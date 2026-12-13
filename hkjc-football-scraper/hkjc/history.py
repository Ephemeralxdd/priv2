"""Deep per-team match history from HKJC's own results archive.

The matchResult GraphQL query accepts a teamId filter and reaches back
years (verified to at least Oct 2021), but only returns match rows for
date windows of about one month -- so history is assembled from
calendar-month requests. Within results[]: resultType 1 = goals,
2 = corners; stageId 3 = half time, 5 = full time (same encoding the
`results` CLI command uses).

Compared with footylogic (capped at the last 8 games), this source has
no game cap, covers every league HKJC offers, and shares HKJC team ids
and Chinese names directly. Games where HKJC recorded no corner result
(e.g. no corner pools offered) carry corners=None.

Each team-month is cached on disk under data/history/: a fully passed
month never changes, so it is fetched exactly once; recent months get a
TTL. Delete the cache directory to force a refetch.
"""
import calendar
import json
import time
from datetime import date, timedelta
from pathlib import Path

from .scraper import HKJCFootball

CACHE_DIR = Path(__file__).resolve().parent.parent / "data" / "history"

# a month's results are final once it ended this long ago (results can
# confirm a couple of days late)
FINAL_AFTER_DAYS = 3


def _stage(results, rtype, sid):
    return next(
        (r for r in results or []
         if r.get("resultType") == rtype and r.get("stageId") == sid),
        None,
    )


def _ok_pair(entry):
    """True when an entry carries a real home/away number pair (-1 = none)."""
    return (entry is not None
            and isinstance(entry.get("homeResult"), int) and entry["homeResult"] >= 0
            and isinstance(entry.get("awayResult"), int) and entry["awayResult"] >= 0)


def _trim(m):
    """Reduce one matchResult row to the fields history needs."""
    ft = _stage(m.get("results"), 1, 5)
    if not _ok_pair(ft):
        return None  # abandoned / not settled
    cn = _stage(m.get("results"), 2, 5)
    home, away = m.get("homeTeam") or {}, m.get("awayTeam") or {}
    tourn = m.get("tournament") or {}
    corners_ok = _ok_pair(cn)
    return {
        "ko": m.get("kickOffTime") or m.get("matchDate") or "",
        "homeId": str(home.get("id")),
        "awayId": str(away.get("id")),
        "home": home.get("name_ch") or home.get("name_en") or "",
        "away": away.get("name_ch") or away.get("name_en") or "",
        "comp": tourn.get("name_ch") or tourn.get("name_en") or tourn.get("code") or "",
        "hg": ft.get("homeResult"), "ag": ft.get("awayResult"),
        "hc": cn.get("homeResult") if corners_ok else None,
        "ac": cn.get("awayResult") if corners_ok else None,
    }


class ResultsHistory:
    def __init__(self, fb=None, months=14, cache_dir=CACHE_DIR, recent_ttl=6 * 3600):
        self.fb = fb or HKJCFootball()
        self.months = max(1, int(months))
        self.cache_dir = Path(cache_dir)
        self.recent_ttl = recent_ttl
        self._mem = {}  # (team_id, "YYYYMM") -> {"fetched": ts, "games": [...]}

    def _month_windows(self):
        """[(year, month), ...] newest first, covering self.months months."""
        y, m = date.today().year, date.today().month
        out = []
        for _ in range(self.months):
            out.append((y, m))
            y, m = (y - 1, 12) if m == 1 else (y, m - 1)
        return out

    def _is_final(self, y, m):
        last = date(y, m, calendar.monthrange(y, m)[1])
        return date.today() > last + timedelta(days=FINAL_AFTER_DAYS)

    def _cache_path(self, team_id, ym):
        return self.cache_dir / str(team_id) / ("%s.json" % ym)

    def _load_month(self, team_id, y, m):
        ym = "%04d%02d" % (y, m)
        key = (str(team_id), ym)
        ent = self._mem.get(key)
        final = self._is_final(y, m)
        if ent and (final or time.time() - ent["fetched"] < self.recent_ttl):
            return ent["games"]

        path = self._cache_path(team_id, ym)
        if ent is None and path.exists():
            try:
                ent = json.loads(path.read_text(encoding="utf-8"))
                self._mem[key] = ent
                if final or time.time() - ent.get("fetched", 0) < self.recent_ttl:
                    return ent["games"]
            except (ValueError, OSError):
                ent = None

        sd = "%04d-%02d-01" % (y, m)
        ed = "%04d-%02d-%02d" % (y, m, calendar.monthrange(y, m)[1])
        res = self.fb.fetch_results(start_date=sd, end_date=ed, team_id=str(team_id))
        games = [g for g in (_trim(mm) for mm in res["matches"]) if g]
        ent = {"fetched": time.time(), "games": games}
        self._mem[key] = ent
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(ent, ensure_ascii=False), encoding="utf-8")
        except OSError:
            pass  # read-only filesystem: memory cache still works
        return games

    def team_games(self, team_id):
        """All recorded games for a team in the window, newest first."""
        games = []
        for y, m in self._month_windows():
            games.extend(self._load_month(team_id, y, m))
        games.sort(key=lambda g: g["ko"], reverse=True)
        return games

    # ---- fixture-level views in the dashboard's game-dict shape ----

    @staticmethod
    def _side_view(games, team_id):
        """Games from one team's perspective (same keys as footylogic form)."""
        out = []
        for g in games:
            at_home = g["homeId"] == str(team_id)
            tg, og = (g["hg"], g["ag"]) if at_home else (g["ag"], g["hg"])
            tc, oc = (g["hc"], g["ac"]) if at_home else (g["ac"], g["hc"])
            out.append({
                "d": g["ko"][5:10], "opp": g["away"] if at_home else g["home"],
                "comp": g["comp"], "score": "%s:%s" % (tg, og),
                "c": tc + oc if tc is not None else None, "tc": tc, "oc": oc,
                "g": tg + og, "tg": tg, "og": og,
                "v": "H" if at_home else "A",
            })
        return out

    def deep_stats(self, home_id, away_id):
        """H2H + venue-split recent form for one fixture, dashboard-shaped."""
        home_id, away_id = str(home_id), str(away_id)
        hgames = self.team_games(home_id)
        agames = self.team_games(away_id)
        h2h = []
        for g in hgames:
            if away_id not in (g["homeId"], g["awayId"]):
                continue
            at_home = g["homeId"] == home_id
            h2h.append({
                # 對賽跨年，日期連年份（近績先用 MM-DD）
                "d": g["ko"][2:10], "opp": "%s 對 %s" % (g["home"], g["away"]),
                "comp": g["comp"], "score": "%s:%s" % (g["hg"], g["ag"]),
                "c": g["hc"] + g["ac"] if g["hc"] is not None else None,
                "g": g["hg"] + g["ag"],
                "v": "H" if at_home else "A",
                # current home/away team's own goals in that meeting
                "hg": g["hg"] if at_home else g["ag"],
                "ag": g["ag"] if at_home else g["hg"],
            })
        hv = self._side_view(hgames, home_id)
        av = self._side_view(agames, away_id)
        return {
            "months": self.months,
            "h2h": {"games": h2h},
            "home": {"games": [g for g in hv if g["v"] == "H"], "all": {"games": hv}},
            "away": {"games": [g for g in av if g["v"] == "A"], "all": {"games": av}},
        }
