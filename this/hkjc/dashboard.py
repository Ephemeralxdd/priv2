"""Local real-time dashboard: polls HKJC odds and serves a live page.

    python3 -m hkjc dashboard [--port 8765] [--interval 15]

Two background threads:
  - OddsPoller refreshes HAD + CHL (corners hi-lo) odds for every offered
    match each cycle (two GraphQL requests) and keeps movement history.
  - CornerStatsCache slowly prefetches footylogic H2H / recent-form corner
    stats per match (3 requests each, throttled, nearest kickoff first) and
    caches them -- they only change when new games are played.

The page polls /api/state and re-renders in place; it has an odds view and
a corners view.
"""
import json
import os
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from .footballdata import FootballData, div_for
from .footylogic import FootyLogic, corner_stats
from .history import ResultsHistory
from .scraper import HKJCFootball

HISTORY_CAP = 400  # odds points kept per selection (only stored on change)

CORNER_POOLS = ["CHL", "ECH", "FHC", "FCH", "CHD", "ECD",
                "CHH", "CHA", "CEH", "CEA", "CFH", "CFA"]


class OddsPoller(threading.Thread):
    def __init__(self, interval=15.0):
        super().__init__(daemon=True)
        self.interval = max(5.0, interval)
        self.fb = HKJCFootball()
        self.lock = threading.Lock()
        self.state = {"ts": None, "interval": self.interval, "matches": [], "error": None}
        self._history = {}  # (match_id, selection_key) -> [[unix_ts, odds], ...]

    def run(self):
        while True:
            started = time.time()
            try:
                self._poll()
            except Exception as exc:  # keep serving the last good snapshot
                with self.lock:
                    self.state = dict(self.state, error=str(exc))
            time.sleep(max(1.0, self.interval - (time.time() - started)))

    def _track(self, match_id, sel_key, value, now, keep_points=True):
        """Record a price point; returns {v, prev, dir, changed[, hist]}."""
        key = (match_id, sel_key)
        hist = self._history.setdefault(key, [])
        if not hist or hist[-1][1] != value:
            hist.append([now, value])
            del hist[:-HISTORY_CAP]
        prev = hist[-2][1] if len(hist) >= 2 else None
        out = {
            "v": value,
            "prev": prev,
            "dir": 0 if prev is None else (1 if value > prev else -1),
            "changed": hist[-1][0],
        }
        if keep_points:
            out["hist"] = hist[-60:]
        return out

    def _pool_lines(self, match_id, fetched_match, pool_code, now, seen):
        """Extract hi-lo lines for one pool, tracking odds movement."""
        pool = next(
            (p for p in (fetched_match.get("foPools") if fetched_match else None) or []
             if p.get("oddsType") == pool_code), None
        )
        lines = []
        for line in (pool.get("lines") if pool else None) or []:
            combs = {c.get("str"): c.get("currentOdds")
                     for c in line.get("combinations") or []}
            entry = {"line": line.get("condition"), "main": bool(line.get("main"))}
            for side in ("H", "L"):
                try:
                    v = float(combs.get(side))
                except (TypeError, ValueError):
                    continue
                sel_key = "%s:%s:%s" % (pool_code, side, entry["line"])
                seen.add((match_id, sel_key))
                entry[side.lower()] = self._track(match_id, sel_key, v, now,
                                                  keep_points=False)
            lines.append(entry)
        return lines

    def _poll(self):
        matches = self.fb.fetch_odds("HAD")
        pools_by_id = {}  # field name -> {match_id: fetched match}
        for field, page in (("chl", "CHL"), ("hil", "HIL"),
                            ("teamchl", "TEAMCHL"), ("teamhil", "TEAMHIL")):
            try:
                pools_by_id[field] = {m["id"]: m for m in self.fb.fetch_odds(page)}
            except Exception:
                pools_by_id[field] = {}  # that view just shows no odds this cycle

        now = int(time.time())
        out = []
        seen = set()
        for m in matches:
            had = next(
                (p for p in m.get("foPools") or [] if p.get("oddsType") == "HAD"), None
            )
            odds = {}
            for line in (had.get("lines") if had else None) or []:
                for c in line.get("combinations") or []:
                    sel = c.get("str")
                    try:
                        v = float(c.get("currentOdds"))
                    except (TypeError, ValueError):
                        continue
                    seen.add((m["id"], sel))
                    odds[sel] = self._track(m["id"], sel, v, now)

            chl_lines = self._pool_lines(
                m["id"], pools_by_id["chl"].get(m["id"]), "CHL", now, seen)
            hil_lines = self._pool_lines(
                m["id"], pools_by_id["hil"].get(m["id"]), "HIL", now, seen)
            tc_m = pools_by_id["teamchl"].get(m["id"])
            th_m = pools_by_id["teamhil"].get(m["id"])
            team_lines = {
                "chh": self._pool_lines(m["id"], tc_m, "CHH", now, seen),
                "cha": self._pool_lines(m["id"], tc_m, "CHA", now, seen),
                "hlh": self._pool_lines(m["id"], th_m, "HLH", now, seen),
                "hla": self._pool_lines(m["id"], th_m, "HLA", now, seen),
            }

            pool_info = m.get("poolInfo") or {}
            defined = [p for p in CORNER_POOLS if p in (pool_info.get("definedPools") or [])]
            selling = [p for p in CORNER_POOLS if p in (pool_info.get("sellingPools") or [])]

            rr = m.get("runningResult") or {}
            out.append(
                {
                    "id": m["id"],
                    "fe": m.get("frontEndId"),
                    "homeId": (m.get("homeTeam") or {}).get("id"),
                    "awayId": (m.get("awayTeam") or {}).get("id"),
                    "ko": m.get("kickOffTime"),
                    "status": m.get("status"),
                    "tourn": (m.get("tournament") or {}).get("code"),
                    "tournName": (m.get("tournament") or {}).get("name_en"),
                    "tournNameCh": (m.get("tournament") or {}).get("name_ch"),
                    "home": (m.get("homeTeam") or {}).get("name_en"),
                    "away": (m.get("awayTeam") or {}).get("name_en"),
                    "homeCh": (m.get("homeTeam") or {}).get("name_ch"),
                    "awayCh": (m.get("awayTeam") or {}).get("name_ch"),
                    "score": [rr.get("homeScore"), rr.get("awayScore")]
                    if rr.get("homeScore") is not None
                    else None,
                    "liveCorners": [rr.get("homeCorner"), rr.get("awayCorner")]
                    if rr.get("homeCorner") is not None
                    else None,
                    "odds": odds,
                    "chl": chl_lines,
                    "hil": hil_lines,
                    "chh": team_lines["chh"],
                    "cha": team_lines["cha"],
                    "hlh": team_lines["hlh"],
                    "hla": team_lines["hla"],
                    "cornerPools": {"defined": defined, "selling": selling},
                }
            )
        for key in [k for k in self._history if k not in seen]:
            del self._history[key]
        with self.lock:
            self.state = {
                "ts": now,
                "interval": self.interval,
                "matches": out,
                "error": None,
            }


class CornerStatsCache(threading.Thread):
    """Slowly prefetch footylogic corner stats for matches with corner pools.

    3 HTTP requests per match, throttled; results cached for `ttl` seconds
    (H2H / recent form only change when new games are played).
    """

    def __init__(self, poller, ttl=6 * 3600):
        super().__init__(daemon=True)
        self.poller = poller
        self.ttl = ttl
        self.fl = FootyLogic(min_interval=0.6)
        self.lock = threading.Lock()
        self.cache = {}  # match_id -> {"at": ts, "ok": bool, ...stats}
        self._team_ch = None  # english name -> chinese name

    def _ch(self, name_en):
        """Translate a team name to Chinese via HKJC's team list."""
        if self._team_ch is None:
            try:
                from . import queries

                teams = self.poller.fb.client.gql(queries.TEAM_LIST).get("teamList") or []
                self._team_ch = {
                    t["name_en"]: t["name_ch"]
                    for t in teams
                    if t.get("name_en") and t.get("name_ch")
                }
            except Exception:
                self._team_ch = {}
        return self._team_ch.get(name_en) or name_en or ""

    @staticmethod
    def _goals(score):
        """'2:1' -> (2, 1); anything unparseable -> (None, None)."""
        try:
            a, b = str(score or "").split(":")
            return int(a), int(b)
        except (ValueError, TypeError):
            return None, None

    def _fetch(self, match_id):
        banner = self.fl.banner(match_id) or {}
        h2h = self.fl.h2h_corners(match_id)
        recent = self.fl.recent_corners(banner["homeTeamId"], banner["awayTeamId"])
        h2h_games = []
        for g in h2h:
            hg, ag = self._goals(g.get("scoreFT"))
            # venue from the CURRENT home team's perspective
            at_home = g.get("home") == banner.get("homeTeamName")
            h2h_games.append(
                {"d": (g.get("kickOff") or "")[2:10],  # 對賽跨年，日期連年份
                 "opp": "%s 對 %s" % (self._ch(g["home"]), self._ch(g["away"])),
                 "comp": g.get("competition"),
                 "score": g.get("scoreFT"), "c": g["corners"],
                 "g": hg + ag if hg is not None else None,
                 "v": "H" if at_home else "A",
                 # current home/away team's own goals in that meeting
                 "hg": (hg if at_home else ag) if hg is not None else None,
                 "ag": (ag if at_home else hg) if hg is not None else None}
            )

        def compact(games):
            out = []
            for g in games:
                own, opp = self._goals(g.get("score"))
                ha = str(g.get("homeOrAway") or "").upper()
                out.append(
                    {"d": (g.get("kickOff") or "")[5:10], "opp": self._ch(g.get("opp")),
                     "comp": g.get("competition"),
                     "score": g.get("score"), "c": g.get("corners"),
                     "tc": g.get("teamCorners"), "oc": g.get("oppCorners"),
                     "g": own + opp if own is not None else None,
                     "tg": own, "og": opp,
                     "v": "H" if ha.startswith("H") else "A" if ha.startswith("A") else None}
                )
            return out

        def form(games):
            gs = compact(games)
            return {
                "stats": corner_stats([g["c"] for g in gs]),
                "statsTeam": corner_stats([g["tc"] for g in gs]),
                "statsOpp": corner_stats([g["oc"] for g in gs]),
                "goals": {
                    "stats": corner_stats([g["g"] for g in gs]),
                    "statsTeam": corner_stats([g["tg"] for g in gs]),
                    "statsOpp": corner_stats([g["og"] for g in gs]),
                },
                "games": gs,
            }

        recent_all = self.fl.recent_corners(
            banner["homeTeamId"], banner["awayTeamId"], option_h=1, option_a=1)
        same = [g for g in h2h_games if g["v"] == "H"]
        rev = [g for g in h2h_games if g["v"] == "A"]

        def venue_split(games, key):
            return {"stats": corner_stats([g[key] for g in games]), "total": len(games)}

        home = form(recent["home"])
        home["all"] = form(recent_all["home"])
        away = form(recent["away"])
        away["all"] = form(recent_all["away"])
        return {
            "ok": True,
            "comp": banner.get("competitionName"),
            "h2h": {
                "stats": corner_stats([g["c"] for g in h2h_games]),
                "sameVenue": venue_split(same, "c"),
                "reverseVenue": venue_split(rev, "c"),
                "goals": {
                    "stats": corner_stats([g["g"] for g in h2h_games]),
                    "sameVenue": venue_split(same, "g"),
                    "reverseVenue": venue_split(rev, "g"),
                    "statsTeam": corner_stats([g["hg"] for g in h2h_games]),
                    "statsOpp": corner_stats([g["ag"] for g in h2h_games]),
                },
                "games": h2h_games,
            },
            "home": home,
            "away": away,
        }

    def run(self):
        while True:
            with self.poller.lock:
                matches = [dict(m) for m in self.poller.state["matches"]]
            # corner-pool matches first (both views need them), then by kickoff
            matches.sort(key=lambda m: (
                not (m.get("cornerPools") or {}).get("defined"),
                m.get("status") == "PREEVENT",
                m.get("ko") or "",
            ))
            now = time.time()
            for m in matches:
                with self.lock:
                    ent = self.cache.get(m["id"])
                if ent and now - ent["at"] < self.ttl:
                    continue
                try:
                    entry = self._fetch(m["id"])
                except Exception as exc:
                    entry = {"ok": False, "err": str(exc)}
                entry["at"] = time.time()
                with self.lock:
                    self.cache[m["id"]] = entry
            time.sleep(30)


class DeepStatsCache(threading.Thread):
    """Prefetch deep per-team history from HKJC's own results archive.

    Assembled from monthly matchResult queries per team (see history.py):
    no 8-game cap, every HKJC league, corners + goals. Team-months are
    cached (past months on disk, permanently), so after the first sweep
    only the current month refreshes. First fetch of a new team costs
    `months` requests, hence the separate slow thread -- footylogic stats
    stay as fast as before and deep data streams in behind them.
    """

    def __init__(self, poller, months=36, ttl=6 * 3600):
        super().__init__(daemon=True)
        self.poller = poller
        self.months = months
        self.ttl = ttl
        self.hist = ResultsHistory(months=months)  # own client/connection
        self.fd = FootballData()  # multi-season European-league H2H
        self.lock = threading.Lock()
        self.cache = {}  # match_id -> {"at": ts, "ok": bool, ...}

    def _fd_h2h(self, m):
        """Multi-season H2H from football-data, dashboard-shaped, or None.

        Teams are resolved by result fingerprints against their HKJC
        archive games (already cached by deep_stats), so no name table.
        """
        div = div_for(m.get("tournName"))
        if not div:
            return None
        ha = self.fd.resolve(div, self.hist.team_games(m["homeId"]), m["homeId"])
        aa = self.fd.resolve(div, self.hist.team_games(m["awayId"]), m["awayId"])
        if not ha or not aa:
            return None
        home_ch = m.get("homeCh") or m.get("home") or ""
        away_ch = m.get("awayCh") or m.get("away") or ""
        comp = m.get("tournNameCh") or m.get("tournName") or ""
        games = []
        for r in self.fd.h2h_rows(div, ha, aa):
            cur_home = r["home"] == ha  # current home team at home that day
            games.append({
                "d": r["date"][2:],
                "opp": "%s 對 %s" % ((home_ch, away_ch) if cur_home else (away_ch, home_ch)),
                "comp": comp,
                "score": "%d:%d" % (r["hg"], r["ag"]),
                "c": r["hc"] + r["ac"] if r["hc"] is not None and r["ac"] is not None else None,
                "g": r["hg"] + r["ag"],
                "v": "H" if cur_home else "A",
                "hg": r["hg"] if cur_home else r["ag"],
                "ag": r["ag"] if cur_home else r["hg"],
            })
        return games

    def run(self):
        while True:
            with self.poller.lock:
                matches = [dict(m) for m in self.poller.state["matches"]]
            # same priority as CornerStatsCache: corner matches, nearest first
            matches.sort(key=lambda m: (
                not (m.get("cornerPools") or {}).get("defined"),
                m.get("status") == "PREEVENT",
                m.get("ko") or "",
            ))
            now = time.time()
            for m in matches:
                if not m.get("homeId") or not m.get("awayId"):
                    continue
                with self.lock:
                    ent = self.cache.get(m["id"])
                if ent and now - ent["at"] < self.ttl:
                    continue
                try:
                    entry = dict(self.hist.deep_stats(m["homeId"], m["awayId"]),
                                 ok=True, comp=m.get("tournNameCh") or m.get("tournName"))
                    try:
                        fdh = self._fd_h2h(m)
                        if fdh and len(fdh) > len(entry["h2h"]["games"]):
                            entry["h2h"] = {"games": fdh}
                            entry["h2hSrc"] = "football-data"
                    except Exception:
                        pass  # extension only -- archive h2h stays
                except Exception as exc:
                    entry = {"ok": False, "err": str(exc)}
                entry["at"] = time.time()
                with self.lock:
                    self.cache[m["id"]] = entry
            time.sleep(30)


class DashboardHandler(BaseHTTPRequestHandler):
    poller = None  # set by serve()
    corners = None
    deep = None

    def _send(self, code, ctype, body):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path.startswith("/api/state"):
            with self.poller.lock:
                state = dict(self.poller.state)
                state["matches"] = [dict(m) for m in state["matches"]]
            with self.corners.lock:
                for m in state["matches"]:
                    ent = self.corners.cache.get(m["id"])
                    if ent and ent.get("ok"):
                        m["cornerStats"] = {k: ent[k] for k in ("comp", "h2h", "home", "away")}
                    elif ent:
                        m["cornerStats"] = {"error": ent.get("err", "unavailable")}
                    # no entry yet -> key absent -> page shows "loading"
            # page version = dashboard.html mtime; the page reloads itself
            # when this changes, so edits show up without a manual refresh
            try:
                state["pageVer"] = int((Path(__file__).parent / "dashboard.html").stat().st_mtime)
            except OSError:
                pass
            if self.deep is not None:
                state["historyMonths"] = self.deep.months
                with self.deep.lock:
                    for m in state["matches"]:
                        ent = self.deep.cache.get(m["id"])
                        if ent and ent.get("ok"):
                            m["cornerStatsDeep"] = {
                                k: ent[k]
                                for k in ("comp", "months", "h2h", "home", "away", "h2hSrc")
                                if k in ent}
                        elif ent:
                            m["cornerStatsDeep"] = {"error": ent.get("err", "unavailable")}
            self._send(200, "application/json", json.dumps(state).encode())
        elif self.path in ("/", "/index.html"):
            page = (Path(__file__).parent / "dashboard.html").read_bytes()
            self._send(200, "text/html; charset=utf-8", page)
        else:
            self._send(404, "text/plain", b"not found")

    def log_message(self, fmt, *args):
        pass


def serve(port=8765, interval=15.0, open_browser=True, host="127.0.0.1",
          history_months=36):
    # Render (and most PaaS) inject PORT and expect a bind on 0.0.0.0
    port = int(os.environ.get("PORT", port))
    if os.environ.get("PORT"):
        host = "0.0.0.0"
        open_browser = False
    history_months = int(os.environ.get("HISTORY_MONTHS", history_months))

    poller = OddsPoller(interval=interval)
    poller.start()
    corners = CornerStatsCache(poller)
    corners.start()
    deep = None
    if history_months > 0:
        deep = DeepStatsCache(poller, months=history_months)
        deep.start()
    DashboardHandler.poller = poller
    DashboardHandler.corners = corners
    DashboardHandler.deep = deep
    httpd = ThreadingHTTPServer((host, port), DashboardHandler)
    url = "http://%s:%d/" % (host, port)
    print("HKJC dashboard on %s (refresh every %.0fs, Ctrl+C to stop)" % (url, poller.interval))
    if open_browser:
        webbrowser.open(url)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nstopped")
