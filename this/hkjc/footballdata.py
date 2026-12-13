"""football-data.co.uk history source -- deep multi-season H2H with corners.

Free per-season CSVs for the main European leagues (England, Scotland,
Spain, Italy, Germany, France, Netherlands, Belgium, Portugal, Turkey,
Greece), one row per played league game with goals and corners (HC/AC).
Used to extend head-to-head history far beyond footylogic's 8 meetings
and the HKJC archive window. League games only -- cups/other regions are
not covered and silently return nothing.

Team-name mapping is automatic: football-data spells names its own way
("Man United", "Nott'm Forest"), so instead of an alias table we resolve
each HKJC team by *result fingerprints* -- the football-data team whose
(date, score, venue) rows line up with the team's known games from the
HKJC results archive is the same club. Requires >=4 aligned games and a
clear margin over the runner-up, otherwise resolution fails closed.

Season files: past seasons never change (cached on disk forever under
data/footballdata/); the current season gets a TTL.
"""
import csv
import io
import json
import time
import urllib.request
from datetime import date, datetime, timedelta
from pathlib import Path

CACHE_DIR = Path(__file__).resolve().parent.parent / "data" / "footballdata"
BASE = "https://www.football-data.co.uk/mmz4281/%s/%s.csv"
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}


def div_for(tourn_name_en):
    """HKJC tournament name -> football-data division code, or None."""
    n = (tourn_name_en or "").lower()
    has = lambda *ws: all(w in n for w in ws)
    if has("english", "premier league"): return "E0"
    if has("english", "championship"): return "E1"
    if has("english", "league one"): return "E2"
    if has("english", "league two"): return "E3"
    if has("scottish", "premier"): return "SC0"
    if has("italian", "division 1"): return "I1"
    if has("italian", "division 2"): return "I2"
    if has("spanish", "division 1"): return "SP1"
    if has("spanish", "division 2"): return "SP2"
    if has("german", "division 1"): return "D1"
    if has("german", "division 2"): return "D2"
    if has("french", "division 1"): return "F1"
    if has("french", "division 2"): return "F2"
    if has("dutch", "division 1"): return "N1"
    if has("belgian"): return "B1"
    if has("portuguese"): return "P1"
    if has("turkish"): return "T1"
    if has("greek"): return "G1"
    return None


def _parse_date(s):
    for fmt in ("%d/%m/%Y", "%d/%m/%y"):
        try:
            return datetime.strptime(s, fmt).date().isoformat()
        except (ValueError, TypeError):
            pass
    return None


def _num(s):
    try:
        return int(s)
    except (TypeError, ValueError):
        return None


class FootballData:
    def __init__(self, seasons=8, cache_dir=CACHE_DIR, recent_ttl=6 * 3600,
                 min_interval=0.3):
        self.seasons = seasons
        self.cache_dir = Path(cache_dir)
        self.recent_ttl = recent_ttl
        self.min_interval = min_interval
        self._last = 0.0
        self._mem = {}       # (season, div) -> {"fetched": ts, "rows": [...]}
        self._resolved = {}  # (div, team_key) -> fd name or None

    def _season_codes(self):
        """['2526', '2425', ...] newest first; season flips in July."""
        today = date.today()
        start = today.year if today.month >= 7 else today.year - 1
        return ["%02d%02d" % ((start - i) % 100, (start - i + 1) % 100)
                for i in range(self.seasons)]

    def _load(self, season, div):
        key = (season, div)
        current = season == self._season_codes()[0]
        ent = self._mem.get(key)
        if ent and (not current or time.time() - ent["fetched"] < self.recent_ttl):
            return ent["rows"]
        path = self.cache_dir / season / ("%s.json" % div)
        if ent is None and path.exists():
            try:
                ent = json.loads(path.read_text(encoding="utf-8"))
                self._mem[key] = ent
                if not current or time.time() - ent.get("fetched", 0) < self.recent_ttl:
                    return ent["rows"]
            except (ValueError, OSError):
                ent = None

        wait = self.min_interval - (time.monotonic() - self._last)
        if wait > 0:
            time.sleep(wait)
        self._last = time.monotonic()
        try:
            req = urllib.request.Request(BASE % (season, div), headers=UA)
            with urllib.request.urlopen(req, timeout=20) as r:
                body = r.read()
        except Exception:
            # keep whatever stale copy we had; otherwise remember the miss
            if ent:
                return ent["rows"]
            body = b""
        rows = []
        if body:
            try:
                text = body.decode("utf-8-sig")
            except UnicodeDecodeError:
                text = body.decode("latin-1")
            for rec in csv.DictReader(io.StringIO(text)):
                d = _parse_date((rec.get("Date") or "").strip())
                home, away = (rec.get("HomeTeam") or "").strip(), (rec.get("AwayTeam") or "").strip()
                hg, ag = _num(rec.get("FTHG")), _num(rec.get("FTAG"))
                if not d or not home or not away or hg is None or ag is None:
                    continue
                rows.append({"date": d, "home": home, "away": away,
                             "hg": hg, "ag": ag,
                             "hc": _num(rec.get("HC")), "ac": _num(rec.get("AC"))})
        ent = {"fetched": time.time(), "rows": rows}
        self._mem[key] = ent
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(ent, ensure_ascii=False), encoding="utf-8")
        except OSError:
            pass
        return rows

    def _all_rows(self, div):
        rows = []
        for season in self._season_codes():
            rows.extend(self._load(season, div))
        return rows

    def resolve(self, div, hkjc_games, team_id, cache_key=None):
        """Find the football-data name for an HKJC team by result fingerprints.

        hkjc_games: raw games from ResultsHistory.team_games(team_id).
        Returns the fd team name, or None if no confident match.
        """
        key = (div, cache_key or str(team_id))
        if key in self._resolved:
            return self._resolved[key]
        team_id = str(team_id)
        prints = []  # (iso_date, own, opp, at_home)
        for g in hkjc_games[:40]:
            at_home = g["homeId"] == team_id
            prints.append((g["ko"][:10],
                           g["hg"] if at_home else g["ag"],
                           g["ag"] if at_home else g["hg"], at_home))
        scores = {}
        for r in self._all_rows(div):
            for name, own, opp, at_home in (
                    (r["home"], r["hg"], r["ag"], True),
                    (r["away"], r["ag"], r["hg"], False)):
                for pd, po, pq, ph in prints:
                    # HKJC dates are HKT: European evening games land a day later
                    if ph == at_home and po == own and pq == opp and \
                            abs((date.fromisoformat(pd) - date.fromisoformat(r["date"])).days) <= 1:
                        scores[name] = scores.get(name, 0) + 1
                        break
        best = sorted(scores.items(), key=lambda x: -x[1])
        name = None
        if best and best[0][1] >= 4 and (len(best) == 1 or best[0][1] >= best[1][1] + 2):
            name = best[0][0]
        self._resolved[key] = name
        return name

    def h2h_rows(self, div, name_a, name_b):
        """All league meetings between two fd team names, newest first."""
        out = [r for r in self._all_rows(div)
               if {r["home"], r["away"]} == {name_a, name_b}]
        out.sort(key=lambda r: r["date"], reverse=True)
        return out
