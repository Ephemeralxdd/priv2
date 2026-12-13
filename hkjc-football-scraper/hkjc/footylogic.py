"""Client for footylogic.com -- HKJC's official stats partner (Bettorlogic).

This is the API behind the H2H icon on bet.hkjc.com. It shares HKJC's ids:
eventId = HKJC match id, team ids = HKJC team ids, so results chain directly
from the GraphQL scraper. No auth. Parameter conventions (reverse-engineered
from the footylogic frontend):

  channelId=1 always; languageId 1=Chinese 2=English
  marketGroupId: 1=HAD/handicap 2=hi-lo+corners (h2h) 4=corners (recentform)
  optionIdH/optionIdA: 1=all games 2=home games only 3=away games only

Corner counts are encoded in outcomeName as "H<n>"/"L<n>" where <n> is the
actual number of corners (e.g. line 8.5 -> "H9" means 9 corners, over).
"""
import gzip
import json
import re
import time
import urllib.request

BASE = "https://api.footylogic.com/"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36"
    ),
    "Origin": "https://footylogic.com",
    "Referer": "https://footylogic.com/",
    "Accept": "application/json",
}

_OUTCOME = re.compile(r"^[HL](\d+)$")


def _corners_from(hilo_list):
    """Extract the raw corner count from a cornersHiLo outcome list."""
    for o in hilo_list or []:
        m = _OUTCOME.match(o.get("outcomeName") or "")
        if m:
            return int(m.group(1))
    return None


class FootyLogic:
    def __init__(self, min_interval=0.4, timeout=25):
        self.min_interval = min_interval
        self.timeout = timeout
        self._last = 0.0

    def _get(self, path):
        wait = self.min_interval - (time.monotonic() - self._last)
        if wait > 0:
            time.sleep(wait)
        self._last = time.monotonic()
        req = urllib.request.Request(BASE + path, headers=HEADERS)
        with urllib.request.urlopen(req, timeout=self.timeout) as r:
            body = r.read()
        if body[:2] == b"\x1f\x8b":
            body = gzip.decompress(body)
        return json.loads(body).get("data")

    def banner(self, event_id):
        """Team ids/names, positions and odds for one HKJC match id."""
        return self._get(
            "match/h2h/banner?languageId=2&channelId=1&eventId=%s" % event_id
        )

    def h2h_corners(self, event_id):
        """Last head-to-head encounters with total corner counts.

        Returns [{kickOff, home, away, scoreFT, corners, cornersHT}, ...]
        newest first; corners is None when not recorded.
        """
        data = self._get(
            "match/h2h/h2h-information?languageId=2&channelId=1&eventId=%s"
            "&marketGroupId=2&optionId=1&mode=2" % event_id
        )
        out = []
        for e in (data or {}).get("h2hLast8Encounters") or []:
            out.append(
                {
                    "kickOff": e.get("kickOff"),
                    "competition": e.get("competitionName"),
                    "home": e.get("homeTeamName"),
                    "away": e.get("awayTeamName"),
                    "scoreFT": e.get("scoreFT"),
                    "corners": _corners_from(e.get("cornersHiLo")),
                    "cornersHT": _corners_from(e.get("cornersHiLoHT")),
                }
            )
        return out

    def recent_corners(self, home_team_id, away_team_id, option_h=2, option_a=3):
        """Recent games with corners. Options: 1=all games, 2=home games
        only, 3=away games only. Defaults: home team's HOME games only and
        away team's AWAY games only (optionIdH=2 / optionIdA=3).

        Returns {"home": [...], "away": [...]}, each entry
        {kickOff, opp, competition, score, corners, cornersHT,
         teamCorners, teamCornersHT, oppCorners}. teamCorners is the team's
        OWN corner count in that game (from teamCornerHiLo); oppCorners is
        derived as total - own.
        """
        data = self._get(
            "match/h2h/recentform-information?languageId=2&channelId=1"
            "&homeTeamId=%s&awayTeamId=%s&marketGroupId=4"
            "&optionIdH=%s&optionIdA=%s&mode=2"
            % (home_team_id, away_team_id, option_h, option_a)
        )
        rf = (data or {}).get("recent8Results") or {}
        out = {}
        for side, key in (("home", "homeTeam"), ("away", "awayTeam")):
            games = []
            for e in rf.get(key) or []:
                total = _corners_from(e.get("cornerHiLo"))
                own = _corners_from(e.get("teamCornerHiLo"))
                games.append(
                    {
                        "kickOff": e.get("kickOff"),
                        "opp": e.get("oppTeamName"),
                        "competition": e.get("competitionName"),
                        "homeOrAway": e.get("homeOrAway"),
                        "score": e.get("fullTimeScore"),
                        "corners": total,
                        "cornersHT": _corners_from(e.get("cornerHiLoHT")),
                        "teamCorners": own,
                        "teamCornersHT": _corners_from(e.get("teamCornerHiLoHT")),
                        "oppCorners": total - own
                        if total is not None and own is not None
                        else None,
                    }
                )
            out[side] = games
        return out


def corner_stats(values):
    """avg/max/min over the games where a corner count exists."""
    vs = [v for v in values if v is not None]
    if not vs:
        return None
    return {
        "n": len(vs),
        "avg": round(sum(vs) / len(vs), 1),
        "max": max(vs),
        "min": min(vs),
    }
