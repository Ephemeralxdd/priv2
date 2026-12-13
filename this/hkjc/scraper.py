"""High-level scraping API for HKJC football data."""
import time

from .client import HKJCClient
from .pages import build_variables
from . import queries


class HKJCFootball:
    def __init__(self, client=None):
        self.client = client or HKJCClient()

    def list_matches(self):
        """All matches currently offered, with metadata and pool info (no odds)."""
        return self.client.gql(queries.ALL_MATCH_LIST).get("matches") or []

    def fetch_odds(self, page="HAD", **kwargs):
        """Matches with foPools odds for one page's odds-type combination.

        page is a bet.hkjc.com page key (see pages.PAGE_ODDS_TYPES), e.g.
        "HAD", "HDC", "HIL", "CRS", "ALLODDS". kwargs pass through to
        build_variables (match_ids, front_end_ids, tourn_ids, start_date,
        end_date, start_index, end_index, in_play_only, show_all_match).
        """
        variables = build_variables(page, **kwargs)
        return self.client.gql(queries.MATCH_ODDS, variables).get("matches") or []

    def fetch_all_odds(self, match_ids=None, delay=0.5, progress=None):
        """Every offered market for the given matches (default: all matches).

        Fans out one ALLODDS request per match -- the endpoint rejects
        arbitrary odds-type combinations, and per-match ALLODDS is the
        pattern the site itself uses, so it stays whitelisted.
        """
        if match_ids is None:
            match_ids = [m["id"] for m in self.list_matches()]
        out = []
        for n, mid in enumerate(match_ids, 1):
            out.extend(self.fetch_odds("ALLODDS", match_ids=[mid]))
            if progress:
                progress(n, len(match_ids), mid)
            if n < len(match_ids):
                time.sleep(delay)
        return out

    def fetch_results(self, start_date=None, end_date=None, start_index=1, end_index=None, team_id=None):
        """Finished matches with confirmed scores.

        Dates are "YYYY-MM-DD"; the endpoint keeps roughly the last 30 days.
        Pages larger than 20 rows silently return nothing, so results are
        fetched in pages of 20 and concatenated (all of them by default,
        or up to end_index).
        """
        sd = start_date[:10].replace("-", "") if start_date else None
        ed = end_date[:10].replace("-", "") if end_date else None
        page_size = 20
        matches = []
        total = None
        idx = start_index
        while True:
            cap = idx + page_size - 1 if end_index is None else min(idx + page_size - 1, end_index)
            data = self.client.gql(
                queries.MATCH_RESULTS,
                {"startDate": sd, "endDate": ed, "startIndex": idx, "endIndex": cap, "teamId": team_id},
            )
            if total is None:
                total = (data.get("matchNumByDate") or {}).get("total") or 0
            batch = data.get("matches") or []
            matches.extend(batch)
            idx += page_size
            stop_at = total if end_index is None else min(total, end_index)
            if not batch or idx > stop_at:
                break
        return {"total": total, "matches": matches}


def flatten_odds(matches):
    """Flatten match/foPools trees into one row per odds combination."""
    rows = []
    for m in matches:
        base = {
            "match_id": m.get("id"),
            "front_end_id": m.get("frontEndId"),
            "kick_off": m.get("kickOffTime"),
            "status": m.get("status"),
            "tournament": (m.get("tournament") or {}).get("code"),
            "home": (m.get("homeTeam") or {}).get("name_en"),
            "away": (m.get("awayTeam") or {}).get("name_en"),
            "home_ch": (m.get("homeTeam") or {}).get("name_ch"),
            "away_ch": (m.get("awayTeam") or {}).get("name_ch"),
        }
        for pool in m.get("foPools") or []:
            for line in pool.get("lines") or []:
                for comb in line.get("combinations") or []:
                    row = dict(base)
                    row.update(
                        {
                            "odds_type": pool.get("oddsType"),
                            "pool_status": pool.get("status"),
                            "in_play": pool.get("inplay"),
                            "line_id": line.get("lineId"),
                            "condition": line.get("condition"),
                            "main_line": line.get("main"),
                            "comb_id": comb.get("combId"),
                            "selection": comb.get("str"),
                            "odds": comb.get("currentOdds"),
                            "comb_status": comb.get("status"),
                            "updated_at": pool.get("updateAt"),
                        }
                    )
                    rows.append(row)
    return rows
