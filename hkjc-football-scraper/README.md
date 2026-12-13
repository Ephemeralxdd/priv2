# hkjc-football-scraper

Pulls live football match, odds, and results data from the Hong Kong Jockey
Club's public betting-info GraphQL endpoint (`info.cld.hkjc.com/graphql/base/`)
— the same API that powers bet.hkjc.com. No login, no cookies, no API key.
Python 3.9+, standard library only.

> **Use responsibly.** This reads publicly served data, but automated access
> is likely restricted by HKJC's terms of use. Intended for personal research
> and analysis: keep request rates low (the client throttles by default),
> don't hammer the endpoint, and don't redistribute the data commercially.

## How it works (and why it's built this way)

The endpoint is not an open GraphQL API — it enforces two whitelists:

1. **Query text** must match the queries embedded in the bet.hkjc.com JS
   bundle **byte-for-byte** (whitespace, operation name, everything).
   Anything else returns `WHITELIST_ERROR`. So [hkjc/queries.py](hkjc/queries.py)
   is auto-generated verbatim from the live bundle — never edit or reformat it.
   When HKJC redeploys their frontend and queries start failing, regenerate:

   ```sh
   python3 tools/refresh_queries.py
   ```

2. **Variables** must match a combination the site itself sends. Odds types
   can't be mixed freely: `["HAD","EHA"]` (the HAD page) is accepted,
   `["HAD","HDC"]` is rejected with `Invalid queration arguments`. The valid
   per-page combinations live in [hkjc/pages.py](hkjc/pages.py), replicated
   from the frontend's page→oddsTypes switch. "Every market at once" is done
   the way the site's All Odds page does it: one `ALLODDS` call per match.

Responses may come back gzipped regardless of `Accept-Encoding`; the client
handles that.

## CLI usage

```sh
cd hkjc-football-scraper

# all matches currently on offer (~300)
python3 -m hkjc list

# home/away/draw odds for everything
python3 -m hkjc odds --page HAD

# handicap / hi-lo / correct score pages
python3 -m hkjc odds --page HDC
python3 -m hkjc odds --page HIL
python3 -m hkjc odds --page CRS

# every market for one match (by FBxxxx id from `list`)
python3 -m hkjc odds --page ALLODDS --match FB3407

# every market for every match -> CSV (throttled, one call per match)
python3 -m hkjc odds --all --out data/all_odds.csv

# finished-match results (endpoint keeps roughly the last 30 days)
python3 -m hkjc results --from 2026-08-20 --to 2026-08-23

# any command: --out file.csv / --out file.json --format json

# live dashboard at http://127.0.0.1:8765/ — auto-refreshing HAD odds for
# every offered match, with in-play scores, movement arrows and sparklines.
# The "Corners" view shows, per corner-pool match: live CHL lines/odds,
# in-play corner counts, and H2H + home-only/away-only corner stats
# (footylogic data, prefetched in the background and cached for 6h).
# The 數據 selector switches stats between footylogic (8-game cap) and the
# deep 賽果庫 source (HKJC's own results archive, no game cap — see below);
# --history-months controls its window (default 36, 0 disables). 場數 picks
# how many recent games count (1–20). On the 亮點清單 tab: direction/scope
# filters plus 命中 to relax highlights from 100% (全大/全細) to >=90%/80%
# of games (偏大/偏細)
python3 -m hkjc dashboard            # --port 8765 --interval 15 --no-open

# corner analysis: which upcoming matches offer corner pools…
python3 -m hkjc corners
# …and per match: CHL lines/odds + H2H & recent-form total-corner stats
# (home team = home games only, away team = away games only; avg/max/min)
python3 -m hkjc corners FB3403 FB2839 [--out data/corners.csv]
```

Corner stats come from footylogic.com — HKJC's official stats partner (the
H2H button on bet.hkjc.com) — via [hkjc/footylogic.py](hkjc/footylogic.py).
It shares HKJC's match/team ids, needs no auth, and encodes raw corner counts
in its hi-lo outcomes ("H9" = 9 corners). H2H and recent form cap at the last
8 games (same as HKJC's own site) — the cap is server-side (the response
fields are literally `h2hLast8Encounters` / `recent8Results`) and no
parameter lifts it.

For more than 8 games there is a second, deeper source:
[hkjc/history.py](hkjc/history.py) assembles per-team history from **HKJC's
own results archive** (the `matchResults` query with a `teamId` filter). It
reaches back years (verified to at least Oct 2021), covers every league HKJC
offers, shares HKJC team ids and Chinese names, and carries goals and
home/away corner counts (`resultType 1` = goals, `2` = corners, `stageId 5`
= full time). The endpoint only returns rows for ~1-month windows, so
history is stitched from one request per team per calendar month; past
months never change and are cached on disk under `data/history/` forever,
so after the first sweep only the current month is refreshed. The dashboard
prefetches this in a background thread (nearest corner-pool matches first)
and the 數據 selector switches the whole stats/highlights pipeline between
the two sources. Matches where HKJC recorded no corner result (no corner
pools offered) show corners as not recorded, same as footylogic gaps.

Head-to-head has a third source: [hkjc/footballdata.py](hkjc/footballdata.py)
pulls **football-data.co.uk** per-season CSVs (main European leagues, goals
+ corners, 8 seasons back) and the dashboard uses whichever H2H source has
the most meetings — labelled ・馬會 / ・football-data in the box title.
Team names are resolved automatically by *result fingerprints* (aligning
date+score+venue against the team's HKJC archive games), so there is no
manual name table; resolution fails closed when ambiguous. Cups and
non-European leagues simply fall back to the other two sources.

## Library usage

```python
from hkjc import HKJCFootball, flatten_odds

fb = HKJCFootball()

matches = fb.list_matches()                      # metadata + pool info, no odds
had = fb.fetch_odds("HAD")                       # HAD/EHA odds for all matches
one = fb.fetch_odds("ALLODDS", match_ids=[matches[0]["id"]])
rows = flatten_odds(one)                         # one dict per selection/odds
```

## Market codes (odds types)

| Code | Market | Code | Market |
|------|--------|------|--------|
| HAD | Home/Away/Draw 主客和 | CRS | Correct Score 波膽 |
| FHA | First-Half HAD 半場主客和 | FCS | First-Half Correct Score |
| HHA | HAD w/ Handicap 讓球主客和 | TTG | Total Goals 總入球 |
| HDC | Handicap 讓球 | FTS | First Team to Score 第一隊入球 |
| HIL | Hi-Lo 入球大細 | NTS | Next Team to Score (in-play) |
| FHL | First-Half Hi-Lo | OOE | Odd/Even 入球單雙 |
| CHL | Corner Hi-Lo 角球大細 | HFT | Half-Time/Full-Time 半全場 |
| FCH | First-Half Corner Hi-Lo | FGS | First Goal Scorer 首名入球 |
| CHD | Corner Handicap | LGS | Last Goal Scorer |
| CHP | Tournament Winner 冠軍 | AGS | Anytime Goal Scorer |
| TQL | To Qualify 晉級 | MSP | Match Specials |

E-prefixed codes (EHA, EDC, EHL, ECH, ECS, ETG, …) are companion pools of
the base market and are fetched together with it by the page mapping.
The authoritative list of what a match actually offers is
`poolInfo.definedPools` / `sellingPools` on each match from `list`.

## Layout

- [hkjc/client.py](hkjc/client.py) — transport: headers, throttle, retries, gzip
- [hkjc/queries.py](hkjc/queries.py) — **auto-generated** byte-exact whitelisted queries
- [hkjc/pages.py](hkjc/pages.py) — page→oddsTypes combos + variable builder
- [hkjc/scraper.py](hkjc/scraper.py) — high-level API + `flatten_odds`
- [hkjc/footylogic.py](hkjc/footylogic.py) — footylogic H2H/recent-form corner stats (8-game cap)
- [hkjc/history.py](hkjc/history.py) — deep per-team history from HKJC's results archive
- [hkjc/__main__.py](hkjc/__main__.py) — CLI
- [tools/refresh_queries.py](tools/refresh_queries.py) — regenerate queries from the live bundle
