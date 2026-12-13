"""CLI for the HKJC football scraper.

    python3 -m hkjc list
    python3 -m hkjc odds --page HAD
    python3 -m hkjc odds --page ALLODDS --match FB3407
    python3 -m hkjc odds --all --out data/all_odds.csv
    python3 -m hkjc results --from 2026-08-20 --to 2026-08-23
"""
import argparse
import csv
import json
import sys

from .pages import PAGE_ODDS_TYPES
from .scraper import HKJCFootball, flatten_odds


def write_rows(rows, out, fmt):
    if not rows:
        print("no rows to write", file=sys.stderr)
        return
    if fmt == "csv":
        keys = list(rows[0].keys())
        with open(out, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=keys, extrasaction="ignore")
            w.writeheader()
            w.writerows(rows)
    else:
        with open(out, "w", encoding="utf-8") as f:
            json.dump(rows, f, ensure_ascii=False, indent=2)
    print("wrote %d rows -> %s" % (len(rows), out))


def resolve_match_ids(fb, tokens):
    """Accept internal ids or FBxxxx front-end ids."""
    fe = [t for t in tokens if t.upper().startswith("FB")]
    ids = [t for t in tokens if not t.upper().startswith("FB")]
    if fe:
        wanted = {t.upper() for t in fe}
        listing = fb.list_matches()
        found = {m["frontEndId"]: m["id"] for m in listing if m["frontEndId"] in wanted}
        missing = wanted - set(found)
        if missing:
            sys.exit("match ids not currently offered: %s" % ", ".join(sorted(missing)))
        ids.extend(found.values())
    return ids


def cmd_list(fb, args):
    matches = fb.list_matches()
    rows = [
        {
            "match_id": m["id"],
            "front_end_id": m["frontEndId"],
            "kick_off": m["kickOffTime"],
            "status": m["status"],
            "tournament": (m.get("tournament") or {}).get("code"),
            "home": (m.get("homeTeam") or {}).get("name_en"),
            "away": (m.get("awayTeam") or {}).get("name_en"),
            "pools": "+".join((m.get("poolInfo") or {}).get("sellingPools") or []),
        }
        for m in matches
    ]
    if args.out:
        write_rows(rows, args.out, args.format)
    else:
        for r in rows:
            print(
                "%(front_end_id)s  %(kick_off)s  %(status)-10s %(tournament)-5s %(home)s vs %(away)s"
                % {**r, "kick_off": (r["kick_off"] or "")[:16]}
            )
        print("-- %d matches" % len(rows))


def cmd_odds(fb, args):
    if args.all or (args.match and args.page == "ALLODDS"):
        ids = resolve_match_ids(fb, args.match) if args.match else None
        matches = fb.fetch_all_odds(
            match_ids=ids,
            delay=args.delay,
            progress=lambda n, t, _: print("  %d/%d" % (n, t), end="\r", file=sys.stderr),
        )
        print(file=sys.stderr)
    else:
        ids = resolve_match_ids(fb, args.match) if args.match else None
        matches = fb.fetch_odds(args.page, match_ids=ids)
    rows = flatten_odds(matches)
    if args.out:
        write_rows(rows, args.out, args.format)
    else:
        for r in rows:
            print(
                "%s %-28s %-4s line=%-12s %-6s %s"
                % (
                    r["front_end_id"],
                    "%s vs %s" % (r["home"], r["away"]),
                    r["odds_type"],
                    r["condition"] or "-",
                    r["selection"],
                    r["odds"],
                )
            )
        print("-- %d odds rows across %d matches" % (len(rows), len(matches)))


def cmd_results(fb, args):
    res = fb.fetch_results(start_date=args.date_from, end_date=args.date_to,
                           start_index=args.start, end_index=args.end)
    rows = []
    for m in res["matches"]:
        # results[] mixes stages and measures: resultType 1=goals 2=corners,
        # stageId 3=half-time 5=full-time
        def stage(rtype, sid, results=m.get("results") or []):
            return next(
                (r for r in results if r.get("resultType") == rtype and r.get("stageId") == sid),
                None,
            )

        ft, ht, corners = stage(1, 5), stage(1, 3), stage(2, 5)
        rows.append(
            {
                "match_id": m["id"],
                "front_end_id": m["frontEndId"],
                "kick_off": m["kickOffTime"],
                "tournament": (m.get("tournament") or {}).get("code"),
                "home": (m.get("homeTeam") or {}).get("name_en"),
                "away": (m.get("awayTeam") or {}).get("name_en"),
                "home_score": ft.get("homeResult") if ft else None,
                "away_score": ft.get("awayResult") if ft else None,
                "ht_home": ht.get("homeResult") if ht else None,
                "ht_away": ht.get("awayResult") if ht else None,
                "corners_home": corners.get("homeResult") if corners else None,
                "corners_away": corners.get("awayResult") if corners else None,
                "payout_confirmed": ft.get("payoutConfirmed") if ft else None,
            }
        )
    if args.out:
        write_rows(rows, args.out, args.format)
    else:
        for r in rows:
            print(
                "%(front_end_id)s  %(kick_off).16s  %(tournament)-5s %(home)s %(home_score)s - %(away_score)s %(away)s"
                % r
            )
        print("-- %d of %s results" % (len(rows), res["total"]))


CORNER_POOLS = ["CHL", "ECH", "FHC", "FCH", "CHD", "ECD",
                "CHH", "CHA", "CEH", "CEA", "CFH", "CFA"]


def _fmt_games(games):
    """Compact newest-first corner list, '-' where not recorded."""
    return " ".join("-" if g["corners"] is None else str(g["corners"]) for g in games)


def _fmt_stats(s):
    if not s:
        return "no corner data"
    return "n=%d  avg %.1f  max %d  min %d" % (s["n"], s["avg"], s["max"], s["min"])


def cmd_corners(fb, args):
    from .footylogic import FootyLogic, corner_stats

    listing = fb.list_matches()
    by_fe = {m["frontEndId"]: m for m in listing}

    def corner_pools(m):
        defined = (m.get("poolInfo") or {}).get("definedPools") or []
        selling = (m.get("poolInfo") or {}).get("sellingPools") or []
        return ([p for p in CORNER_POOLS if p in defined],
                [p for p in CORNER_POOLS if p in selling])

    if not args.matches:  # overview: which matches have corners to play
        rows = []
        for m in sorted(listing, key=lambda x: x["kickOffTime"] or ""):
            if any(w in (m.get("status") or "") for w in ("ENDED", "COMPLETED")):
                continue
            defined, selling = corner_pools(m)
            if defined:
                rows.append((m, defined, selling))
        for m, defined, selling in rows:
            print("%s  %s  %-5s %-45s %-18s selling: %s" % (
                m["frontEndId"], (m["kickOffTime"] or "")[5:16],
                (m.get("tournament") or {}).get("code"),
                "%s vs %s" % (m["homeTeam"]["name_en"], m["awayTeam"]["name_en"]),
                " ".join(defined), " ".join(selling) or "-"))
        print("-- %d of %d matches offer corner pools "
              "(pass FB ids for H2H/recent-form corner stats)" % (len(rows), len(listing)))
        return

    fl = FootyLogic()
    report = []
    for fe in args.matches:
        m = by_fe.get(fe.upper())
        if not m:
            print("%s: not currently offered" % fe, file=sys.stderr)
            continue
        defined, selling = corner_pools(m)
        entry = {
            "front_end_id": m["frontEndId"],
            "home": m["homeTeam"]["name_en"], "away": m["awayTeam"]["name_en"],
            "kick_off": m["kickOffTime"],
            "tournament": (m.get("tournament") or {}).get("name_en"),
            "corner_pools": defined, "selling_now": selling,
            "chl_lines": [], "h2h": None, "home_form": None, "away_form": None,
        }

        # current CHL (corners hi-lo) lines and odds from HKJC
        try:
            om = fb.fetch_odds("CHL", match_ids=[m["id"]])
            for pool in (om[0].get("foPools") if om else None) or []:
                if pool.get("oddsType") != "CHL":
                    continue
                for line in pool.get("lines") or []:
                    combs = {c.get("str"): c.get("currentOdds")
                             for c in line.get("combinations") or []}
                    entry["chl_lines"].append({
                        "line": line.get("condition"), "main": bool(line.get("main")),
                        "hi": combs.get("H"), "lo": combs.get("L")})
        except Exception as exc:
            print("%s: CHL odds unavailable (%s)" % (fe, exc), file=sys.stderr)

        # footylogic: H2H + recent home-only/away-only corner counts
        try:
            banner = fl.banner(m["id"]) or {}
            h2h = fl.h2h_corners(m["id"])
            recent = fl.recent_corners(banner["homeTeamId"], banner["awayTeamId"])
            entry["h2h"] = {"games": h2h,
                            "stats": corner_stats([g["corners"] for g in h2h])}
            for key, games in (("home_form", recent["home"]), ("away_form", recent["away"])):
                entry[key] = {
                    "games": games,
                    "stats": corner_stats([g["corners"] for g in games]),
                    "stats_team": corner_stats([g["teamCorners"] for g in games]),
                    "stats_opp": corner_stats([g["oppCorners"] for g in games]),
                }
        except Exception as exc:
            print("%s: no footylogic stats (%s)" % (fe, exc), file=sys.stderr)
        report.append(entry)

        # ---- display ----
        print("%s  %s vs %s  ·  %s  ·  KO %s HKT" % (
            entry["front_end_id"], entry["home"], entry["away"],
            entry["tournament"], (entry["kick_off"] or "")[5:16]))
        print("  corner pools: %s   selling now: %s" % (
            " ".join(defined) or "NONE", " ".join(selling) or "-"))
        if entry["chl_lines"]:
            print("  CHL odds:  " + "   ".join(
                "%s%s → Hi %s / Lo %s" % ("[main] " if l["main"] else "",
                                          l["line"], l["hi"], l["lo"])
                for l in entry["chl_lines"]))
        if entry["h2h"]:
            print("  H2H last %d meetings:        %s   (%s)" % (
                len(entry["h2h"]["games"]), _fmt_stats(entry["h2h"]["stats"]),
                _fmt_games(entry["h2h"]["games"])))
        for key, team, label in (("home_form", entry["home"], "HOME"),
                                 ("away_form", entry["away"], "AWAY")):
            form = entry[key]
            if not form:
                continue
            print("  %-22s %s:  %s   (%s)" % (
                team, label, _fmt_stats(form["stats"]), _fmt_games(form["games"])))
            if form.get("stats_team"):
                print("  %-22s   single-side: own %s%s" % (
                    "", _fmt_stats(form["stats_team"]),
                    "  |  conceded " + _fmt_stats(form["stats_opp"])
                    if form.get("stats_opp") else ""))
        print("  (total corners per game, newest first; '-' = not recorded)")
        print()

    if args.out:
        if args.format == "json":
            with open(args.out, "w", encoding="utf-8") as f:
                json.dump(report, f, ensure_ascii=False, indent=2)
            print("wrote %d matches -> %s" % (len(report), args.out))
        else:
            rows = []
            for e in report:
                row = {k: e[k] for k in ("front_end_id", "home", "away", "kick_off")}
                row["corner_pools"] = "+".join(e["corner_pools"])
                main = next((l for l in e["chl_lines"] if l["main"]),
                            e["chl_lines"][0] if e["chl_lines"] else None)
                row.update({"chl_line": main and main["line"],
                            "chl_hi": main and main["hi"], "chl_lo": main and main["lo"]})
                for scope in ("h2h", "home_form", "away_form"):
                    s = (e.get(scope) or {}).get("stats") or {}
                    for k in ("n", "avg", "max", "min"):
                        row["%s_%s" % (scope, k)] = s.get(k)
                for scope in ("home_form", "away_form"):
                    s = (e.get(scope) or {}).get("stats_team") or {}
                    for k in ("avg", "max", "min"):
                        row["%s_own_%s" % (scope, k)] = s.get(k)
                rows.append(row)
            write_rows(rows, args.out, "csv")


def cmd_dashboard(fb, args):
    from .dashboard import serve

    serve(port=args.port, interval=args.interval, open_browser=not args.no_open,
          history_months=args.history_months)


def main():
    ap = argparse.ArgumentParser(prog="hkjc", description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("list", help="list all currently offered matches")
    p.set_defaults(func=cmd_list)

    p = sub.add_parser("odds", help="fetch odds")
    p.add_argument("--page", default="HAD", choices=sorted(PAGE_ODDS_TYPES),
                   help="odds page / market group (default: HAD)")
    p.add_argument("--match", nargs="+", metavar="ID",
                   help="limit to matches (FBxxxx front-end ids or internal ids)")
    p.add_argument("--all", action="store_true",
                   help="every market for every match (one ALLODDS call per match)")
    p.add_argument("--delay", type=float, default=0.5,
                   help="seconds between per-match calls with --all (default 0.5)")
    p.set_defaults(func=cmd_odds)

    p = sub.add_parser("corners", help="corner markets + H2H/recent-form corner stats")
    p.add_argument("matches", nargs="*", metavar="FBID",
                   help="FBxxxx ids for detailed stats; none = list matches with corner pools")
    p.set_defaults(func=cmd_corners)

    p = sub.add_parser("results", help="fetch finished-match results")
    p.add_argument("--from", dest="date_from", metavar="YYYY-MM-DD")
    p.add_argument("--to", dest="date_to", metavar="YYYY-MM-DD")
    p.add_argument("--start", type=int, default=1, help="pagination start index")
    p.add_argument("--end", type=int, default=None,
                   help="stop at this result index (default: fetch all)")
    p.set_defaults(func=cmd_results)

    for sp in sub.choices.values():
        sp.add_argument("--out", help="write to file instead of stdout")
        sp.add_argument("--format", choices=["json", "csv"], default="csv",
                        help="output file format (default csv)")

    p = sub.add_parser("dashboard", help="serve a live-updating local odds dashboard")
    p.add_argument("--port", type=int, default=8765)
    p.add_argument("--interval", type=float, default=15,
                   help="seconds between odds refreshes (default 15, min 5)")
    p.add_argument("--no-open", action="store_true", help="don't open the browser")
    p.add_argument("--history-months", type=int, default=36,
                   help="months of deep results history to assemble per team "
                        "(HKJC results archive; 0 disables; default 36; "
                        "past months cache to disk so the cost is one-off)")
    p.set_defaults(func=cmd_dashboard)

    args = ap.parse_args()
    args.func(HKJCFootball(), args)


if __name__ == "__main__":
    main()
