"""Page -> odds-type combinations, replicated from the bet.hkjc.com frontend.

The endpoint validates VARIABLES as well as query text: an odds-type list is
only accepted if it exactly matches one of the combinations the site itself
sends for some page (e.g. ["HAD","EHA"] passes, ["HAD","HDC"] is rejected
with "Invalid queration arguments"). This table is the frontend's `mi(page)`
switch and `build_variables` mirrors its `hi(params)` variable builder.
If HKJC changes their frontend, re-derive both from the current main.*.js.
"""

_ALLODDS = [
    "HAD", "EHA", "SGA", "CHP", "TQL", "FHA", "HHA", "HDC", "EDC", "HIL",
    "EHL", "FHL", "CHL", "ECH", "FCH", "CRS", "ECS", "FCS", "FTS", "TTG",
    "ETG", "OOE", "FGS", "HFT", "MSP", "NTS", "ENT", "FHH", "FHC", "CHD",
    "ECD", "EHH", "AGS", "LGS", "NGS", "HLH", "HLA", "FLH", "FLA", "ELH",
    "ELA", "CHH", "CHA", "CFH", "CFA", "CEH", "CEA",
]

_INPLAY_ALL = [
    "HAD", "EHA", "CHP", "TQL", "FHA", "HHA", "HDC", "EDC", "HIL", "EHL",
    "FHL", "CHL", "ECH", "FCH", "CRS", "ECS", "FCS", "AGS", "NGS", "FTS",
    "TTG", "ETG", "NTS", "ENT", "FHH", "FHC", "CHD", "ECD", "EHH", "HLH",
    "HLA", "FLH", "FLA", "ELH", "ELA", "CHH", "CHA", "CFH", "CFA", "CEH",
    "CEA",
]

PAGE_ODDS_TYPES = {
    "HOME": ["HAD", "EHA"],
    "HAD": ["HAD", "EHA"],
    "OFM": ["HAD", "EHA"],
    "INPLAY": ["HAD", "EHA"],
    "FHA": ["FHA"],
    "HHA": ["HHA", "EHH"],
    "FHH": ["FHH"],
    "HDC": ["HDC", "EDC"],
    "HIL": ["HIL", "EHL"],
    "FHL": ["FHL"],
    "CHL": ["CHL", "ECH"],
    "FHC": ["FHC"],
    "CHD": ["CHD", "ECD"],
    "FCH": ["FCH"],
    "CRS": ["CRS", "ECS"],
    "FCS": ["FCS"],
    "FTS": ["FTS"],
    "NTS": ["NTS", "ENT"],
    "OOE": ["OOE"],
    "TTG": ["TTG", "ETG"],
    "HFT": ["HFT"],
    "FGS": ["FGS"],
    "LGS": ["LGS"],
    "AGS": ["AGS"],
    "NGS": ["NGS"],
    "MSP": ["MSP"],
    "SGA": ["SGA"],
    "TEAMHIL": ["HLH", "HLA", "ELH", "ELA"],
    "TEAMFHL": ["FLH", "FLA"],
    "TEAMCHL": ["CHH", "CHA", "CEH", "CEA"],
    "TEAMFCH": ["CFH", "CFA"],
    "CHP": ["CHP"],
    "TQL": ["TQL"],
    "TOURNAMENT": ["CHP", "TQL", "GPW", "GPF", "TPS", "TSP"],
    "ALLODDS": _ALLODDS,
    "INPLAY_ALL": _INPLAY_ALL,
}


def build_variables(
    page,
    match_ids=None,
    front_end_ids=None,
    tourn_ids=None,
    tourn_id=None,
    start_date=None,
    end_date=None,
    start_index=None,
    end_index=None,
    in_play_only=False,
    show_all_match=False,
    early_settlement_only=False,
):
    """Mirror of the frontend's hi() variable builder for match queries.

    start_date/end_date accept "YYYY-MM-DD" and are converted to the
    "YYYYMMDD" form the endpoint expects.
    """
    if page not in PAGE_ODDS_TYPES:
        raise KeyError(
            "unknown page %r; valid pages: %s" % (page, ", ".join(sorted(PAGE_ODDS_TYPES)))
        )
    odds_types = PAGE_ODDS_TYPES[page]
    return {
        "fbOddsTypes": odds_types,
        "fbOddsTypesM": ["ALL"] if page in ("OFM", "INPLAY") else odds_types,
        "inplayOnly": "INPLAY" in page or in_play_only,
        "featuredMatchesOnly": page == "OFM",
        "startDate": start_date[:10].replace("-", "") if start_date else None,
        "endDate": end_date[:10].replace("-", "") if end_date else None,
        "tournIds": tourn_ids or None,
        "matchIds": match_ids or None,
        "tournId": tourn_id or None,
        "tournProfileId": None,
        "subType": None,
        "startIndex": start_index or None,
        "endIndex": end_index or None,
        "frontEndIds": front_end_ids or None,
        "earlySettlementOnly": early_settlement_only is True,
        "showAllMatch": show_all_match is True,
        "tday": None,
        "tIdList": None,
    }
