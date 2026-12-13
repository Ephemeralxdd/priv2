# -*- coding: utf-8 -*-
"""
HKJC 足智彩 · 亞盤分析系統 v2
=================================
1. 只保留「馬會已開售亞洲讓球 (HDC)」的比賽
2. 用 1X2 (HAD) + 大細 (HIL) 反推雙方入球期望 (Dixon-Coles Poisson 模型)
3. 由模型計出公平亞盤、公平水位、每邊 EV
4. 跨市場比較 (亞盤 vs 1X2) + 盤口/水位走勢 → 偵測莊家是否「誘」某一邊
5. 每次分析自動存快照 (SQLite)，越多快照，走勢/陷阱判斷越準
6. SofaScore 陣容搜尋 (模糊配對隊名 + 傷停名單)
7. 走地分析：現時比數 + 剩餘時間入球模型 (馬會即場讓球以全場比數結算)
8. 賽果輸入 (手動 / 馬會自動下載) → 結算建議、計 ROI，並自動調整各陷阱訊號權重
9. 大細 (入球大細) EV + 陷阱偵測
10. 公眾熱門方：SofaScore 球迷投票 / 經驗法則，用嚟加權陷阱指數
11. 分數 Kelly 注碼建議 (單注 / 每日上限)
12. 投注紀錄：自動結算盈虧
13. 收盤值 CLV：評估建議同你自己落注嘅價錢係咪好過收盤

注意：所有「陷阱」訊號都是統計/經驗法則，並不保證結果。請理性投注。
"""
import sys
import os
import csv
import math
import time
import sqlite3
import difflib
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path
from collections import defaultdict
from functools import lru_cache

# Force UTF-8
os.environ["PYTHONIOENCODING"] = "utf-8"
# line_buffering=True：每行即刻顯示 (唔係會卡喺緩衝區，cmd 見唔到持續監察 / 追蹤嘅輸出)
for _s in (sys.stdout, sys.stderr):
    try:
        _s.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)
    except (AttributeError, ValueError):
        pass

# 支援兩種放法：
#   (a) 放喺 hkjc-football-scraper/ 根目錄
#   (b) 放喺 hkjc-football-scraper/hkjc/ 入面 (同原本 code 一樣)
if __package__:
    from .scraper import HKJCFootball
else:
    project_root = str(Path(__file__).resolve().parent.parent)
    if project_root not in sys.path:
        sys.path.insert(0, project_root)
    from hkjc.scraper import HKJCFootball

try:
    from sofascrape import SofascoreClient
    HAS_SOFASCORE = True
except ImportError:
    HAS_SOFASCORE = False


# ============================================================
# 設定
# ============================================================
MAX_GOALS = 10            # 比分矩陣上限
DC_RHO = -0.06            # Dixon-Coles 低比分修正 (負數 = 0-0/1-1 機會略高)
EV_THRESHOLD = 0.03       # EV >= 3% 才算有價值
TRAP_WARN = 40            # 陷阱分數 >= 40 發出警告
MIN_MOVE_MINUTES = 20     # 開盤快照與現在相隔至少 N 分鐘才計走勢
LOW_WATER = 1.80
HIGH_WATER = 2.00
INCLUDE_INPLAY = False    # 是否包括走地中的比賽
OU_EV_THRESHOLD = 0.03    # 大細 EV 門檻
OU_TRAP_WARN = 35
PUBLIC_VOTE_BIAS = 0.08   # SofaScore 投票比去水機會高 8% 以上 = 公眾熱門方
BIG_CLUBS = ["real madrid", "barcelona", "manchester united", "manchester city", "liverpool",
             "arsenal", "chelsea", "tottenham", "bayern munich", "juventus", "inter milan",
             "ac milan", "paris saint germain", "borussia dortmund", "atletico madrid", "napoli",
             "newcastle", "aston villa", "benfica", "porto", "ajax", "celtic", "rangers"]
DEFAULT_SETTINGS = {"bankroll": 10000.0, "kelly_frac": 0.25, "max_pct": 0.03, "daily_pct": 0.10,
                    "lean_pct": 0.005, "use_bias": 1.0, "use_calib": 1.0,
                    "use_learn_live": 1.0, "auto_results_min": 60.0}
# 傾向 (Lean) 分級門檻：分數 = 相對公平價優勢 % + 陷阱 / 公眾 / 走勢加減分
LEAN_GRADES = ((2.8, "A"), (1.8, "B"), (1.0, "C"))
MIN_CAL_MATCHES = 8       # 當日至少 N 場先做市場校準
DEFAULT_CAL_B = 0.85      # 場次唔夠時用嘅預設校準斜率
DB_PATH = Path(__file__).resolve().with_name("hkjc_odds_history.db")
CSV_DIR = Path(__file__).resolve().parent

CLOSED_POOL_STATUS = {"SELLINGSTOPPED", "SUSPENDED", "CLOSED", "PAYOUTSTARTED",
                      "PAYOUTSTOPPED", "REFUNDBEFORESUSPEND", "REFUND", "SETTLED"}
INPLAY_MATCH_STATUS = {"FIRSTHALF", "HALFTIME", "SECONDHALF", "FULLTIME", "INPLAY",
                       "ETFIRSTHALF", "ETSECONDHALF", "PENALTY", "RESULTFINAL",
                       "MATCHENDED", "ABANDONED", "POSTPONED", "CANCELLED"}


# ============================================================
# 基本工具
# ============================================================
def to_float(x):
    try:
        v = float(str(x).strip())
        return v if v > 0 else None
    except (TypeError, ValueError):
        return None


def parse_hdc_line(condition: str):
    """'-0.5/-1.0' -> -0.75 ; '+0.5' -> 0.5 ; '0/-0.5' -> -0.25"""
    if condition is None:
        return None
    c = str(condition).strip().replace(" ", "").replace("[", "").replace("]", "")
    try:
        if "/" in c:
            a, b = c.split("/")
            return (float(a) + float(b)) / 2
        return float(c)
    except ValueError:
        return None


def split_line(line: float):
    """四分一盤拆成兩半注，例如 -0.75 -> [-1.0, -0.5]"""
    x4 = round(line * 4)
    if x4 % 2 != 0:
        return [(x4 - 1) / 4, (x4 + 1) / 4]
    return [x4 / 4]


def fmt_line(line):
    """-0.75 -> '-0.5/-1'  (方便睇)"""
    if line is None:
        return "-"
    parts = split_line(line)
    f = lambda v: ("+" if v > 0 else "") + (f"{v:g}")
    return "/".join(f(p) for p in parts) if len(parts) == 2 else f(parts[0])


def devig_power(odds):
    """Power method 去水 (比比例法更能處理熱門/冷門偏差)"""
    imp = [1 / o for o in odds]
    if sum(imp) <= 1:
        s = sum(imp)
        return [p / s for p in imp]
    lo, hi = 1.0, 10.0
    for _ in range(60):
        k = (lo + hi) / 2
        if sum(p ** k for p in imp) > 1:
            lo = k
        else:
            hi = k
    k = (lo + hi) / 2
    probs = [p ** k for p in imp]
    s = sum(probs)
    return [p / s for p in probs]


def margin(odds):
    return sum(1 / o for o in odds) - 1


# ============================================================
# 讀取馬會資料 (只要已開售)
# ============================================================
def get_pool(match, odds_type):
    for pool in match.get("foPools") or []:
        if pool.get("oddsType") == odds_type:
            return pool
    return None


def pool_is_open(pool):
    if not pool:
        return False
    status = str(pool.get("status") or "").upper()
    if status in CLOSED_POOL_STATUS:
        return False
    if pool.get("sellStatus") and str(pool["sellStatus"]).upper() in CLOSED_POOL_STATUS:
        return False
    return True


def match_is_eligible(match):
    if INCLUDE_INPLAY:
        return True
    status = str(match.get("status") or "").upper()
    return status not in INPLAY_MATCH_STATUS


def pick_main_line(pool):
    lines = [l for l in (pool.get("lines") or [])
             if str(l.get("status") or "AVAILABLE").upper() in ("AVAILABLE", "")]
    if not lines:
        lines = pool.get("lines") or []
    mains = [l for l in lines if l.get("main")]
    return mains[0] if mains else (lines[0] if lines else None)


def read_combos(line, mapping):
    out = {}
    for comb in line.get("combinations") or []:
        if str(comb.get("status") or "AVAILABLE").upper() not in ("AVAILABLE", ""):
            continue
        sel = (comb.get("str") or "").upper()
        for key, aliases in mapping.items():
            if sel in aliases:
                out[key] = to_float(comb.get("currentOdds"))
    return out


def get_main_hdc(match):
    pool = get_pool(match, "HDC")
    if not pool_is_open(pool):
        return None
    line = pick_main_line(pool)
    if not line:
        return None
    hdc = parse_hdc_line(line.get("condition"))
    odds = read_combos(line, {"h": ("H", "HOME", "1"), "a": ("A", "AWAY", "2")})
    if hdc is None or not odds.get("h") or not odds.get("a"):
        return None
    if min(odds["h"], odds["a"]) <= 1.0:
        return None
    return {"condition": line.get("condition"), "line": hdc, "h": odds["h"], "a": odds["a"]}


def get_had_odds(match):
    pool = get_pool(match, "HAD")
    if not pool_is_open(pool):
        return None
    for line in pool.get("lines") or []:
        o = read_combos(line, {"h": ("H", "HOME", "1"), "d": ("D", "DRAW", "X"),
                               "a": ("A", "AWAY", "2")})
        if o.get("h") and o.get("d") and o.get("a") and min(o.values()) > 1:
            return o
    return None


def get_main_hil(match):
    pool = get_pool(match, "HIL")
    if not pool_is_open(pool):
        return None
    line = pick_main_line(pool)
    if not line:
        return None
    t = parse_hdc_line(line.get("condition"))
    o = read_combos(line, {"o": ("H", "HIGH", "O", "OVER"), "u": ("L", "LOW", "U", "UNDER")})
    if t is None or not o.get("o") or not o.get("u"):
        return None
    return {"line": t, "o": o["o"], "u": o["u"]}


def safe_fetch(fb, odds_type):
    try:
        return fb.fetch_odds(odds_type) or []
    except Exception as e:
        print(f"  (讀取 {odds_type} 失敗: {e})")
        return []


# ============================================================
# 入球模型 (Dixon-Coles Poisson)
# ============================================================
@lru_cache(maxsize=200000)
def pois_vec(lam):
    p = [math.exp(-lam)]
    for k in range(1, MAX_GOALS + 1):
        p.append(p[-1] * lam / k)
    return tuple(p)


class GoalModel:
    def __init__(self, lh, la, rho=DC_RHO, offset=(0, 0)):
        """offset = 現時比數 (走地用)：最終比數 = 現時比數 + 剩餘時間入球"""
        self.lh, self.la, self.rho = lh, la, rho
        self.offset = offset
        oh, oa = offset
        ph, pa = pois_vec(round(lh, 4)), pois_vec(round(la, 4))
        m = [[ph[i] * pa[j] for j in range(MAX_GOALS + 1)] for i in range(MAX_GOALS + 1)]
        # Dixon-Coles 修正
        m[0][0] *= max(0.0, 1 - lh * la * rho)
        m[0][1] *= max(0.0, 1 + lh * rho)
        m[1][0] *= max(0.0, 1 + la * rho)
        m[1][1] *= max(0.0, 1 - rho)
        s = sum(map(sum, m))
        self.matrix = [[v / s for v in row] for row in m]
        self.diff = defaultdict(float)   # 主 - 客
        self.total = defaultdict(float)
        for i, row in enumerate(self.matrix):
            for j, v in enumerate(row):
                self.diff[i - j + oh - oa] += v
                self.total[i + j + oh + oa] += v

    def p1x2(self):
        h = sum(v for d, v in self.diff.items() if d > 0)
        d = self.diff.get(0, 0.0)
        return h, d, 1 - h - d

    def ah_home(self, line):
        """主隊讓 line 的結果: (贏機會, 走盤, 輸機會)，四分一盤每半各佔 0.5"""
        halves = split_line(line)
        w = p = l = 0.0
        for h in halves:
            for d, v in self.diff.items():
                x = d + h
                if x > 1e-9: w += v
                elif x < -1e-9: l += v
                else: p += v
        n = len(halves)
        return w / n, p / n, l / n

    def ou_over(self, line):
        halves = split_line(line)
        w = p = l = 0.0
        for h in halves:
            for t, v in self.total.items():
                x = t - h
                if x > 1e-9: w += v
                elif x < -1e-9: l += v
                else: p += v
        n = len(halves)
        return w / n, p / n, l / n

    def top_scores(self, n=5):
        oh, oa = self.offset
        cells = [(self.matrix[i][j], f"{i + oh}-{j + oa}") for i in range(MAX_GOALS + 1)
                 for j in range(MAX_GOALS + 1)]
        return sorted(cells, reverse=True)[:n]


def win_share(w, l):
    """撇除走盤後的公平「贏面」，公平賠率 = 1 / win_share"""
    return w / (w + l) if (w + l) > 0 else 0.5


def ev(w, l, odds):
    """每 $1 注碼的期望值 (已包括走盤退款)"""
    return w * (odds - 1) - l


def fit_model(p_h, p_d, p_a, hil=None, offset=(0, 0), rho=DC_RHO, lo=0.15, hi=4.2, step=0.15):
    """由 1X2 (+ 大細) 反推 λ主 / λ客，粗→細格點搜尋"""
    target_over = None
    if hil:
        qo, _ = devig_power([hil["o"], hil["u"]])
        target_over = (hil["line"], qo)

    def loss(lh, la):
        m = GoalModel(lh, la, rho, offset)
        h, d, a = m.p1x2()
        e = (h - p_h) ** 2 + (d - p_d) ** 2 + (a - p_a) ** 2
        if target_over:
            w, _, l = m.ou_over(target_over[0])
            e += 0.7 * (win_share(w, l) - target_over[1]) ** 2
        return e

    best = (9e9, 1.0, 1.0)
    floor = lo
    lo_h, hi_h, lo_a, hi_a = lo, hi, lo, hi
    for _ in range(3):
        lh = lo_h
        while lh <= hi_h + 1e-9:
            la = lo_a
            while la <= hi_a + 1e-9:
                e = loss(lh, la)
                if e < best[0]:
                    best = (e, lh, la)
                la += step
            lh += step
        _, bh, ba = best
        lo_h, hi_h = max(floor / 3, bh - step), bh + step
        lo_a, hi_a = max(floor / 3, ba - step), ba + step
        step /= 5
    err, lh, la = best
    return GoalModel(lh, la, rho, offset), math.sqrt(err)


def implied_supremacy_from_ah(total_goals, line, q_home, offset=(0, 0), rho=DC_RHO):
    """固定總入球，找出令亞盤去水後機會吻合的「主隊淨勝球期望」(走地 = 剩餘時間)"""
    lim = max(0.02, total_goals - 0.01) if offset != (0, 0) or rho == 0 else max(0.3, total_goals - 0.06)
    lo, hi = -lim, lim
    for _ in range(40):
        s = (lo + hi) / 2
        m = GoalModel((total_goals + s) / 2, (total_goals - s) / 2, rho, offset)
        w, _, l = m.ah_home(line)
        if win_share(w, l) < q_home:
            lo = s
        else:
            hi = s
    return (lo + hi) / 2


def fair_line(model):
    best = None
    for k in range(-16, 17):
        L = k / 4
        w, _, l = model.ah_home(L)
        gap = abs(win_share(w, l) - 0.5)
        if best is None or gap < best[0]:
            best = (gap, L)
    return best[1]


# ============================================================
# 資料庫：快照 + 賽果
# ============================================================
SNAP_EXTRA_COLS = {"ev_h": "REAL", "ev_a": "REAL", "q_home": "REAL", "trap_score": "REAL",
                   "rec": "TEXT", "rec_side": "TEXT", "codes": "TEXT",
                   "total": "REAL", "s_cal": "REAL", "t_hil": "REAL", "t_1x2": "REAL",
                   "ou_ev_o": "REAL", "ou_ev_u": "REAL", "ou_trap": "REAL", "ou_rec": "TEXT",
                   "ou_rec_side": "TEXT", "ou_codes": "TEXT", "pub_side": "TEXT",
                   "lean_side": "TEXT", "lean_grade": "TEXT", "ou_lean_side": "TEXT", "ou_lean_grade": "TEXT",
                   "league": "TEXT", "q_over": "REAL"}


def db():
    con = sqlite3.connect(DB_PATH)
    con.execute("""CREATE TABLE IF NOT EXISTS snap(
        match_id TEXT, ts TEXT, kick TEXT, front_id TEXT, home TEXT, away TEXT,
        hdc_line REAL, hdc_h REAL, hdc_a REAL,
        had_h REAL, had_d REAL, had_a REAL,
        hil_line REAL, hil_o REAL, hil_u REAL,
        s_ah REAL, s_1x2 REAL, true_h REAL)""")
    have = {row[1] for row in con.execute("PRAGMA table_info(snap)")}
    for col, typ in SNAP_EXTRA_COLS.items():          # 舊資料庫自動升級
        if col not in have:
            con.execute(f"ALTER TABLE snap ADD COLUMN {col} {typ}")
    con.execute("CREATE INDEX IF NOT EXISTS ix_snap ON snap(match_id, ts)")
    con.execute("""CREATE TABLE IF NOT EXISTS results(
        match_id TEXT PRIMARY KEY, hg INTEGER, ag INTEGER, source TEXT, ts TEXT)""")
    con.execute("CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value REAL)")
    con.execute("""CREATE TABLE IF NOT EXISTS votes(
        match_id TEXT PRIMARY KEY, v1 INTEGER, vx INTEGER, v2 INTEGER, ts TEXT)""")
    con.execute("""CREATE TABLE IF NOT EXISTS bets(
        id INTEGER PRIMARY KEY AUTOINCREMENT, ts TEXT, match_id TEXT, front_id TEXT,
        home TEXT, away TEXT, kick TEXT, market TEXT, side TEXT, line REAL, odds REAL,
        stake REAL, live INTEGER, model_ev REAL, status TEXT DEFAULT 'OPEN', pnl REAL)""")
    return con


def load_history(con, match_id):
    cols = ["ts", "hdc_line", "hdc_h", "hdc_a", "had_h", "had_d", "had_a", "s_ah", "s_1x2", "true_h",
            "hil_line", "hil_o", "hil_u", "t_hil", "t_1x2"]
    cur = con.execute(f"SELECT {', '.join(cols)} FROM snap WHERE match_id=? ORDER BY ts", (match_id,))
    return [dict(zip(cols, row)) for row in cur.fetchall()]


def save_snapshots(con, results):
    ts = datetime.now().isoformat(timespec="seconds")
    rows = []
    for r in results:
        hil = r["hil"] or {}
        codes = ",".join(f"{c}:{sg:+d}" for c, sg in r.get("codes", []))
        rows.append((r["id"], ts, r["kick"], r["front_id"], r["home_ch"], r["away_ch"],
                     r["line"], r["hdc_h"], r["hdc_a"], *r["had"],
                     hil.get("line"), hil.get("o"), hil.get("u"),
                     r["s_ah"], r["s_1x2"], r["true_h"],
                     r["ev_h"], r["ev_a"], r.get("q_home_raw", win_share(r["p_win"], r["p_lose"])), r["trap_score"],
                     r["recommendation"], r["best_side"] if r["recommendation"].startswith("★") else None,
                     codes,
                     r["total"], r["s_cal"], r.get("t_hil"), r.get("t_1x2"),
                     r.get("ou_ev_o"), r.get("ou_ev_u"), r.get("ou_trap"), r.get("ou_rec"),
                     r.get("ou_best") if (r.get("ou_rec") or "").startswith("★") else None,
                     ",".join(f"{c}:{sg:+d}" for c, sg in r.get("ou_codes", [])),
                     r.get("pub_side"),
                     r.get("lean_side"), r.get("lean_grade"), r.get("ou_lean_side"), r.get("ou_lean_grade"),
                     r.get("league"), r.get("q_over_raw")))
    cols = ("match_id, ts, kick, front_id, home, away, hdc_line, hdc_h, hdc_a,"
            " had_h, had_d, had_a, hil_line, hil_o, hil_u, s_ah, s_1x2, true_h,"
            " ev_h, ev_a, q_home, trap_score, rec, rec_side, codes,"
            " total, s_cal, t_hil, t_1x2, ou_ev_o, ou_ev_u, ou_trap, ou_rec, ou_rec_side, ou_codes, pub_side,"
            " lean_side, lean_grade, ou_lean_side, ou_lean_grade, league, q_over")
    n = cols.count(",") + 1
    con.executemany(f"INSERT INTO snap ({cols}) VALUES ({','.join('?' * n)})", rows)
    con.commit()


def save_result(con, match_id, hg, ag, source="manual"):
    con.execute("INSERT OR REPLACE INTO results VALUES (?,?,?,?,?)",
                (str(match_id), int(hg), int(ag), source, datetime.now().isoformat(timespec="seconds")))
    con.commit()


# ============================================================
# 結算 + 學習
# ============================================================
def settle_ah(line, hg, ag, side, odds):
    """亞盤結算，回傳每 $1 注碼淨利 (side = 'H' / 'A')"""
    d = hg - ag
    profit = 0.0
    halves = split_line(line)
    for h in halves:
        x = d + h if side == "H" else -(d + h)
        if x > 1e-9:
            profit += (odds - 1)
        elif x < -1e-9:
            profit -= 1
    return profit / len(halves)


def settle_ou(line, hg, ag, side, odds):
    """大細結算 (side = 'O' 大 / 'U' 細)"""
    t = hg + ag
    halves = split_line(line)
    profit = 0.0
    for h in halves:
        x = (t - h) if side == "O" else (h - t)
        if x > 1e-9:
            profit += odds - 1
        elif x < -1e-9:
            profit -= 1
    return profit / len(halves)


def settle_bet(market, line, hg, ag, side, odds):
    if market == "HIL":
        return settle_ou(line, hg, ag, side, odds)
    return settle_ah(line, hg, ag, side, odds)


def closing_rows(con):
    """每場已有賽果比賽，取開賽前最後一個快照 (收盤) 同第一個快照 (開盤)"""
    sql = """
    SELECT s.*, r.hg, r.ag FROM snap s
    JOIN results r ON r.match_id = s.match_id
    WHERE s.ts = (SELECT MAX(ts) FROM snap s2 WHERE s2.match_id = s.match_id)
    """
    cur = con.execute(sql)
    cols = [c[0] for c in cur.description]
    return [dict(zip(cols, row)) for row in cur.fetchall()]


def learned_weights(con=None):
    """
    每種陷阱訊號嘅實際命中率 → 權重倍數
    命中 = 被指為「被誘」嗰邊亞盤輸錢
    用貝葉斯收縮：(命中 + 5) / (樣本 + 10)，樣本少時接近 1.0 倍
    """
    own = con is None
    con = con or db()
    stats = defaultdict(lambda: [0, 0])
    for row in closing_rows(con):
        for item in (row.get("ou_codes") or "").split(","):
            if ":" not in item or row.get("hil_line") is None:
                continue
            code, sg = item.split(":")
            side = "O" if int(sg) > 0 else "U"
            pnl = settle_ou(row["hil_line"], row["hg"], row["ag"], side,
                            row["hil_o"] if side == "O" else row["hil_u"])
            if abs(pnl) < 1e-9:
                continue
            stats[code][0] += 1
            stats[code][1] += 1 if pnl < 0 else 0
        for item in (row.get("codes") or "").split(","):
            if ":" not in item:
                continue
            code, sg = item.split(":")
            trap_side = "H" if int(sg) > 0 else "A"
            odds = row["hdc_h"] if trap_side == "H" else row["hdc_a"]
            pnl = settle_ah(row["hdc_line"], row["hg"], row["ag"], trap_side, odds)
            if abs(pnl) < 1e-9:
                continue                                  # 走盤唔計
            stats[code][0] += 1
            stats[code][1] += 1 if pnl < 0 else 0
    live_db(con)
    seen = set()
    cur = con.execute("SELECT l.match_id, l.hdc_line, l.hdc_h, l.hdc_a, l.codes, r.hg, r.ag FROM live_snap l "
                      "JOIN results r ON r.match_id = l.match_id WHERE l.codes != '' ORDER BY l.ts")
    for mid, line, oh, oa, cds, hg, ag in cur.fetchall():
        for item in cds.split(","):
            if ":" not in item or (mid, item) in seen:
                continue
            seen.add((mid, item))
            code, sg = item.split(":")
            trap_side = "H" if int(sg) > 0 else "A"
            pnl = settle_ah(line, hg, ag, trap_side, oh if trap_side == "H" else oa)
            if abs(pnl) < 1e-9:
                continue
            stats[code][0] += 1
            stats[code][1] += 1 if pnl < 0 else 0
    if own:
        con.close()
    weights = {}
    for code, (n, hit) in stats.items():
        rate = (hit + 5) / (n + 10)
        weights[code] = max(0.3, min(1.7, 1 + (rate - 0.5) * 3))
    return weights, dict(stats)


SIGNAL_NAMES = {"XMKT": "跨市場偏離", "SHALLOW_LOW": "淺盤低水", "DEEP_HIGH": "深盤高水",
                "RLM": "走勢背離", "STEAM": "真錢流入",
                "XMKT_L": "走地跨市場", "RLM_L": "走地背離",
                "OU_XMKT": "大細跨市場", "OU_RLM": "大細背離"}


# ============================================================
# 陷阱偵測
# ============================================================
def movement_label(dline_fav, dwater_fav):
    """經典盤路術語 (以上盤/讓球方角度)"""
    if abs(dline_fav) < 1e-9 and abs(dwater_fav) < 0.03:
        return "盤口水位穩定"
    a = "升盤" if dline_fav > 0 else ("降盤" if dline_fav < 0 else "盤口不變")
    b = "降水" if dwater_fav < -0.02 else ("升水" if dwater_fav > 0.02 else "水位不變")
    return a + b


def trap_analysis(r, history, weights=None):
    """
    回傳 (score, signals, movement, codes)
    score > 0 → 疑似誘「主隊」；score < 0 → 疑似誘「客隊」
    codes = [(訊號代號, +1 主 / -1 客)]，用嚟結算後學習
    """
    weights = weights or {}
    score = 0.0
    signals, codes = [], []

    def add(code, pts, sign, text):
        nonlocal score
        w = weights.get(code, 1.0)
        score += pts * w * sign
        codes.append((code, sign))
        tag = f" [歷史權重 x{w:.2f}]" if code in weights else ""
        signals.append(text + tag)

    fav_sign = 1 if (r["line"] < 0 or (r["line"] == 0 and r["true_h"] >= r["true_a"])) else -1
    fav_name = "主隊" if fav_sign > 0 else "客隊"
    dog_name = "客隊" if fav_sign > 0 else "主隊"

    # 1) 跨市場偏離：亞盤 vs 校準後 1X2
    div = r["s_ah"] - r["s_cal"]
    if abs(div) >= 0.12:
        side = "主隊" if div < 0 else "客隊"
        add("XMKT", min(20, abs(div) * 60), 1 if div < 0 else -1,
            f"亞盤比1X2對{side}更「平」(差 {abs(div):.2f} 球) → {side}盤口吸引，價值或誘餌")

    # 2) 靜態水位 vs 盤口深淺 (以上盤角度)
    diff_fav = r["diff"] * fav_sign
    fav_water = r["hdc_h"] if fav_sign > 0 else r["hdc_a"]
    if diff_fav >= 0.25 and fav_water <= LOW_WATER:
        add("SHALLOW_LOW", 15, fav_sign, f"淺盤低水 ({fav_name}水 {fav_water}) → 經典「誘上」格局")
    if diff_fav <= -0.25 and fav_water >= HIGH_WATER:
        add("DEEP_HIGH", 15, -fav_sign, f"深盤高水 ({fav_name}水 {fav_water}) → 「阻上」格局，提防誘{dog_name}")

    # 3) 走勢 (需要歷史快照)
    movement = None
    if history:
        op = history[0]
        try:
            mins = (datetime.now() - datetime.fromisoformat(op["ts"])).total_seconds() / 60
        except ValueError:
            mins = 0
        if mins >= MIN_MOVE_MINUTES:
            d_ah = r["s_ah"] - op["s_ah"]
            d_1x2 = r["cal"][1] * (r["s_1x2"] - op["s_1x2"])
            D = d_ah - d_1x2
            dline_fav = -(r["line"] - op["hdc_line"]) * fav_sign
            dwater_fav = fav_water - (op["hdc_h"] if fav_sign > 0 else op["hdc_a"])
            label = movement_label(dline_fav, dwater_fav)
            movement = {"label": label, "d_ah": d_ah, "d_1x2": d_1x2, "D": D,
                        "open_line": op["hdc_line"], "open_h": op["hdc_h"], "open_a": op["hdc_a"],
                        "open_ts": op["ts"], "mins": mins, "n": len(history)}

            if D <= -0.12 and d_1x2 <= 0.03:
                add("RLM", min(45, abs(D) * 120), 1,
                    f"走勢背離：亞盤令主隊變平 ({d_ah:+.2f})，1X2 卻無跟 ({d_1x2:+.2f}) → 疑似誘主")
            elif D >= 0.12 and d_1x2 >= -0.03:
                add("RLM", min(45, abs(D) * 120), -1,
                    f"走勢背離：亞盤令客隊變平 ({-d_ah:+.2f})，1X2 卻無跟 ({-d_1x2:+.2f}) → 疑似誘客")

            if abs(r["line"] - op["hdc_line"]) < 1e-9:
                dh, da = r["hdc_h"] - op["hdc_h"], r["hdc_a"] - op["hdc_a"]
                # STEAM 記錄方向為「非陷阱方」的相反，即真錢方 = 唔係被誘
                if dh <= -0.08 and d_1x2 > 0:
                    add("STEAM", 10, -1, f"主隊降水 {dh:+.2f} 而 1X2 同步睇好主 → 似真錢流入主，非陷阱")
                if da <= -0.08 and d_1x2 < 0:
                    add("STEAM", 10, 1, f"客隊降水 {da:+.2f} 而 1X2 同步睇好客 → 似真錢流入客，非陷阱")
            signals.append(f"走勢：{label} (開 {fmt_line(op['hdc_line'])} {op['hdc_h']}/{op['hdc_a']}"
                           f" → 現 {fmt_line(r['line'])} {r['hdc_h']}/{r['hdc_a']}，{mins:.0f} 分鐘)")

    return max(-100, min(100, round(score))), signals, movement, codes


# ============================================================
# 分析主流程
# ============================================================
def analyse_match(m, had, hdc, hil):
    p_h, p_d, p_a = devig_power([had["h"], had["d"], had["a"]])
    model, fit_err = fit_model(p_h, p_d, p_a, hil)
    total = model.lh + model.la
    s_1x2 = model.lh - model.la

    q_ah_home, _ = devig_power([hdc["h"], hdc["a"]])
    s_ah = implied_supremacy_from_ah(total, hdc["line"], q_ah_home)
    # 淨用 1X2 (唔用大細) 推算嘅總入球，用嚟同大細盤比較
    t_1x2 = None
    if hil:
        m1, _ = fit_model(p_h, p_d, p_a, None, step=0.2)
        t_1x2 = m1.lh + m1.la

    return {
        "match": m, "id": str(m.get("id")), "front_id": m.get("frontEndId", ""),
        "kick": m.get("kickOffTime") or "",
        "league": (m.get("tournament") or {}).get("name_ch", ""),
        "home_ch": m["homeTeam"].get("name_ch"), "away_ch": m["awayTeam"].get("name_ch"),
        "home_en": m["homeTeam"].get("name_en") or m["homeTeam"].get("name_ch"),
        "away_en": m["awayTeam"].get("name_en") or m["awayTeam"].get("name_ch"),
        "condition": hdc["condition"], "line": hdc["line"], "hdc_h": hdc["h"], "hdc_a": hdc["a"],
        "had": (had["h"], had["d"], had["a"]), "hil": hil,
        "true_h": p_h, "true_d": p_d, "true_a": p_a,
        "lh_raw": model.lh, "la_raw": model.la, "total": total, "fit_err": fit_err,
        "s_1x2": s_1x2, "s_ah": s_ah, "t_1x2": t_1x2,
        "margin_hdc": margin([hdc["h"], hdc["a"]]),
        "margin_had": margin([had["h"], had["d"], had["a"]]),
    }


def calibrate(results):
    """
    馬會 1X2 抽水 ~13%，去水後熱門一方普遍被高估。
    用當日所有場次做回歸：亞盤隱含淨勝 = a + b × 1X2 隱含淨勝
    (剔除偏離 > 0.30 球的場次再擬合一次，避免異常場次拉歪)。
    之後只有「偏離當日正常關係」的場次先會被標記。
    """
    pts = [(r["s_1x2"], r["s_ah"]) for r in results]

    def linfit(ps):
        n = len(ps)
        mx = sum(x for x, _ in ps) / n
        my = sum(y for _, y in ps) / n
        sxx = sum((x - mx) ** 2 for x, _ in ps)
        if sxx < 1e-9:
            return 0.0, DEFAULT_CAL_B
        b = sum((x - mx) * (y - my) for x, y in ps) / sxx
        return my - b * mx, b

    if len(pts) < MIN_CAL_MATCHES:
        return 0.0, DEFAULT_CAL_B
    a, b = linfit(pts)
    core = [(x, y) for x, y in pts if abs(y - (a + b * x)) <= 0.30]
    if len(core) >= MIN_CAL_MATCHES:
        a, b = linfit(core)
    b = max(0.6, min(1.1, b))
    a = max(-0.15, min(0.15, a))
    return a, b


def calibrate_totals(results):
    """
    1X2 推算嘅總入球普遍比大細盤高 (和局賠率偏差)。
    同樣用當日回歸：大細盤隱含 = a + b × 1X2 隱含，再用殘差判斷偏離。
    """
    pts = [(r["t_1x2"], r["t_hil"]) for r in results
           if r.get("t_1x2") is not None and r.get("t_hil") is not None]
    if len(pts) < MIN_CAL_MATCHES:
        return
    def fit(ps):
        n = len(ps)
        mx, my = sum(x for x, _ in ps) / n, sum(y for _, y in ps) / n
        sxx = sum((x - mx) ** 2 for x, _ in ps)
        b = sum((x - mx) * (y - my) for x, y in ps) / sxx if sxx > 1e-9 else 1.0
        return my - b * mx, b
    a, b = fit(pts)
    core = [(x, y) for x, y in pts if abs(y - (a + b * x)) <= 0.35]
    if len(core) >= MIN_CAL_MATCHES:
        a, b = fit(core)
    for r in results:
        if r.get("t_1x2") is not None:
            r["t_1x2_raw"] = r["t_1x2"]
            r["t_1x2"] = a + b * r["t_1x2"]


# ============================================================
# 學習模組：偏差修正 (Bias correction) + 機率校準 (Calibration)
# ============================================================
# 1) 偏差修正：用已結算比賽，比較「模型預期淨勝 / 總入球」同「實際」，
#    學出 實際淨勝 ≈ a + b × 模型淨勝、實際總入球 ≈ 模型 + c，再加聯賽修正。
#    全部用貝葉斯收縮 (樣本少時接近 0 修正)，並設上限 ±0.30 球。
# 2) 機率校準：p = σ(β + α·logit(模型) + (1−α)·logit(馬會去水))
#    α < 1 = 模型過度自信 → 向馬會拉返；β = 系統性偏向主隊 / 大。
# 只會用賽前收盤快照，唔會用走地資料。
MIN_BIAS_N = 30           # 至少 N 場已結算先啟用偏差修正
MIN_CALIB_N = 40          # 至少 N 場 (非走盤) 先啟用機率校準
# 貝葉斯先驗：真實偏差通常好細 (標準差 τ)，每場入球雜訊 σ ≈ 1.6 球
# 收縮權重 = n / (n + σ²/τ²)  → 300 場大約只信一半，雜訊唔會變成「價值」
TAU_SUP = 0.12            # 淨勝偏差先驗標準差 (球)
TAU_TOT = 0.12            # 總入球偏差先驗標準差 (球)
TAU_SLOPE = 0.10          # 熱門斜率先驗標準差
TAU_LEAGUE = 0.08         # 聯賽額外偏差先驗標準差
LEAGUE_MIN_N = 15
BIAS_CAP = 0.30
LEAGUE_CAP = 0.15
CORR = {"bias": None, "cal_ah": None, "cal_ou": None}


def clamp(x, lo, hi):
    return max(lo, min(hi, x))


def _logit(p):
    p = clamp(p, 1e-4, 1 - 1e-4)
    return math.log(p / (1 - p))


def _sig(x):
    return 1 / (1 + math.exp(-clamp(x, -30, 30)))


def learning_rows(con):
    rows = [r for r in closing_rows(con)
            if r.get("hg") is not None and r.get("total") is not None and r.get("s_cal") is not None]
    rows.sort(key=lambda r: r.get("kick") or "")
    return rows


def fit_bias(rows):
    pts = [(r["s_cal"], r["hg"] - r["ag"], r["total"], r["hg"] + r["ag"], r.get("league") or "")
           for r in rows]
    n = len(pts)
    if n < 3:
        return None
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    b_hat = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx if sxx > 1e-6 else 1.0
    a_hat = my - b_hat * mx
    raw_c = sum(p[3] - p[2] for p in pts) / n
    # 每場雜訊 (未修正殘差)，最少當 1.2 球，避免樣本少時低估
    var_s = max(1.44, sum((y - x) ** 2 for x, y in zip(xs, ys)) / n - (my - mx) ** 2)
    var_t = max(1.44, sum((p[3] - p[2] - raw_c) ** 2 for p in pts) / n)
    wb = sxx / (sxx + var_s / TAU_SLOPE ** 2)     # 斜率要靠盤口有分佈先估得準
    b = clamp(1 + wb * (b_hat - 1), 0.80, 1.15)
    w_s = n / (n + var_s / TAU_SUP ** 2)
    a = clamp(w_s * (my - b * mx), -BIAS_CAP, BIAS_CAP)
    w_t = n / (n + var_t / TAU_TOT ** 2)
    c = clamp(w_t * raw_c, -BIAS_CAP, BIAS_CAP)
    res_s = [y - (a + b * x) for x, y in zip(xs, ys)]
    res_t = [p[3] - (p[2] + c) for p in pts]
    sd_s = math.sqrt(sum(e * e for e in res_s) / max(1, n - 1))
    sd_t = math.sqrt(sum(e * e for e in res_t) / max(1, n - 1))
    k_lg_s, k_lg_t = var_s / TAU_LEAGUE ** 2, var_t / TAU_LEAGUE ** 2
    groups = defaultdict(list)
    for p, es, et in zip(pts, res_s, res_t):
        groups[p[4]].append((es, et))
    leagues = {}
    for lg, arr in groups.items():
        if lg and len(arr) >= LEAGUE_MIN_N:
            nl = len(arr)
            leagues[lg] = {"n": nl,
                           "sup": clamp(sum(e for e, _ in arr) / (nl + k_lg_s), -LEAGUE_CAP, LEAGUE_CAP),
                           "tot": clamp(sum(t for _, t in arr) / (nl + k_lg_t), -LEAGUE_CAP, LEAGUE_CAP)}
    return {"n": n, "a": a, "b": b, "c": c, "w_s": w_s, "w_t": w_t, "a_hat": a_hat, "b_hat": b_hat, "raw_c": raw_c,
            "mean_s_model": mx, "mean_s_real": my,
            "mean_t_model": sum(p[2] for p in pts) / n, "mean_t_real": sum(p[3] for p in pts) / n,
            "sd_s": sd_s, "sd_t": sd_t, "leagues": leagues, "active": n >= MIN_BIAS_N}


def apply_bias(s, T, league, bias):
    """回傳修正後 (淨勝, 總入球)，冇啟用就原數奉還"""
    if not bias or not bias.get("active"):
        return s, T
    lg = bias["leagues"].get(league or "", {})
    T2 = max(0.6, T + bias["c"] + lg.get("tot", 0.0))
    s2 = bias["a"] + bias["b"] * s + lg.get("sup", 0.0)
    return clamp(s2, -(T2 - 0.06), T2 - 0.06), T2


def calib_pairs(rows, market, bias=None):
    """
    (模型機會, 馬會去水機會, 結果 1/0)，走盤剔除；半贏/半輸當贏/輸。
    模型機會用「已做偏差修正」嘅模型重新計，校準先唔會同偏差修正重複計數。
    """
    out = []
    for r in rows:
        hg, ag = r["hg"], r["ag"]
        T, s = r["total"], clamp(r["s_cal"], -(r["total"] - 0.06), r["total"] - 0.06)
        s, T = apply_bias(s, T, r.get("league"), bias)
        gm = GoalModel((T + s) / 2, (T - s) / 2)
        if market == "AH":
            if r.get("hdc_h") is None or r.get("hdc_line") is None:
                continue
            w, _, l = gm.ah_home(r["hdc_line"])
            qm = win_share(w, l)
            qk = devig_power([r["hdc_h"], r["hdc_a"]])[0]
            pnl = settle_ah(r["hdc_line"], hg, ag, "H", 2.0)
        else:
            if r.get("hil_line") is None or r.get("hil_o") is None:
                continue
            w, _, l = gm.ou_over(r["hil_line"])
            qm = win_share(w, l)
            qk = devig_power([r["hil_o"], r["hil_u"]])[0]
            pnl = settle_ou(r["hil_line"], hg, ag, "O", 2.0)
        if abs(pnl) < 1e-9:
            continue
        out.append((qm, qk, 1.0 if pnl > 0 else 0.0))
    return out


def calib_prob(qm, qk, alpha, beta):
    return _sig(beta + alpha * _logit(qm) + (1 - alpha) * _logit(qk))


def fit_calib(pairs):
    if len(pairs) < 5:
        return None
    pre = [(_logit(qm), _logit(qk), y) for qm, qk, y in pairs]
    best = None
    for ai in range(0, 21):                    # α 最多 1.0：只會向馬會收縮，唔會放大模型
        alpha = ai * 0.05
        for bi in range(-20, 21):
            beta = bi * 0.02
            ll = 0.0
            for lm, lk, y in pre:
                p = _sig(beta + alpha * lm + (1 - alpha) * lk)
                ll += math.log(p if y else 1 - p)
            obj = ll - 0.5 * ((alpha - 1) / 0.5) ** 2 - 0.5 * (beta / 0.15) ** 2
            if best is None or obj > best[0]:
                best = (obj, alpha, beta)
    return {"n": len(pairs), "alpha": best[1], "beta": best[2], "active": len(pairs) >= MIN_CALIB_N}


def scores(pairs, fn):
    if not pairs:
        return None, None
    br = ll = 0.0
    for qm, qk, y in pairs:
        p = clamp(fn(qm, qk), 1e-4, 1 - 1e-4)
        br += (p - y) ** 2
        ll -= math.log(p if y else 1 - p)
    return br / len(pairs), ll / len(pairs)


def apply_calib(w, l, q_mkt, cal):
    if not cal or not cal.get("active") or (w + l) <= 0:
        return w, l
    p = calib_prob(win_share(w, l), q_mkt, cal["alpha"], cal["beta"])
    return p * (w + l), (1 - p) * (w + l)


def load_corrections(con, st=None):
    st = st or get_settings(con)
    rows = learning_rows(con)
    bias = fit_bias(rows) if st.get("use_bias", 1) else None
    cal_ah = fit_calib(calib_pairs(rows, "AH", bias)) if st.get("use_calib", 1) else None
    cal_ou = fit_calib(calib_pairs(rows, "OU", bias)) if st.get("use_calib", 1) else None
    CORR.update({"bias": bias, "cal_ah": cal_ah, "cal_ou": cal_ou})
    return CORR


def option_calibration():
    con = db()
    rows = learning_rows(con)
    st = get_settings(con)
    header(f"模型校準 / 偏差檢查 · 已結算 {len(rows)} 場 (以收盤快照計)")
    if len(rows) < 3:
        print("\n樣本太少。用 7 / 8 輸入賽果後再睇。偏差修正要 "
              f"{MIN_BIAS_N} 場、機率校準要 {MIN_CALIB_N} 場 (非走盤) 先會自動啟用。")
        con.close()
        print_live_learning()
        return
    b = fit_bias(rows)
    print("\n【偏差修正】(正數 = 實際比模型多)")
    se_s, se_t = b["sd_s"] / math.sqrt(b["n"]), b["sd_t"] / math.sqrt(b["n"])
    ds = b["mean_s_real"] - b["mean_s_model"]
    dt = b["mean_t_real"] - b["mean_t_model"]
    sig = lambda d, se: "★ 顯著" if abs(d) > 2 * se else "未顯著 (可能係運氣)"
    print(f"  主隊淨勝: 模型平均 {b['mean_s_model']:+.2f} | 實際 {b['mean_s_real']:+.2f} | "
          f"差 {ds:+.2f} ± {se_s:.2f}  {sig(ds, se_s)}")
    print(f"  總入球  : 模型平均 {b['mean_t_model']:.2f} | 實際 {b['mean_t_real']:.2f} | "
          f"差 {dt:+.2f} ± {se_t:.2f}  {sig(dt, se_t)}")
    print(f"  擬合: 實際淨勝 ≈ {b['a_hat']:+.2f} + {b['b_hat']:.2f} × 模型淨勝   (收縮後用 {b['a']:+.2f} + {b['b']:.2f}×)")
    if b["b"] < 0.98:
        print("    → 熱門隊贏得冇模型預期咁多 (熱門被高估)，修正會將讓球方淨勝收細")
    elif b["b"] > 1.02:
        print("    → 熱門隊贏得比模型預期多 (熱門被低估)，修正會將讓球方淨勝放大")
    print(f"  總入球修正 (收縮後): {b['c']:+.2f} 球   [數據可信度: 淨勝 {b['w_s']*100:.0f}% / 總入球 {b['w_t']*100:.0f}%，"
          f"其餘當無偏差]")
    if b["leagues"]:
        print(f"  聯賽修正 (至少 {LEAGUE_MIN_N} 場，已收縮，上限 ±{LEAGUE_CAP} 球):")
        for lg, v in sorted(b["leagues"].items(), key=lambda kv: -kv[1]["n"])[:10]:
            print(f"    {lg:<14} {v['n']:>3} 場  淨勝 {v['sup']:+.2f}  總入球 {v['tot']:+.2f}")
    on = st.get("use_bias", 1)
    print(f"  狀態: {'已啟用' if (b['active'] and on) else ('已關閉 (設定)' if not on else f'未啟用 (需 {MIN_BIAS_N} 場)')}")

    used_bias = b if st.get("use_bias", 1) else None
    for mk, lab in (("AH", "亞盤 (主隊贏盤機會)"), ("OU", "大細 (大波機會)")):
        pairs = calib_pairs(rows, mk, used_bias)
        print(f"\n【機率校準 · {lab}】非走盤樣本 {len(pairs)}"
              + (" (以偏差修正後模型計)" if used_bias and used_bias.get("active") else ""))
        if len(pairs) < 5:
            print("  樣本不足")
            continue
        bins = [(0, .40), (.40, .45), (.45, .50), (.50, .55), (.55, .60), (.60, 1.01)]
        print("   模型機會區間   場數   模型平均   馬會平均   實際命中")
        for lo, hi in bins:
            sub = [p for p in pairs if lo <= p[0] < hi]
            if sub:
                k = len(sub)
                print(f"   {lo*100:>3.0f}–{min(hi, 1)*100:<3.0f}%      {k:>4}    {sum(p[0] for p in sub)/k*100:5.1f}%"
                      f"     {sum(p[1] for p in sub)/k*100:5.1f}%     {sum(p[2] for p in sub)/k*100:5.1f}%")
        c = fit_calib(pairs)
        bm = scores(pairs, lambda qm, qk: qm)
        bk = scores(pairs, lambda qm, qk: qk)
        bc = scores(pairs, lambda qm, qk: calib_prob(qm, qk, c["alpha"], c["beta"]))
        print(f"   Brier (越低越好): 模型 {bm[0]:.4f} | 馬會 {bk[0]:.4f} | 校準後 {bc[0]:.4f} (樣本內)")
        print(f"   Log loss       : 模型 {bm[1]:.4f} | 馬會 {bk[1]:.4f} | 校準後 {bc[1]:.4f} (樣本內)")
        if len(pairs) >= 60:
            cut = int(len(pairs) * 0.7)
            ct = fit_calib(pairs[:cut])
            test = pairs[cut:]
            tm = scores(test, lambda qm, qk: qm)
            tc = scores(test, lambda qm, qk: calib_prob(qm, qk, ct["alpha"], ct["beta"]))
            verdict = ("校準有效" if tc[0] < tm[0] - 0.0005 else
                       ("校準反而變差，建議關閉" if tc[0] > tm[0] + 0.0005 else "差別不大"))
            print(f"   樣本外測試 (前 70% 學、後 30% 驗): 模型 {tm[0]:.4f} vs 校準 {tc[0]:.4f} → {verdict}")
        print(f"   校準參數: α = {c['alpha']:.2f} (模型權重)  β = {c['beta']:+.2f}")
        if c["alpha"] < 0.9:
            print("    → 模型過度自信，系統會將機會向馬會拉返")
        else:
            print("    → 模型同馬會嘅差異有參考價值，保留模型訊號")
        if abs(c["beta"]) >= 0.04:
            who = ("主隊" if c["beta"] > 0 else "客隊") if mk == "AH" else ("大" if c["beta"] > 0 else "細")
            print(f"    → 系統性偏向 {who} (實際命中比預期高)")
        on = st.get("use_calib", 1)
        print(f"   狀態: {'已啟用' if (c['active'] and on) else ('已關閉 (設定)' if not on else f'未啟用 (需 {MIN_CALIB_N} 場)')}")
    print_live_learning()
    print("\n提示：可喺 13 設定入面將「偏差修正 / 機率校準 / 走地權重學習」設為 0 關閉。")
    con.close()


def finalize(r, cal):
    a, b = cal
    s_cal = a + b * r["s_1x2"]
    T = r["total"]
    s_cal = max(-(T - 0.06), min(T - 0.06, s_cal))
    s_adj, t_adj = apply_bias(s_cal, T, r.get("league"), CORR.get("bias"))
    r["s_adj"], r["t_adj"] = s_adj, t_adj
    model = GoalModel((t_adj + s_adj) / 2, (t_adj - s_adj) / 2)
    w, push, l = model.ah_home(r["line"])
    r["q_home_raw"] = win_share(w, l)
    q_mkt_ah = devig_power([r["hdc_h"], r["hdc_a"]])[0]
    w, l = apply_calib(w, l, q_mkt_ah, CORR.get("cal_ah"))
    q_model = win_share(w, l)
    fl = fair_line(model)
    diff = r["line"] - fl
    if diff >= 0.35:
        light_heavy = "【輕盤】對主隊有利"
    elif diff <= -0.35:
        light_heavy = "【重盤】對主隊不利"
    else:
        light_heavy = "正常"
    r.update({
        "model": model, "lh": model.lh, "la": model.la, "s_cal": s_cal, "cal": cal,
        "fair_line": fl, "diff": diff, "light_heavy": light_heavy,
        "p_win": w, "p_push": push, "p_lose": l,
        "fair_h": 1 / q_model, "fair_a": 1 / (1 - q_model),
        "ev_h": ev(w, l, r["hdc_h"]), "ev_a": ev(l, w, r["hdc_a"]),
    })
    hil = r["hil"]
    if hil:
        ow, op_, ol = model.ou_over(hil["line"])
        r["q_over_raw"] = win_share(ow, ol)
        q_mkt, _ = devig_power([hil["o"], hil["u"]])
        ow, ol = apply_calib(ow, ol, q_mkt, CORR.get("cal_ou"))
        qo = win_share(ow, ol)
        r.update({"ou_w": ow, "ou_p": op_, "ou_l": ol,
                  "ou_fair_o": 1 / max(1e-6, qo), "ou_fair_u": 1 / max(1e-6, 1 - qo),
                  "ou_ev_o": ev(ow, ol, hil["o"]), "ou_ev_u": ev(ol, ow, hil["u"]),
                  "t_hil": implied_total_from_ou(s_cal, hil["line"], q_mkt),
                  "ou_fair_line": fair_total_line(model)})
    return r


def implied_total_from_ou(s, line, q_over, offset=(0, 0), rho=DC_RHO):
    """固定淨勝球，搵出令大細盤去水機會吻合嘅總入球期望"""
    lo, hi = abs(s) + 0.05, 8.0
    for _ in range(40):
        T = (lo + hi) / 2
        w, _, l = GoalModel((T + s) / 2, (T - s) / 2, rho, offset).ou_over(line)
        if win_share(w, l) < q_over:
            lo = T
        else:
            hi = T
    return (lo + hi) / 2


def fair_total_line(model):
    best = None
    for k in range(2, 29):
        L = k / 4
        w, _, l = model.ou_over(L)
        gap = abs(win_share(w, l) - 0.5)
        if best is None or gap < best[0]:
            best = (gap, L)
    return best[1]


# ============================================================
# 公眾熱門方 (#8)
# ============================================================
def is_big_club(name):
    n = norm_name(name)
    return any(c in n or (n and n in c and len(n) > 5) for c in BIG_CLUBS)


def public_side(r, con):
    """
    公眾最可能落注嗰邊。
    優先用 SofaScore 球迷投票 (投票 % 高過去水機會 = 公眾高估)，
    冇投票就用經驗法則：豪門 / 大熱 / 主場。
    回傳 (side 'H'/'A'/None, 說明)
    """
    row = con.execute("SELECT v1, vx, v2 FROM votes WHERE match_id=?", (r["id"],)).fetchone()
    if row and sum(row) >= 50:
        v1, vx, v2 = row
        tot = v1 + vx + v2
        bh, ba = v1 / tot - r["true_h"], v2 / tot - r["true_a"]
        if max(bh, ba) >= PUBLIC_VOTE_BIAS:
            side = "H" if bh >= ba else "A"
            return side, (f"SofaScore 投票 主 {v1/tot*100:.0f}% / 和 {vx/tot*100:.0f}% / 客 {v2/tot*100:.0f}%"
                          f" → 公眾高估{'主' if side == 'H' else '客'}隊 {max(bh, ba)*100:.0f}%")
        return None, f"SofaScore 投票同去水機會接近 (樣本 {tot})"
    sh = 2.0 * is_big_club(r["home_en"]) + (1.0 if r["true_h"] > 0.55 else 0) + 0.5
    sa = 2.0 * is_big_club(r["away_en"]) + (1.0 if r["true_a"] > 0.55 else 0)
    if abs(sh - sa) >= 1.5:
        side = "H" if sh > sa else "A"
        return side, f"經驗法則 (豪門/大熱/主場) → 公眾較可能買{'主' if side == 'H' else '客'}隊"
    return None, "未能判斷公眾方向"


def apply_public(r, con):
    side, text = public_side(r, con)
    r["pub_side"], r["pub_text"] = side, text
    ts = r["trap_score"]
    if side and ts:
        trap = "H" if ts > 0 else "A"
        if trap == side:
            r["trap_score"] = max(-100, min(100, round(ts * 1.25)))
            r["signals"].append("被指被誘嗰邊正正係公眾熱門方 → 陷阱可信度 x1.25")
        else:
            r["trap_score"] = round(ts * 0.85)
            r["signals"].append("被指被誘嗰邊係冷門方 (公眾唔多買) → 陷阱可信度 x0.85")


# ============================================================
# 大細分析 (#5)
# ============================================================
def ou_analysis(r, history, weights=None):
    """回傳 (score, signals, codes)：score > 0 → 疑似誘「大」；< 0 → 疑似誘「細」"""
    weights = weights or {}
    score, signals, codes = 0.0, [], []
    if not r["hil"] or r.get("t_hil") is None:
        return 0, [], []

    def add(code, pts, sign, text):
        nonlocal score
        w = weights.get(code, 1.0)
        score += pts * w * sign
        codes.append((code, sign))
        signals.append(text + (f" [歷史權重 x{w:.2f}]" if code in weights else ""))

    if r.get("t_1x2") is not None:
        div = r["t_hil"] - r["t_1x2"]
        if abs(div) >= 0.25:
            if div > 0:
                add("OU_XMKT", min(20, abs(div) * 40), -1,
                    f"大細盤隱含 {r['t_hil']:.2f} 球 > 1X2 校準 {r['t_1x2']:.2f} → 盤口開高，細波吸引 (價值或誘細)")
            else:
                add("OU_XMKT", min(20, abs(div) * 40), 1,
                    f"大細盤隱含 {r['t_hil']:.2f} 球 < 1X2 校準 {r['t_1x2']:.2f} → 盤口開低，大波吸引 (價值或誘大)")

    op = next((h for h in history if h.get("t_hil") is not None and h.get("t_1x2") is not None), None)
    if op:
        try:
            mins = (datetime.now() - datetime.fromisoformat(op["ts"])).total_seconds() / 60
        except ValueError:
            mins = 0
        if mins >= MIN_MOVE_MINUTES and r.get("t_1x2") is not None:
            d_hil = r["t_hil"] - op["t_hil"]
            d_1x2 = r["t_1x2"] - op["t_1x2"]
            D = d_hil - d_1x2
            if D <= -0.15 and d_1x2 >= -0.05:
                add("OU_RLM", min(40, abs(D) * 100), 1,
                    f"大細走勢背離：大細盤降 ({d_hil:+.2f})，1X2 無跟 ({d_1x2:+.2f}) → 大波變平，疑似誘大")
            elif D >= 0.15 and d_1x2 <= 0.05:
                add("OU_RLM", min(40, abs(D) * 100), -1,
                    f"大細走勢背離：大細盤升 ({d_hil:+.2f})，1X2 無跟 ({d_1x2:+.2f}) → 細波變平，疑似誘細")
            signals.append(f"大細走勢：{fmt_line(op['hil_line']).replace('+', '')} 大{op['hil_o']}/細{op['hil_u']}"
                           f" → {fmt_line(r['hil']['line']).replace('+', '')} 大{r['hil']['o']}/細{r['hil']['u']}")
    # 公眾一般鍾意買大
    if score > 0:
        score *= 1.15
        signals.append("公眾普遍偏好買大 → 誘大可信度 x1.15")
    return max(-100, min(100, round(score))), signals, codes


def ou_verdict(r):
    if not r["hil"]:
        return None, None
    best, bev = ("O", r["ou_ev_o"]) if r["ou_ev_o"] >= r["ou_ev_u"] else ("U", r["ou_ev_u"])
    name = {"O": "大", "U": "細"}
    ts = r["ou_trap"]
    trap = "O" if ts > 0 else "U"
    strong = abs(ts) >= OU_TRAP_WARN
    if strong and trap == best:
        rec = f"⚠ 大細陷阱：{name[best]}表面 EV {bev*100:+.1f}%，但走勢背離 → 避開"
    elif bev >= OU_EV_THRESHOLD and strong:
        rec = f"★★ 大細強烈：疑似誘{name[trap]}，價值在{name[best]} (EV {bev*100:+.1f}%)"
    elif bev >= OU_EV_THRESHOLD:
        rec = f"★ 大細價值：{name[best]} (EV {bev*100:+.1f}%)"
    elif strong:
        rec = f"⚠ 疑似誘{name[trap]} → 觀望"
    else:
        rec = f"觀望 (大 {r['ou_ev_o']*100:+.1f}% / 細 {r['ou_ev_u']*100:+.1f}%)"
    return best, rec


# ============================================================
# 注碼 (#11) — 分數 Kelly
# ============================================================
def attach_stakes(r, st, today):
    r["stake_ah"] = r["stake_ou"] = 0
    # 傾向只建議平注 (A 級 = lean_pct，B 級 = 一半，C 級唔落)
    lp = st.get("lean_pct", 0) or 0
    mult = {"A": 1.0, "B": 0.5}
    r["lean_stake"] = int(st["bankroll"] * lp * mult.get(r.get("lean_grade"), 0) // 10 * 10)
    r["ou_lean_stake"] = int(st["bankroll"] * lp * mult.get(r.get("ou_lean_grade"), 0) // 10 * 10)
    if r["recommendation"].startswith("★"):
        side = r["best_side"]
        w, l = (r["p_win"], r["p_lose"]) if side == "H" else (r["p_lose"], r["p_win"])
        r["stake_ah"], r["kelly_ah"] = kelly_stake(w, l, r["hdc_h"] if side == "H" else r["hdc_a"], st, today)
    if (r.get("ou_rec") or "").startswith("★"):
        side = r["ou_best"]
        w, l = (r["ou_w"], r["ou_l"]) if side == "O" else (r["ou_l"], r["ou_w"])
        r["stake_ou"], r["kelly_ou"] = kelly_stake(w, l, r["hil"]["o"] if side == "O" else r["hil"]["u"],
                                                   st, today)


def get_settings(con):
    out = dict(DEFAULT_SETTINGS)
    for k, v in con.execute("SELECT key, value FROM settings"):
        out[k] = v
    return out


def staked_today(con):
    today = datetime.now().strftime("%Y-%m-%d")
    row = con.execute("SELECT COALESCE(SUM(stake), 0) FROM bets WHERE substr(ts, 1, 10)=?", (today,)).fetchone()
    return row[0] or 0.0


def kelly_stake(w, l, odds, st, already_today=0.0):
    """
    有走盤嘅 Kelly：f* = (b·贏 − 輸) / (b·(贏+輸))，再乘分數 Kelly，
    並受單注上限 / 每日上限限制。馬會最低 $10，向下取整至 $10。
    """
    b = odds - 1
    if b <= 0 or (w + l) <= 0:
        return 0, 0.0
    f = (b * w - l) / (b * (w + l))
    if f <= 0:
        return 0, 0.0
    f = min(f * st["kelly_frac"], st["max_pct"])
    stake = st["bankroll"] * f
    room = max(0.0, st["bankroll"] * st["daily_pct"] - already_today)
    stake = min(stake, room)
    stake = int(stake // 10 * 10)
    return (stake if stake >= 10 else 0), f


def grade_of(score):
    for th, g in LEAN_GRADES:
        if score >= th:
            return g
    return None


def lean_analysis(r):
    """
    馬會抽水約 6%，模型由馬會自己嘅 1X2 / 大細反推，所以大部分場次兩邊都係負 EV。
    傾向 = 揀兩邊之中 EV 較高 (蝕得少) 嗰邊，分數 = 兩邊 EV 差距嘅一半，
    再按陷阱方向、公眾方向、資料質素加減分，分 A / B / C 級。
    注意：傾向唔等於正 EV，長遠要靠成績報告驗證。
    """
    # ---- 亞盤 ----
    side = r["best_side"]
    best_ev = r["ev_h"] if side == "H" else r["ev_a"]
    other_ev = r["ev_a"] if side == "H" else r["ev_h"]
    rel = (best_ev - other_ev) / 2 * 100          # 呢邊比對面抵幾多 (每邊各佔一半差距)
    score, why = rel, [f"比對面抵 {rel:.1f}%"]
    ts = r["trap_score"]
    if abs(ts) >= 10:
        tside = "H" if ts > 0 else "A"
        if tside != side:
            add = min(3.0, abs(ts) / 15)
            score += add
            why.append(f"對面疑似被誘 +{add:.1f}")
        else:
            sub = abs(ts) / 10
            score -= sub
            why.append(f"呢邊疑似被誘 −{sub:.1f}")
    if r.get("pub_side"):
        if r["pub_side"] != side:
            score += 0.5
            why.append("反公眾 +0.5")
        else:
            score -= 0.5
            why.append("跟公眾 −0.5")
    score *= r["confidence"] / 60
    r["lean_side"], r["lean_score"], r["lean_why"] = side, score, why
    r["lean_grade"] = grade_of(score)
    r["lean_ev"] = best_ev

    # ---- 大細 ----
    r["ou_lean_side"] = r["ou_lean_grade"] = None
    r["ou_lean_score"] = -99
    if r["hil"]:
        oside = r["ou_best"]
        oev, o_other = (r["ou_ev_o"], r["ou_ev_u"]) if oside == "O" else (r["ou_ev_u"], r["ou_ev_o"])
        orel = (oev - o_other) / 2 * 100
        osc, owhy = orel, [f"比對面抵 {orel:.1f}%"]
        ots = r.get("ou_trap") or 0
        if abs(ots) >= 10:
            tside = "O" if ots > 0 else "U"
            if tside != oside:
                add = min(3.0, abs(ots) / 15)
                osc += add
                owhy.append(f"對面疑似被誘 +{add:.1f}")
            else:
                osc -= abs(ots) / 10
                owhy.append(f"呢邊疑似被誘 −{abs(ots) / 10:.1f}")
        # 兩個市場對總入球睇法唔同 (大細盤 vs 1X2) 都計入
        if r.get("t_1x2") and r.get("t_hil"):
            gap = r["t_1x2"] - r["t_hil"]
            if abs(gap) >= 0.05:
                agree = (gap > 0) == (oside == "O")
                adj = min(1.5, abs(gap) * 10) * (1 if agree else -1)
                osc += adj
                owhy.append(f"1X2 總入球{'支持' if agree else '唔支持'} {adj:+.1f}")
        osc *= r["confidence"] / 60
        r["ou_lean_side"], r["ou_lean_score"], r["ou_lean_why"] = oside, osc, owhy
        r["ou_lean_grade"] = grade_of(osc)
        r["ou_lean_ev"] = oev


def lean_text(r, market="AH"):
    if market == "AH":
        g, sd, ev_, why = r.get("lean_grade"), r.get("lean_side"), r.get("lean_ev"), r.get("lean_why", [])
        name = {"H": f"主隊 {r['home_ch']} {fmt_line(r['line'])}", "A": f"客隊 {r['away_ch']} {fmt_line(-r['line'])}"}
    else:
        g, sd, ev_, why = r.get("ou_lean_grade"), r.get("ou_lean_side"), r.get("ou_lean_ev"), r.get("ou_lean_why", [])
        hl = fmt_line(r["hil"]["line"]).replace("+", "") if r.get("hil") else ""
        name = {"O": f"大 {hl}", "U": f"細 {hl}"}
    if not g or not sd:
        return None
    return f"傾向 {g} 級：{name[sd]} (EV {ev_*100:+.1f}%；{'、'.join(why)})"


def final_verdict(r):
    score = r["trap_score"]
    best_side, best_ev = ("主", r["ev_h"]) if r["ev_h"] >= r["ev_a"] else ("客", r["ev_a"])
    r["best_side"] = "H" if best_side == "主" else "A"
    trap_side = "主" if score > 0 else "客"
    strong_trap = abs(score) >= TRAP_WARN

    if strong_trap and trap_side == best_side:
        return f"⚠ 陷阱警告：{best_side}隊表面有價值 (EV {best_ev*100:+.1f}%)，但走勢背離 → 觀望/避開"
    if best_ev >= EV_THRESHOLD and strong_trap and trap_side != best_side:
        return f"★★ 強烈：莊家疑似誘{trap_side}，價值在{best_side}隊 (EV {best_ev*100:+.1f}%)"
    if best_ev >= EV_THRESHOLD:
        return f"★ 價值：{best_side}隊 (EV {best_ev*100:+.1f}%)"
    if strong_trap:
        return f"⚠ 疑似誘{trap_side}隊，但另一邊無足夠價值 → 觀望"
    if best_ev >= 0:
        return f"輕微偏向{best_side}隊 (EV {best_ev*100:+.1f}%)，價值不足"
    return "未達價值門檻"


def confidence(r):
    c = 50
    if r["hil"]: c += 15
    if r["fit_err"] < 0.01: c += 10
    elif r["fit_err"] > 0.03: c -= 15
    if r["movement"]: c += min(20, 5 * r["movement"]["n"])
    else: c -= 10
    return max(5, min(95, c))


def fetch_all():
    """一次過攞 HDC / HAD / HIL (賽前同走地都喺入面)"""
    fb = HKJCFootball()
    hdc_list = safe_fetch(fb, "HDC")
    had_map = {m["id"]: m for m in safe_fetch(fb, "HAD")}
    hil_map = {m["id"]: m for m in safe_fetch(fb, "HIL")}
    return hdc_list, had_map, hil_map


LAST_CAL = [0.0, DEFAULT_CAL_B]     # 最近一次賽前校準，走地沿用


def get_hkjc_matches(save=True, return_cal=False, data=None):
    hdc_list, had_map, hil_map = data or fetch_all()

    con = db()
    try:
        load_corrections(con)
    except Exception as e:
        print(f"  (學習修正載入失敗，用原始模型: {e})")
        CORR.update({"bias": None, "cal_ah": None, "cal_ou": None})
    results, skipped = [], 0
    for m in hdc_list:
        if not match_is_eligible(m):
            skipped += 1
            continue
        hdc = get_main_hdc(m)            # ← 篩選：亞盤一定要已開售
        if not hdc:
            skipped += 1
            continue
        had = get_had_odds(had_map.get(m["id"]) or m)
        if not had:
            skipped += 1
            continue
        hil = get_main_hil(hil_map.get(m["id"]) or m)
        try:
            results.append(analyse_match(m, had, hdc, hil))
        except Exception as e:
            print(f"  分析失敗 {m.get('frontEndId')}: {e}")

    cal = calibrate(results)
    LAST_CAL[:] = cal
    st, today = get_settings(con), staked_today(con)
    weights, _ = learned_weights(con)
    for r in results:
        finalize(r, cal)
    calibrate_totals(results)
    for r in results:
        history = load_history(con, r["id"])
        r["trap_score"], r["signals"], r["movement"], r["codes"] = trap_analysis(r, history, weights)
        apply_public(r, con)
        r["ou_trap"], r["ou_signals"], r["ou_codes"] = ou_analysis(r, history, weights)
        r["ou_best"], r["ou_rec"] = ou_verdict(r)
        r["recommendation"] = final_verdict(r)
        r["confidence"] = confidence(r)
        lean_analysis(r)
        attach_stakes(r, st, today)

    if save and results:
        save_snapshots(con, results)
    con.close()
    results.sort(key=lambda x: x["kick"])
    if return_cal:
        return results, skipped, cal
    return results, skipped


# ============================================================
# 顯示
# ============================================================
def print_match(r, detail=False):
    kick = r["kick"][:16].replace("T", " ")
    print(f"{kick}  |  {r['front_id']}  |  {r['league']}")
    print(f"  {r['home_ch']}  vs  {r['away_ch']}")
    h, d, a = r["had"]
    print(f"  1X2: {h} / {d} / {a}  (去水: 主 {r['true_h']*100:.1f}% 和 {r['true_d']*100:.1f}% "
          f"客 {r['true_a']*100:.1f}%, 抽水 {r['margin_had']*100:.1f}%)")
    if r["hil"]:
        print(f"  大細: {fmt_line(r['hil']['line']).replace('+', '')}  大 {r['hil']['o']} / 細 {r['hil']['u']}")
    print(f"  模型入球 (校準後): 主 {r['lh']:.2f}  客 {r['la']:.2f}  "
          f"(1X2 原始淨勝 {r['s_1x2']:+.2f} → 校準 {r['s_cal']:+.2f}, 擬合誤差 {r['fit_err']:.3f})")
    bias, ca, co = CORR.get("bias"), CORR.get("cal_ah"), CORR.get("cal_ou")
    tags = []
    if bias and bias.get("active"):
        tags.append(f"偏差修正 淨勝 {r['s_cal']:+.2f}→{r['s_adj']:+.2f} 總入球 {r['total']:.2f}→{r['t_adj']:.2f}")
    if ca and ca.get("active"):
        tags.append(f"亞盤校準 主贏盤 {r['q_home_raw']*100:.1f}%→{win_share(r['p_win'], r['p_lose'])*100:.1f}%")
    if co and co.get("active") and r.get("q_over_raw") is not None:
        tags.append(f"大細校準 大 {r['q_over_raw']*100:.1f}%→{win_share(r['ou_w'], r['ou_l'])*100:.1f}%")
    if tags:
        print("  學習修正: " + " | ".join(tags))
    print(f"  亞盤: {r['condition']}  水位 主 {r['hdc_h']} / 客 {r['hdc_a']}  (抽水 {r['margin_hdc']*100:.1f}%)")
    print(f"  公平盤: {fmt_line(r['fair_line'])}  公平水位 主 {r['fair_h']:.2f} / 客 {r['fair_a']:.2f}"
          f"  →  {r['light_heavy']} (差 {r['diff']:+.2f})")
    print(f"  亞盤隱含淨勝 {r['s_ah']:+.2f} vs 1X2 校準 {r['s_cal']:+.2f}  (偏離 {r['s_ah']-r['s_cal']:+.2f} 球)")
    print(f"  主隊上盤: 贏 {r['p_win']*100:.1f}%  走 {r['p_push']*100:.1f}%  輸 {r['p_lose']*100:.1f}%")
    print(f"  EV: 主 {r['ev_h']*100:+.1f}%   客 {r['ev_a']*100:+.1f}%")
    ts = r["trap_score"]
    side = "主隊" if ts > 0 else ("客隊" if ts < 0 else "-")
    bar = "█" * (abs(ts) // 10)
    print(f"  陷阱指數: {ts:+d} {bar}  (疑似被誘方: {side})")
    for s in r["signals"]:
        print(f"    · {s}")
    if not r["movement"]:
        print("    · (未有足夠歷史快照，走勢分析要隔一段時間再跑一次)")
    if r.get("pub_text"):
        print(f"  公眾方向: {r['pub_text']}")
    print(f"  >>> 亞盤建議: {r['recommendation']}   [信心 {r['confidence']}%]")
    if r.get("stake_ah"):
        print(f"      建議注碼: ${r['stake_ah']:,}  (本金 {r['kelly_ah']*100:.1f}%，分數 Kelly)")
    elif not r["recommendation"].startswith(("★", "⚠")):
        lt = lean_text(r, "AH")
        print(f"      {lt}" + (f"  平注參考 ${r['lean_stake']:,}" if r.get("lean_stake") else "")
              if lt else "      無明顯傾向 → 觀望")
    if r["hil"]:
        hl = fmt_line(r["hil"]["line"]).replace("+", "")
        print(f"  大細 {hl}: 模型總入球 {r['lh'] + r['la']:.2f} | 大細盤隱含 {r['t_hil']:.2f}"
              + (f" | 1X2 隱含 (校準) {r['t_1x2']:.2f}" if r.get("t_1x2") else "")
              + f" | 公平盤 {fmt_line(r['ou_fair_line']).replace('+', '')}")
        print(f"    大: 贏 {r['ou_w']*100:.1f}% 走 {r['ou_p']*100:.1f}%  公平 {r['ou_fair_o']:.2f} vs 馬會 {r['hil']['o']}"
              f"  EV {r['ou_ev_o']*100:+.1f}%   |   細: 公平 {r['ou_fair_u']:.2f} vs 馬會 {r['hil']['u']}"
              f"  EV {r['ou_ev_u']*100:+.1f}%")
        ts2 = r["ou_trap"]
        print(f"    大細陷阱指數: {ts2:+d} {'█' * (abs(ts2) // 10)}  (疑似被誘: "
              f"{'大' if ts2 > 0 else ('細' if ts2 < 0 else '-')})")
        for sg in r["ou_signals"]:
            print(f"      · {sg}")
        print(f"  >>> 大細建議: {r['ou_rec']}")
        if r.get("stake_ou"):
            print(f"      建議注碼: ${r['stake_ou']:,}  (本金 {r['kelly_ou']*100:.1f}%)")
        elif not (r.get("ou_rec") or "").startswith(("★", "⚠")):
            lt = lean_text(r, "OU")
            print(f"      {lt}" + (f"  平注參考 ${r['ou_lean_stake']:,}" if r.get("ou_lean_stake") else "")
                  if lt else "      無明顯傾向 → 觀望")
    print(f"  Tipsme → https://tipsme.hk/  (搜尋 {r['front_id']})")
    if detail:
        print("\n  最可能比分: " + "  ".join(f"{s} {p*100:.1f}%" for p, s in r["model"].top_scores(6)))
        print("  亞盤階梯 (模型公平水位):")
        for k in range(-3, 4):
            L = r["fair_line"] + k * 0.25
            w, p, l = r["model"].ah_home(L)
            q = win_share(w, l)
            mark = "  ← 馬會" if abs(L - r["line"]) < 1e-9 else ""
            print(f"     主 {fmt_line(L):>9}:  主 {1/q:5.2f}  客 {1/(1-q):5.2f}{mark}")
    print("-" * 72)


def header(title):
    print("\n" + "=" * 72)
    print(title)
    print(f"更新時間：{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}")
    print("=" * 72)


def show_hkjc_analysis(only_flagged=False):
    header("馬會足智彩 · 亞盤 vs 1X2 模型分析 + 陷阱偵測")
    results, skipped, cal = get_hkjc_matches(return_cal=True)
    record_corner_prematch()                      # 順便存賽前角球盤，俾走地角球做先驗
    print(f"\n已開亞盤並成功分析 {len(results)} 場 (略過 {skipped} 場未開盤/走地/資料不全)")
    print(f"當日市場校準: 亞盤淨勝 ≈ {cal[0]:+.2f} + {cal[1]:.2f} × 1X2淨勝\n")
    if not results:
        return results

    values = [r for r in results if r["recommendation"].startswith("★")
              or (r.get("ou_rec") or "").startswith("★")]
    traps = [r for r in results if abs(r["trap_score"]) >= TRAP_WARN or abs(r.get("ou_trap") or 0) >= OU_TRAP_WARN]
    print(f"摘要：價值場次 {len(values)} 場 (亞盤+大細) | 陷阱警告 {len(traps)} 場\n")
    print_top_leans(results)

    shown = results
    if only_flagged:
        shown = [r for r in results if r in values or r in traps]
        shown.sort(key=lambda r: -max(r["ev_h"], r["ev_a"], r.get("ou_ev_o") or -1, r.get("ou_ev_u") or -1))
        if not shown:
            print("今日暫時無正 EV / 陷阱場次。以下係傾向分數最高嘅場次:\n")
            seen, shown = set(), []
            for _, r, _ in top_leans(results, 10):
                if r["id"] not in seen:
                    seen.add(r["id"])
                    shown.append(r)
            shown = shown[:5]
    for r in shown:
        print_match(r)
    return results


def top_leans(results, n=8):
    picks = []
    for r in results:
        if r.get("lean_grade") and not r["recommendation"].startswith("⚠"):
            picks.append((r["lean_score"], r, "AH"))
        if r.get("ou_lean_grade") and not (r.get("ou_rec") or "").startswith("⚠"):
            picks.append((r["ou_lean_score"], r, "OU"))
    picks.sort(key=lambda x: -x[0])
    return picks[:n]


def print_top_leans(results, n=8):
    picks = top_leans(results, n)
    print("【今日傾向精選】(按分數排；A 級最強。★ = 真正正 EV，其餘係負 EV 嘅相對最抵選擇)")
    if not picks:
        print("  今日冇場次達到 C 級或以上 → 建議全部觀望\n")
        return
    for sc, r, mk in picks:
        star = r["recommendation"].startswith("★") if mk == "AH" else (r.get("ou_rec") or "").startswith("★")
        kick = r["kick"][5:16].replace("T", " ")
        t = lean_text(r, mk).split("(")[0].replace("傾向 ", "")
        stake = r.get("lean_stake") if mk == "AH" else r.get("ou_lean_stake")
        print(f"  {'★' if star else ' '} {kick} {r['front_id']} {r['home_ch']} vs {r['away_ch']} | "
              f"{'亞盤' if mk == 'AH' else '大細'} {t}| 分數 {sc:.1f}" + (f" | 平注 ${stake:,}" if stake else ""))
    print("  (傾向要累積成績先知準唔準 → 記得用 7/8 輸入賽果，再睇 9 成績報告)\n")


def show_detail():
    results, _ = get_hkjc_matches(save=False)
    if not results:
        print("沒有比賽")
        return
    key = input("輸入場次編號 (例如 FB1234) 或主隊名: ").strip().lower()
    for r in results:
        if key and (key == str(r["front_id"]).lower() or key in (r["home_ch"] or "").lower()
                    or key in (r["home_en"] or "").lower()):
            header("單場詳細分析")
            print_match(r, detail=True)
            hist = load_history(db(), r["id"])
            if hist:
                print("  盤口歷史:")
                for h in hist[-12:]:
                    print(f"    {h['ts'][5:16]}  {fmt_line(h['hdc_line']):>9}  {h['hdc_h']}/{h['hdc_a']}"
                          f"  1X2 {h['had_h']}/{h['had_d']}/{h['had_a']}")
            return
    print("找不到該場")


def export_csv():
    results, _ = get_hkjc_matches()
    path = CSV_DIR / f"hkjc_analysis_{datetime.now():%Y%m%d_%H%M}.csv"
    cols = ["kick", "front_id", "league", "home_ch", "away_ch", "condition", "hdc_h", "hdc_a",
            "fair_line", "fair_h", "fair_a", "diff", "lh", "la", "s_1x2", "s_cal", "s_ah",
            "true_h", "true_d", "true_a", "ev_h", "ev_a", "trap_score", "confidence", "recommendation",
            "stake_ah", "pub_side", "t_hil", "t_1x2", "ou_ev_o", "ou_ev_u", "ou_trap", "ou_rec", "stake_ou"]
    with open(path, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(cols + ["signals"])
        for r in results:
            row = [round(r.get(c), 4) if isinstance(r.get(c), float) else r.get(c) for c in cols]
            w.writerow(row + [" | ".join(r["signals"])])
    print(f"已匯出: {path}")


def auto_fetch_results():
    """監察模式用：自動做 8 (下載賽果 + 結算投注 + 角球賽果)，失敗唔會停監察"""
    print("\n" + "·" * 72 + f"\n[自動下載賽果 {datetime.now().strftime('%H:%M')}]")
    try:
        option_fetch_results()
    except Exception as e:
        print(f"自動下載賽果失敗: {e}")
    # 角球：有啲場只有角球快照 (冇入球盤快照)，完場 2 小時後先補下載
    try:
        con = db()
        old = [p for p in corner_pending(con)
               if p[1] and datetime.fromisoformat(p[1][:19]) < datetime.now() - timedelta(hours=2)]
        if old:
            n = fetch_corner_results(con)
            if n:
                print(f"新增 {n} 場角球賽果")
        con.close()
    except Exception as e:
        print(f"角球賽果下載失敗: {e}")
    print("·" * 72)


def monitor():
    try:
        mins = float(input("每隔幾多分鐘更新一次? (有走地建議 1-2 分鐘；只睇賽前 10-15): ").strip() or "2")
    except ValueError:
        mins = 2
    mins = max(1.0, mins)       # 唔好太密，避免對馬會伺服器造成負擔
    detail = input("走地角球顯示每條線 EV? (y/N): ").strip().lower() in ("y", "yes", "是")
    con = db()
    st = get_settings(con)
    cur_auto = st.get("auto_results_min", 60)
    t = input(f"每隔幾多分鐘自動下載賽果 (即係 8)? (Enter = {cur_auto:g}，0 = 唔自動): ").strip()
    try:
        auto = float(t) if t else cur_auto
    except ValueError:
        auto = cur_auto
    auto = 0 if auto <= 0 else max(10.0, auto)          # 最密 10 分鐘一次
    if auto != cur_auto:
        con.execute("INSERT OR REPLACE INTO settings VALUES (?,?)", ("auto_results_min", auto))
        con.commit()
    con.close()
    next_res = datetime.now()                          # 開始時先做一次
    print("持續監察中 (Ctrl+C 停止)…賽前、走地同角球快照會分開儲存"
          + (f"；每 {auto:g} 分鐘自動下載賽果" if auto else "；自動下載賽果已關閉"))
    try:
        while True:
            if auto and datetime.now() >= next_res:
                auto_fetch_results()
                next_res = datetime.now() + timedelta(minutes=auto)
            header("監察模式 · 賽前 + 走地 + 角球")
            data = fetch_all()
            results, _ = get_hkjc_matches(data=data)
            corner = live_corner_rows()               # 同時存賽前角球盤 + 走地角球分析
            live, waiting = get_live_matches(data=data)
            try:
                allm = {str(k): v for k, v in data[1].items()}       # 同 16 一樣以 1X2 頁為主
                for x in data[0]:
                    allm.setdefault(str(x.get("id")), x)
                gcon = db()
                gev = scan_goals(gcon, allm)
                gcon.close()
                if gev:
                    print("\n【入波 / 比數變動 (上次更新至今)】")
                    for e in gev:
                        print("  " + event_text(e))
            except Exception as e:
                print(f"(入波追蹤失敗: {e})")
            flagged = [r for r in results if r["recommendation"].startswith(("★", "⚠"))
                       or (r.get("ou_rec") or "").startswith(("★", "⚠"))]
            print(f"\n【賽前】{len(results)} 場中有 {len(flagged)} 場值得留意\n")
            for r in flagged:
                print_match(r)
            print(f"\n【走地 + 角球】進行中 {len(live)} 場" + (f" ({waiting} 場暫停投注)" if waiting else "")
                  + f"，有走地角球盤 {len(corner)} 場\n")
            print_live_with_corners(live, corner, detail)
            print(f"\n下次更新：{(datetime.now() + timedelta(minutes=mins)).strftime('%H:%M')}"
                  + (f"  |  下次自動下載賽果：{next_res.strftime('%H:%M')}" if auto else "") + " (Ctrl+C 停止)")
            time.sleep(mins * 60)
    except KeyboardInterrupt:
        print("\n已停止監察")


# ============================================================
# 走地 (In-Play) 分析
# ============================================================
# 馬會規則：即場讓球 / 即場大細「以全場比數結算，不按落注一刻比數調整」
#   → 最終比數 = 現時比數 + 剩餘時間入球。模型就係咁計。
# 馬會資料冇比賽時鐘，分鐘數由開賽時間 + 上/下半場狀態估算 (約數)。
# 剩餘入球期望 λ 直接由走地 1X2 + 大細反推，所以分鐘估錯都唔太影響 EV。
LIVE_STATUS = {"FIRSTHALF", "HALFTIME", "SECONDHALF"}
LIVE_EV_THRESHOLD = 0.05      # 走地有延遲 + 賠率跳得快，門檻高啲
LIVE_TRAP_WARN = 35


def estimate_minute(m):
    status = str(m.get("status") or "").upper()
    k = parse_kick(m.get("kickOffTime") or "")
    if not k:
        return None
    el = (datetime.now().astimezone() - k).total_seconds() / 60
    if status == "FIRSTHALF":
        return max(1, min(45, round(el)))
    if status == "HALFTIME":
        return 45
    if status == "SECONDHALF":
        return max(46, min(90, round(el - 17)))     # 上半場 ~47 分鐘 + 中場 15 分鐘
    return None


def running_score(m):
    rr = m.get("runningResult") or {}
    try:
        h, a = int(rr.get("homeScore")), int(rr.get("awayScore"))
        return (h, a) if h >= 0 and a >= 0 else None
    except (TypeError, ValueError):
        return None


def live_db(con):
    con.execute("""CREATE TABLE IF NOT EXISTS live_snap(
        match_id TEXT, ts TEXT, kick TEXT, front_id TEXT, home TEXT, away TEXT,
        status TEXT, minute INTEGER, hs INTEGER, as_ INTEGER,
        hdc_line REAL, hdc_h REAL, hdc_a REAL, had_h REAL, had_d REAL, had_a REAL,
        hil_line REAL, hil_o REAL, hil_u REAL,
        lh_rem REAL, la_rem REAL, s_ah REAL, s_rem REAL,
        ev_h REAL, ev_a REAL, trap_score REAL, rec TEXT, rec_side TEXT, codes TEXT)""")
    con.execute("CREATE INDEX IF NOT EXISTS ix_live ON live_snap(match_id, ts)")
    have = {x[1] for x in con.execute("PRAGMA table_info(live_snap)")}
    for col in ("t_hil", "t_1x2", "t_prior", "s_prior", "pf", "t_fair"):
        if col not in have:
            con.execute(f"ALTER TABLE live_snap ADD COLUMN {col} REAL")


def prematch_closing(con, match_id):
    row = con.execute("SELECT had_h, had_d, had_a, hil_line, hil_o, hil_u, s_1x2 FROM snap "
                      "WHERE match_id=? ORDER BY ts DESC LIMIT 1", (match_id,)).fetchone()
    return row


def live_history(con, match_id, hs, as_):
    """同一比數下嘅走地快照 (入波後重新計走勢)"""
    cur = con.execute("SELECT ts, minute, hdc_line, hdc_h, hdc_a, s_ah, s_rem FROM live_snap "
                      "WHERE match_id=? AND hs=? AND as_=? ORDER BY ts", (match_id, hs, as_))
    cols = ["ts", "minute", "hdc_line", "hdc_h", "hdc_a", "s_ah", "s_rem"]
    return [dict(zip(cols, r)) for r in cur.fetchall()]


def analyse_live(m, had, hdc, hil, con, cal, weights):
    sc = running_score(m)
    if sc is None:
        return None
    hs, as_ = sc
    minute = estimate_minute(m)
    p_h, p_d, p_a = devig_power([had["h"], had["d"], had["a"]])
    # 剩餘時間入球：獨立 Poisson (rho=0)，加上現時比數
    model_raw, fit_err = fit_model(p_h, p_d, p_a, hil, offset=sc, rho=0.0, lo=0.01, hi=3.2, step=0.1)
    T = model_raw.lh + model_raw.la
    s_rem = model_raw.lh - model_raw.la
    s_cal = max(-(T - 0.005), min(T - 0.005, cal[1] * s_rem))      # 熱門偏差校準 (斜率沿用賽前)
    model = GoalModel((T + s_cal) / 2, (T - s_cal) / 2, 0.0, sc)

    q_ah, _ = devig_power([hdc["h"], hdc["a"]])
    s_ah = implied_supremacy_from_ah(T, hdc["line"], q_ah, offset=sc, rho=0.0)
    w, push, l = model.ah_home(hdc["line"])
    ev_h, ev_a = ev(w, l, hdc["h"]), ev(l, w, hdc["a"])

    r = {"match": m, "id": str(m.get("id")), "front_id": m.get("frontEndId", ""),
         "kick": m.get("kickOffTime") or "", "league": (m.get("tournament") or {}).get("name_ch", ""),
         "home_ch": m["homeTeam"].get("name_ch"), "away_ch": m["awayTeam"].get("name_ch"),
         "status": m.get("status"), "minute": minute, "hs": hs, "as": as_,
         "condition": hdc["condition"], "line": hdc["line"], "hdc_h": hdc["h"], "hdc_a": hdc["a"],
         "had": (had["h"], had["d"], had["a"]), "hil": hil, "fit_err": fit_err,
         "lh_rem": model.lh, "la_rem": model.la, "s_rem": s_cal, "s_ah": s_ah, "model": model,
         "p_win": w, "p_push": push, "p_lose": l, "ev_h": ev_h, "ev_a": ev_a,
         "fair_h": 1 / max(1e-6, win_share(w, l)), "fair_a": 1 / max(1e-6, 1 - win_share(w, l)),
         "fair_line": fair_line(model), "delay": bool(m.get("inplayDelay"))}
    if hil:
        ow, _, ol = model.ou_over(hil["line"])
        r.update({"ou_w": ow, "ou_l": ol, "ou_ev_o": ev(ow, ol, hil["o"]), "ou_ev_u": ev(ol, ow, hil["u"])})

    # ---------- 走地訊號 ----------
    score, signals, codes = 0.0, [], []

    def add(code, pts, sign, text):
        nonlocal score
        wgt = weights.get(code, 1.0)
        score += pts * wgt * sign
        codes.append((code, sign))
        signals.append(text + (f" [歷史權重 x{wgt:.2f}]" if code in weights else ""))

    div = s_ah - s_cal
    if abs(div) >= 0.10:
        side = "主隊" if div < 0 else "客隊"
        add("XMKT_L", min(25, abs(div) * 80), 1 if div < 0 else -1,
            f"走地亞盤比走地1X2對{side}更「平」(差 {abs(div):.2f} 球)")

    # 賽前基準：剩餘時間應有幾多入球
    pre = prematch_closing(con, r["id"])
    r["prior"] = None
    if pre and minute is not None:
        frac = max(0.02, (93 - minute) / 93)
        ph0, pd0, pa0 = devig_power(list(pre[:3]))
        hil0 = {"line": pre[3], "o": pre[4], "u": pre[5]} if pre[3] else None
        m0, _ = fit_model(ph0, pd0, pa0, hil0)
        s0 = cal[0] + cal[1] * (m0.lh - m0.la)
        T0 = m0.lh + m0.la
        exp_T, exp_s = T0 * frac, s0 * frac
        r["prior"] = {"T": exp_T, "s": exp_s}
        # 落後一方通常會加強進攻，總入球期望略升；只比較方向
        gap_s = s_cal - exp_s
        gap_T = T - exp_T
        if abs(gap_s) >= 0.25:
            side = "主隊" if gap_s > 0 else "客隊"
            signals.append(f"市場對{side}剩餘時間嘅期望比賽前基準高 {abs(gap_s):.2f} 球 (可能反應過度 / 有紅牌傷患)")
        if abs(gap_T) >= 0.4:
            signals.append(f"市場剩餘總入球 {T:.2f} vs 賽前基準 {exp_T:.2f} → "
                           f"{'市場預期更多入球' if gap_T > 0 else '市場預期節奏放慢'}")

    # 同一比數下嘅盤口走勢
    hist = live_history(con, r["id"], hs, as_)
    if hist:
        op = hist[0]
        d_ah = s_ah - op["s_ah"]
        d_rem = s_cal - op["s_rem"]
        D = d_ah - d_rem
        if D <= -0.12 and d_rem <= 0.03:
            add("RLM_L", min(40, abs(D) * 120), 1,
                f"走地背離：亞盤令主隊變平 ({d_ah:+.2f})，1X2 無跟 ({d_rem:+.2f}) → 疑似誘主")
        elif D >= 0.12 and d_rem >= -0.03:
            add("RLM_L", min(40, abs(D) * 120), -1,
                f"走地背離：亞盤令客隊變平 ({-d_ah:+.2f})，1X2 無跟 ({-d_rem:+.2f}) → 疑似誘客")

    r["trap_score"] = max(-100, min(100, round(score)))
    r["signals"], r["codes"] = signals, codes

    # ---------- 建議 ----------
    best_side, best_ev = ("主", ev_h) if ev_h >= ev_a else ("客", ev_a)
    r["best_side"] = "H" if best_side == "主" else "A"
    trap_side = "主" if r["trap_score"] > 0 else "客"
    strong = abs(r["trap_score"]) >= LIVE_TRAP_WARN
    prior_ok = True
    if r["prior"]:
        gs = s_cal - r["prior"]["s"]
        prior_ok = (gs <= 0.25) if best_side == "主" else (gs >= -0.25)   # 賽前基準唔反對
    if strong and trap_side == best_side:
        rec = f"⚠ 走地陷阱：{best_side}隊表面 EV {best_ev*100:+.1f}%，但盤口背離 → 避開"
    elif best_ev >= LIVE_EV_THRESHOLD and prior_ok:
        rec = f"★ 走地價值：{best_side}隊 (EV {best_ev*100:+.1f}%)"
    elif best_ev >= LIVE_EV_THRESHOLD:
        rec = f"走地 EV {best_ev*100:+.1f}% ({best_side})，但賽前基準唔支持 → 觀望"
    elif strong:
        rec = f"⚠ 疑似誘{trap_side}隊 → 觀望"
    else:
        rec = "觀望"
    r["recommendation"] = rec
    return r


# ============================================================
# 走地盤口評估：大細 + 亞盤 (公平值 + 資金走勢，扣除時間衰減)
# ============================================================
# 走地賠率會「自然」郁：冇入波時，時間過得越多，細波水自然越低、讓球方淨勝期望自然收窄。
# 所以「水位跌咗」本身唔代表有錢落、更加唔代表抵。做法：
#   1) 用上一個快照嘅盤口，只計時間流逝，推算「而家應該開幾多水」
#   2) 實際水位同呢個預期比較 → 多出嚟嘅先算資金流 (單位：球)
#   3) 公平值 = 大細盤 / 1X2 / 賽前基準 (+ 角球節奏) 混合；同現價比較先知抵唔抵
# 資金方向同公平值一致 → 跟；資金已推到無值 → 唔好追低水；只係亞盤/大細郁、1X2 唔跟 → 疑似誘
LIVE_FULL_MIN = 94.0
LIVE_STEAM = {"OU": 0.10, "AH": 0.08}      # 超過呢個 (球) 先當有資金流
LIVE_LEAN_EV = 0.015


def live_rem(minute):
    return max(1.5, LIVE_FULL_MIN - (minute if minute is not None else 45))


def all_lines(match, odds_type):
    """[(line, odds1, odds2, main?)]；HDC = (主隊讓球線, 主, 客)，HIL = (線, 大, 細)"""
    pool = get_pool(match, odds_type) if match else None
    if not pool_is_open(pool):
        return []
    mp = ({"x": ("H", "HOME", "1"), "y": ("A", "AWAY", "2")} if odds_type == "HDC"
          else {"x": ("H", "HIGH", "O", "OVER"), "y": ("L", "LOW", "U", "UNDER")})
    out = []
    for ln in pool.get("lines") or []:
        if str(ln.get("status") or "AVAILABLE").upper() not in ("AVAILABLE", ""):
            continue
        t = parse_hdc_line(ln.get("condition"))
        o = read_combos(ln, mp)
        if t is None or not o.get("x") or not o.get("y") or min(o["x"], o["y"]) <= 1.0:
            continue
        out.append((t, o["x"], o["y"], bool(ln.get("main"))))
    if out and not any(x[3] for x in out):
        out[0] = out[0][:3] + (True,)
    return sorted(out)


def live_hist_full(con, match_id, hs, as_):
    cols = ["ts", "minute", "hdc_line", "hdc_h", "hdc_a", "had_h", "had_d", "had_a",
            "hil_line", "hil_o", "hil_u", "lh_rem", "la_rem", "s_ah", "s_rem"]
    cur = con.execute(f"SELECT {', '.join(cols)} FROM live_snap WHERE match_id=? AND hs=? AND as_=? ORDER BY ts",
                      (match_id, hs, as_))
    return [dict(zip(cols, x)) for x in cur.fetchall()]


def snap_t_hil(h, sc):
    if not h.get("hil_line") or not h.get("hil_o") or not h.get("hil_u"):
        return None
    qo, _ = devig_power([h["hil_o"], h["hil_u"]])
    return implied_total_from_ou(h["s_rem"] or 0.0, h["hil_line"], qo, offset=sc, rho=0.0)


def expected_corners_so_far(con, match_id, minute):
    row = con.execute("SELECT ft_exp FROM corner_pre WHERE match_id=? AND ft_exp IS NOT NULL ORDER BY ts DESC LIMIT 1",
                      (match_id,)).fetchone() if con else None
    exp_ft = row[0] if row and row[0] else DEFAULT_CORNERS
    played = min(LIVE_FULL_MIN, (minute or 0) + (2 if (minute or 0) > 45 else 0))
    return exp_ft * played / LIVE_FULL_MIN, bool(row)


def pressure_factor(r, con):
    """角球節奏 → 比賽開放程度 (只作輕微調整，最多 ±5%)"""
    rr = (r.get("match") or {}).get("runningResult") or {}
    try:
        ch, ca = int(rr.get("homeCorner")), int(rr.get("awayCorner"))
    except (TypeError, ValueError):
        return 1.0, None
    if ch < 0 or ca < 0 or not r["minute"] or r["minute"] < 15:
        return 1.0, None
    try:
        exp, has_pre = expected_corners_so_far(con, r["id"], r["minute"])
    except Exception:
        exp, has_pre = DEFAULT_CORNERS * r["minute"] / LIVE_FULL_MIN, False
    ratio = (ch + ca + 1) / (exp + 1)
    f = 1 + clamp((ratio - 1) * 0.08, -0.05, 0.05)
    return f, f"角球 {ch}-{ca} (預期約 {exp:.1f}{'' if has_pre else '，冇賽前角球盤用預設'}) → ×{f:.2f}"


def decayed_price(model_then, line, kind, overround):
    """只計時間流逝，而家呢條線應該開幾多水"""
    if kind == "OU":
        w, _, l = model_then.ou_over(line)
    else:
        w, _, l = model_then.ah_home(line)
    q = win_share(w, l)
    q = clamp(q, 0.02, 0.98)
    return 1 / (q * overround), 1 / ((1 - q) * overround)


def steam_read(kind, r, hist, sc, cur_line, cur_x, cur_y, T_now, s_now):
    """回傳 (資金流 E 球數 (+ = 大 / 主), 文字列表, 1X2 有冇跟)"""
    if not hist:
        return 0.0, ["走勢：此比數下未有之前快照 (用 4 持續監察，或隔幾分鐘再用 10，先睇到走勢)"], None
    usable = [h for h in hist if h["minute"] is not None and r["minute"] is not None
              and r["minute"] - h["minute"] >= 2]
    if not usable:
        return 0.0, [f"走勢：上一個快照太近 (約{hist[-1]['minute']}')，未夠時間判斷"], None
    op = usable[0]
    ratio = live_rem(r["minute"]) / live_rem(op["minute"])
    T_then = (op["lh_rem"] or 0) + (op["la_rem"] or 0)
    if kind == "OU":
        Th = snap_t_hil(op, sc)
        if Th is None:
            return 0.0, ["走勢：之前快照冇大細盤"], None
        E = T_now - Th * ratio
        s_then = op["s_rem"] or 0.0
        m_then = GoalModel(max(0.01, (Th * ratio + s_then * ratio) / 2), max(0.01, (Th * ratio - s_then * ratio) / 2),
                           0.0, sc)
        exp_x, exp_y = decayed_price(m_then, cur_line, "OU", 1 / cur_x + 1 / cur_y)
        names = ("大", "細")
        old = f"{op['hil_line']:g} 大 {op['hil_o']:.2f}/細 {op['hil_u']:.2f}"
        new = f"{cur_line:g} 大 {cur_x:.2f}/細 {cur_y:.2f}"
        # 1X2 隱含總入球有冇同步
        try:
            ph, pd_, pa = devig_power([op["had_h"], op["had_d"], op["had_a"]])
            m1_then, _ = fit_model(ph, pd_, pa, None, offset=sc, rho=0.0, lo=0.01, hi=3.2, step=0.2)
            E_1x2 = r["_t1x2"] - (m1_then.lh + m1_then.la) * ratio
        except Exception:
            E_1x2 = None
    else:
        sa = op["s_ah"] or 0.0
        E = s_now - sa * ratio
        m_then = GoalModel(max(0.01, (T_then * ratio + sa * ratio) / 2), max(0.01, (T_then * ratio - sa * ratio) / 2),
                           0.0, sc)
        exp_x, exp_y = decayed_price(m_then, cur_line, "AH", 1 / cur_x + 1 / cur_y)
        names = ("主", "客")
        old = f"{fmt_line(op['hdc_line'])} 主 {op['hdc_h']:.2f}/客 {op['hdc_a']:.2f}"
        new = f"{fmt_line(cur_line)} 主 {cur_x:.2f}/客 {cur_y:.2f}"
        E_1x2 = (r["s_rem"] - (op["s_rem"] or 0.0) * ratio) if op.get("s_rem") is not None else None
    lines = [f"走勢 (此比數 約{op['minute']}' → 約{r['minute']}')：{old} → {new}"]
    lines.append(f"  只計時間流逝，而家應開 {names[0]} {exp_x:.2f} / {names[1]} {exp_y:.2f}；"
                 f"實際 {names[0]} {cur_x:.2f} / {names[1]} {cur_y:.2f}")
    thr = LIVE_STEAM[kind]
    if abs(E) < thr / 2:
        lines.append(f"  → 水位變化基本上係時間衰減 (資金流 {E:+.2f} 球)，唔代表有錢落邊邊")
    else:
        side = names[0] if E > 0 else names[1]
        size = "明顯" if abs(E) >= thr else "輕微"
        lines.append(f"  → 扣除時間後，{side}邊水位低過預期 = {size}資金流向{side} ({E:+.2f} 球)")
        if E_1x2 is not None and abs(E) >= thr:
            same = (E_1x2 > 0) == (E > 0) and abs(E_1x2) >= abs(E) * 0.4
            lines.append("  → 1X2 有同步 (資金一致，較可信)" if same
                         else f"  → 1X2 無跟 ({E_1x2:+.2f})：只係{'大細' if kind == 'OU' else '亞盤'}單獨郁 → 小心誘{side}")
            return E, lines, same
    return E, lines, None


LIVE_XMKT_MAX = {"OU": 0.45, "AH": 0.40}   # 跨市場差距大過呢個 → 好可能有一邊未更新，唔畀 ★


def market_verdict(kind, rows, E, follow, trap_pts=0, xgap=0.0):
    """rows: [(line, x_odds, y_odds, main, ev_x, ev_y)]；x = 大/主"""
    names = ("大", "細") if kind == "OU" else ("主", "客")
    best = None
    for line, xo, yo, main, ex, ey in rows:
        for side, e, o in ((0, ex, xo), (1, ey, yo)):
            if best is None or e > best[2]:
                best = (line, side, e, o, main)
    line, side, e, o, _ = best
    lt = f"{line:g}" if kind == "OU" else fmt_line(line if side == 0 else -line)
    pick = f"{names[side]} {lt} @ {o}"
    sgn = 1 if side == 0 else -1
    thr = LIVE_STEAM[kind]
    with_money = E * sgn >= thr
    against = E * sgn <= -thr
    trap = follow is False and with_money
    if kind == "AH" and abs(trap_pts) >= LIVE_TRAP_WARN and (trap_pts > 0) == (side == 0):
        trap = True
    # 資金推緊另一邊，但嗰邊已經冇值
    m_side = None if abs(E) < thr else (0 if E > 0 else 1)
    chase = None
    if m_side is not None:
        ev_m = max((r_[4] if m_side == 0 else r_[5]) for r_ in rows)
        if ev_m < -0.03:
            chase = f"資金推緊{names[m_side]}，但{names[m_side]}已經冇值 (EV {ev_m*100:+.1f}%) → 水低唔等於抵，唔好追"
    if trap:
        v = f"⚠ 避開：{pick} 表面 EV {e*100:+.1f}%，但走勢似誘{names[side]}"
        tag = "TRAP"
    elif abs(xgap) > LIVE_XMKT_MAX[kind] and e >= LIVE_LEAN_EV:
        v = (f"觀望：{pick} 表面 EV {e*100:+.1f}%，但 1X2 同{'大細盤' if kind == 'OU' else '亞盤'}相差 {abs(xgap):.2f} 球，"
             f"好可能有一邊未更新 (啱啱入波 / 暫停後) → 等下一次更新")
        tag = "WATCH"
    elif e >= LIVE_EV_THRESHOLD and not against:
        v = f"★ 值博：{pick}  (EV {e*100:+.1f}%" + ("，資金同方向)" if with_money else ")")
        tag = "STAR"
    elif e >= LIVE_EV_THRESHOLD and against:
        v = f"觀望：{pick} EV {e*100:+.1f}%，但資金明顯推緊另一邊 (可能有我哋睇唔到嘅事，例如紅牌 / 傷患)"
        tag = "WATCH"
    elif e >= LIVE_LEAN_EV and not against:
        v = f"傾向 (細注)：{pick}  (EV {e*100:+.1f}%" + ("，資金同方向)" if with_money else "，未達門檻)")
        tag = "LEAN"
    elif with_money and e >= -0.01:
        v = f"傾向 (跟資金，細注)：{pick}  (EV {e*100:+.1f}%，扣除時間後有錢落{names[side]})"
        tag = "LEAN"
    elif against and e > 0:
        v = f"觀望：{pick} EV {e*100:+.1f}%，但資金推緊另一邊"
        tag = "WATCH"
    elif e > 0:
        v = f"觀望：{pick} EV {e*100:+.1f}% (未夠門檻)"
        tag = "WATCH"
    else:
        v = f"觀望：兩邊都冇正 EV (最高 {e*100:+.1f}%，抽水食晒)"
        tag = "WATCH"
    return v, tag, best, chase


LIVE_LEAN_GRADES = ((4.0, "A"), (2.5, "B"), (1.5, "C"))   # 單位：機會率差 (百分點)


def live_lean(kind, rows, E, follow, q_model, xgap=0.0, trap_pts=0):
    """就算冇正 EV，都講邊一邊較好。
    用「模型機會率 − 馬會去水機會率」比較，唔用 EV 差：
    馬會抽水通常抽高水嗰邊多啲，直接比 EV 會偏向低水 (熱門) 嗰邊，即係「水低就當好」嘅錯誤。"""
    main = next((x for x in rows if x[3]), rows[0])
    xo, yo = main[1], main[2]
    q_mkt, _ = devig_power([xo, yo])
    edge = (q_model - q_mkt) * 100             # + = 大 / 主 較抵
    side = 0 if edge >= 0 else 1
    names = ("大", "細") if kind == "OU" else ("主", "客")
    score = abs(edge)
    why = [f"模型{names[side]}機會 {(q_model if side == 0 else 1 - q_model)*100:.1f}% vs "
           f"馬會去水後 {(q_mkt if side == 0 else 1 - q_mkt)*100:.1f}% (差 {abs(edge):.1f} 個百分點)"]
    thr = LIVE_STEAM[kind]
    sgn = 1 if side == 0 else -1
    if abs(E) >= thr / 2:
        adj = min(2.0, abs(E) / thr)
        if E * sgn > 0:
            score += adj
            why.append("扣除時間後資金同方向")
        else:
            score -= adj
            why.append("資金推緊另一邊")
    if follow is False and E * sgn > 0:
        score -= 1.5
        why.append("但 1X2 無跟，可能係誘")
    if kind == "AH" and abs(trap_pts) >= LIVE_TRAP_WARN and (trap_pts > 0) == (side == 0):
        score -= 1.5
        why.append("陷阱指數指向呢邊")
    g = next((gr for th, gr in LIVE_LEAN_GRADES if score >= th), None)
    if g and abs(xgap) > LIVE_XMKT_MAX[kind]:
        g = "C"
        why.append("跨市場差距大，降至 C")
    # 同一邊揀 EV 最高嗰條線 (副線有時更抵)
    cand = [(x[4] if side == 0 else x[5], x) for x in rows]
    e, row = max(cand, key=lambda t: t[0])
    o = row[1] if side == 0 else row[2]
    if kind == "OU":
        pick = f"{names[side]} {row[0]:g} @ {o}"
    else:
        pick = f"{names[side]} {fmt_line(row[0] if side == 0 else -row[0])} @ {o}"
    return {"grade": g, "score": score, "side": side, "pick": pick, "ev": e, "why": why}


def live_market_eval(r, hil_match, con):
    sc = (r["hs"], r["as"])
    hil = r["hil"]
    minute = r["minute"]
    p_h, p_d, p_a = devig_power(list(r["had"]))
    m1, _ = fit_model(p_h, p_d, p_a, None, offset=sc, rho=0.0, lo=0.01, hi=3.2, step=0.1)
    T_1x2 = m1.lh + m1.la
    r["_t1x2"] = T_1x2
    s_1x2 = r["s_rem"]
    pf, ptxt = pressure_factor(r, con)
    state = 1.0
    if minute is not None and abs(r["hs"] - r["as"]) == 1 and minute >= 60:
        state = 1.04              # 落後一方壓上
    elif abs(r["hs"] - r["as"]) >= 2:
        state = 0.96
    prior = r.get("prior")
    T_hil = None
    if hil:
        qo, _ = devig_power([hil["o"], hil["u"]])
        T_hil = implied_total_from_ou(s_1x2, hil["line"], qo, offset=sc, rho=0.0)
    w1, w2, w3 = live_w("OU")
    parts = [(T_hil, w1), (T_1x2, w2), ((prior["T"] * state) if prior else None, w3)]
    tot_w = sum(w for v, w in parts if v is not None)
    T_f = sum(v * w for v, w in parts if v is not None) / tot_w * pf
    a1, a2, a3 = live_w("AH")
    sp = [(r["s_ah"], a1), (s_1x2, a2), (prior["s"] if prior else None, a3)]
    sw = sum(w for v, w in sp if v is not None)
    s_f = sum(v * w for v, w in sp if v is not None) / sw
    s_f = clamp(s_f, -(T_f - 0.01), T_f - 0.01)
    fm = GoalModel((T_f + s_f) / 2, (T_f - s_f) / 2, 0.0, sc)
    hist = live_hist_full(con, r["id"], *sc)
    ev_ = {"rem": live_rem(minute), "T": {"hil": T_hil, "1x2": T_1x2, "prior": prior["T"] * state if prior else None,
                                           "fair": T_f, "pf": ptxt},
           "s": {"ah": r["s_ah"], "1x2": s_1x2, "prior": prior["s"] if prior else None, "fair": s_f}}
    # ---- 大細 ----
    ou_lines = all_lines(hil_match, "HIL") or ([(hil["line"], hil["o"], hil["u"], True)] if hil else [])
    if ou_lines and T_hil is not None:
        rows = []
        for line, o, u, main in ou_lines:
            w, _, l = fm.ou_over(line)
            rows.append((line, o, u, main, ev(w, l, o), ev(l, w, u)))
        E, txt, follow = steam_read("OU", r, hist, sc, hil["line"], hil["o"], hil["u"], T_hil, None)
        v, tag, best, chase = market_verdict("OU", rows, E, follow, 0, T_1x2 - T_hil)
        mn = next((x for x in rows if x[3]), rows[0])
        w, _, l = fm.ou_over(mn[0])
        q = clamp(win_share(w, l), 0.01, 0.99)
        ev_["ou"] = {"rows": rows, "E": E, "steam": txt, "verdict": v, "tag": tag, "best": best, "chase": chase,
                     "lean": live_lean("OU", rows, E, follow, q, T_1x2 - T_hil),
                     "fair_line": fair_total_line(fm), "fair_odds": (1 / q, 1 / (1 - q)), "main": mn}
    # ---- 亞盤 ----
    ah_lines = all_lines(r["match"], "HDC") or [(r["line"], r["hdc_h"], r["hdc_a"], True)]
    rows = []
    for line, h, a, main in ah_lines:
        w, _, l = fm.ah_home(line)
        rows.append((line, h, a, main, ev(w, l, h), ev(l, w, a)))
    E, txt, follow = steam_read("AH", r, hist, sc, r["line"], r["hdc_h"], r["hdc_a"], r["lh_rem"] + r["la_rem"], r["s_ah"])
    v, tag, best, chase = market_verdict("AH", rows, E, follow, r["trap_score"], s_1x2 - r["s_ah"])
    mn = next((x for x in rows if x[3]), rows[0])
    w, _, l = fm.ah_home(mn[0])
    q = clamp(win_share(w, l), 0.01, 0.99)
    ev_["ah"] = {"rows": rows, "E": E, "steam": txt, "verdict": v, "tag": tag, "best": best, "chase": chase,
                 "lean": live_lean("AH", rows, E, follow, q, s_1x2 - r["s_ah"], r["trap_score"]),
                 "fair_line": fair_line(fm), "fair_odds": (1 / q, 1 / (1 - q)), "main": mn}
    r["eval"] = ev_
    r["_learn"] = {"t_hil": T_hil, "t_1x2": T_1x2, "t_prior": prior["T"] * state if prior else None,
                   "s_prior": prior["s"] if prior else None, "pf": pf, "t_fair": T_f}
    # 走地建議 (會存入 live_snap，用嚟計走地成績)
    r["recommendation"] = ("★ 走地價值：" + v.split("：", 1)[1]) if tag == "STAR" else v
    r["best_side"] = "H" if best[1] == 0 else "A"
    return r


def lean_label(x):
    """總結用：有 ★ / 傾向 就用；觀望時用 A/B 級傾向"""
    if x["tag"] in ("STAR", "LEAN", "TRAP"):
        return x["verdict"].split("  (")[0]
    ln = x.get("lean") or {}
    if ln.get("grade") in ("A", "B"):
        return f"{ln['grade']} 級傾向 {ln['pick']} (EV {ln['ev']*100:+.1f}%)"
    return "觀望" + (f" (C 級參考: {ln['pick']})" if ln.get("grade") == "C" else "")


def print_lean_line(lab, x):
    ln = x.get("lean")
    if not ln or x["tag"] in ("STAR", "TRAP"):
        return
    if not ln["grade"]:
        print(f"    >>> 建議{lab}: 兩邊差唔多，唔建議落 ({'；'.join(ln['why'])})")
        return
    stake = {"A": "細注", "B": "半注 / 細注", "C": "只作參考，唔建議落"}[ln["grade"]]
    print(f"    >>> 建議{lab}: {ln['pick']}  [{ln['grade']} 級傾向，{stake}]")
    print(f"        理由: {'；'.join(ln['why'])}；EV {ln['ev']*100:+.1f}%"
          + ("" if ln["ev"] >= 0 else " (仍然係負數，只係兩邊之中較好嗰邊)"))


def print_live_eval(r):
    e = r.get("eval")
    if not e:
        return
    sc = f"{r['hs']}-{r['as']}"
    T = e["T"]
    if "ou" in e:
        o = e["ou"]
        print(f"  【走地大細評估】現時 {sc}，剩約 {e['rem']:.0f} 分鐘")
        src = [f"大細盤 {T['hil']:.2f}", f"1X2 {T['1x2']:.2f}"]
        if T["prior"] is not None:
            src.append(f"賽前基準 {T['prior']:.2f}")
        print(f"    剩餘入球: {' | '.join(src)} → 公平 {T['fair']:.2f} 球 → 預計完場 {r['hs'] + r['as'] + T['fair']:.1f} 球")
        if T["pf"]:
            print(f"    比賽節奏: {T['pf']}")
        gap = T["1x2"] - T["hil"]
        if abs(gap) >= 0.12:
            print(f"    跨市場: 1X2 隱含剩餘入球{'多' if gap > 0 else '少'}過大細盤 {abs(gap):.2f} 球 → "
                  f"{'大' if gap > 0 else '細'}邊較有支持")
        for t in o["steam"]:
            print("    " + t)
        for line, xo, yo, main, ex, ey in o["rows"]:
            mk = lambda x: " ★" if x >= LIVE_EV_THRESHOLD else ""
            print(f"    {line:>5g}: 大 {xo:.2f} (EV {ex*100:+5.1f}%{mk(ex)})  細 {yo:.2f} (EV {ey*100:+5.1f}%{mk(ey)})"
                  + ("  ←主線" if main else ""))
        if o["chase"]:
            print("    ! " + o["chase"])
        ml = o["main"]
        print(f"    公平大細線: {o['fair_line']:g}  (主線 {ml[0]:g} 公平水 大 {o['fair_odds'][0]:.2f} / 細 {o['fair_odds'][1]:.2f}"
              f"，馬會 大 {ml[1]:.2f} / 細 {ml[2]:.2f})")
        print(f"    >>> 大細：{o['verdict']}")
        print_lean_line("大細", o)
    a = e["ah"]
    S = e["s"]
    print("  【走地亞盤評估】(以全場比數結算)")
    src = [f"亞盤 {S['ah']:+.2f}", f"1X2 {S['1x2']:+.2f}"]
    if S["prior"] is not None:
        src.append(f"賽前基準 {S['prior']:+.2f}")
    print(f"    主隊剩餘淨勝: {' | '.join(src)} → 公平 {S['fair']:+.2f} 球")
    for t in a["steam"]:
        print("    " + t)
    for line, h, aw, main, eh, ea in a["rows"]:
        mk = lambda x: " ★" if x >= LIVE_EV_THRESHOLD else ""
        print(f"    主 {fmt_line(line):>9}: 主 {h:.2f} (EV {eh*100:+5.1f}%{mk(eh)})  客 {aw:.2f} (EV {ea*100:+5.1f}%{mk(ea)})"
              + ("  ←主線" if main else ""))
    if a["chase"]:
        print("    ! " + a["chase"])
    ml = a["main"]
    fl = a["fair_line"]
    cmp_ = ("一致" if abs(fl - ml[0]) < 1e-9 else
            ("公平盤主隊應讓多啲 → 盤口對主有利 (要睇埋水位)" if fl < ml[0] else "公平盤主隊應讓少啲 → 盤口對客有利 (要睇埋水位)"))
    print(f"    公平讓球: 主 {fmt_line(fl)} (馬會開 {fmt_line(ml[0])}，{cmp_})")
    print(f"    此線公平水: 主 {a['fair_odds'][0]:.2f} / 客 {a['fair_odds'][1]:.2f}  vs 馬會 主 {ml[1]:.2f} / 客 {ml[2]:.2f}")
    print(f"    >>> 亞盤：{a['verdict']}")
    print_lean_line("亞盤", a)


def save_live(con, rows):
    ts = datetime.now().isoformat(timespec="seconds")
    data = []
    for r in rows:
        hil = r["hil"] or {}
        data.append((r["id"], ts, r["kick"], r["front_id"], r["home_ch"], r["away_ch"],
                     r["status"], r["minute"], r["hs"], r["as"],
                     r["line"], r["hdc_h"], r["hdc_a"], *r["had"],
                     hil.get("line"), hil.get("o"), hil.get("u"),
                     r["lh_rem"], r["la_rem"], r["s_ah"], r["s_rem"],
                     r["ev_h"], r["ev_a"], r["trap_score"], r["recommendation"],
                     r["best_side"] if r["recommendation"].startswith("★") else None,
                     ",".join(f"{c}:{sg:+d}" for c, sg in r["codes"]),
                     *[(r.get("_learn") or {}).get(k) for k in ("t_hil", "t_1x2", "t_prior", "s_prior", "pf", "t_fair")]))
    cols = ("match_id, ts, kick, front_id, home, away, status, minute, hs, as_, hdc_line, hdc_h, hdc_a, had_h, had_d,"
            " had_a, hil_line, hil_o, hil_u, lh_rem, la_rem, s_ah, s_rem, ev_h, ev_a, trap_score, rec, rec_side, codes,"
            " t_hil, t_1x2, t_prior, s_prior, pf, t_fair")
    con.executemany(f"INSERT INTO live_snap ({cols}) VALUES (" + ",".join("?" * 35) + ")", data)
    con.commit()


def get_live_matches(data=None, save=True):
    hdc_list, had_map, hil_map = data or fetch_all()
    con = db()
    live_db(con)
    load_live_learning(con)
    weights, _ = learned_weights(con)
    out, waiting = [], 0
    for m in hdc_list:
        if str(m.get("status") or "").upper() not in LIVE_STATUS:
            continue
        hdc = get_main_hdc(m)
        had = get_had_odds(had_map.get(m["id"]) or m)
        if not hdc or not had:
            waiting += 1            # 入波 / 暫停投注中
            continue
        hil = get_main_hil(hil_map.get(m["id"]) or m)
        try:
            r = analyse_live(m, had, hdc, hil, con, LAST_CAL, weights)
        except Exception as e:
            print(f"  走地分析失敗 {m.get('frontEndId')}: {e}")
            continue
        if r:
            try:
                live_market_eval(r, hil_map.get(m["id"]) or m, con)
            except Exception as e:
                print(f"  走地盤口評估失敗 {m.get('frontEndId')}: {e}")
        if r:
            out.append(r)
    if save and out:
        save_live(con, out)
    con.close()
    out.sort(key=lambda r: r["kick"])
    return out, waiting


def print_live(r, sep=True):
    mn = f"約{r['minute']}'" if r["minute"] is not None else "?"
    st = {"FIRSTHALF": "上半場", "HALFTIME": "半場", "SECONDHALF": "下半場"}.get(r["status"], r["status"])
    print(f"[走地 {st} {mn}]  {r['front_id']}  |  {r['league']}")
    print(f"  {r['home_ch']}  {r['hs']} - {r['as']}  {r['away_ch']}" + ("   (馬會有投注延遲)" if r["delay"] else ""))
    h, d, a = r["had"]
    print(f"  走地 1X2: {h} / {d} / {a}" + (f"   大細 {r['hil']['line']:g}  大 {r['hil']['o']} / 細 {r['hil']['u']}"
                                             if r["hil"] else ""))
    print(f"  剩餘時間入球期望: 主 {r['lh_rem']:.2f}  客 {r['la_rem']:.2f}"
          + (f"   (賽前基準 總 {r['prior']['T']:.2f} / 淨勝 {r['prior']['s']:+.2f})" if r["prior"] else ""))
    print(f"  走地亞盤: {r['condition']}  主 {r['hdc_h']} / 客 {r['hdc_a']}")
    ts = r["trap_score"]
    print(f"  走地陷阱指數: {ts:+d} {'█' * (abs(ts) // 10)}")
    for sgn in r["signals"]:
        print(f"    · {sgn}")
    print("  最可能完場比分: " + "  ".join(f"{s_} {p*100:.0f}%" for p, s_ in r["model"].top_scores(4)))
    if r.get("eval"):
        print_live_eval(r)
        e = r["eval"]
        print(f"  >>> 走地總結: 亞盤 {lean_label(e['ah'])}"
              + (f" | 大細 {lean_label(e['ou'])}" if "ou" in e else ""))
    else:
        print(f"  EV: 主 {r['ev_h']*100:+.1f}%   客 {r['ev_a']*100:+.1f}%")
        print(f"  >>> 走地建議: {r['recommendation']}")
    if sep:
        print("-" * 72)


def show_live_analysis():
    header("馬會走地分析 (以全場比數結算)")
    data = fetch_all()
    get_hkjc_matches(save=False, data=data)       # 用今日賽前盤做熱門偏差校準
    rows, waiting = get_live_matches(data=data)
    print(f"\n進行中有賠率 {len(rows)} 場" + (f"，{waiting} 場暫停投注中 (可能啱啱入波)" if waiting else "") + "\n")
    if not rows:
        print("暫時無走地比賽")
    print_live_with_corners(rows, live_corner_rows())


def print_live_with_corners(rows, corner, detail=False):
    """走地入球盤 + 半場 / 全場角球 (10 同 4 共用)"""
    corner = dict(corner)
    for r in rows:
        print_live(r, sep=False)
        c = corner.pop(r["id"], None)
        if c and detail:
            print_corner_detail(c)
        elif c:
            print_corner_brief(c)
        print("-" * 72)
    if corner:                                    # 有角球盤但入球盤暫停嘅場
        print("\n【其他有走地角球盤嘅比賽】(入球盤暫停中)")
        for c in sorted(corner.values(), key=lambda c: c["kick"]):
            print(f"{c['front_id']}  {c['home_ch']} {c['hs']}-{c['as']} {c['away_ch']}  (約{c['minute']}')")
            (print_corner_detail if detail else print_corner_brief)(c)
            print("-" * 72)
    goal_summary(rows)
    corner_summary(LIVE_CORNER_CACHE)


def goal_summary(rows):
    picks = []
    for r in rows:
        e = r.get("eval") or {}
        for k, lab in (("ah", "亞盤"), ("ou", "大細")):
            x = e.get(k)
            if x and x["tag"] in ("STAR", "LEAN"):
                picks.append((0 if x["tag"] == "STAR" else 1, r, lab, x))
            elif x and (x.get("lean") or {}).get("grade") in ("A", "B"):
                picks.append((1.5, r, lab, x))
            elif x and x["tag"] == "TRAP":
                picks.append((2, r, lab, x))
    print(f"\n入球盤摘要：{len(rows)} 場走地，{sum(1 for p in picks if p[0] < 2)} 個有傾向"
          + ("" if picks else " (全部觀望，唔好硬落)"))
    for _, r, lab, x in sorted(picks, key=lambda t: (t[0], -t[3]["best"][2])):
        print(f"  {r['front_id']} {r['home_ch']} {r['hs']}-{r['as']} {r['away_ch']} (約{r['minute']}') | "
              f"{lab} {lean_label(x)}")


def print_corner_detail(c):
    """簡短結論 + 每條角球線 EV"""
    print_corner_brief(c)
    for key, lab in (("ht", "半場"), ("ft", "全場")):
        x = c[key]
        if not x:
            continue
        print(f"    {lab}每條線 (剩約 {x['rem']:.0f} 分鐘，節奏 {x['rate']*10:.2f} 個/10分；先驗: {x['prior_src']})")
        for row in x["rows"]:
            mark = lambda e: " ★" if e >= CORNER_EV_THRESHOLD else ""
            print(f"      {row['line']:>5g}: 大 {row['o']:.2f} (EV {row['ev_o']*100:+5.1f}%{mark(row['ev_o'])})"
                  f"  細 {row['u']:.2f} (EV {row['ev_u']*100:+5.1f}%{mark(row['ev_u'])})"
                  + ("  ←主線" if row["main"] else ""))


# ---- 走地分析 (#10) 入面嘅角球部分 ----
LIVE_CORNER_CACHE = []


def live_corner_rows():
    """攞晒進行中嘅角球盤分析，存入 corner_live (option 16 會結算)"""
    LIVE_CORNER_CACHE.clear()
    try:
        chl, fch = fetch_corner_data()
    except Exception as e:
        print(f"(角球盤下載失敗: {e})")
        return {}
    con = db()
    corner_tables(con)
    load_live_learning(con)
    save_corner_prematch(con, chl, fch)
    out = {}
    for m in chl:
        if str(m.get("status") or "").upper() not in LIVE_STATUS:
            continue
        try:
            r = analyse_corner_live(m, fch.get(m["id"]), con)
        except Exception:
            continue
        if r:
            for k in ("ht", "ft"):
                if r[k]:
                    r[k]["verdict"] = corner_verdict(r[k], r["cur"])
            out[r["id"]] = r
    if out:
        save_corner_live(con, list(out.values()))
    con.close()
    LIVE_CORNER_CACHE.extend(out.values())
    return out


def corner_call(x, cur):
    """一句講晓：揀大定細、邊條線"""
    line, side, e, odds = x["best"]
    v = x["verdict"]
    proj = cur + x["mu"]
    name = "大" if side == "O" else "細"
    if v.startswith("★"):
        lvl = "★ 值博"
    elif v.startswith("傾向"):
        lvl = "傾向 (強)" if "(強)" in v[:6] else "傾向 (細注)"
    else:
        lvl = "觀望"
    main = next((rw for rw in x["rows"] if rw["main"]), x["rows"][0])
    lean_main = "大" if proj > main["line"] else "細"
    s = (f"預計完{{}} {proj:.1f} 個 (盤口 {cur + x['mkt']:.1f} / 節奏 {cur + x['pace']:.1f})；"
         f"主線 {main['line']:g} 大 {main['o']:.2f} 細 {main['u']:.2f}\n")
    if lvl == "觀望":
        me = main["ev_o"] if lean_main == "大" else main["ev_u"]
        s += (f"      → 觀望：模型睇{lean_main} {main['line']:g}，但 EV 只有 {me*100:+.1f}% "
              f"({'抽水食晒' if me < 0 else '未夠門檻'})，唔建議落")
    else:
        s += f"      → {lvl}：買 {name} {line:g} @ {odds}  (EV {e*100:+.1f}%)"
    return s


def print_corner_brief(c):
    print(f"  角球 {c['ch']} - {c['ca']} (共 {c['cur']})"
          + ("" if (c["pre_ft"] or c["pre_ht"]) else "   [冇賽前角球盤紀錄，可信度較低]"))
    if c["ht"]:
        print("    半場角球: " + corner_call(c["ht"], c["cur"]).format("半"))
    elif c["status"] == "FIRSTHALF":
        print("    半場角球: 暫停 / 未開")
    if c["ft"]:
        print("    全場角球: " + corner_call(c["ft"], c["cur"]).format("場"))
    else:
        print("    全場角球: 暫停 / 未開")


def corner_summary(rows):
    picks = [(c, k) for c in rows for k in ("ht", "ft")
             if c[k] and not c[k]["verdict"].startswith("觀望") and c[k]["best"]]
    print(f"\n角球摘要：{len(rows)} 場有走地角球盤，{len(picks)} 個有傾向"
          + ("" if picks else " (全部觀望，唔好硬落)"))
    order = {"★": 0}
    for c, k in sorted(picks, key=lambda t: (order.get(t[0][t[1]]["verdict"][0], 1), -t[0][t[1]]["best"][2])):
        line, side, e, odds = c[k]["best"]
        tag = "★" if c[k]["verdict"].startswith("★") else "傾向"
        print(f"  {tag} {c['front_id']} {c['home_ch']} vs {c['away_ch']} | {'半場' if k == 'ht' else '全場'}"
              f" {'大' if side == 'O' else '細'} {line:g} @ {odds}  EV {e*100:+.1f}%  (現時 {c['cur']} 個角球)")
    print("  持續監察 + 每條線 EV 用 4；角球成績用 15。")


# ============================================================
# 走地角球分析 (#15)：半場開出角球大細 (FCH) + 開出角球大細 (CHL)
# ============================================================
# 馬會規則：即場角球大細以「法定時間全場 (或上半場) 總角球」結算，
#   包括落注前已開出嘅角球 → 最終角球 = 現時角球 + 剩餘時間角球。
# 剩餘角球用負二項分佈 (角球比 Poisson 更分散)，期望值由兩個來源混合：
#   1) 盤口隱含：用馬會所有角球線 (主線 + 副線) 去水後反推
#   2) 節奏模型：賽前預期角球 (先驗) + 今場實際角球節奏 (貝葉斯更新) + 比分形勢
#   兩者有分歧先會出現價值。
# 貝葉斯 Gamma-Poisson：每場真實角球率 ~ Gamma(形狀 α)，α = 1/CV²。
# CV ≈ 25% (賽前盤估角球大約 ±2.5 個誤差) → α ≈ 16，
# 即係賽前預期嘅份量 ≈ 150 分鐘實際比賽，頭 20 分鐘節奏只會輕微影響預測。
# 剩餘角球 = 負二項 (形狀 α + 已開角球)，自動包括角球率嘅不確定性。
CORNER_PRIOR_SHAPE = 16.0
CORNER_MODEL_W = 0.5        # 節奏模型權重 (其餘用盤口隱含)
CORNER_EV_THRESHOLD = 0.05  # 走地角球 EV 門檻 (抽水約 8%，門檻要高)
FT_MINUTES = 94.0           # 全場連補時約 94 分鐘
HT_MINUTES = 47.0           # 上半場連補時約 47 分鐘
DEFAULT_CORNERS = 10.0      # 完全冇資料時嘅全場預期角球


def corner_db(con):
    con.execute("""CREATE TABLE IF NOT EXISTS corner_pre(
        match_id TEXT, ts TEXT, kick TEXT, ft_line REAL, ft_exp REAL, ht_line REAL, ht_exp REAL)""")
    con.execute("""CREATE TABLE IF NOT EXISTS corner_live(
        match_id TEXT, ts TEXT, front_id TEXT, home TEXT, away TEXT, status TEXT, minute INTEGER,
        hs INTEGER, as_ INTEGER, ch INTEGER, ca INTEGER,
        ft_mkt REAL, ft_pace REAL, ft_pick TEXT, ft_ev REAL,
        ht_mkt REAL, ht_pace REAL, ht_pick TEXT, ht_ev REAL)""")


@lru_cache(maxsize=20000)
def nb_pmf(mu, r=CORNER_PRIOR_SHAPE, kmax=40):
    mu = max(1e-6, mu)
    p = r / (r + mu)
    out, lg = [], math.lgamma(r)
    for k in range(kmax + 1):
        out.append(math.exp(math.lgamma(k + r) - lg - math.lgamma(k + 1) + r * math.log(p) + k * math.log(1 - p)))
    s = sum(out)
    return tuple(x / s for x in out)


def corner_ou(cur, mu, line, r=CORNER_PRIOR_SHAPE):
    """回傳 (大贏, 走, 大輸)，四分一盤拆半計"""
    parts = split_line(line)
    pmf = nb_pmf(round(mu, 3), round(r, 1))
    W = P = L = 0.0
    for ln in parts:
        for k, pk in enumerate(pmf):
            t = cur + k
            if t > ln + 1e-9:
                W += pk
            elif abs(t - ln) < 1e-9:
                P += pk
            else:
                L += pk
    n = len(parts)
    return W / n, P / n, L / n


def corner_lines(m, odds_type):
    """所有可投注嘅角球線：[(line, 大賠率, 細賠率, 主線?)]"""
    out = []
    for pool in m.get("foPools") or []:
        if pool.get("oddsType") != odds_type or pool.get("status") != "SELLINGSTARTED":
            continue
        for ln in pool.get("lines") or []:
            if ln.get("status") != "AVAILABLE":
                continue
            line = parse_hdc_line(ln.get("condition"))
            o = u = None
            for c in ln.get("combinations") or []:
                if c.get("status") != "AVAILABLE":
                    continue
                v = to_float(c.get("currentOdds"))
                if c.get("str") == "H":
                    o = v
                elif c.get("str") == "L":
                    u = v
            if line is not None and o and u and o > 1 and u > 1:
                out.append((line, o, u, bool(ln.get("main"))))
    out.sort()
    return out


def implied_remaining(cur, lines, r=CORNER_PRIOR_SHAPE):
    """用所有線去水後嘅大波機會，反推剩餘角球期望 (最小平方)"""
    if not lines:
        return None
    tg = []
    for line, o, u, main in lines:
        q, _ = devig_power([o, u])
        tg.append((line, q, 2.0 if main else 1.0))

    def err(mu):
        e = 0.0
        for line, q, wt in tg:
            w, _, l = corner_ou(cur, mu, line, r)
            e += wt * (win_share(w, l) - q) ** 2
        return e
    lo, hi = 0.0, 25.0
    for _ in range(50):                      # 三分搜尋 (誤差對 μ 係單峰)
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if err(a) < err(b):
            hi = b
        else:
            lo = a
    return (lo + hi) / 2


def corner_prematch(con, match_id):
    row = con.execute("SELECT ft_exp, ht_exp FROM corner_pre WHERE match_id=? ORDER BY ts DESC LIMIT 1",
                      (match_id,)).fetchone()
    return row if row else (None, None)


def save_corner_prematch(con, chl_list, fch_map):
    """將未開賽比賽嘅賽前角球盤存起，用嚟做走地先驗"""
    ts = datetime.now().isoformat(timespec="seconds")
    rows = []
    for m in chl_list:
        if str(m.get("status") or "").upper() != "PREEVENT":
            continue
        ft = corner_lines(m, "CHL")
        fm = fch_map.get(m["id"])
        ht = corner_lines(fm, "FCH") if fm else []
        ft_exp = implied_remaining(0, ft)
        ht_exp = implied_remaining(0, ht)
        if ft_exp is None and ht_exp is None:
            continue
        main_ft = next((l for l, _, _, mn in ft if mn), None)
        main_ht = next((l for l, _, _, mn in ht if mn), None)
        rows.append((str(m["id"]), ts, m.get("kickOffTime"), main_ft, ft_exp, main_ht, ht_exp))
    if rows:
        con.executemany("INSERT INTO corner_pre VALUES (?,?,?,?,?,?,?)", rows)
        con.commit()
    return len(rows)


def fetch_corner_data():
    fb = HKJCFootball()
    chl = safe_fetch(fb, "CHL")
    fch = {m["id"]: m for m in safe_fetch(fb, "FCH")}
    return chl, fch


def record_corner_prematch(data=None):
    """俾 1 / 4 / 10 叫：靜靜雞存賽前角球盤 (失敗唔影響其他功能)"""
    try:
        chl, fch = data or fetch_corner_data()
        con = db()
        corner_db(con)
        n = save_corner_prematch(con, chl, fch)
        con.close()
        return n
    except Exception:
        return 0


def corner_state_factor(hs, as_, minute):
    """比分形勢：落後一方會壓上 → 角球多啲；大比數領先 → 節奏放慢"""
    d = abs(hs - as_)
    if minute is None:
        return 1.0
    if d == 1 and minute >= 55:
        return 1.08
    if d >= 2:
        return 0.93
    return 1.0


def evaluate_corner_market(cur, mu, lines, r=CORNER_PRIOR_SHAPE):
    """每條線兩邊 EV，回傳 (列表, 最佳)"""
    rows, best = [], None
    for line, o, u, main in lines:
        w, p, l = corner_ou(cur, mu, line, r)
        eo, eu = ev(w, l, o), ev(l, w, u)
        q = win_share(w, l)
        rows.append({"line": line, "o": o, "u": u, "main": main, "w": w, "p": p, "l": l,
                     "ev_o": eo, "ev_u": eu, "fair_o": 1 / max(1e-6, q), "fair_u": 1 / max(1e-6, 1 - q)})
        for side, e in (("O", eo), ("U", eu)):
            if best is None or e > best[2]:
                best = (line, side, e, o if side == "O" else u)
    return rows, best


def analyse_corner_live(m, fm, con):
    status = str(m.get("status") or "").upper()
    if status not in LIVE_STATUS:
        return None
    rr = m.get("runningResult") or {}
    try:
        ch, ca = int(rr.get("homeCorner") or 0), int(rr.get("awayCorner") or 0)
    except (TypeError, ValueError):
        return None
    cur = ch + ca
    sc = running_score(m) or (0, 0)
    minute = estimate_minute(m)
    mn = minute or (45 if status == "HALFTIME" else 1)
    pre_ft, pre_ht = corner_prematch(con, str(m["id"]))
    r = {"id": str(m["id"]), "front_id": m.get("frontEndId", ""), "kick": m.get("kickOffTime") or "",
         "league": (m.get("tournament") or {}).get("name_ch", ""), "status": status, "minute": minute,
         "home_ch": m["homeTeam"].get("name_ch"), "away_ch": m["awayTeam"].get("name_ch"),
         "hs": sc[0], "as": sc[1], "ch": ch, "ca": ca, "cur": cur, "pre_ft": pre_ft, "pre_ht": pre_ht,
         "ft": None, "ht": None}
    gf = corner_state_factor(sc[0], sc[1], minute)

    # ---- 全場 ----
    ft_lines = corner_lines(m, "CHL")
    if ft_lines:
        shape = CORNER_PRIOR_SHAPE + cur
        mkt = implied_remaining(cur, ft_lines, shape)
        played = 47 + max(0, mn - 45) if status == "SECONDHALF" else min(mn, 47)
        rem = max(0.0, FT_MINUTES - played)
        # 冇賽前盤：由現時盤反推「賽前率」(假設盤口已用同一條式更新)，即係唔會重複計節奏
        if pre_ft:
            rate0 = pre_ft / FT_MINUTES
        else:
            rate_now = mkt / max(1.0, rem)
            K_guess = CORNER_PRIOR_SHAPE / max(1e-3, rate_now)
            rate0 = max(1e-3, (rate_now * (K_guess + played) - cur) / K_guess)
        K = CORNER_PRIOR_SHAPE / rate0
        rate = (rate0 * K + cur) / (K + played)
        pace = rate * rem * gf
        cw = corner_w("ft")
        mu = cw * pace + (1 - cw) * mkt
        rows, best = evaluate_corner_market(cur, mu, ft_lines, shape)
        r["ft"] = {"mkt": mkt, "pace": pace, "mu": mu, "rem": rem, "rate": rate, "rate0": rate0,
                   "rows": rows, "best": best, "has_prior": bool(pre_ft),
                   "prior_src": "賽前盤" if pre_ft else "由現時盤反推 (無賽前紀錄，可信度低)"}

    # ---- 半場 (只限上半場進行中) ----
    ht_lines = corner_lines(fm, "FCH") if (fm and status == "FIRSTHALF") else []
    if ht_lines:
        shape = CORNER_PRIOR_SHAPE + cur
        mkt = implied_remaining(cur, ht_lines, shape)
        played = min(mn, 46)
        rem = max(0.0, HT_MINUTES - played)
        prior_ht = pre_ht if pre_ht else (pre_ft * 0.46 if pre_ft else None)
        if prior_ht:
            rate0 = prior_ht / HT_MINUTES
        else:
            rate_now = mkt / max(1.0, rem)
            K_guess = CORNER_PRIOR_SHAPE / max(1e-3, rate_now)
            rate0 = max(1e-3, (rate_now * (K_guess + played) - cur) / K_guess)
        K = CORNER_PRIOR_SHAPE / rate0
        rate = (rate0 * K + cur) / (K + played)
        pace = rate * rem
        cw = corner_w("ht")
        mu = cw * pace + (1 - cw) * mkt
        rows, best = evaluate_corner_market(cur, mu, ht_lines, shape)
        r["ht"] = {"mkt": mkt, "pace": pace, "mu": mu, "rem": rem, "rate": rate, "rate0": rate0,
                   "rows": rows, "best": best, "has_prior": bool(prior_ht),
                   "prior_src": "賽前半場盤" if pre_ht else ("賽前全場盤 ×46%" if pre_ft else
                                                          "由現時盤反推 (無賽前紀錄，可信度低)")}
    if not r["ft"] and not r["ht"]:
        return None
    return r


def corner_verdict(x, cur):
    if not x or not x["best"]:
        return "無盤"
    line, side, e, odds = x["best"]
    name = "大" if side == "O" else "細"
    gap = x["pace"] - x["mkt"]
    agree = (gap > 0) == (side == "O")
    why = f"節奏預計剩 {x['pace']:.1f} 個 vs 盤口 {x['mkt']:.1f} 個"
    if e >= CORNER_EV_THRESHOLD and agree and abs(gap) >= 0.6 and not x.get("has_prior"):
        return f"傾向 (強)：{name} {line:g} @ {odds}  (EV {e*100:+.1f}%，但冇賽前紀錄唔畀 ★；{why})"
    if e >= CORNER_EV_THRESHOLD and agree and abs(gap) >= 0.6:
        return f"★ 價值：{name} {line:g} @ {odds}  (EV {e*100:+.1f}%；{why})"
    if e >= 0 and agree:
        return f"傾向：{name} {line:g} @ {odds}  (EV {e*100:+.1f}%，未達門檻；{why})"
    if abs(gap) < 0.4:
        return f"觀望：盤口已跟足節奏 ({why})，最抵 {name} {line:g} EV {e*100:+.1f}%"
    return f"觀望：最抵 {name} {line:g} EV {e*100:+.1f}% ({why})"


def print_corner_live(r):
    st = {"FIRSTHALF": "上半場", "HALFTIME": "半場", "SECONDHALF": "下半場"}.get(r["status"], r["status"])
    mn = f"約{r['minute']}'" if r["minute"] is not None else "?"
    print(f"[走地角球 {st} {mn}]  {r['front_id']}  |  {r['league']}")
    print(f"  {r['home_ch']}  {r['hs']} - {r['as']}  {r['away_ch']}     角球 {r['ch']} - {r['ca']} (共 {r['cur']})")
    pre = []
    if r["pre_ft"]:
        pre.append(f"全場 {r['pre_ft']:.1f}")
    if r["pre_ht"]:
        pre.append(f"半場 {r['pre_ht']:.1f}")
    print(f"  賽前預期角球: {' / '.join(pre) if pre else '冇紀錄 (開賽前用 1 或 4 存低賽前盤會更準)'}")
    for key, lab in (("ht", "半場角球大細 (上半場總角球)"), ("ft", "全場角球大細 (全場總角球)")):
        x = r[key]
        if not x:
            continue
        print(f"  【{lab}】剩約 {x['rem']:.0f} 分鐘")
        print(f"    節奏: 賽前 {x['rate0']*10:.2f} 個/10分 → 更新後 {x['rate']*10:.2f} 個/10分 (先驗: {x['prior_src']})")
        print(f"    剩餘角球預期: 盤口隱含 {x['mkt']:.2f} | 節奏模型 {x['pace']:.2f} | 綜合 {x['mu']:.2f}"
              f"  → 預計完{'半' if key == 'ht' else '場'} {r['cur'] + x['mu']:.1f} 個")
        for row in x["rows"]:
            tag = " ←主線" if row["main"] else ""
            mark = lambda e: " ★" if e >= CORNER_EV_THRESHOLD else ""
            print(f"    {row['line']:>5g}:  大 {row['o']:.2f} (公平 {row['fair_o']:.2f}, EV {row['ev_o']*100:+5.1f}%{mark(row['ev_o'])})"
                  f"   細 {row['u']:.2f} (公平 {row['fair_u']:.2f}, EV {row['ev_u']*100:+5.1f}%{mark(row['ev_u'])}){tag}")
        x["verdict"] = corner_verdict(x, r["cur"])
        print(f"    >>> {x['verdict']}")
    print("-" * 72)


def save_corner_live(con, rows):
    corner_tables(con)
    ts = datetime.now().isoformat(timespec="seconds")
    out = []
    for r in rows:
        f, h = r["ft"] or {}, r["ht"] or {}
        fb, hb = f.get("best"), h.get("best")
        ftag = verdict_tag(f.get("verdict") or corner_verdict(f, r["cur"])) if fb else None
        htag = verdict_tag(h.get("verdict") or corner_verdict(h, r["cur"])) if hb else None
        out.append((r["id"], ts, r["front_id"], r["home_ch"], r["away_ch"], r["status"], r["minute"],
                    r["hs"], r["as"], r["ch"], r["ca"],
                    f.get("mkt"), f.get("pace"), f"{fb[1]}{fb[0]:g}" if fb else None, fb[2] if fb else None,
                    h.get("mkt"), h.get("pace"), f"{hb[1]}{hb[0]:g}" if hb else None, hb[2] if hb else None,
                    r["kick"],
                    fb[0] if fb else None, fb[1] if fb else None, fb[3] if fb else None, ftag, f.get("mu"),
                    hb[0] if hb else None, hb[1] if hb else None, hb[3] if hb else None, htag, h.get("mu")))
    cols = ("match_id, ts, front_id, home, away, status, minute, hs, as_, ch, ca, ft_mkt, ft_pace, ft_pick, ft_ev,"
            " ht_mkt, ht_pace, ht_pick, ht_ev, kick, ft_line, ft_side, ft_odds, ft_tag, ft_mu,"
            " ht_line, ht_side, ht_odds, ht_tag, ht_mu")
    con.executemany(f"INSERT INTO corner_live ({cols}) VALUES ({','.join('?' * 30)})", out)
    con.commit()


def corner_once():
    chl, fch = fetch_corner_data()
    con = db()
    corner_tables(con)
    save_corner_prematch(con, chl, fch)
    rows, closed = [], 0
    for m in chl:
        if str(m.get("status") or "").upper() not in LIVE_STATUS:
            continue
        try:
            r = analyse_corner_live(m, fch.get(m["id"]), con)
        except Exception as e:
            print(f"  角球分析失敗 {m.get('frontEndId')}: {e}")
            continue
        if r:
            rows.append(r)
        else:
            closed += 1
    header("走地角球分析 · 半場 + 全場角球大細")
    print(f"\n進行中有角球盤 {len(rows)} 場" + (f"，{closed} 場角球盤暫停" if closed else ""))
    print("(馬會以全場 / 上半場總角球結算，已開出嘅角球都計；分鐘數係估算，可能差 2–3 分鐘)\n")
    if not rows:
        print("暫時無走地角球盤")
    for r in sorted(rows, key=lambda r: r["kick"]):
        print_corner_live(r)
    if rows:
        save_corner_live(con, rows)
        picks = [(r, k) for r in rows for k in ("ht", "ft")
                 if r[k] and r[k].get("verdict", "").startswith("★")]
        print(f"摘要：{len(picks)} 個角球價值選擇" + ("" if picks else " (冇就唔好硬落)"))
        for r, k in picks:
            print(f"  ★ {r['front_id']} {r['home_ch']} vs {r['away_ch']} | {'半場' if k == 'ht' else '全場'} "
                  f"{r[k]['verdict'][5:].split('(')[0].strip()}")
    con.close()


def show_corner_live():
    t = input("每隔幾多分鐘刷新? (Enter = 只睇一次，建議 1–2): ").strip()
    try:
        mins = float(t) if t else 0
    except ValueError:
        mins = 0
    if mins <= 0:
        corner_once()
        return
    mins = max(1.0, mins)
    print("持續刷新中 (Ctrl+C 停止)…")
    try:
        while True:
            corner_once()
            time.sleep(mins * 60)
    except KeyboardInterrupt:
        print("\n已停止")


# ============================================================
# 自動學習：走地入球盤混合權重 + 角球節奏權重
# ============================================================
# 每個快照記低各來源嘅預測，完場後用實際結果評分 (對數似然)，
# 搵出最準嘅權重，再用貝葉斯收縮拉向預設值：
#   權重 = (n × 數據最佳 + N0 × 預設) / (n + N0)，n = 已完場「場數」(唔係快照數)
# 每場比賽無論影咗幾多個快照都只當 1 場計，避免同一場重複計。
LIVE_LEARN_N0 = 60           # 收縮強度 (等於預設值有 60 場嘅份量)
MIN_LIVE_LEARN_N = 30        # 至少 30 場已完場走地快照先啟用
CORNER_LEARN_N0 = 40
MIN_CORNER_LEARN_N = 20
LIVE_W_DEFAULT = {"OU": (0.55, 0.25, 0.20), "AH": (0.50, 0.30, 0.20)}
LEARN = {"key": None, "OU": None, "AH": None, "ft": None, "ht": None, "info": {}}


def live_learn_on():
    try:
        con = db()
        on = get_settings(con).get("use_learn_live", 1)
        con.close()
        return bool(on)
    except Exception:
        return True


def live_w(kind):
    x = LEARN.get(kind)
    return x["w"] if (x and x["active"] and live_learn_on()) else LIVE_W_DEFAULT[kind]


def corner_w(key):
    x = LEARN.get(key)
    return x["w"] if (x and x["active"] and live_learn_on()) else CORNER_MODEL_W


def _pois_ll(k, lam):
    lam = max(1e-4, lam)
    return k * math.log(lam) - lam - math.lgamma(k + 1)


def _nb_ll(k, mu, r):
    mu = max(1e-4, mu)
    p = r / (r + mu)
    return math.lgamma(k + r) - math.lgamma(r) - math.lgamma(k + 1) + r * math.log(p) + k * math.log(1 - p)


def simplex(step=0.05, fixed=None):
    """三個權重加埋 = 1 嘅格點；fixed = {位置: 固定值} (冇數據嘅來源唔學，保持預設)"""
    n = int(round(1 / step))
    for i in range(n + 1):
        for j in range(n + 1 - i):
            w = (i / n, j / n, (n - i - j) / n)
            if fixed and any(abs(w[k] - v) > step / 2 + 1e-9 for k, v in fixed.items()):
                continue
            yield w


def frozen_sources(data, idx, default, min_frac=0.3):
    """某來源喺少過 30% 場次有數據 → 唔學，固定喺預設值"""
    tot = sum(d[0] for d in data)
    fixed = {}
    for k in range(3):
        have = sum(d[0] for d in data if d[idx][k] is not None)
        if tot <= 0 or have / tot < min_frac:
            fixed[k] = round(default[k] / 0.05) * 0.05
    if len(fixed) >= 2:          # 得一個來源有數據 → 冇嘢可學
        return None
    return fixed


def blend(vals, w):
    tw = sum(wi for v, wi in zip(vals, w) if v is not None)
    if tw <= 1e-9:
        return vals[0]
    return sum(v * wi for v, wi in zip(vals, w) if v is not None) / tw


def shrink(w_hat, w_def, n, n0):
    w = [(n * a + n0 * b) / (n + n0) for a, b in zip(w_hat, w_def)]
    s = sum(w)
    return tuple(x / s for x in w)


def live_learn_rows(con):
    live_db(con)
    q = ("SELECT l.match_id, l.hs, l.as_, l.t_hil, l.t_1x2, l.t_prior, l.s_ah, l.s_rem, l.s_prior, l.pf, l.t_fair, "
         "r.hg, r.ag FROM live_snap l JOIN results r ON r.match_id = l.match_id "
         "WHERE l.t_hil IS NOT NULL AND r.hg >= l.hs AND r.ag >= l.as_")
    rows = con.execute(q).fetchall()
    cnt = {}
    for x in rows:
        cnt[x[0]] = cnt.get(x[0], 0) + 1
    return rows, cnt


def fit_live_blend(con):
    rows, cnt = live_learn_rows(con)
    n = len(cnt)
    out = {}
    if not rows:
        return {"OU": None, "AH": None}, n
    data = []
    for mid, hs, as_, th, t1, tp, sa, s1, sp, pf, tf, hg, ag in rows:
        data.append((1 / cnt[mid], (th, t1, tp), (sa, s1, sp), pf or 1.0, tf or th, hg - hs, ag - as_))
    # ---- 大細：剩餘總入球 ~ Poisson(T) ----
    def ll_ou(w):
        return sum(wt * _pois_ll(dh + da, blend(T, w) * pf) for wt, T, S, pf, tf, dh, da in data)
    fx = frozen_sources(data, 1, LIVE_W_DEFAULT["OU"])
    best = max(simplex(fixed=fx), key=ll_ou) if fx is not None else LIVE_W_DEFAULT["OU"]
    base = ll_ou((1, 0, 0))
    dflt = ll_ou(LIVE_W_DEFAULT["OU"])
    w = shrink(best, LIVE_W_DEFAULT["OU"], n, LIVE_LEARN_N0)
    out["OU"] = {"w": w, "w_hat": best, "n": n, "active": n >= MIN_LIVE_LEARN_N,
                 "gain_vs_mkt": (ll_ou(w) - base) / max(1, n), "gain_vs_def": (ll_ou(w) - dflt) / max(1, n)}

    # ---- 亞盤：主 / 客剩餘入球各自 Poisson，總數固定用公平總入球 ----
    def ll_ah(w):
        tot = 0.0
        for wt, T, S, pf, tf, dh, da in data:
            s = clamp(blend(S, w), -(tf - 0.01), tf - 0.01)
            tot += wt * (_pois_ll(dh, (tf + s) / 2) + _pois_ll(da, (tf - s) / 2))
        return tot
    fx = frozen_sources(data, 2, LIVE_W_DEFAULT["AH"])
    best = max(simplex(fixed=fx), key=ll_ah) if fx is not None else LIVE_W_DEFAULT["AH"]
    base = ll_ah((1, 0, 0))
    dflt = ll_ah(LIVE_W_DEFAULT["AH"])
    w = shrink(best, LIVE_W_DEFAULT["AH"], n, LIVE_LEARN_N0)
    out["AH"] = {"w": w, "w_hat": best, "n": n, "active": n >= MIN_LIVE_LEARN_N,
                 "gain_vs_mkt": (ll_ah(w) - base) / max(1, n), "gain_vs_def": (ll_ah(w) - dflt) / max(1, n)}
    return out, n


def fit_corner_weight(con):
    corner_tables(con)
    rows = con.execute("""SELECT l.match_id, l.ch, l.ca, l.ft_mkt, l.ft_pace, l.ht_mkt, l.ht_pace,
                                 c.ht_h, c.ht_a, c.ft_h, c.ft_a
                          FROM corner_live l JOIN corner_results c ON c.match_id = l.match_id""").fetchall()
    out = {}
    for key in ("ft", "ht"):
        data, cnt = [], {}
        for mid, ch, ca, fm, fp, hm, hp, hh, ha, fh, fa in rows:
            cur = (ch or 0) + (ca or 0)
            mkt, pace = (fm, fp) if key == "ft" else (hm, hp)
            act = (fh + fa) if key == "ft" else (None if hh is None else hh + (ha or 0))
            if mkt is None or pace is None or act is None or act < cur:
                continue
            data.append((mid, act - cur, mkt, pace, CORNER_PRIOR_SHAPE + cur))
            cnt[mid] = cnt.get(mid, 0) + 1
        n = len(cnt)
        if not data:
            out[key] = None
            continue

        def ll(w):
            return sum(_nb_ll(k, w * p + (1 - w) * m, r) / cnt[mid] for mid, k, m, p, r in data)
        grid = [i / 20 for i in range(21)]
        w_hat = max(grid, key=ll)
        w = (n * w_hat + CORNER_LEARN_N0 * CORNER_MODEL_W) / (n + CORNER_LEARN_N0)
        out[key] = {"w": w, "w_hat": w_hat, "n": n, "active": n >= MIN_CORNER_LEARN_N,
                    "gain_vs_mkt": (ll(w) - ll(0.0)) / max(1, n), "gain_vs_def": (ll(w) - ll(CORNER_MODEL_W)) / max(1, n)}
    return out


def load_live_learning(con=None, force=False):
    """有新賽果先重新學 (用已結算快照數做 key，避免每次監察都重算)"""
    own = con is None
    con = con or db()
    try:
        live_db(con)
        corner_tables(con)
        k1 = con.execute("SELECT COUNT(*) FROM live_snap l JOIN results r ON r.match_id = l.match_id "
                         "WHERE l.t_hil IS NOT NULL").fetchone()[0]
        k2 = con.execute("SELECT COUNT(*) FROM corner_live l JOIN corner_results c ON c.match_id = l.match_id"
                         ).fetchone()[0]
        key = (k1, k2)
        if force or key != LEARN["key"]:
            lb, n = fit_live_blend(con)
            cw = fit_corner_weight(con)
            LEARN.update({"key": key, "OU": lb.get("OU"), "AH": lb.get("AH"),
                          "ft": cw.get("ft"), "ht": cw.get("ht")})
    except Exception as e:
        print(f"(權重學習失敗，用預設值: {e})")
    finally:
        if own:
            con.close()
    return LEARN


def print_live_learning():
    load_live_learning(force=True)
    on = live_learn_on()
    print("\n【走地 / 角球權重自動學習】" + ("" if on else " (已喺 13 關閉，而家用預設值)"))
    names = {"OU": ("走地大細 (剩餘總入球)", ("大細盤", "1X2", "賽前基準")),
             "AH": ("走地亞盤 (剩餘淨勝球)", ("亞盤", "1X2", "賽前基準"))}
    for k, (lab, src) in names.items():
        x = LEARN.get(k)
        d = LIVE_W_DEFAULT[k]
        if not x:
            print(f"  {lab}: 未有已完場嘅走地快照 (用 4 / 10 睇走地，完場後用 8 下載賽果)")
            continue
        fmt = lambda w: " / ".join(f"{s} {v:.2f}" for s, v in zip(src, w))
        print(f"  {lab}: {x['n']} 場")
        print(f"    預設: {fmt(d)}")
        print(f"    數據最佳: {fmt(x['w_hat'])}")
        print(f"    收縮後 (實際使用): {fmt(x['w'])}  "
              + ("[已啟用]" if x["active"] and on else f"[未啟用，需 {MIN_LIVE_LEARN_N} 場]"))
        print(f"    每場對數似然: 比淨用盤口 {x['gain_vs_mkt']:+.4f}，比預設 {x['gain_vs_def']:+.4f} (正數 = 更準)")
    for k, lab in (("ht", "半場角球"), ("ft", "全場角球")):
        x = LEARN.get(k)
        if not x:
            print(f"  {lab}節奏權重: 未有已結算角球快照")
            continue
        print(f"  {lab}節奏權重: {x['n']} 場  預設 {CORNER_MODEL_W:.2f} → 數據最佳 {x['w_hat']:.2f} → 使用 {x['w']:.2f}  "
              + ("[已啟用]" if x["active"] and on else f"[未啟用，需 {MIN_CORNER_LEARN_N} 場]")
              + f"  (比淨用盤口 {x['gain_vs_mkt']:+.4f})")
    print("  註：樣本少時權重會貼近預設值，場數越多先越似數據最佳值。")


# ============================================================
# 入波 / 比數變動追蹤 (#16)
# ============================================================
# 每次讀馬會走地比數 (runningResult)，同上一次記低嘅比數比較：
#   比數增加 → 入波；比數減少 → 入球被取消 / 改判 (多數係 VAR)
#   投注暫停 → 可能入波、VAR 檢查、紅牌、危險進攻；恢復後比數無變 → 多數係 VAR 取消 / 誤判
# 狀態同事件都存入資料庫，關咗再開都會接住上次比數比較。
GOAL_POLL_MIN_SEC = 20
LAST_GOAL = {}   # 今次運行期間每場最近一次入波 / 改判 (記憶體，唔存檔)
STATUS_NAME = {"FIRSTHALF": "上半場", "HALFTIME": "半場", "SECONDHALF": "下半場"}


def goal_db(con):
    con.execute("""CREATE TABLE IF NOT EXISTS score_state(
        match_id TEXT PRIMARY KEY, front_id TEXT, home TEXT, away TEXT, hs INTEGER, as_ INTEGER,
        status TEXT, suspended INTEGER, susp_ts TEXT, ts TEXT, susp_h INTEGER, susp_a INTEGER)""")
    con.execute("DROP TABLE IF EXISTS score_events")          # 唔再保留紀錄
    old = (datetime.now() - timedelta(hours=6)).isoformat(timespec="seconds")
    con.execute("DELETE FROM score_state WHERE ts < ?", (old,))  # 只留最近比數作比較


def fetch_live_scores():
    """用 1X2 頁 (最細) 攞走地比賽；失敗就用亞盤頁"""
    fb = HKJCFootball()
    out = {}
    for t in ("HAD", "HDC"):
        for m in safe_fetch(fb, t):
            out.setdefault(str(m.get("id")), m)
        if out:
            break
    return out


def pool_suspended(m):
    pools = [p for p in (m.get("foPools") or []) if p.get("oddsType") in ("HAD", "HDC", "HIL")]
    if not pools:
        return None
    return not any(pool_is_open(p) for p in pools)


def event_text(e):
    kind, fid, home, away = e["kind"], e["front_id"], e["home"], e["away"]
    mn = f"約{e['minute']}'" if e.get("minute") is not None else ""
    sc_new = f"{e['new_h']}-{e['new_a']}" if e.get("new_h") is not None else ""
    sc_old = f"{e['old_h']}-{e['old_a']}" if e.get("old_h") is not None else ""
    if kind == "GOAL":
        return f"⚽ 入波！ {fid} {home} {sc_new} {away}  ({e['note']}，{mn})"
    if kind == "CANCEL":
        return f"✗ 比數改返！ {fid} {home} {sc_old} → {sc_new} {away}  ({e['note']}，{mn})"
    if kind == "SUSP":
        return f"⏸ 暫停投注 {fid} {home} {sc_old} {away}  (可能入波 / VAR / 紅牌 / 危險進攻，{mn})"
    if kind == "RESUME":
        return f"▶ 恢復投注 {fid} {home} {sc_new} {away}  ({e['note']}，{mn})"
    if kind == "STATUS":
        return f"• {fid} {home} {sc_new} {away}  {e['note']}"
    return f"{kind} {fid} {e['note']}"


def scan_goals(con, matches, now=None):
    """比較今次同上次，回傳新事件 (只即時顯示，唔保存紀錄)"""
    goal_db(con)
    now = now or datetime.now().isoformat(timespec="seconds")
    state = {x[0]: {"hs": x[1], "as": x[2], "status": x[3], "susp": x[4], "susp_ts": x[5], "susp_sc": (x[6], x[7])}
             for x in con.execute("SELECT match_id, hs, as_, status, suspended, susp_ts, susp_h, susp_a "
                                  "FROM score_state")}
    events, seen = [], set()

    def add(m, kind, old, new, note, minute):
        e = {"ts": now, "match_id": str(m.get("id")), "front_id": m.get("frontEndId", ""),
             "home": m["homeTeam"].get("name_ch"), "away": m["awayTeam"].get("name_ch"), "minute": minute,
             "kind": kind, "old_h": old[0] if old else None, "old_a": old[1] if old else None,
             "new_h": new[0] if new else None, "new_a": new[1] if new else None, "note": note}
        if kind in ("GOAL", "CANCEL"):
            LAST_GOAL[e["match_id"]] = (now, kind)
        events.append(e)

    for mid, m in matches.items():
        status = str(m.get("status") or "").upper()
        if status not in LIVE_STATUS:
            continue
        sc = running_score(m)
        if sc is None:
            continue
        seen.add(mid)
        minute = estimate_minute(m)
        susp = pool_suspended(m)
        prev = state.get(mid)
        if prev is None:
            if sc != (0, 0) or status != "FIRSTHALF" or (minute or 0) > 3:
                pass                                   # 中途先開始追蹤：唔當入波
            else:
                add(m, "STATUS", None, sc, "開賽", minute)
        else:
            old = (prev["hs"], prev["as"])
            if sc != old:
                dh, da = sc[0] - old[0], sc[1] - old[1]
                if dh >= 0 and da >= 0:
                    who = []
                    if dh:
                        who.append(f"主隊 {m['homeTeam'].get('name_ch')} 入球" + (f" x{dh}" if dh > 1 else ""))
                    if da:
                        who.append(f"客隊 {m['awayTeam'].get('name_ch')} 入球" + (f" x{da}" if da > 1 else ""))
                    add(m, "GOAL", old, sc, "、".join(who), minute)
                else:
                    who = []
                    if dh < 0:
                        who.append(f"主隊入球被取消 ({-dh} 球)")
                    if da < 0:
                        who.append(f"客隊入球被取消 ({-da} 球)")
                    if dh > 0 or da > 0:
                        who.append("同時有改判")
                    add(m, "CANCEL", old, sc, "、".join(who) + "，多數係 VAR / 改判", minute)
            if prev["status"] != status:
                note = {"HALFTIME": "半場", "SECONDHALF": "下半場開波", "FIRSTHALF": "上半場"}.get(status, status)
                add(m, "STATUS", None, sc, note, minute)
            if susp is not None and prev["susp"] is not None and bool(susp) != bool(prev["susp"]) \
                    and status != "HALFTIME" and prev["status"] != "HALFTIME":
                if susp:
                    add(m, "SUSP", sc, None, "", minute)
                else:
                    secs = None
                    try:
                        secs = (datetime.fromisoformat(now) - datetime.fromisoformat(prev["susp_ts"])).total_seconds()
                    except (TypeError, ValueError):
                        pass
                    at_susp = prev["susp_sc"] if prev["susp_sc"][0] is not None else old
                    if tuple(sc) != tuple(at_susp):
                        note = f"暫停期間比數由 {at_susp[0]}-{at_susp[1]} 變 {sc[0]}-{sc[1]}"
                    else:
                        note = "比數無變：可能 VAR 取消入球 / 危險進攻 / 紅牌"
                    if secs:
                        note += f"，暫停約 {secs/60:.0f} 分鐘" if secs >= 90 else f"，暫停約 {secs:.0f} 秒"
                    add(m, "RESUME", None, sc, note, minute)
        susp_ts = (prev or {}).get("susp_ts")
        susp_sc = (prev or {}).get("susp_sc") or (None, None)
        if susp and not (prev or {}).get("susp"):
            susp_ts = now
            susp_sc = (prev["hs"], prev["as"]) if prev else sc      # 暫停嗰一刻嘅比數
        con.execute("INSERT OR REPLACE INTO score_state VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                    (mid, m.get("frontEndId", ""), m["homeTeam"].get("name_ch"), m["awayTeam"].get("name_ch"),
                     sc[0], sc[1], status, None if susp is None else int(susp), susp_ts, now,
                     susp_sc[0], susp_sc[1]))
    # 上次仲係走地、今次唔見咗 / 唔再係走地 → 完場
    for mid, prev in state.items():
        if matches and prev["status"] in LIVE_STATUS and mid not in seen:   # 成頁讀唔到就唔當完場
            m = matches.get(mid)
            if m and str(m.get("status") or "").upper() in LIVE_STATUS:
                continue                               # 仲係走地，只係今次讀唔到比數
            row = con.execute("SELECT front_id, home, away FROM score_state WHERE match_id=?", (mid,)).fetchone()
            fake = m or {"id": mid, "frontEndId": row[0], "homeTeam": {"name_ch": row[1]},
                         "awayTeam": {"name_ch": row[2]}}
            add(fake, "STATUS", None, (prev["hs"], prev["as"]), "完場 (以馬會最後比數；賽果以 8 下載為準)", None)
            con.execute("DELETE FROM score_state WHERE match_id=?", (mid,))
            LAST_GOAL.pop(mid, None)
    con.commit()
    return events


def print_scoreboard(con, matches):
    rows = []
    for mid, m in matches.items():
        status = str(m.get("status") or "").upper()
        if status not in LIVE_STATUS:
            continue
        sc = running_score(m)
        if sc is None:
            continue
        rr = m.get("runningResult") or {}
        mn = estimate_minute(m)
        susp = pool_suspended(m)
        last = LAST_GOAL.get(mid)
        rows.append((m.get("kickOffTime") or "", m.get("frontEndId", ""), m["homeTeam"].get("name_ch"),
                     m["awayTeam"].get("name_ch"), sc, STATUS_NAME.get(status, status), mn, rr, susp, last))
    print(f"\n【走地比數】{len(rows)} 場")
    for _, fid, h, a, sc, st, mn, rr, susp, last in sorted(rows):
        cn = ""
        try:
            if int(rr.get("homeCorner")) >= 0:
                cn = f"  角球 {rr.get('homeCorner')}-{rr.get('awayCorner')}"
        except (TypeError, ValueError):
            pass
        flag = "  ⏸ 暫停投注" if susp else ""
        lt = f"  (最近{'入波' if last[1] == 'GOAL' else '改判'} {last[0][11:16]})" if last else ""
        print(f"  {fid:<7} {st} {('約' + str(mn) + chr(39)) if mn is not None else '':<6} {h} {sc[0]}-{sc[1]} {a}{cn}{flag}{lt}")


def goal_tracker_loop(secs, beep):
    print(f"即時追蹤中 (每 {secs:g} 秒，Ctrl+C 停止)…")
    first = True
    try:
        while True:
            try:
                matches = fetch_live_scores()
            except Exception as e:
                print(f"讀取失敗: {e}")
                time.sleep(secs)
                continue
            con = db()
            evs = scan_goals(con, matches)
            if first or evs:
                header("入波 / 比數變動追蹤")
                print_scoreboard(con, matches)
                if first:
                    print("\n(中途先開始追蹤嘅比賽，由而家比數開始計)")
            for e in evs:
                print(("\a" if beep and e["kind"] in ("GOAL", "CANCEL") else "")
                      + f"[{datetime.now().strftime('%H:%M:%S')}] " + event_text(e))
            if not first and not evs:
                n = sum(1 for m in matches.values() if str(m.get("status") or "").upper() in LIVE_STATUS)
                print(f"[{datetime.now().strftime('%H:%M:%S')}] 無變動 ({n} 場走地)")
            con.close()
            first = False
            time.sleep(secs)
    except KeyboardInterrupt:
        print("\n已停止追蹤")


def option_goal_tracker():
    print("\n即時追蹤 入波 / VAR 取消 / 暫停投注 (只顯示，唔保存紀錄)")
    t = input(f"每隔幾多秒更新? (Enter = 60，最少 {GOAL_POLL_MIN_SEC}): ").strip()
    try:
        secs = float(t) if t else 60.0
    except ValueError:
        secs = 60.0
    secs = max(GOAL_POLL_MIN_SEC, secs)
    beep = input("有入波 / 改判時響聲? (y/N): ").strip().lower() in ("y", "yes", "是")
    goal_tracker_loop(secs, beep)


# ============================================================
# 角球賽果 + 角球成績報告 (#16)
# ============================================================
# 馬會賽果入面 resultType 2 = 角球；stageId 3 = 半場，5 = 全場
CORNER_LIVE_EXTRA = {"kick": "TEXT", "ft_line": "REAL", "ft_side": "TEXT", "ft_odds": "REAL", "ft_tag": "TEXT",
                     "ft_mu": "REAL", "ht_line": "REAL", "ht_side": "TEXT", "ht_odds": "REAL", "ht_tag": "TEXT",
                     "ht_mu": "REAL"}
MARKET_NAME = {"HDC": "亞盤", "HIL": "大細", "CHL": "全場角球", "FCH": "半場角球"}


def corner_tables(con):
    corner_db(con)
    have = {row[1] for row in con.execute("PRAGMA table_info(corner_live)")}
    for col, typ in CORNER_LIVE_EXTRA.items():
        if col not in have:
            con.execute(f"ALTER TABLE corner_live ADD COLUMN {col} {typ}")
    con.execute("""CREATE TABLE IF NOT EXISTS corner_results(
        match_id TEXT PRIMARY KEY, ht_h INTEGER, ht_a INTEGER, ft_h INTEGER, ft_a INTEGER, source TEXT, ts TEXT)""")


def verdict_tag(v):
    v = v or ""
    if v.startswith("★"):
        return "STAR"
    if v.startswith("傾向"):
        return "LEAN"
    return "WATCH"


def corners_from_result(m):
    """由馬會賽果攞 (半場主, 半場客, 全場主, 全場客)；冇就 None"""
    ht = ft = None
    for x in m.get("results") or []:
        if x.get("resultType") != 2:
            continue
        h, a = x.get("homeResult"), x.get("awayResult")
        if not isinstance(h, int) or not isinstance(a, int) or h < 0 or a < 0:
            continue
        if x.get("stageId") == 3:
            ht = (h, a)
        elif x.get("stageId") == 5:
            ft = (h, a)
    if not ft:
        return None
    return (ht or (None, None)) + ft


def save_corner_results_from(con, data, ids):
    n = 0
    for m in data.get("matches") or []:
        mid = str(m.get("id"))
        if mid not in ids:
            continue
        c = corners_from_result(m)
        if not c:
            continue
        con.execute("INSERT OR REPLACE INTO corner_results VALUES (?,?,?,?,?,?,?)",
                    (mid, *c, "hkjc", datetime.now().isoformat(timespec="seconds")))
        n += 1
        ht = f"半場 {c[0]}-{c[1]} / " if c[0] is not None else ""
        print(f"  ✓ 角球 {m.get('frontEndId')}  {m['homeTeam'].get('name_ch')} vs {m['awayTeam'].get('name_ch')}  "
              f"{ht}全場 {c[2]}-{c[3]} (共 {c[2] + c[3]})")
    con.commit()
    return n


def corner_pending(con):
    corner_tables(con)
    rows = con.execute("""SELECT match_id, MIN(ts), MAX(front_id) FROM (
                             SELECT match_id, ts, front_id FROM corner_live
                             UNION ALL
                             SELECT match_id, ts, front_id FROM bets WHERE market IN ('CHL', 'FCH'))
                          WHERE match_id NOT IN (SELECT match_id FROM corner_results)
                          GROUP BY match_id""").fetchall()
    return rows


def fetch_corner_results(con, data=None):
    pend = corner_pending(con)
    if not pend:
        return 0
    ids = {p[0] for p in pend}
    if data is None:
        start = (datetime.fromisoformat(min(p[1] for p in pend)[:19]) - timedelta(days=1)).strftime("%Y-%m-%d")
        end = datetime.now().strftime("%Y-%m-%d")
        print(f"正在從馬會下載 {start} 至 {end} 嘅角球賽果…")
        try:
            data = HKJCFootball().fetch_results(start_date=start, end_date=end)
        except Exception as e:
            print(f"下載失敗: {e}")
            return 0
    return save_corner_results_from(con, data, ids)


def manual_corner_result(con):
    t = input("手動輸入角球賽果？格式「編號 半場角球 全場角球」，例如 FB0358 4 11 (Enter = 略過): ").strip()
    if not t:
        return
    parts = t.replace(",", " ").split()
    if len(parts) != 3:
        print("格式唔啱")
        return
    fid, ht, ft = parts[0].upper(), parts[1], parts[2]
    row = con.execute("SELECT match_id FROM corner_live WHERE UPPER(front_id)=? ORDER BY ts DESC LIMIT 1",
                      (fid,)).fetchone() or \
        con.execute("SELECT match_id FROM bets WHERE UPPER(front_id)=? ORDER BY ts DESC LIMIT 1", (fid,)).fetchone()
    if not row:
        print("搵唔到該場嘅角球紀錄")
        return
    try:
        ht_v, ft_v = int(ht), int(ft)
    except ValueError:
        print("角球數要係整數")
        return
    # 手動只知總數：當主隊 = 總數、客隊 = 0 (大細結算只用總數)
    con.execute("INSERT OR REPLACE INTO corner_results VALUES (?,?,?,?,?,?,?)",
                (row[0], ht_v, 0, ft_v, 0, "manual", datetime.now().isoformat(timespec="seconds")))
    con.commit()
    print(f"✓ 已記錄 {fid}: 半場 {ht_v} / 全場 {ft_v} 角球")


def option_corner_report():
    con = db()
    corner_tables(con)
    n = fetch_corner_results(con)
    if n:
        print(f"新增 {n} 場角球賽果")
    left = corner_pending(con)
    if left:
        print(f"仲有 {len(left)} 場未有角球賽果 (未完場 / 馬會未派彩)")
        manual_corner_result(con)
    settle_open_bets(con)
    rows = con.execute("""SELECT l.match_id, l.ts, l.front_id, l.home, l.away, l.minute, l.status, l.ch, l.ca,
                                 l.ft_mkt, l.ft_pace, l.ft_mu, l.ft_line, l.ft_side, l.ft_odds, l.ft_tag,
                                 l.ht_mkt, l.ht_pace, l.ht_mu, l.ht_line, l.ht_side, l.ht_odds, l.ht_tag,
                                 c.ht_h, c.ht_a, c.ft_h, c.ft_a
                          FROM corner_live l JOIN corner_results c ON c.match_id = l.match_id
                          ORDER BY l.ts""").fetchall()
    cols = ["mid", "ts", "fid", "home", "away", "minute", "status", "ch", "ca",
            "ft_mkt", "ft_pace", "ft_mu", "ft_line", "ft_side", "ft_odds", "ft_tag",
            "ht_mkt", "ht_pace", "ht_mu", "ht_line", "ht_side", "ht_odds", "ht_tag",
            "ht_h", "ht_a", "ft_h", "ft_a"]
    rows = [dict(zip(cols, r)) for r in rows]
    nm = len({r["mid"] for r in rows})
    header(f"走地角球成績報告 · 已結算 {nm} 場 ({len(rows)} 個分析快照)")
    if not rows:
        print("\n未有已結算嘅角球分析。用 4 或 10 分析走地角球，完場後再嚟 (或用 8 下載賽果)。")
        con.close()
        return

    def summary(picks, label):
        if not picks:
            print(f"  {label}: 未有樣本")
            return
        w = sum(1 for p in picks if p > 1e-9)
        lo = sum(1 for p in picks if p < -1e-9)
        roi = sum(picks) / len(picks) * 100
        print(f"  {label}: {len(picks)} 注  贏 {w} / 走 {len(picks) - w - lo} / 輸 {lo}   ROI {roi:+.1f}%")

    picks = {(k, tag): [] for k in ("ft", "ht") for tag in ("STAR", "LEAN", "WATCH")}
    seen, recent = set(), []
    acc = {k: {"mkt": [], "pace": [], "mu": [], "pairs": []} for k in ("ft", "ht")}
    for r in rows:
        for k in ("ft", "ht"):
            if k == "ht" and r["ht_h"] is None:
                continue
            actual = (r["ft_h"] + r["ft_a"]) if k == "ft" else (r["ht_h"] + (r["ht_a"] or 0))
            cur = (r["ch"] or 0) + (r["ca"] or 0)
            if r[f"{k}_mkt"] is not None:
                a = acc[k]
                a["mkt"].append(actual - (cur + r[f"{k}_mkt"]))
                a["pace"].append(actual - (cur + r[f"{k}_pace"]))
                if r[f"{k}_mu"] is not None:
                    a["mu"].append(actual - (cur + r[f"{k}_mu"]))
                a["pairs"].append((actual - cur, r[f"{k}_mkt"], r[f"{k}_pace"]))
            tag, side, line, odds = r[f"{k}_tag"], r[f"{k}_side"], r[f"{k}_line"], r[f"{k}_odds"]
            if not tag or not side or line is None or not odds:
                continue
            key = (r["mid"], k, tag)
            if key in seen:
                continue                                 # 每場每個市場每種建議只計第一次
            seen.add(key)
            pnl = settle_ou(line, actual, 0, side, odds)
            picks[(k, tag)].append(pnl)
            if tag != "WATCH":
                recent.append((r, k, tag, side, line, odds, actual, pnl))

    print("\n【建議成績】(每場每個市場只計第一次出現嘅建議)")
    for k, lab in (("ht", "半場角球"), ("ft", "全場角球")):
        summary(picks[(k, "STAR")], f"{lab} ★ 價值")
        summary(picks[(k, "LEAN")], f"{lab} 傾向")
        summary(picks[(k, "WATCH")], f"{lab} 觀望時最抵一邊 (參考)")

    print("\n【預測準確度】實際剩餘角球 − 預測 (平均誤差越近 0 越好；MAE 越細越準)")
    for k, lab in (("ht", "半場"), ("ft", "全場")):
        a = acc[k]
        if not a["mkt"]:
            print(f"  {lab}: 未有樣本")
            continue
        def st_(arr):
            return sum(arr) / len(arr), sum(abs(x) for x in arr) / len(arr)
        bm, mm = st_(a["mkt"])
        bp, mp = st_(a["pace"])
        line = f"  {lab} ({len(a['mkt'])} 快照): 盤口 偏差 {bm:+.2f} MAE {mm:.2f} | 節奏 偏差 {bp:+.2f} MAE {mp:.2f}"
        if a["mu"]:
            bb, mb = st_(a["mu"])
            line += f" | 綜合 偏差 {bb:+.2f} MAE {mb:.2f}"
        print(line)
        best_w, best_e = 0.0, None
        for i in range(0, 11):
            w = i / 10
            e = sum(abs(y - (w * p + (1 - w) * m)) for y, m, p in a["pairs"]) / len(a["pairs"])
            if best_e is None or e < best_e:
                best_w, best_e = w, e
        hint = "節奏模型有幫助" if best_w >= 0.3 else "盤口已經夠準，節奏模型幫助唔大"
        load_live_learning(con)
        lw = LEARN.get(k)
        print(f"    → 用呢批數據，最佳節奏權重 ≈ {best_w:.1f}；系統自動學習後使用 {corner_w(k):.2f}"
              + ("" if (lw and lw["active"]) else f" (未夠 {MIN_CORNER_LEARN_N} 場，暫用預設)") + f"：{hint}"
              + ("  [樣本少，僅供參考]" if len({x for x in a['pairs']}) < 50 else ""))
        if abs(bm) >= 0.4 and len(a["mkt"]) >= 30:
            print(f"    → 馬會角球盤平均{'低估' if bm > 0 else '高估'}剩餘角球 {abs(bm):.2f} 個")

    if recent:
        print("\n【最近建議】")
        for r, k, tag, side, line, odds, actual, pnl in recent[-15:][::-1]:
            res = "贏" if pnl > 1e-9 else ("輸" if pnl < -1e-9 else "走")
            print(f"  {r['ts'][5:16]} {r['fid']} {r['home']} vs {r['away']} [{r['minute']}' 角球 {r['ch']}-{r['ca']}] "
                  f"{'半場' if k == 'ht' else '全場'} {'★' if tag == 'STAR' else '傾向'} "
                  f"{SIDE_NAME[side]} {line:g} @{odds} → 實際 {actual} 個 {res} ({pnl:+.2f})")

    mine = con.execute("SELECT COUNT(*), COALESCE(SUM(stake), 0), COALESCE(SUM(pnl), 0) FROM bets "
                       "WHERE market IN ('CHL', 'FCH') AND status='SETTLED'").fetchone()
    if mine[0]:
        print(f"\n【我的角球投注】{mine[0]} 注  投注額 ${mine[1]:,.0f}  盈虧 {mine[2]:+,.0f}  "
              f"ROI {(mine[2] / mine[1] * 100 if mine[1] else 0):+.1f}%")
    print("\n提示：樣本 50 場以上先有參考價值；★ 長期 ROI > 0 先值得認真跟。")
    con.close()


# ============================================================
# 收盤值 CLV (#13)
# ============================================================
# CLV = 用「收盤 (開賽前最後一個快照) 嘅市場」去評估你落注嗰陣嘅賠率。
# 長遠嚟講，持續 CLV > 0 比贏輸更能證明揀注有真價值。
def closing_snapshot(con, match_id):
    cur = con.execute("SELECT * FROM snap WHERE match_id=? ORDER BY ts DESC LIMIT 1", (match_id,))
    row = cur.fetchone()
    if not row:
        return None
    return dict(zip([c[0] for c in cur.description], row))


def clv(con, match_id, market, side, line, odds, bet_ts=None):
    """回傳 CLV (小數，例如 0.03 = +3%)；未收盤 / 資料不足回傳 None"""
    c = closing_snapshot(con, match_id)
    if not c or c.get("total") is None or c.get("s_ah") is None:
        return None
    k = parse_kick(c["kick"] or "")
    if not k or datetime.now().astimezone() < k:
        return None                                      # 未開賽 = 未收盤
    if bet_ts and c["ts"] < bet_ts[:19]:
        return None                                      # 落注後無再影快照
    T, sup = c["total"], c["s_ah"]
    if market == "HIL":
        if c.get("t_hil") is None:
            return None
        T = c["t_hil"]
    sup = max(-(T - 0.06), min(T - 0.06, sup))
    m = GoalModel((T + sup) / 2, (T - sup) / 2)
    if market == "HIL":
        w, _, l = m.ou_over(line)
        return ev(w, l, odds) if side == "O" else ev(l, w, odds)
    w, _, l = m.ah_home(line)
    return ev(w, l, odds) if side == "H" else ev(l, w, odds)


# ============================================================
# 投注紀錄 (#12)
# ============================================================
SIDE_NAME = {"H": "主", "A": "客", "O": "大", "U": "細"}


def settle_open_bets(con):
    rows = con.execute("SELECT b.id, b.market, b.side, b.line, b.odds, b.stake, r.hg, r.ag FROM bets b "
                       "JOIN results r ON r.match_id = b.match_id "
                       "WHERE b.status='OPEN' AND b.market IN ('HDC', 'HIL')").fetchall()
    try:
        corner_tables(con)
        for bid, market, side, line, odds, stake, hh, ha, fh, fa in con.execute(
                "SELECT b.id, b.market, b.side, b.line, b.odds, b.stake, c.ht_h, c.ht_a, c.ft_h, c.ft_a "
                "FROM bets b JOIN corner_results c ON c.match_id = b.match_id "
                "WHERE b.status='OPEN' AND b.market IN ('CHL', 'FCH')").fetchall():
            total = (fh + fa) if market == "CHL" else (None if hh is None else hh + (ha or 0))
            if total is None:
                continue
            pnl = settle_ou(line, total, 0, side, odds) * stake
            con.execute("UPDATE bets SET status='SETTLED', pnl=? WHERE id=?", (round(pnl, 2), bid))
    except sqlite3.Error:
        pass
    for bid, market, side, line, odds, stake, hg, ag in rows:
        pnl = settle_bet(market, line, hg, ag, side, odds) * stake
        con.execute("UPDATE bets SET status='SETTLED', pnl=? WHERE id=?", (round(pnl, 2), bid))
    con.commit()
    return len(rows)


def option_log_bet():
    print("\n--- 記錄投注 ---")
    data = fetch_all()
    pre, _ = get_hkjc_matches(save=True, data=data)
    live, _ = get_live_matches(data=data, save=True)
    pool = {r["front_id"].upper(): (r, False) for r in pre}
    pool.update({r["front_id"].upper(): (r, True) for r in live})
    flagged = [r for r in pre if r["recommendation"].startswith("★") or (r.get("ou_rec") or "").startswith("★")]
    if flagged:
        print("今日系統建議:")
        for r in flagged:
            print(f"  {r['front_id']}  {r['home_ch']} vs {r['away_ch']}  |  {r['recommendation']}"
                  + (f"  |  {r['ou_rec']}" if (r.get('ou_rec') or '').startswith('★') else ""))
    fid = input("場次編號 (例如 FB0264): ").strip().upper()
    try:
        chl, fch = fetch_corner_data()
        cmap = {str(m.get("frontEndId") or "").upper(): m for m in chl}
    except Exception:
        chl, fch, cmap = [], {}, {}
    cm = cmap.get(fid)
    if fid not in pool and cm:
        log_corner_bet(cm, fch.get(cm["id"]))
        return
    if fid not in pool:
        print("搵唔到該場 (要已開亞盤或角球盤)")
        return
    r, is_live = pool[fid]
    if cm:
        print("  (呢場有角球盤：輸入 3 = 全場角球大細 / 4 = 半場角球大細)")
    print(f"{r['home_ch']} vs {r['away_ch']}" + (f"  [走地 {r['hs']}-{r['as']}]" if is_live else ""))
    print(f"  1) 亞盤 {r['condition']}  主 {r['hdc_h']} / 客 {r['hdc_a']}")
    if r["hil"]:
        print(f"  2) 大細 {r['hil']['line']:g}  大 {r['hil']['o']} / 細 {r['hil']['u']}")
    mk = input("玩法 (1 亞盤 / 2 大細" + (" / 3 全場角球 / 4 半場角球" if cm else "") + "): ").strip()
    if mk in ("3", "4") and cm:
        log_corner_bet(cm, fch.get(cm["id"]), "CHL" if mk == "3" else "FCH")
        return
    if mk == "2" and r["hil"]:
        market, line = "HIL", r["hil"]["line"]
        side = {"o": "O", "大": "O", "u": "U", "細": "U"}.get(input("大 / 細 (o/u): ").strip().lower())
        cur_odds = r["hil"]["o"] if side == "O" else r["hil"]["u"]
        mod_ev = r.get("ou_ev_o") if side == "O" else r.get("ou_ev_u")
    else:
        market, line = "HDC", r["line"]
        side = {"h": "H", "主": "H", "a": "A", "客": "A"}.get(input("主 / 客 (h/a): ").strip().lower())
        cur_odds = r["hdc_h"] if side == "H" else r["hdc_a"]
        mod_ev = r["ev_h"] if side == "H" else r["ev_a"]
    if not side:
        print("選項唔啱")
        return
    t = input(f"實際賠率 (Enter = 現時 {cur_odds}): ").strip()
    odds = to_float(t) or cur_odds
    t = input(f"盤口 (Enter = {line:g}): ").strip()
    line = parse_hdc_line(t) if t else line
    con = db()
    st = get_settings(con)
    if market == "HIL":
        w, l = (r["ou_w"], r["ou_l"]) if side == "O" else (r["ou_l"], r["ou_w"])
    else:
        w, l = (r["p_win"], r["p_lose"]) if side == "H" else (r["p_lose"], r["p_win"])
    sugg, _ = kelly_stake(w, l, odds, st, staked_today(con)) if not is_live else (0, 0)
    t = input(f"注碼 $ (Enter = 建議 {sugg}): ").strip()
    stake = to_float(t) or sugg
    if not stake:
        print("注碼為 0，已取消")
        con.close()
        return
    con.execute("INSERT INTO bets (ts, match_id, front_id, home, away, kick, market, side, line, odds, stake,"
                " live, model_ev) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (datetime.now().isoformat(timespec="seconds"), r["id"], r["front_id"], r["home_ch"],
                 r["away_ch"], r["kick"], market, side, line, odds, stake, int(is_live), mod_ev))
    con.commit()
    con.close()
    print(f"✓ 已記錄：{r['front_id']} {'亞盤' if market == 'HDC' else '大細'} "
          f"{SIDE_NAME[side]} {fmt_line(line)} @ {odds}  ${stake:,.0f}")


def log_corner_bet(m, fm, market=None):
    ft = corner_lines(m, "CHL")
    ht = corner_lines(fm, "FCH") if fm else []
    rr = m.get("runningResult") or {}
    print(f"{m['homeTeam'].get('name_ch')} vs {m['awayTeam'].get('name_ch')}  "
          f"(角球 {rr.get('homeCorner', 0)}-{rr.get('awayCorner', 0)})")
    if not market:
        market = "FCH" if input("玩法 (3 全場角球 / 4 半場角球): ").strip() == "4" else "CHL"
    lines = ft if market == "CHL" else ht
    if not lines:
        print("呢個角球盤暫時冇得落")
        return
    main = next((x for x in lines if x[3]), lines[0])
    print("  可選線: " + "  ".join(f"{l:g} (大 {o} / 細 {u})" for l, o, u, _ in lines))
    t = input(f"角球線 (Enter = 主線 {main[0]:g}): ").strip()
    line = parse_hdc_line(t) if t else main[0]
    sel = next((x for x in lines if abs(x[0] - line) < 1e-9), None)
    side = {"o": "O", "大": "O", "u": "U", "細": "U"}.get(input("大 / 細 (o/u): ").strip().lower())
    if not side:
        print("選項唔啱")
        return
    cur_odds = (sel[1] if side == "O" else sel[2]) if sel else None
    t = input("實際賠率" + (f" (Enter = 現時 {cur_odds})" if cur_odds else "") + ": ").strip()
    odds = to_float(t) or cur_odds
    stake = to_float(input("注碼 $: ").strip())
    if not odds or not stake:
        print("賠率 / 注碼唔啱，已取消")
        return
    is_live = str(m.get("status") or "").upper() in LIVE_STATUS
    con = db()
    corner_tables(con)
    con.execute("INSERT INTO bets (ts, match_id, front_id, home, away, kick, market, side, line, odds, stake,"
                " live, model_ev) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (datetime.now().isoformat(timespec="seconds"), str(m["id"]), m.get("frontEndId"),
                 m["homeTeam"].get("name_ch"), m["awayTeam"].get("name_ch"), m.get("kickOffTime"),
                 market, side, line, odds, stake, int(is_live), None))
    con.commit()
    con.close()
    print(f"✓ 已記錄：{m.get('frontEndId')} {MARKET_NAME[market]} {SIDE_NAME[side]} {line:g} @ {odds}  ${stake:,.0f}")


def option_my_bets():
    con = db()
    settle_open_bets(con)
    rows = con.execute("SELECT id, ts, match_id, front_id, home, away, market, side, line, odds, stake, live,"
                       " model_ev, status, pnl FROM bets ORDER BY ts DESC").fetchall()
    if not rows:
        print("\n未有投注紀錄 (用「記錄投注」加入)")
        con.close()
        return
    header("我的投注紀錄")
    tot_stake = tot_pnl = 0.0
    clvs = []
    for (bid, ts, mid, fid, home, away, market, side, line, odds, stake, live, mev, status, pnl) in rows[:40]:
        c = None if (live or market in ("CHL", "FCH")) else clv(con, mid, market, side, line, odds, ts)
        if c is not None:
            clvs.append(c)
        res = f"{pnl:+,.0f}" if status == "SETTLED" else "未結算"
        ln = f"{line:g}" if market in ("CHL", "FCH") else fmt_line(line)
        print(f"  #{bid:<3} {ts[5:16]}  {fid}  {home} vs {away}  {MARKET_NAME.get(market, market)} "
              f"{SIDE_NAME[side]} {ln} @{odds}  ${stake:,.0f}"
              f"{'  [走地]' if live else ''}  | 結果 {res}"
              + (f"  | CLV {c*100:+.1f}%" if c is not None else ""))
    for (_, _, _, _, _, _, _, _, _, _, stake, _, _, status, pnl) in rows:
        if status == "SETTLED":
            tot_stake += stake
            tot_pnl += pnl
    st = get_settings(con)
    print(f"\n已結算投注額 ${tot_stake:,.0f}  盈虧 {tot_pnl:+,.0f}  "
          f"ROI {(tot_pnl / tot_stake * 100 if tot_stake else 0):+.1f}%   |   今日已落 ${staked_today(con):,.0f}"
          f" / 上限 ${st['bankroll'] * st['daily_pct']:,.0f}")
    if clvs:
        print(f"平均 CLV {sum(clvs) / len(clvs) * 100:+.2f}%  (正 CLV {sum(1 for c in clvs if c > 0)}/{len(clvs)})")
    con.close()


def option_settings():
    con = db()
    st = get_settings(con)
    print("\n--- 本金 / 注碼設定 (Enter = 不變) ---")
    labels = {"bankroll": "本金 $", "kelly_frac": "Kelly 分數 (建議 0.1–0.25)",
              "max_pct": "單注上限 (本金比例，例如 0.03)", "daily_pct": "每日上限 (本金比例，例如 0.10)",
              "lean_pct": "傾向 A 級平注 (本金比例，0 = 唔顯示，例如 0.005)",
              "use_bias": "偏差修正 (1 = 開 / 0 = 關)", "use_calib": "機率校準 (1 = 開 / 0 = 關)",
              "use_learn_live": "走地 / 角球權重自動學習 (1 = 開 / 0 = 關)",
              "auto_results_min": "監察 (4) 自動下載賽果間隔 (分鐘，0 = 關)"}
    for k, lab in labels.items():
        t = input(f"{lab} [現時 {st[k]}]: ").strip()
        try:
            v = float(t) if t else None
        except ValueError:
            v = None
        if v is not None and (v > 0 or (v == 0 and k in ("lean_pct", "use_bias", "use_calib", "use_learn_live", "auto_results_min"))):
            con.execute("INSERT OR REPLACE INTO settings VALUES (?,?)", (k, v))
    con.commit()
    print("已儲存:", get_settings(con))
    con.close()


# ============================================================
# 賽果輸入 / 自動下載 / 成績報告
# ============================================================
def parse_kick(k):
    try:
        d = datetime.fromisoformat(k.replace("Z", "+00:00"))
        return d if d.tzinfo else d.astimezone()
    except (ValueError, AttributeError):
        return None


def pending_matches(con):
    """已開賽 (開賽 2 小時後) 但未有賽果、而且有快照嘅比賽"""
    now = datetime.now().astimezone()
    live_db(con)
    cur = con.execute("""SELECT match_id, MAX(kick), MAX(front_id), MAX(home), MAX(away) FROM (
                             SELECT match_id, kick, front_id, home, away FROM snap
                             UNION ALL
                             SELECT match_id, kick, front_id, home, away FROM live_snap)
                         WHERE match_id NOT IN (SELECT match_id FROM results)
                         GROUP BY match_id""")
    out = []
    for mid, kick, fid, home, away in cur.fetchall():
        k = parse_kick(kick)
        if k and (now - k).total_seconds() > 2 * 3600:
            out.append({"id": mid, "kick": kick, "front_id": fid, "home": home, "away": away})
    return sorted(out, key=lambda x: x["kick"], reverse=True)


def parse_score(text):
    t = text.replace("：", ":").replace(" ", "")
    for sep in ("-", ":", "/", ","):
        if sep in t:
            a, b = t.split(sep, 1)
            if a.isdigit() and b.isdigit():
                return int(a), int(b)
    return None


def option_submit_result():
    con = db()
    pend = pending_matches(con)
    if not pend:
        print("\n暫時無待輸入賽果嘅比賽 (只計有快照、已開賽 2 小時以上嘅場次)")
        con.close()
        return
    print("\n--- 手動輸入賽果 (全場 90 分鐘比分，唔計加時/十二碼) ---")
    for i, m in enumerate(pend[:40], 1):
        print(f"  {i:>2}. {m['kick'][:16].replace('T', ' ')}  {m['front_id']}  {m['home']} vs {m['away']}")
    print("輸入「編號 比分」，例如 3 2-1  (主隊入球-客隊入球)。直接按 Enter 結束。")
    saved = 0
    while True:
        line = input("> ").strip()
        if not line:
            break
        parts = line.split(maxsplit=1)
        if len(parts) != 2 or not parts[0].isdigit():
            print("  格式: 編號 主-客，例如 3 2-1")
            continue
        idx = int(parts[0])
        sc = parse_score(parts[1])
        if not (1 <= idx <= min(40, len(pend))) or not sc:
            print("  編號或比分唔啱")
            continue
        m = pend[idx - 1]
        save_result(con, m["id"], sc[0], sc[1], "manual")
        saved += 1
        print(f"  ✓ 已記錄 {m['home']} {sc[0]}-{sc[1]} {m['away']}")
    n = settle_open_bets(con)
    con.close()
    print(f"共記錄 {saved} 場。" + (f"已自動結算 {n} 張投注。" if n else "") + "可用「成績報告」睇系統命中率。")


def option_fetch_results():
    con = db()
    pend = pending_matches(con)
    if not pend:
        print("\n暫時無待結算比賽")
        con.close()
        return
    known = {m["id"] for m in pend}
    dates = [parse_kick(m["kick"]) for m in pend]
    start = min(dates).strftime("%Y-%m-%d")
    end = datetime.now().strftime("%Y-%m-%d")
    print(f"\n正在從馬會下載 {start} 至 {end} 嘅賽果…")
    try:
        data = HKJCFootball().fetch_results(start_date=start, end_date=end)
    except Exception as e:
        print(f"下載失敗: {e}\n可改用手動輸入")
        con.close()
        return
    saved = 0
    for m in data.get("matches") or []:
        mid = str(m.get("id"))
        if mid not in known:
            continue
        ft = next((x for x in m.get("results") or []
                   if x.get("resultType") == 1 and x.get("stageId") == 5), None)
        if not ft or not isinstance(ft.get("homeResult"), int) or ft["homeResult"] < 0:
            continue
        save_result(con, mid, ft["homeResult"], ft["awayResult"], "hkjc")
        saved += 1
        print(f"  ✓ {m.get('frontEndId')}  {m['homeTeam'].get('name_ch')} "
              f"{ft['homeResult']}-{ft['awayResult']} {m['awayTeam'].get('name_ch')}")
    left = len(pend) - saved
    try:
        corner_tables(con)
        cids = {p[0] for p in corner_pending(con)}
        if cids:
            save_corner_results_from(con, data, cids)
    except Exception:
        pass
    n = settle_open_bets(con)
    if n:
        print(f"已自動結算 {n} 張投注紀錄")
    con.close()
    print(f"自動記錄 {saved} 場。{'仲有 ' + str(left) + ' 場未有結果 (可能未派彩/腰斬)，可手動輸入。' if left else ''}")


def option_performance():
    con = db()
    rows = closing_rows(con)
    if not rows:
        print("\n未有已結算比賽。先用系統分析比賽，賽後輸入/下載賽果。")
        con.close()
        return
    header(f"成績報告 · 已結算 {len(rows)} 場 (以收盤快照計)")

    def summary(picks, label):
        if not picks:
            print(f"  {label}: 未有樣本")
            return
        w = sum(1 for p in picks if p > 1e-9)
        l = sum(1 for p in picks if p < -1e-9)
        pu = len(picks) - w - l
        roi = sum(picks) / len(picks) * 100
        print(f"  {label}: {len(picks)} 注  贏 {w} / 走 {pu} / 輸 {l}   ROI {roi:+.1f}%")

    value, strong, model_all = [], [], []
    trap_hit = [0, 0]
    brier_m = brier_k = 0.0
    nb = 0
    for r in rows:
        line, hg, ag = r["hdc_line"], r["hg"], r["ag"]
        if r.get("rec_side"):
            side = r["rec_side"]
            pnl = settle_ah(line, hg, ag, side, r["hdc_h"] if side == "H" else r["hdc_a"])
            (strong if (r.get("rec") or "").startswith("★★") else value).append(pnl)
        if r.get("ev_h") is not None:
            side = "H" if r["ev_h"] >= r["ev_a"] else "A"
            model_all.append(settle_ah(line, hg, ag, side, r["hdc_h"] if side == "H" else r["hdc_a"]))
        ts = r.get("trap_score") or 0
        if abs(ts) >= TRAP_WARN:
            ts_side = "H" if ts > 0 else "A"
            pnl = settle_ah(line, hg, ag, ts_side, r["hdc_h"] if ts_side == "H" else r["hdc_a"])
            if abs(pnl) > 1e-9:
                trap_hit[0] += 1
                trap_hit[1] += 1 if pnl < 0 else 0
        # 模型 vs 市場準確度 (Brier，越低越好)
        hp = settle_ah(line, hg, ag, "H", 2.0)
        if abs(hp) > 1e-9 and r.get("q_home") is not None:
            y = 1.0 if hp > 0 else 0.0
            qk, _ = devig_power([r["hdc_h"], r["hdc_a"]])
            brier_m += (r["q_home"] - y) ** 2
            brier_k += (qk - y) ** 2
            nb += 1

    ou_picks, fade_pub, clv_ah, clv_ou = [], [], [], []
    for r in rows:
        line, hg, ag = r["hdc_line"], r["hg"], r["ag"]
        if r.get("ou_rec_side") and r.get("hil_line") is not None:
            sd = r["ou_rec_side"]
            ou_picks.append(settle_ou(r["hil_line"], hg, ag, sd, r["hil_o"] if sd == "O" else r["hil_u"]))
        if r.get("pub_side"):
            sd = "A" if r["pub_side"] == "H" else "H"          # 反買公眾方
            fade_pub.append(settle_ah(line, hg, ag, sd, r["hdc_h"] if sd == "H" else r["hdc_a"]))
    # CLV：每場第一次出 ★ 嗰個快照 vs 收盤
    first = con.execute("""SELECT s.match_id, s.ts, s.hdc_line, s.hdc_h, s.hdc_a, s.rec_side,
                                  s.hil_line, s.hil_o, s.hil_u, s.ou_rec_side
                           FROM snap s JOIN results r ON r.match_id = s.match_id
                           WHERE s.rec_side IS NOT NULL OR s.ou_rec_side IS NOT NULL ORDER BY s.ts""").fetchall()
    seen = set()
    for mid, ts, line, oh, oa, rs, hl, ho, hu, ors in first:
        if rs and (mid, "AH") not in seen:
            seen.add((mid, "AH"))
            c = clv(con, mid, "HDC", rs, line, oh if rs == "H" else oa)
            if c is not None:
                clv_ah.append(c)
        if ors and hl is not None and (mid, "OU") not in seen:
            seen.add((mid, "OU"))
            c = clv(con, mid, "HIL", ors, hl, ho if ors == "O" else hu)
            if c is not None:
                clv_ou.append(c)

    print("\n【建議成績】")
    summary(strong, "★★ 強烈建議")
    summary(value, "★  價值建議")
    summary(ou_picks, "★  大細建議")
    summary(fade_pub, "反買公眾熱門方 (參考)")
    summary(model_all, "模型每場揀 EV 較高一邊 (參考)")
    lean_g = {("AH", g): [] for g in "ABC"}
    lean_g.update({("OU", g): [] for g in "ABC"})
    for r in rows:
        line, hg, ag = r["hdc_line"], r["hg"], r["ag"]
        if r.get("lean_side") and r.get("lean_grade") in ("A", "B", "C"):
            sd = r["lean_side"]
            lean_g[("AH", r["lean_grade"])].append(
                settle_ah(line, hg, ag, sd, r["hdc_h"] if sd == "H" else r["hdc_a"]))
        if r.get("ou_lean_side") and r.get("ou_lean_grade") in ("A", "B", "C") and r.get("hil_line") is not None:
            sd = r["ou_lean_side"]
            lean_g[("OU", r["ou_lean_grade"])].append(
                settle_ou(r["hil_line"], hg, ag, sd, r["hil_o"] if sd == "O" else r["hil_u"]))
    print("\n【傾向成績】(收盤快照嘅傾向；樣本 30+ 先有參考價值，ROI 跑贏 −3% 已經算好過亂揀)")
    for mk, lab in (("AH", "亞盤"), ("OU", "大細")):
        for g in "ABC":
            summary(lean_g[(mk, g)], f"{lab}傾向 {g} 級")

    live_picks = []
    cur = con.execute("SELECT l.match_id, l.rec_side, l.hdc_line, l.hdc_h, l.hdc_a, r.hg, r.ag FROM live_snap l "
                      "JOIN results r ON r.match_id = l.match_id WHERE l.rec_side IS NOT NULL ORDER BY l.ts")
    seen = set()
    for mid, side, line, oh, oa, hg, ag in cur.fetchall():
        if (mid, side) in seen:
            continue                     # 每場每邊只計第一次建議
        seen.add((mid, side))
        live_picks.append(settle_ah(line, hg, ag, side, oh if side == "H" else oa))
    summary(live_picks, "★  走地價值建議")

    print("\n【收盤值 CLV】(> 0 代表落注價錢好過收盤，長遠最可靠嘅指標)")
    for lab, arr in (("亞盤建議", clv_ah), ("大細建議", clv_ou)):
        if arr:
            print(f"  {lab}: 平均 {sum(arr) / len(arr) * 100:+.2f}%   正 CLV {sum(1 for c in arr if c > 0)}/{len(arr)}")
        else:
            print(f"  {lab}: 未有樣本 (要喺建議之後、開賽前再影快照，例如開住監察模式)")

    settle_open_bets(con)
    b = con.execute("SELECT COUNT(*), COALESCE(SUM(stake),0), COALESCE(SUM(pnl),0) FROM bets "
                    "WHERE status='SETTLED'").fetchone()
    print("\n【我的投注】")
    if b[0]:
        print(f"  {b[0]} 注  投注額 ${b[1]:,.0f}  盈虧 {b[2]:+,.0f}  ROI {b[2] / b[1] * 100:+.1f}%  (詳情睇「我的投注紀錄」)")
    else:
        print("  未有已結算投注")

    print("\n【陷阱警告】")
    if trap_hit[0]:
        print(f"  {trap_hit[0]} 場警告中，被指「被誘」一方亞盤輸 {trap_hit[1]} 場 "
              f"→ 命中率 {trap_hit[1] / trap_hit[0] * 100:.0f}%  (>50% 代表有用)")
    else:
        print("  未有樣本")

    print("\n【各訊號命中率 → 自動權重】(命中 = 被指被誘一方輸盤，走盤唔計)")
    weights, stats = learned_weights(con)
    for code, name in SIGNAL_NAMES.items():
        n, hit = stats.get(code, (0, 0))
        if n:
            print(f"  {name:<6} 樣本 {n:>3}  命中 {hit / n * 100:5.1f}%  → 權重 x{weights[code]:.2f}")
        else:
            print(f"  {name:<6} 未有樣本 (權重 x1.00)")

    if nb:
        print("\n【模型準確度】Brier 分數 (越低越好)")
        print(f"  本模型 {brier_m / nb:.4f}  vs  馬會亞盤去水 {brier_k / nb:.4f}  (樣本 {nb})")
        print("  模型分數低過馬會 = 模型有額外資訊；高過 = 應該更信盤口")
    print("\n註：樣本少於 50-100 場時，以上數字波動好大，唔好過度解讀。")
    con.close()


# ============================================================
# SofaScore 陣容 (模糊配對)
# ============================================================
STOP_WORDS = {"fc", "cf", "sc", "afc", "ac", "club", "de", "the", "u23", "u21", "fk", "sk", "cd", "ud"}
ALIASES = {"man utd": "manchester united", "man city": "manchester city", "spurs": "tottenham",
           "wolves": "wolverhampton", "nottm forest": "nottingham forest", "inter": "inter milan",
           "psg": "paris saint-germain", "atl madrid": "atletico madrid"}


def norm_name(s):
    s = unicodedata.normalize("NFKD", s or "").encode("ascii", "ignore").decode().lower()
    s = s.replace(".", " ").replace("-", " ")
    s = ALIASES.get(s.strip(), s)
    return " ".join(t for t in s.split() if t not in STOP_WORDS)


def name_sim(a, b):
    a, b = norm_name(a), norm_name(b)
    if not a or not b:
        return 0.0
    if a in b or b in a:
        return 0.95
    ratio = difflib.SequenceMatcher(None, a, b).ratio()
    ta, tb = set(a.split()), set(b.split())
    jac = len(ta & tb) / len(ta | tb) if ta | tb else 0
    return max(ratio, jac)


def fetch_scheduled(client, date_str):
    for name in ["get_scheduled_events", "get_sport_scheduled_events", "get_football_scheduled_events"]:
        if not hasattr(client, name):
            continue
        method = getattr(client, name)
        for call in (lambda: method(date=date_str), lambda: method(date_str),
                     lambda: method("football", date_str)):
            try:
                res = call()
                data = getattr(res, "data", res)
                if isinstance(data, dict):
                    return data.get("events", []) or data.get("scheduledEvents", [])
                if isinstance(data, list):
                    return data
            except Exception:
                continue
    return None


def option_lineup_auto():
    if not HAS_SOFASCORE:
        print("\n請先安裝 sofascrape： pip install sofascrape")
        return
    print("\n--- 自動搜尋 SofaScore 陣容 ---")
    results, _ = get_hkjc_matches(save=False)
    if not results:
        print("沒有比賽可以搜尋")
        return

    by_date = defaultdict(list)
    for r in results:
        by_date[r["kick"][:10] or datetime.now().strftime("%Y-%m-%d")].append(r)

    found = 0
    try:
        with SofascoreClient() as client:
            for date_str, matches in by_date.items():
                print(f"\n>>> 拉取 {date_str} 的 SofaScore 賽程...")
                events = fetch_scheduled(client, date_str)
                if events is None:
                    print("  這個 sofascrape 版本沒有 scheduled events 方法")
                    continue
                print(f"  找到 {len(events)} 場")
                for r in matches:
                    best, best_sc = None, 0
                    for ev_ in events:
                        e = ev_.get("event") or ev_
                        hn = (e.get("homeTeam") or {}).get("name", "")
                        an = (e.get("awayTeam") or {}).get("name", "")
                        sc = (name_sim(r["home_en"], hn) + name_sim(r["away_en"], an)) / 2
                        if sc > best_sc:
                            best, best_sc = e, sc
                    if not best or best_sc < 0.6:
                        print(f"  ✗ 找不到: {r['home_ch']} vs {r['away_ch']}")
                        continue
                    try:
                        vt = client.get_event_votes(best["id"])
                        vd = (getattr(vt, "data", vt) or {}).get("vote") or {}
                        v1, vx, v2 = (int(vd.get(k) or 0) for k in ("vote1", "voteX", "vote2"))
                        if v1 + vx + v2 > 0:
                            vcon = db()
                            vcon.execute("INSERT OR REPLACE INTO votes VALUES (?,?,?,?,?)",
                                         (r["id"], v1, vx, v2, datetime.now().isoformat(timespec="seconds")))
                            vcon.commit()
                            vcon.close()
                            tot = v1 + vx + v2
                            print(f"  ☆ 球迷投票 {r['home_ch']} vs {r['away_ch']}: 主 {v1/tot*100:.0f}% "
                                  f"和 {vx/tot*100:.0f}% 客 {v2/tot*100:.0f}% (共 {tot} 票，已用作公眾方向)")
                    except Exception:
                        pass
                    try:
                        lu = client.get_event_lineups(best["id"])
                        data = getattr(lu, "data", lu)
                    except Exception as e:
                        print(f"  取得陣容失敗 ({r['home_ch']}): {e}")
                        continue
                    if not data:
                        print(f"  ○ 未出陣容: {r['home_ch']} vs {r['away_ch']}")
                        continue
                    status = "已確認 ✅" if data.get("confirmed") else "預測陣容"
                    print(f"  ✓ ({status}, 配對 {best_sc:.2f}): {r['home_ch']} vs {r['away_ch']}"
                          f"  | 建議: {r['recommendation']}")
                    found += 1
                    for side, label in [("home", r["home_ch"]), ("away", r["away_ch"])]:
                        team = data.get(side, {}) or {}
                        starters = [p for p in team.get("players", []) if not p.get("substitute")]
                        names = [(p.get("player") or {}).get("shortName")
                                 or (p.get("player") or {}).get("name") or "?" for p in starters]
                        print(f"     {label} ({team.get('formation', 'N/A')}): {' | '.join(names)}")
                        missing = team.get("missingPlayers") or []
                        if missing:
                            miss = [(mp.get("player") or {}).get("shortName", "?") for mp in missing]
                            print(f"       缺陣: {', '.join(miss)}")
                    print()
    except Exception as e:
        print(f"SofaScore Client 錯誤: {e}\n可能需要先執行: playwright install")
    print(f"\n完成，共找到 {found} 場有陣容的比賽")


# ============================================================
# 主選單
# ============================================================
# ============================================================
# Tipsme 多公司盤口 + 陣容 + 誘盤機器學習 (#17 / #18)
# ============================================================
# 每日額度好少 (免費 30 次 + 賽程 50 次)，所以：
#   • 自己揀場先查；每場 = 多公司賠率 1 次 (+ 陣容 1 次，可選)
#   • 馬會即時盤口用馬會網 (唔使額度)
#   • 所有原始回應永久保存 (tm_raw)，日後改良特徵可以用全部歷史重新計算再學習
TM_BASE = "https://api.tipsme.hk/v1/football"
TM_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) hkjc-analyzer/2.0"
TM_KEY_FILE = Path(__file__).resolve().with_name("tipsme_key.txt")
TM_TTL = {"fixtures": 30 * 60, "odds": 10 * 60, "lineups": 30 * 60, "static": 7 * 86400,
          "extra": 30 * 60, "past": 30 * 86400}
TM_HKJC, TM_AGG = 1, (98, 99)
TM_SHARP = {17: 3.0, 3: 2.5, 4: 2.0}          # 平博 / 皇冠 / 365 (較準嘅公司，權重高)
TM_SOFT = {2: 0.5}                             # 澳門 (偏保守，權重低)
TM_BOOK_NAME = {1: "馬會", 2: "澳門", 3: "皇冠", 4: "365", 17: "平博"}
TM_FEAT_VER = 3                                # 特徵版本：一改就自動用全部原始數據重算
LINEUP_K, LINEUP_CAP = 0.25, 0.12              # 正選評分每差 1 分 ≈ 0.25 球，上限 0.12 球
TM_LURE_WARN = 40
ML_FEATS = ("gap", "gap_pin", "line_adv", "sharp_mv", "all_mv", "hk_mv", "diverge", "x12_mv",
            "fav", "low_water", "disp", "lineup", "abs_key", "pub", "tips", "lure_s", "trap_x")
ML_FEAT_NAME = {"gap": "馬會水位比市場抵", "gap_pin": "馬會比平博抵", "line_adv": "馬會盤口比主流多",
                "sharp_mv": "聰明錢流向", "all_mv": "全市場流向", "hk_mv": "馬會調盤方向",
                "diverge": "聰明錢 vs 馬會背馳", "x12_mv": "獨贏走勢", "fav": "熱門方",
                "low_water": "低水 (<1.85)", "disp": "公司分歧", "lineup": "陣容修正",
                "abs_key": "對手缺陣多過自己", "pub": "Betfair 公眾偏向", "tips": "用戶貼士偏向",
                "lure_s": "誘盤分", "trap_x": "表面抵 × 聰明錢反向"}
ML_CACHE = {}

_AH_WORD = {"平手": 0, "平": 0, "和": 0, "和手": 0, "平局": 0, "二": 2, "二球半": 2.5, "五球半": 5.5, "半球": 0.5, "半": 0.5, "一球": 1, "一": 1, "球半": 1.5, "一球半": 1.5,
            "兩球": 2, "两球": 2, "兩": 2, "两": 2, "二球": 2, "兩球半": 2.5, "两球半": 2.5,
            "三球": 3, "三": 3, "三球半": 3.5, "四球": 4, "四": 4, "四球半": 4.5, "五球": 5, "五": 5}


class TmError(Exception):
    pass


class TmPlanError(TmError):
    pass


def tm_ah_line(text):
    """主隊讓球線：'受平/半' → +0.25 (主隊受讓)；'半/一' → -0.75 (主隊讓)；數字照讀"""
    if text is None:
        return None
    t = str(text).strip().replace(" ", "")
    if not t:
        return None
    v = parse_hdc_line(t)
    if v is not None:
        return v
    sign = -1
    for pre in ("受讓", "受让", "受"):
        if t.startswith(pre):
            sign, t = 1, t[len(pre):]
            break
    vals = []
    for p in t.split("/"):
        if p not in _AH_WORD:
            return None
        vals.append(_AH_WORD[p])
    return sign * sum(vals) / len(vals) if vals else None


def hk2dec(x):
    """香港盤 (淨贏 0.95) → 歐洲盤 1.95；已經係歐洲盤就照用"""
    v = to_float(x)
    if not v:
        return None
    return 1 + v if v <= 1.5 else v


def tm_weight(bid):
    if bid in TM_AGG or bid == TM_HKJC or bid is None:
        return 0.0
    return TM_SHARP.get(bid) or TM_SOFT.get(bid) or 1.0


def tm_db(con):
    con.execute("CREATE TABLE IF NOT EXISTS tm_cache(k TEXT PRIMARY KEY, ts REAL, body TEXT)")
    con.execute("""CREATE TABLE IF NOT EXISTS tm_raw(
        tm_id TEXT, kind TEXT, ts TEXT, body TEXT, PRIMARY KEY (tm_id, kind, ts))""")
    con.execute("""CREATE TABLE IF NOT EXISTS tm_matches(
        tm_id TEXT PRIMARY KEY, kick TEXT, league TEXT, home TEXT, away TEXT,
        hkjc_id TEXT, front_id TEXT, ts TEXT)""")
    con.execute("""CREATE TABLE IF NOT EXISTS tm_samples(
        tm_id TEXT, market TEXT, side TEXT, ts TEXT, kick TEXT, hkjc_id TEXT, front_id TEXT,
        home TEXT, away TEXT, line REAL, odds REAL, q_m REAL, q_hk REAL, feats TEXT, lure REAL,
        pick TEXT, grade TEXT, y REAL, pnl REAL, src TEXT, ver INTEGER,
        PRIMARY KEY (tm_id, market, side))""")
    old = time.time() - 3 * 86400
    con.execute("DELETE FROM tm_cache WHERE ts < ?", (old,))   # 只清快取；原始數據 tm_raw 永久保留


def tm_key():
    k = os.environ.get("TIPSME_API_KEY", "").strip()
    if not k and TM_KEY_FILE.exists():
        k = TM_KEY_FILE.read_text(encoding="utf-8").strip()
    if not k and os.environ.get("TIPSME_NOAUTH") != "1":
        import getpass
        print("\n未設定 Tipsme API key。建議喺 cmd 打：setx TIPSME_API_KEY \"你的key\"  (之後開新 cmd 生效)")
        k = getpass.getpass("或者而家貼上 (唔會顯示)：").strip()
        if k:
            os.environ["TIPSME_API_KEY"] = k
            if input("儲存喺本機 tipsme_key.txt 下次唔使再輸入? (y/N): ").strip().lower() in ("y", "yes"):
                TM_KEY_FILE.write_text(k, encoding="utf-8")
    return k


def tm_save_quota(con, headers):
    if not headers:
        return
    mp = {"X-Quota-Remaining": "tm_q_rem", "X-Quota-Limit": "tm_q_lim", "X-Matches-Bonus-Remaining": "tm_b_rem",
          "X-Matches-Bonus-Limit": "tm_b_lim", "X-RateLimit-Remaining": "tm_r_rem"}
    for h, k in mp.items():
        v = headers.get(h)
        if v is not None:
            try:
                con.execute("INSERT OR REPLACE INTO settings VALUES (?,?)", (k, float(v)))
            except ValueError:
                pass
    rs = headers.get("X-Quota-Reset") or headers.get("X-Matches-Bonus-Reset")
    if rs:
        try:
            con.execute("INSERT OR REPLACE INTO settings VALUES (?,?)", ("tm_reset_at", time.time() + float(rs)))
        except ValueError:
            pass
    con.commit()


def tm_quota_text(con):
    s = dict(con.execute("SELECT key, value FROM settings WHERE key LIKE 'tm_%'").fetchall())
    if "tm_q_rem" not in s and "tm_b_rem" not in s:
        return "Tipsme 額度：未知 (未用過)"
    reset = s.get("tm_reset_at")
    if reset and time.time() > reset:
        return "Tipsme 額度：已過香港時間午夜，應該已重設"
    left = f"，約 {max(0, (reset - time.time())) / 3600:.1f} 小時後重設" if reset else ""
    q = f"{int(s['tm_q_rem'])}/{int(s.get('tm_q_lim', 30))}" if "tm_q_rem" in s else "?"
    b = f"{int(s['tm_b_rem'])}/{int(s.get('tm_b_lim', 50))}" if "tm_b_rem" in s else "?"
    return f"Tipsme 額度：今日剩 {q} 次 (賽程免費額 {b}){left}"


def tm_quota_left(con):
    row = con.execute("SELECT value FROM settings WHERE key='tm_q_rem'").fetchone()
    reset = con.execute("SELECT value FROM settings WHERE key='tm_reset_at'").fetchone()
    if not row or (reset and time.time() > reset[0]):
        return None
    return int(row[0])


def _tm_http(url, hdr):
    """回傳 (status, headers, text)；有 requests 就用 (支援 HTTPS proxy)，冇就用 urllib"""
    try:
        import requests
    except ImportError:
        requests = None
    if requests is not None:
        try:
            r = requests.get(url, headers=hdr, timeout=25)
        except requests.RequestException as e:
            raise OSError(str(e)) from None
        r.encoding = "utf-8"
        return r.status_code, r.headers, r.text
    import urllib.request
    import urllib.error
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=hdr), timeout=25) as resp:
            return resp.status, resp.headers, resp.read().decode("utf-8")
    except urllib.error.HTTPError as e:
        return e.code, e.headers, e.read().decode("utf-8", "replace")
    except urllib.error.URLError as e:
        raise OSError(str(e.reason)) from None


def tm_get(con, path, params=None, ttl=0, force=False, raw=None):
    """GET Tipsme；ttl 秒內用快取 (唔扣額度)；raw=(tm_id, kind) 會永久存原始回應"""
    import json
    import urllib.parse
    q = dict(params or {})
    url = TM_BASE + path + ("?" + urllib.parse.urlencode(q) if q else "")
    ck = path + "?" + urllib.parse.urlencode(sorted(q.items()))
    if ttl and not force:
        row = con.execute("SELECT ts, body FROM tm_cache WHERE k=?", (ck,)).fetchone()
        if row and time.time() - row[0] < ttl:
            return json.loads(row[1]), True
    hdr = {"User-Agent": TM_UA, "Accept": "application/json"}
    key = tm_key()
    if key:
        hdr["Authorization"] = "Bearer " + key       # 金鑰只放喺標頭，唔放網址、唔印出
    elif os.environ.get("TIPSME_NOAUTH") != "1":
        raise TmError("冇 API key")
    try:
        code, rh, body = _tm_http(url, hdr)
    except OSError as e:
        raise TmError(f"網絡錯誤: {e}")
    tm_save_quota(con, rh)
    if code != 200:
        txt = body[:400]
        if code == 404:
            return None, False
        if code == 401:
            raise TmError("API key 無效或已失效 (401)")
        if code == 403:
            if "just a moment" in txt.lower() or "cloudflare" in txt.lower():
                raise TmError("被 Cloudflare 攔截 (403)，遲啲再試或者轉網絡")
            raise TmPlanError("你嘅方案冇呢個功能 (403，要 Plus / Pro)")
        if code == 429:
            raise TmError(f"額度用完或者太密 (429)，{rh.get('Retry-After', '?')} 秒後再試")
        raise TmError(f"HTTP {code}: {txt[:120]}")
    data = json.loads(body)
    con.execute("INSERT OR REPLACE INTO tm_cache VALUES (?,?,?)", (ck, time.time(), body))
    if raw:
        con.execute("INSERT OR REPLACE INTO tm_raw VALUES (?,?,?,?)",
                    (str(raw[0]), raw[1], datetime.now().isoformat(timespec="seconds"), body))
    con.commit()
    return data, False


def tm_raw_latest(con, tm_id, kind, before=None, with_ts=False):
    import json
    sql, args = "SELECT body, ts FROM tm_raw WHERE tm_id=? AND kind=?", [str(tm_id), kind]
    if before:
        sql += " AND ts <= ?"
        args.append(before)
    row = con.execute(sql + " ORDER BY ts DESC LIMIT 1", args).fetchone()
    body = json.loads(row[0]) if row else None
    return (body, _utc(row[1]) if row else None) if with_ts else body


def tm_save_raw(con, tm_id, kind, obj):
    import json
    con.execute("INSERT OR REPLACE INTO tm_raw VALUES (?,?,?,?)",
                (str(tm_id), kind, datetime.now().isoformat(timespec="seconds"), json.dumps(obj, ensure_ascii=False)))
    con.commit()


# ---------------- 對應馬會場次 ----------------
def _sim(a, b):
    a, b = (a or "").strip(), (b or "").strip()
    if not a or not b:
        return 0.0
    if a == b:
        return 1.0
    if a in b or b in a:
        return 0.9
    return difflib.SequenceMatcher(None, a, b).ratio()


def tm_map_hkjc(tm, hk_matches):
    k = parse_kick(tm.get("kickoffUtc") or "")
    best = (0.0, None)
    for m in hk_matches:
        hk = parse_kick(m.get("kickOffTime") or "")
        if k and hk and abs((hk - k).total_seconds()) > 30 * 60:
            continue
        sc = (_sim(tm["home"]["name"], (m.get("homeTeam") or {}).get("name_ch"))
              + _sim(tm["away"]["name"], (m.get("awayTeam") or {}).get("name_ch")))
        if sc > best[0]:
            best = (sc, m)
    return best[1] if best[0] >= 1.2 else None


def tm_hk_lines(m_hdc, m_hil):
    """馬會網即時盤口 (唔使 Tipsme 額度)"""
    return {"ah": [list(x) for x in all_lines(m_hdc, "HDC")] if m_hdc else [],
            "ou": [list(x) for x in all_lines(m_hil, "HIL")] if m_hil else []}


# ---------------- 多公司共識 ----------------
def _wstats(vals):
    vals = [(v, w) for v, w in vals if v is not None and w > 0]
    if not vals:
        return None, None, 0
    srt = sorted(vals)
    tot, acc, med = sum(w for _, w in srt), 0.0, srt[0][0]
    for v, w in srt:
        acc += w
        if acc >= tot / 2:
            med = v
            break
    dev = sorted(abs(v - med) for v, _ in vals)
    mad = dev[len(dev) // 2]
    keep = [(v, w) for v, w in vals if abs(v - med) <= max(0.25, 3 * mad)]   # 剔走離群公司
    W = sum(w for _, w in keep)
    mean = sum(v * w for v, w in keep) / W
    sd = math.sqrt(sum(w * (v - mean) ** 2 for v, w in keep) / W)
    return mean, sd, len(keep)


def tm_books(odds, when):
    """when = 'open' / 'close' → {bookmakerId: {name, had, ah, ou}}"""
    books = {}

    def row(r):
        return books.setdefault(r.get("bookmakerId"), {"name": r.get("bookmakerDisplayName") or r.get("bookmaker")})
    for r in odds.get("matchResult") or []:
        h, d, a = (to_float(r.get(when + k)) for k in ("Home", "Draw", "Away"))
        if h and d and a and min(h, d, a) > 1:
            row(r)["had"] = (h, d, a)
    for r in odds.get("asianHandicap") or []:
        L, h, a = tm_ah_line(r.get(when + "Line")), hk2dec(r.get(when + "Home")), hk2dec(r.get(when + "Away"))
        if L is not None and h and a:
            row(r)["ah"] = (L, h, a)
    for r in odds.get("overUnder") or []:
        L, o, u = parse_hdc_line(r.get(when + "Line")), hk2dec(r.get(when + "Over")), hk2dec(r.get(when + "Under"))
        if L is not None and o and u:
            row(r)["ou"] = (L, o, u)
    return books


def _mode_line(items):
    acc = defaultdict(float)
    for L, w in items:
        acc[round(L * 4) / 4] += w
    return max(acc.items(), key=lambda t: t[1])[0] if acc else None


def tm_consensus(books, only=None, base=None):
    sel = {b: v for b, v in books.items() if tm_weight(b) > 0 and (only is None or b in only)}
    if not sel:
        return None
    acc, W = [0.0, 0.0, 0.0], 0.0
    for b, v in sel.items():
        if "had" in v:
            p, w = devig_power(list(v["had"])), tm_weight(b)
            acc = [x + w * y for x, y in zip(acc, p)]
            W += w
    p1x2 = [x / W for x in acc] if W else None
    if base is None:
        if not p1x2:
            return None
        ou = [(v["ou"], tm_weight(b)) for b, v in sel.items() if "ou" in v]
        hil = None
        if ou:
            L, o, u = max(ou, key=lambda t: t[1])[0]
            hil = {"line": L, "o": o, "u": u}
        m0, _ = fit_model(*p1x2, hil)
        s0, T0 = m0.lh - m0.la, m0.lh + m0.la
    else:
        s0, T0 = base
    Ts = [(implied_total_from_ou(s0, v["ou"][0], devig_power([v["ou"][1], v["ou"][2]])[0]), tm_weight(b))
          for b, v in sel.items() if "ou" in v]
    T_ou, T_sd, nT = _wstats(Ts)
    T_use = T_ou if T_ou is not None else T0
    Ss = [(implied_supremacy_from_ah(T_use, v["ah"][0], devig_power([v["ah"][1], v["ah"][2]])[0]), tm_weight(b))
          for b, v in sel.items() if "ah" in v]
    s_ah, s_sd, nS = _wstats(Ss)
    s = 0.75 * s_ah + 0.25 * s0 if s_ah is not None else s0
    T = 0.75 * T_ou + 0.25 * T0 if T_ou is not None else T0
    return {"s": s, "T": T, "s0": s0, "T0": T0, "s_sd": s_sd or 0.0, "T_sd": T_sd or 0.0,
            "n": max(nS, nT), "p1x2": p1x2,
            "ah_main": _mode_line([(v["ah"][0], tm_weight(b)) for b, v in sel.items() if "ah" in v]),
            "ou_main": _mode_line([(v["ou"][0], tm_weight(b)) for b, v in sel.items() if "ou" in v])}


def tm_hk_state(b, T, s):
    """馬會 (或任何一間) 盤口 → 隱含淨勝 / 總入球"""
    out = {}
    if b and "ah" in b:
        L, h, a = b["ah"]
        out["s"] = implied_supremacy_from_ah(T, L, devig_power([h, a])[0])
    if b and "ou" in b:
        L, o, u = b["ou"]
        out["T"] = implied_total_from_ou(out.get("s", s), L, devig_power([o, u])[0])
    return out


# ---------------- 陣容 ----------------
def tm_lineup_team(t):
    if not t:
        return None
    sq = {}
    for p in t.get("squadRatings") or []:
        r = to_float(p.get("seasonRating"))
        if r:
            sq[str(p.get("shirtNumber"))] = (p.get("name"), r)
    byname = {n: r for n, r in sq.values()}
    starters = [p for p in t.get("players") or [] if p.get("isStarter")]
    st_r = [sq[str(p.get("shirtNumber"))][1] for p in starters if str(p.get("shirtNumber")) in sq]
    top = sorted((r for _, r in sq.values()), reverse=True)[:11]
    st_avg = sum(st_r) / len(st_r) if len(st_r) >= 7 else None
    top_avg = sum(top) / len(top) if len(top) >= 8 else None
    absn = [(a.get("name"), a.get("position"), a.get("reason"), byname.get(a.get("name")))
            for a in t.get("absences") or []]
    key_abs = sum(1 for a in absn if a[3] and a[3] >= 7.0)
    return {"formation": t.get("formation"), "n_start": len(starters), "st_avg": st_avg, "top_avg": top_avg,
            "rot": (st_avg - top_avg) if st_avg and top_avg else None, "abs": absn, "key_abs": key_abs}


def tm_lineup(lu):
    d = (lu or {}).get("data") or {}
    if not d:
        return None
    h, a = tm_lineup_team(d.get("home")), tm_lineup_team(d.get("away"))
    adj = 0.0
    if h and a and h["rot"] is not None and a["rot"] is not None:
        adj = clamp(LINEUP_K * (h["rot"] - a["rot"]), -LINEUP_CAP, LINEUP_CAP)
        if not d.get("confirmed"):
            adj /= 2
    return {"confirmed": bool(d.get("confirmed")), "home": h, "away": a, "adj": adj}


# ---------------- Plus / Pro 額外數據 (有就用) ----------------
def _pct(x):
    try:
        return float(str(x).replace("%", "")) / (100 if "%" in str(x) or float(str(x).replace("%", "")) > 1 else 1)
    except (TypeError, ValueError):
        return None


def tm_betfair_pub(bf):
    """Betfair 成交比例 (主, 客)"""
    try:
        w = bf["data"]["detailedView"]["win"]
        return _pct(w["home"]["proportion"]), _pct(w["away"]["proportion"])
    except (KeyError, TypeError):
        return None


def tm_find_pair(obj, a, b, hint=None):
    """喺未知結構入面搵 {a: 數, b: 數} (例如貼士分佈 home/away)"""
    if isinstance(obj, dict):
        ka = next((k for k in obj if k.lower() == a), None)
        kb = next((k for k in obj if k.lower() == b), None)
        if ka and kb:
            x, y = _pct(obj[ka]) if not isinstance(obj[ka], dict) else None, \
                _pct(obj[kb]) if not isinstance(obj[kb], dict) else None
            if x is not None and y is not None and x + y > 0:
                return x / (x + y)
        keys = sorted(obj, key=lambda k: 0 if hint and hint in k.lower() else 1)
        for k in keys:
            r = tm_find_pair(obj[k], a, b, hint)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = tm_find_pair(v, a, b, hint)
            if r is not None:
                return r
    return None


# ---------------- 主分析 ----------------
def _side_ah(model, L, dh, da):
    w, p, l = model.ah_home(L)
    return {"H": (w, p, l, dh), "A": (l, p, w, da)}


def _side_ou(model, L, do, du):
    w, p, l = model.ou_over(L)
    return {"O": (w, p, l, do), "U": (l, p, w, du)}


def lure_score(f):
    sc, why = 0.0, []
    if f["gap"] > 0.01:
        sc += min(30, f["gap"] * 1000)
        why.append(f"馬會比市場抵 {f['gap'] * 100:.1f} 個百分點")
    if f["line_adv"] >= 0.25:
        sc += 10
        why.append(f"馬會盤口比主流多 {f['line_adv']:g} 球")
    if f["sharp_mv"] < -0.04:
        sc += min(30, -f["sharp_mv"] * 250)
        why.append(f"平博/皇冠/365 反方向收 {-f['sharp_mv']:.2f} 球")
    elif f["sharp_mv"] > 0.04:
        sc -= min(25, f["sharp_mv"] * 250)
        why.append(f"平博/皇冠/365 同方向 {f['sharp_mv']:.2f} 球")
    if f["hk_mv"] < -0.05 and f["sharp_mv"] <= 0.02:
        sc += 15
        why.append("馬會主動加呢邊盤口/水位，但聰明錢冇跟")
    if f["pub"] > 0.10:
        sc += 10
        why.append(f"Betfair 公眾大熱 (+{f['pub'] * 100:.0f}%)")
    if f["tips"] > 0.15:
        sc += 5
        why.append("用戶貼士一面倒")
    return max(0.0, sc), why


def tm_analyse(meta, odds, lu=None, extras=None, hk=None):
    """meta = Tipsme 場次；odds = /odds 回應 data；hk = {'ah': [(L,主,客,main)], 'ou': [...]} 或 None (用 Tipsme 馬會價)"""
    extras = extras or {}
    cb, ob = tm_books(odds, "close"), tm_books(odds, "open")
    cons = tm_consensus(cb)
    if not cons:
        return None
    cons_o = tm_consensus(ob) if any("had" in v for v in ob.values()) else None
    sharp = tm_consensus(cb, only=TM_SHARP, base=(cons["s0"], cons["T0"]))
    sharp_o = tm_consensus(ob, only=TM_SHARP, base=(cons_o["s0"], cons_o["T0"])) if cons_o else None
    pin = tm_consensus(cb, only={17}, base=(cons["s0"], cons["T0"]))
    hkb_c, hkb_o = cb.get(TM_HKJC), ob.get(TM_HKJC)
    hk_c = tm_hk_state(hkb_c, cons["T"], cons["s"])
    hk_o = tm_hk_state(hkb_o, cons_o["T"] if cons_o else cons["T"], cons_o["s"] if cons_o else cons["s"])
    lineup = tm_lineup(lu)
    adj = lineup["adj"] if lineup else 0.0
    s_f, T_f = cons["s"] + adj, cons["T"]
    model = GoalModel(max(0.05, (T_f + s_f) / 2), max(0.05, (T_f - s_f) / 2))
    m_pin = GoalModel(max(0.05, (pin["T"] + pin["s"]) / 2), max(0.05, (pin["T"] - pin["s"]) / 2)) if pin else None

    # 馬會盤口：優先用馬會網即時，冇就用 Tipsme 入面馬會收盤
    ah_lines = [tuple(x) for x in (hk or {}).get("ah") or []]
    ou_lines = [tuple(x) for x in (hk or {}).get("ou") or []]
    if not ah_lines and hkb_c and "ah" in hkb_c:
        ah_lines = [hkb_c["ah"] + (True,)]
    if not ou_lines and hkb_c and "ou" in hkb_c:
        ou_lines = [hkb_c["ou"] + (True,)]

    mv = lambda a, b, k: (a[k] - b[k]) if a and b and a.get(k) is not None and b.get(k) is not None else 0.0
    sharp_ds, sharp_dT = mv(sharp, sharp_o, "s"), mv(sharp, sharp_o, "T")
    all_ds, all_dT = mv(cons, cons_o, "s"), mv(cons, cons_o, "T")
    hk_ds, hk_dT = mv(hk_c, hk_o, "s"), mv(hk_c, hk_o, "T")
    x12 = 0.0
    if cons_o and cons_o.get("p1x2") and cons.get("p1x2"):
        x12 = (cons["p1x2"][0] - cons["p1x2"][2]) - (cons_o["p1x2"][0] - cons_o["p1x2"][2])
    bf = tm_betfair_pub(extras.get("betfair")) if extras.get("betfair") else None
    tips_ah = tm_find_pair(extras.get("tips"), "home", "away", "handicap") if extras.get("tips") else None
    tips_ou = tm_find_pair(extras.get("tips"), "over", "under", "goal") if extras.get("tips") else None
    p1 = cons["p1x2"] or [0.4, 0.27, 0.33]
    hab = {"H": lineup["home"], "A": lineup["away"]} if lineup and lineup["home"] and lineup["away"] else None

    r = {"meta": meta, "cons": cons, "cons_o": cons_o, "sharp": sharp, "sharp_o": sharp_o, "pin": pin,
         "hk_c": hk_c, "hk_o": hk_o, "lineup": lineup, "model": model, "books_c": cb, "books_o": ob,
         "ah_lines": ah_lines, "ou_lines": ou_lines, "moves": {"sharp": (sharp_ds, sharp_dT), "all": (all_ds, all_dT),
                                                             "hk": (hk_ds, hk_dT), "x12": x12},
         "bf": bf, "markets": {}}

    for kind, lines in (("AH", ah_lines), ("OU", ou_lines)):
        if not lines:
            continue
        main = next((x for x in lines if x[3]), lines[0])
        L, x, y = main[0], main[1], main[2]
        sides = _side_ah(model, L, x, y) if kind == "AH" else _side_ou(model, L, x, y)
        sides_pin = (_side_ah(m_pin, L, x, y) if kind == "AH" else _side_ou(m_pin, L, x, y)) if m_pin else None
        q_hk = devig_power([x, y])
        out = {"line": L, "sides": {}, "all": []}
        for i, sd in enumerate(sides):
            w, p, l, o = sides[sd]
            sg = 1 if i == 0 else -1           # 主/大 = +1，客/細 = -1
            qm = win_share(w, l)
            qp = win_share(sides_pin[sd][0], sides_pin[sd][2]) if sides_pin else qm
            if kind == "AH":
                lm = cons["ah_main"] if cons["ah_main"] is not None else L
                f = {"gap": qm - q_hk[i], "gap_pin": qp - q_hk[i], "line_adv": sg * (L - lm),
                     "sharp_mv": sg * sharp_ds, "all_mv": sg * all_ds, "hk_mv": sg * hk_ds,
                     "x12_mv": sg * x12, "fav": 1.0 if (sg * L < 0 or (L == 0 and o < (y if i == 0 else x))) else -1.0,
                     "disp": cons["s_sd"], "lineup": sg * adj,
                     "abs_key": ((hab["A"]["key_abs"] - hab["H"]["key_abs"]) * sg) if hab else 0.0,
                     "pub": ((bf[0] - p1[0]) if sd == "H" else (bf[1] - p1[2])) if bf and None not in bf else 0.0,
                     "tips": ((tips_ah - 0.5) * sg) if tips_ah is not None else 0.0}
            else:
                lm = cons["ou_main"] if cons["ou_main"] is not None else L
                f = {"gap": qm - q_hk[i], "gap_pin": qp - q_hk[i], "line_adv": sg * (lm - L),
                     "sharp_mv": sg * sharp_dT, "all_mv": sg * all_dT, "hk_mv": sg * hk_dT, "x12_mv": 0.0,
                     "fav": float(sg), "disp": cons["T_sd"], "lineup": 0.0, "abs_key": 0.0, "pub": 0.0,
                     "tips": ((tips_ou - 0.5) * sg) if tips_ou is not None else 0.0}
            f["diverge"] = f["sharp_mv"] - f["hk_mv"]
            f["low_water"] = 1.0 if o < 1.85 else 0.0
            f["water_fav"] = 1.0 if o < (y if i == 0 else x) - 1e-9 else 0.0     # 馬會收水低過另一邊 = 市場偏向
            lure, why = lure_score(f)
            f["lure_s"] = lure / 100.0                          # 交互特徵：俾 ML 學「表面抵但聰明錢反走」
            f["trap_x"] = max(f["gap"], 0.0) * max(-f["sharp_mv"], 0.0) * 10
            out["sides"][sd] = {"w": w, "p": p, "l": l, "odds": o, "q_m": qm, "q_hk": q_hk[i], "f": f,
                                "lure": lure, "why": why, "ev": ev(w, l, o)}
        # 其他馬會線 (揀最抵嗰條)
        for Lx, a1, a2, mn in lines:
            sd2 = _side_ah(model, Lx, a1, a2) if kind == "AH" else _side_ou(model, Lx, a1, a2)
            for k2, (w, p, l, o) in sd2.items():
                out["all"].append((ev(w, l, o), k2, Lx, o, mn))
        r["markets"][kind] = out
    return r


# ---------------- 時序特徵 (馬會盤口走勢) ----------------
# 來源：Tipsme /odds/hkjc 歷史 (每場 1 次) + 你自己用選項 1/2 時儲落嘅馬會快照 (免費)
TS_LOCK_WATER = 1.85            # 歐洲盤 1.85 = 香港水位 0.85


def _utc(s):
    import re
    if not s:
        return None
    try:
        d = datetime.fromisoformat(re.sub(r"\.\d+", "", str(s)).replace("Z", "+00:00"))
        return d if d.tzinfo else d.astimezone()
    except ValueError:
        return None


def tm_series(con, hkjc_id, hist):
    """回傳 {'ah': [(t, 主隊線, 主, 客)], 'ou': [(t, 線, 大, 細)], 'x': [(t, 主, 和, 客)]}，按時間排"""
    ser = {"ah": [], "ou": [], "x": []}
    d = (hist or {}).get("data") or {}
    for it in d.get("handicap") or []:
        L = parse_hdc_line(str(it.get("homeLine") or "").strip("[]"))
        h, a, t = to_float(it.get("home")), to_float(it.get("away")), _utc(it.get("recordedUtc"))
        if None not in (L, h, a, t):
            ser["ah"].append((t, L, h, a))
    grp = defaultdict(list)                       # 大細每個時間點有幾條線，揀最平衡嗰條做主線
    for it in d.get("overUnder") or []:
        L, o, u, t = parse_hdc_line(it.get("line")), to_float(it.get("over")), to_float(it.get("under")), _utc(it.get("recordedUtc"))
        if None not in (L, o, u, t):
            grp[t.replace(second=0, microsecond=0)].append((t, L, o, u))
    for v in grp.values():
        ser["ou"].append(min(v, key=lambda p: abs(p[2] - p[3])))
    for it in d.get("matchResult") or []:
        h, dr, a, t = (to_float(it.get("home")), to_float(it.get("draw")), to_float(it.get("away")),
                       _utc(it.get("recordedUtc")))
        if None not in (h, dr, a, t):
            ser["x"].append((t, h, dr, a))
    if hkjc_id:
        for ts, hl, hh, ha, xh, xd, xa, ol, oo, ou in con.execute(
                """SELECT ts, hdc_line, hdc_h, hdc_a, had_h, had_d, had_a, hil_line, hil_o, hil_u
                   FROM snap WHERE match_id=?""", (str(hkjc_id),)):
            t = _utc(ts)
            if not t:
                continue
            if None not in (hl, hh, ha):
                ser["ah"].append((t, hl, hh, ha))
            if None not in (ol, oo, ou):
                ser["ou"].append((t, ol, oo, ou))
            if None not in (xh, xd, xa):
                ser["x"].append((t, xh, xd, xa))
    for k in ser:
        ser[k].sort(key=lambda p: p[0])
    return ser


def _at(pts, t):
    out = None
    for p in pts:
        if p[0] <= t:
            out = p
        else:
            break
    return out


def _s1x2(p):
    try:
        ph, pd, pa = devig_power([p[1], p[2], p[3]])
        m, _ = fit_model(ph, pd, pa, None, step=0.2)
        return m.lh - m.la
    except Exception:
        return None


def tm_traj_feats(r, ser, as_of=None):
    """將走勢變成每邊嘅時序特徵；資料唔夠就 None (訓練時當中性處理)"""
    k = parse_kick(r["meta"].get("kickoffUtc") or "")
    if not k:
        return
    now = datetime.now(timezone.utc)
    as_of = min(as_of or now, k)
    late = as_of >= k - timedelta(minutes=5)
    after_lu = as_of >= k - timedelta(minutes=45)
    T = r["cons"]["T"]
    info = {}
    for kind, key in (("AH", "ah"), ("OU", "ou")):
        mk = r["markets"].get(kind)
        if not mk:
            continue
        pts = [p for p in ser.get(key) or [] if p[0] <= as_of]
        info[kind] = (len(pts), (pts[-1][0] - pts[0][0]).total_seconds() / 3600 if len(pts) > 1 else 0.0)
        x12_div = None
        if kind == "AH" and len(pts) >= 2:
            xs = [p for p in ser.get("x") or [] if p[0] <= as_of]
            if len(xs) >= 2:
                s0, s1 = _s1x2(xs[0]), _s1x2(xs[-1])
                try:
                    a0 = implied_supremacy_from_ah(T, pts[0][1], devig_power([pts[0][2], pts[0][3]])[0])
                    a1 = implied_supremacy_from_ah(T, pts[-1][1], devig_power([pts[-1][2], pts[-1][3]])[0])
                except Exception:
                    a0 = a1 = None
                if None not in (s0, s1, a0, a1):
                    x12_div = (s1 - s0) - (a1 - a0)
        for i, (sd, x) in enumerate(mk["sides"].items()):
            sg = 1 if i == 0 else -1
            f = x["f"]
            f["x12_ah_div"] = sg * x12_div if x12_div is not None else None
            if len(pts) < 2:
                f["lock_h"] = f["late_spike"] = f["post_lu"] = None
                continue
            j = 2 + i                                   # 主/大 = index 2，客/細 = index 3
            lock = 0.0
            for a, b in zip(pts, pts[1:] + [(as_of,)]):
                if a[j] <= TS_LOCK_WATER:
                    lock += (b[0] - a[0]).total_seconds() / 3600
            f["lock_h"] = min(lock, 72.0)
            f["late_spike"] = None
            if late:
                p60, pk = _at(pts, k - timedelta(minutes=60)), _at(pts, k)
                if p60 and pk:
                    f["late_spike"] = (pk[j] - p60[j]) if abs(pk[1] - p60[1]) < 1e-9 else 0.0
            f["post_lu"] = None
            if after_lu:
                a, b = _at(pts, k - timedelta(minutes=60)), _at(pts, k - timedelta(minutes=45))
                if a and b and abs(a[1] - b[1]) < 1e-9:
                    f["post_lu"] = b[j] - a[j]
    r["ts_info"] = info


# ---------------- 機器學習：市場機率做固定 offset + 誘盤偵測 ----------------
ML_C = 0.075                                        # 等同 sklearn C = 0.075 (λ ≈ 13)，重度收縮
ML_RES = {"AH": ("line_adv", "gap", "x12_ah_div", "lure_s", "lock_h", "late_spike", "post_lu"),
          "OU": ("line_adv", "gap", "sharp_mv", "lure_s", "lock_h", "late_spike", "post_lu")}
ML_TRAP = ("lure_s", "line_adv", "gap", "sharp_mv", "diverge", "x12_ah_div", "lock_h", "late_spike", "post_lu",
           "disp")
ML_MONO = {"x12_ah_div": 1, "lure_s": -1, "line_adv": -1, "lock_h": 1}      # 殘差模型：符號鎖死
TRAP_MONO = {"lure_s": 1, "line_adv": 1, "x12_ah_div": -1, "lock_h": -1}    # 誘盤模型 (目標 = 輸盤)
TRAP_TH = 0.65
WF_MIN, WF_STEP, WF_ROLL = 40, 10, 100              # 最少 40 場先開始 walk-forward；每 10 場重新訓練
ML_UNLOCK, ML_W_LO, ML_W_HI, ML_W_FULL = 300, 0.20, 0.35, 800
TRAP_MIN_FLAG, TRAP_PRIOR, TRAP_PEN_CAP = 15, 20, 0.8
ML_FEAT_NAME.update({"x12_ah_div": "獨贏 vs 亞盤背馳", "lock_h": "低水鎖盤時數", "late_spike": "臨場升水 (盤口唔退)",
                     "post_lu": "開陣後 15 分鐘水位變化"})


def tm_cand(f):
    """市場明顯偏向呢邊 (低水 / 資金湧入 / 馬會偏離主流) → 誘盤候選"""
    g = lambda k: f.get(k) or 0.0
    if g("water_fav") < 1:
        return False
    return (g("low_water") >= 1 or g("all_mv") >= 0.08 or g("hk_mv") >= 0.08 or g("lock_h") >= 2
            or (g("disp") >= 0.15 and g("line_adv") > 0))


def cfit(X, y, off=None, signs=None, intercept=False, lam=1 / ML_C, iters=60):
    """L2 logistic (座標下降)，可加固定 offset 同埋係數正負號限制 (monotonic)"""
    n = len(X)
    d = len(X[0]) if X else 0
    mu, sd = [], []
    for j in range(d):
        v = [x[j] for x in X if x[j] is not None]
        m = sum(v) / len(v) if v else 0.0
        s = math.sqrt(sum((a - m) ** 2 for a in v) / len(v)) if len(v) > 1 else 0.0
        mu.append(m)
        sd.append(s if s > 1e-9 else 0.0)
    Z = [[(x[j] - mu[j]) / sd[j] if (x[j] is not None and sd[j]) else 0.0 for j in range(d)] for x in X]
    eta = list(off) if off else [0.0] * n
    b, b0 = [0.0] * d, 0.0
    if intercept and n:
        b0 = _logit(clamp(sum(y) / n, 0.02, 0.98))
        eta = [e + b0 for e in eta]
    signs = signs or {}
    for _ in range(iters):
        mx = 0.0
        if intercept:
            ps = [_sig(e) for e in eta]
            st = sum(p - t for p, t in zip(ps, y)) / (sum(p * (1 - p) for p in ps) + 1e-9)
            b0 -= st
            eta = [e - st for e in eta]
            mx = abs(st)
        for j in range(d):
            if not sd[j]:
                continue
            g, h = lam * b[j], lam
            for e, t, z in zip(eta, y, Z):
                p = _sig(e)
                g += (p - t) * z[j]
                h += p * (1 - p) * z[j] * z[j]
            nb = b[j] - g / h
            if signs.get(j) == 1 and nb < 0:
                nb = 0.0
            elif signs.get(j) == -1 and nb > 0:
                nb = 0.0
            dl = nb - b[j]
            if dl:
                eta = [e + dl * z[j] for e, z in zip(eta, Z)]
                b[j] = nb
                mx = max(mx, abs(dl))
        if mx < 1e-6:
            break
    return {"b": b, "b0": b0, "mu": mu, "sd": sd, "n": n}


def cpred(fit, xs):
    """回傳 logit 修正值 (唔包 offset)"""
    s = fit["b0"]
    for v, bj, m, sdv in zip(xs, fit["b"], fit["mu"], fit["sd"]):
        if v is not None and sdv:
            s += bj * (v - m) / sdv
    return s


def _ll(p, t):
    p = clamp(p, 1e-6, 1 - 1e-6)
    return -(t * math.log(p) + (1 - t) * math.log(1 - p))


def ml_rows(con, market):
    import json
    out = []
    for fj, qm, y, pnl, tid, lure, kick in con.execute(
            """SELECT feats, q_m, y, pnl, tm_id, lure, kick FROM tm_samples
               WHERE market=? AND y IS NOT NULL AND q_m IS NOT NULL""", (market,)):
        f = json.loads(fj)
        out.append({"f": f, "q": clamp(qm, 0.02, 0.98), "y": y, "pnl": pnl or 0.0, "tid": tid,
                    "lure": lure or 0.0, "kick": kick or ""})
    out.sort(key=lambda r_: (r_["kick"], r_["tid"]))
    return out


def _fit_res(rows, market):
    fs = ML_RES[market]
    return cfit([[r_["f"].get(k) for k in fs] for r_ in rows], [r_["y"] for r_ in rows],
                off=[_logit(r_["q"]) for r_ in rows], signs={j: ML_MONO[k] for j, k in enumerate(fs) if k in ML_MONO})


def _fit_trap(rows):
    c = [r_ for r_ in rows if tm_cand(r_["f"])]
    ys = [1.0 if r_["y"] < 0.5 else 0.0 for r_ in c]
    if len(c) < 20 or not (0 < sum(ys) < len(ys)):
        return None
    return cfit([[r_["f"].get(k) for k in ML_TRAP] for r_ in c], ys, intercept=True,
                signs={j: TRAP_MONO[k] for j, k in enumerate(ML_TRAP) if k in TRAP_MONO})


def ml_walk(rows, market):
    """Walk-forward (擴張窗口)：只用之前嘅比賽訓練，預測下一批；冇未來資料洩漏"""
    order = []
    for r_ in rows:
        if r_["tid"] not in order:
            order.append(r_["tid"])
    idx = {t: i for i, t in enumerate(order)}
    oos = []
    for start in range(WF_MIN, len(order), WF_STEP):
        tr = [r_ for r_ in rows if idx[r_["tid"]] < start]
        te = [r_ for r_ in rows if start <= idx[r_["tid"]] < start + WF_STEP]
        fr, ft = _fit_res(tr, market), _fit_trap(tr)
        base_trap = sum(1.0 for r_ in tr if tm_cand(r_["f"]) and r_["y"] < 0.5) / max(
            1, sum(1 for r_ in tr if tm_cand(r_["f"])))
        for r_ in te:
            d = cpred(fr, [r_["f"].get(k) for k in ML_RES[market]])
            cand = tm_cand(r_["f"])
            pt = _sig(cpred(ft, [r_["f"].get(k) for k in ML_TRAP])) if (ft and cand) else None
            oos.append({"i": idx[r_["tid"]], "q": r_["q"], "y": r_["y"], "d": d, "pt": pt, "cand": cand,
                        "bt": base_trap, "pnl": r_["pnl"]})
    return order, oos


def _wf_delta(oos, lo, hi, w=1.0):
    sub = [o for o in oos if lo <= o["i"] < hi]
    if not sub:
        return None
    return sum(_ll(_sig(_logit(o["q"]) + w * o["d"]), o["y"]) - _ll(o["q"], o["y"]) for o in sub) / len(sub)


ML_SUSPEND = [False]


def ml_state(con, market):
    """訓練 + 驗證 (有新賽果先重算，結果存喺資料庫)"""
    import json
    if ML_SUSPEND[0]:
        return {"n_match": 0, "res": None, "trap": None, "w": 0.0, "pen": 0.0}
    sig = con.execute("SELECT COUNT(*), COALESCE(SUM(y), 0) FROM tm_samples WHERE market=? AND y IS NOT NULL",
                      (market,)).fetchone()
    key = f"ml_state:{market}:v{TM_FEAT_VER}"
    stamp = sig[0] * 1000 + round(sig[1], 2)
    c = ML_CACHE.get(key)
    if c and c["stamp"] == stamp:
        return c
    row = con.execute("SELECT ts, body FROM tm_cache WHERE k=?", (key,)).fetchone()
    if row and abs(row[0] - stamp) < 1e-6:
        st = json.loads(row[1])
        ML_CACHE[key] = st
        return st
    rows = ml_rows(con, market)
    st = {"stamp": stamp, "n_rows": len(rows), "n_match": len({r_["tid"] for r_ in rows}), "res": None,
          "trap": None, "w": 0.0, "pen": 0.0}
    if st["n_match"] >= WF_MIN:
        if st["n_match"] >= 150:
            print(f"  (重新訓練{'亞盤' if market == 'AH' else '大細'}模型，{st['n_match']} 場，請稍等…)")
        order, oos = ml_walk(rows, market)
        M = len(order)
        st["res"], st["trap"] = _fit_res(rows, market), _fit_trap(rows)
        st["oos_n"] = len({o["i"] for o in oos})
        st["cum"] = _wf_delta(oos, 0, M)
        checks = [_wf_delta(oos, e - WF_ROLL, e) if e - WF_ROLL >= WF_MIN else None for e in (M, M - 10, M - 20)]
        st["roll"] = checks[0]
        st["consistent"] = all(x is not None and x < 0 for x in checks)
        if M >= ML_UNLOCK and st["consistent"]:
            st["w"] = ML_W_LO + (ML_W_HI - ML_W_LO) * min(1.0, (M - ML_UNLOCK) / (ML_W_FULL - ML_UNLOCK))
        st["roll_w"] = _wf_delta(oos, M - WF_ROLL, M, st["w"]) if st["w"] else None
        # 誘盤偵測：樣本外 P(誘盤) > 0.65 嗰批，實際贏面比市場預期低幾多 → 收縮後做懲罰
        cands = [o for o in oos if o["pt"] is not None]
        flag = [o for o in cands if o["pt"] > TRAP_TH]
        st["trap_cand"], st["trap_flag"] = len(cands), len(flag)
        if cands:
            st["trap_ll"] = (sum(_ll(o["pt"], 1.0 if o["y"] < 0.5 else 0.0) for o in cands) / len(cands),
                             sum(_ll(o["bt"], 1.0 if o["y"] < 0.5 else 0.0) for o in cands) / len(cands))
        if flag:
            qb = sum(o["q"] for o in flag) / len(flag)
            yb = sum(o["y"] for o in flag) / len(flag)
            st["flag_stats"] = (yb, qb, sum(o["pnl"] for o in flag) / len(flag))
            if len(flag) >= TRAP_MIN_FLAG and st.get("trap_ll") and st["trap_ll"][0] < st["trap_ll"][1]:
                shr = (yb * len(flag) + TRAP_PRIOR * qb) / (len(flag) + TRAP_PRIOR)
                st["pen"] = clamp(_logit(clamp(shr, 0.02, 0.98)) - _logit(qb), -TRAP_PEN_CAP, 0.0)
    con.execute("INSERT OR REPLACE INTO tm_cache VALUES (?,?,?)", (key, stamp, json.dumps(st)))
    con.commit()
    ML_CACHE[key] = st
    return st


def ml_similar(con, market, f, exclude=None, k=15):
    fs = ML_RES[market]
    rows = [r_ for r_ in ml_rows(con, market) if r_["tid"] != str(exclude)]
    if len(rows) < 10:
        return None
    fit = cfit([[r_["f"].get(x) for x in fs] for r_ in rows], [0.0] * len(rows), iters=0)
    z = lambda ff: [((ff.get(x) - m) / s) if (ff.get(x) is not None and s) else 0.0
                    for x, m, s in zip(fs, fit["mu"], fit["sd"])]
    v = z(f)
    dist = sorted((math.dist(z(r_["f"]), v), i) for i, r_ in enumerate(rows))
    near = [rows[i] for _, i in dist[:min(k, len(rows))]]
    return {"n": len(near), "win": sum(r_["y"] for r_ in near) / len(near),
            "exp": sum(r_["q"] for r_ in near) / len(near), "roi": sum(r_["pnl"] for r_ in near) / len(near)}


# ---------------- 結論 + 儲存 ----------------
def tm_verdict(con, r):
    for kind, mk in r["markets"].items():
        st = ml_state(con, kind)
        for sd, x in mk["sides"].items():
            f = x["f"]
            d = cpred(st["res"], [f.get(k) for k in ML_RES[kind]]) if st.get("res") else 0.0
            pt = _sig(cpred(st["trap"], [f.get(k) for k in ML_TRAP])) if (st.get("trap") and tm_cand(f)) else None
            pen = st["pen"] if (pt is not None and pt > TRAP_TH) else 0.0
            x["delta"], x["p_trap"], x["pen"] = d, pt, pen
            x["ml_adj"] = st["w"] * d + pen                  # 市場 logit 固定 (係數 1)，只加細修正
            x["q_ml"] = _sig(_logit(clamp(x["q_m"], 0.02, 0.98)) + x["ml_adj"])
            nw = 1 - x["p"]
            x["ev_ml"] = ev(x["q_ml"] * nw, (1 - x["q_ml"]) * nw, x["odds"])
            x["edge"] = (x["q_ml"] - x["q_hk"]) * 100
            x["sim"] = ml_similar(con, kind, x["f"], exclude=r["meta"]["id"])
        best = max(mk["sides"], key=lambda k: mk["sides"][k]["ev_ml"])
        b = mk["sides"][best]
        lured = [k for k, v in mk["sides"].items()
                 if (v["lure"] >= TM_LURE_WARN and v["f"]["gap"] > 0) or (v["p_trap"] or 0) > TRAP_TH]
        grade = next((g for th, g in LIVE_LEAN_GRADES if b["edge"] >= th), None)
        if b["ev_ml"] >= 0.03 and best not in lured and b["f"]["sharp_mv"] >= -0.03:
            tag = "STAR"
        elif b["ev_ml"] >= 0.005 and best not in lured:
            tag = "LEAN"
        elif lured:
            tag = "TRAP"
        else:
            tag = "WATCH"
        if b["sim"] and b["sim"]["n"] >= 10 and b["sim"]["roi"] < -0.15 and tag in ("STAR", "LEAN"):
            tag = "WATCH"                                   # 相似盤路以往輸得多 → 降級
        mk.update({"best": best, "tag": tag, "grade": grade if tag in ("STAR", "LEAN") else None, "lured": lured})


def tm_save_samples(con, r, src="live", keep_pick=False):
    import json
    meta = r["meta"]
    now = datetime.now().isoformat(timespec="seconds")
    for kind, mk in r["markets"].items():
        for sd, x in mk["sides"].items():
            old = con.execute("SELECT y, pnl, pick, grade FROM tm_samples WHERE tm_id=? AND market=? AND side=?",
                              (str(meta["id"]), kind, sd)).fetchone()
            pick = old[2] if (keep_pick and old) else ("AVOID" if sd in mk["lured"] else
                    (mk["tag"] if sd == mk["best"] and mk["tag"] in ("STAR", "LEAN") else ""))
            con.execute("INSERT OR REPLACE INTO tm_samples VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (str(meta["id"]), kind, sd, now, meta.get("kickoffUtc"), meta.get("hkjc_id"),
                         meta.get("front_id"), meta["home"]["name"], meta["away"]["name"], mk["line"], x["odds"],
                         x["q_m"], x["q_hk"], json.dumps(x["f"]), x["lure"], pick,
                         (old[3] if (keep_pick and old) else mk.get("grade")) or "",
                         old[0] if old else None, old[1] if old else None, src, TM_FEAT_VER))
    con.commit()


def _win_frac(kind, line, hg, ag, side):
    w = l = 0
    for h in split_line(line):
        if kind == "AH":
            x = (hg - ag + h) if side == "H" else -(hg - ag + h)
        else:
            x = (hg + ag - h) if side == "O" else (h - hg - ag)
        if x > 1e-9:
            w += 1
        elif x < -1e-9:
            l += 1
    return w / (w + l) if w + l else None


def tm_label(con, fetch=True):
    """用馬會賽果幫已完場樣本加標籤 (y = 贏面, pnl = 每 $1 盈虧)"""
    rows = con.execute("""SELECT DISTINCT hkjc_id, kick FROM tm_samples
                          WHERE y IS NULL AND hkjc_id IS NOT NULL AND hkjc_id != ''""").fetchall()
    now = datetime.now().astimezone()
    need = [(h, parse_kick(k)) for h, k in rows if parse_kick(k) and (now - parse_kick(k)).total_seconds() > 2.5 * 3600]
    have = {x[0] for x in con.execute("SELECT match_id FROM results")}
    miss = [(h, k) for h, k in need if h not in have]
    if fetch and miss:
        try:
            start = (min(k for _, k in miss) - timedelta(days=1)).strftime("%Y-%m-%d")
            data = HKJCFootball().fetch_results(start_date=start, end_date=now.strftime("%Y-%m-%d"))
            ids = {h for h, _ in miss}
            for m in data.get("matches") or []:
                if str(m.get("id")) in ids:
                    ft = next((x for x in m.get("results") or [] if x.get("resultType") == 1 and x.get("stageId") == 5), None)
                    if ft and isinstance(ft.get("homeResult"), int) and ft["homeResult"] >= 0:
                        save_result(con, str(m["id"]), ft["homeResult"], ft["awayResult"], "hkjc")
        except Exception as e:
            print(f"  (下載馬會賽果失敗: {e})")
    n = 0
    for tid, kind, sd, line, odds, hid in con.execute(
            "SELECT tm_id, market, side, line, odds, hkjc_id FROM tm_samples WHERE y IS NULL").fetchall():
        res = con.execute("SELECT hg, ag FROM results WHERE match_id=?", (hid,)).fetchone()
        if not res:
            continue
        y = _win_frac(kind, line, res[0], res[1], sd)
        pnl = settle_bet("HIL" if kind == "OU" else "HDC", line, res[0], res[1], sd, odds)
        con.execute("UPDATE tm_samples SET y=?, pnl=? WHERE tm_id=? AND market=? AND side=?",
                    (y if y is not None else 0.5, pnl, tid, kind, sd))
        n += 1
    con.commit()
    return n


def tm_rebuild(con, force=False):
    """特徵版本更新時，用 tm_raw 入面全部原始數據重新計特徵 (保留賽果標籤)"""
    row = con.execute("SELECT value FROM settings WHERE key='tm_feat_ver'").fetchone()
    if not force and row and int(row[0]) == TM_FEAT_VER:
        return 0
    n = 0
    ML_SUSPEND[0] = True                    # 重算期間唔訓練 (避免用一半新一半舊嘅特徵)
    for tid, kick, lg, home, away, hid, fid in con.execute(
            "SELECT tm_id, kick, league, home, away, hkjc_id, front_id FROM tm_matches").fetchall():
        meta = {"id": tid, "kickoffUtc": kick, "competition": {"name": lg}, "home": {"name": home},
                "away": {"name": away}, "hkjc_id": hid, "front_id": fid}
        k = parse_kick(kick)
        before = k.astimezone().isoformat(timespec="seconds")[:19] if k else None
        odds, ots = tm_raw_latest(con, tid, "odds", before, with_ts=True)
        if not odds:
            odds, ots = tm_raw_latest(con, tid, "odds", with_ts=True)
        if not odds or not odds.get("data"):
            continue
        extras = {x: tm_raw_latest(con, tid, x) for x in ("betfair", "tips")}
        try:
            r = tm_analyse(meta, odds["data"], tm_raw_latest(con, tid, "lineups"),
                           {k_: v for k_, v in extras.items() if v}, tm_raw_latest(con, tid, "hkjc"))
        except Exception:
            continue
        if r:
            tm_traj_feats(r, tm_series(con, hid, tm_raw_latest(con, tid, "hkjc_hist")), ots)
            tm_verdict(con, r)
            src = con.execute("SELECT src FROM tm_samples WHERE tm_id=? LIMIT 1", (tid,)).fetchone()
            tm_save_samples(con, r, src[0] if src else "rebuild", keep_pick=True)
            n += 1
    ML_SUSPEND[0] = False
    con.execute("INSERT OR REPLACE INTO settings VALUES ('tm_feat_ver', ?)", (float(TM_FEAT_VER),))
    con.execute("DELETE FROM tm_cache WHERE k LIKE 'ml_state:%'")
    con.commit()
    ML_CACHE.clear()
    return n


# ---------------- 顯示 ----------------
SIDE_TXT = {"H": "主", "A": "客", "O": "大", "U": "細"}
TAG_TXT = {"STAR": "★ 值博", "LEAN": "傾向", "TRAP": "⚠ 誘盤嫌疑", "WATCH": "觀望"}


def fmt_ou(L):
    return "/".join(f"{p:g}" for p in split_line(L)) if L is not None else "-"


def _fmt_ah_cn(L):
    return f"主 {fmt_line(L)}" if L is not None else "-"


def _mvtxt(v, kind):
    if abs(v) < 0.02:
        return "冇乜郁"
    if kind == "AH":
        return f"向{'主' if v > 0 else '客'}隊 {abs(v):.2f} 球"
    return f"{'大' if v > 0 else '細'} {abs(v):.2f} 球"


def tm_print(con, r):
    meta = r["meta"]
    k = parse_kick(meta.get("kickoffUtc") or "")
    kt = k.astimezone(datetime.now().astimezone().tzinfo).strftime("%m-%d %H:%M") if k else "?"
    header(f"{meta.get('front_id') or ''} {meta['home']['name']} vs {meta['away']['name']}  "
           f"({(meta.get('competition') or {}).get('name', '')} {kt})")
    c, mvs = r["cons"], r["moves"]
    print(f"【市場共識】{c['n']} 間公司 (平博×3、皇冠×2.5、365×2 加權)")
    print(f"  主流亞盤 {_fmt_ah_cn(c['ah_main'])}，公平盤 {_fmt_ah_cn(fair_line(r['model']))}；"
          f"預期淨勝 {c['s']:+.2f} 球 (分歧 ±{c['s_sd']:.2f})")
    print(f"  主流大細 {fmt_ou(c['ou_main'])}，公平大細 {fmt_ou(fair_total_line(r['model']))}；"
          f"預期總入球 {c['T']:.2f} (分歧 ±{c['T_sd']:.2f})")
    print("【主要公司 初盤 → 即時】")
    for bid in (17, 3, 4, TM_HKJC):
        o, cl = r["books_o"].get(bid) or {}, r["books_c"].get(bid) or {}
        if not cl:
            continue
        ah = lambda b: f"{fmt_line(b['ah'][0])} {b['ah'][1]:.2f}/{b['ah'][2]:.2f}" if "ah" in b else "-"
        ou = lambda b: f"{fmt_ou(b['ou'][0])} {b['ou'][1]:.2f}/{b['ou'][2]:.2f}" if "ou" in b else "-"
        print(f"  {TM_BOOK_NAME.get(bid, bid):<4} 亞盤 {ah(o)} → {ah(cl)}   大細 {ou(o)} → {ou(cl)}")
    print(f"【資金流向】聰明錢 {_mvtxt(mvs['sharp'][0], 'AH')}、{_mvtxt(mvs['sharp'][1], 'OU')} ｜ "
          f"馬會 {_mvtxt(mvs['hk'][0], 'AH')}、{_mvtxt(mvs['hk'][1], 'OU')}")
    lu = r["lineup"]
    if not lu and r.get("lu_asked"):
        print("【陣容】未公佈 (通常開賽前約 1 小時先有，嗰陣再查會準啲)")
    if lu:
        print(f"【陣容】{'已確認' if lu['confirmed'] else '預測'}")
        for nm, t in (("主", lu["home"]), ("客", lu["away"])):
            if not t:
                continue
            rot = f"，正選平均 {t['st_avg']:.2f} vs 最強 11 人 {t['top_avg']:.2f}" if t["rot"] is not None else ""
            ab = "、".join(f"{a[0]}({a[1] or '?'}{'/' + format(a[3], '.1f') if a[3] else ''}:{a[2]})"
                          for a in t["abs"][:5])
            print(f"  {nm} {t['formation'] or '?'}{rot}")
            if ab:
                print(f"     缺陣：{ab}{' …' if len(t['abs']) > 5 else ''}")
        if abs(lu["adj"]) >= 0.01:
            print(f"  陣容修正：{'主' if lu['adj'] > 0 else '客'}隊 +{abs(lu['adj']):.2f} 球")
    if r.get("bf"):
        print(f"【Betfair 成交】主 {r['bf'][0] * 100:.0f}% / 客 {r['bf'][1] * 100:.0f}%")
    for kind, nm in (("AH", "馬會亞盤"), ("OU", "馬會大細")):
        mk = r["markets"].get(kind)
        if not mk:
            continue
        lt = fmt_line(mk["line"]) if kind == "AH" else fmt_ou(mk["line"])
        print(f"【{nm} {lt}】")
        for sd, x in mk["sides"].items():
            ml = f"，ML 修正後 {x['q_ml'] * 100:.1f}%" if abs(x["ml_adj"]) > 1e-9 else ""
            pt = ""
            if x.get("p_trap") is not None:
                pt = f"  誘盤機率 {x['p_trap'] * 100:.0f}%" + (
                    f" (> {TRAP_TH * 100:.0f}%，已扣 {(x['q_m'] - _sig(_logit(clamp(x['q_m'], 0.02, 0.98)) + x['pen'])) * 100:.1f} 個百分點)"
                    if x["pen"] else (" ⚠" if x["p_trap"] > TRAP_TH else ""))
            print(f"  {SIDE_TXT[sd]} @{x['odds']:.2f}  市場贏面 {x['q_m'] * 100:.1f}%{ml} vs 馬會 {x['q_hk'] * 100:.1f}%"
                  f"  EV {x['ev_ml'] * 100:+.1f}%  誘盤分 {x['lure']:.0f}{pt}")
            tsx = tm_ts_text(x["f"])
            if tsx:
                print(f"     走勢：{tsx}")
            if x["why"]:
                print(f"     {'；'.join(x['why'])}")
            if x["sim"]:
                s = x["sim"]
                print(f"     相似盤路 {s['n']} 場：贏面 {s['win'] * 100:.0f}% (模型預期 {s['exp'] * 100:.0f}%)，"
                      f"ROI {s['roi'] * 100:+.0f}%")
        best_alt = max(mk["all"], key=lambda t: t[0]) if mk["all"] else None
        if best_alt and not best_alt[4] and best_alt[0] > mk["sides"][mk["best"]]["ev"] + 0.01:
            lt2 = fmt_line(best_alt[2]) if kind == "AH" else fmt_ou(best_alt[2])
            print(f"  其他線最抵：{SIDE_TXT[best_alt[1]]} {lt2} @{best_alt[3]:.2f} (EV {best_alt[0] * 100:+.1f}%，未計 ML)")
        b = mk["sides"][mk["best"]]
        g = f" ({mk['grade']} 級)" if mk["grade"] else ""
        txt = {"STAR": f"★ 值博：{SIDE_TXT[mk['best']]} @{b['odds']:.2f}{g}",
               "LEAN": f"傾向：{SIDE_TXT[mk['best']]} @{b['odds']:.2f}{g}",
               "TRAP": f"⚠ 誘盤嫌疑：{'、'.join(SIDE_TXT[s] for s in mk['lured'])} 表面抵，避開",
               "WATCH": f"觀望 (最好嗰邊 EV {b['ev_ml'] * 100:+.1f}%)"}[mk["tag"]]
        if mk["lured"] and mk["tag"] != "TRAP":
            txt += f"；避開 {'、'.join(SIDE_TXT[s] for s in mk['lured'])} (誘盤嫌疑)"
        print(f"  ➜ {txt}")
    if r.get("ts_info"):
        print("走勢數據：" + "；".join(f"{'亞盤' if k_ == 'AH' else '大細'} {n_} 個時間點 / {h_:.1f} 小時"
                                    for k_, (n_, h_) in r["ts_info"].items()))
    print("\n學習狀態：" + "；".join(tm_state_text(k_, ml_state(con, k_)) for k_ in ("AH", "OU")))


def tm_ts_text(f):
    out = []
    if f.get("lock_h"):
        out.append(f"低水 (≤0.85) 鎖咗 {f['lock_h']:.1f} 小時")
    if f.get("late_spike"):
        out.append(f"臨場水位 {f['late_spike']:+.2f} (盤口冇退)")
    if f.get("post_lu"):
        out.append(f"開陣後 15 分鐘 {f['post_lu']:+.2f}")
    if f.get("x12_ah_div") is not None and abs(f["x12_ah_div"]) >= 0.05:
        out.append(f"獨贏比亞盤{'更撐' if f['x12_ah_div'] > 0 else '唔跟'}呢邊 {abs(f['x12_ah_div']):.2f} 球")
    return "；".join(out)


def tm_state_text(kind, st):
    nm = "亞盤" if kind == "AH" else "大細"
    n = st.get("n_match", 0)
    if n < WF_MIN:
        return f"{nm} {n} 場已結算 (要 {WF_MIN} 場先開始驗證)"
    t = f"{nm} {n} 場"
    if st["w"]:
        t += f"，ML 權重 {st['w'] * 100:.0f}%"
    elif n < ML_UNLOCK:
        t += f"，ML 權重 0% (要 {ML_UNLOCK} 場 + 連續勝過市場)"
    else:
        t += "，ML 權重 0% (樣本外未持續勝過市場)"
    t += f"，誘盤懲罰 {'啟用' if st['pen'] else '未啟用'}"
    return t


# ---------------- 選項 17：揀場分析 ----------------
def tm_hkjc_data():
    try:
        hdc_list, had_map, hil_map = fetch_all()
    except Exception as e:
        print(f"  (讀取馬會失敗：{e})")
        return [], {}, {}
    allm = list(had_map.values()) + [m for m in hdc_list if m["id"] not in had_map]
    return allm, {m["id"]: m for m in hdc_list}, hil_map


def tm_parse_pick(text, n):
    out = []
    for part in text.replace("，", ",").replace(" ", ",").split(","):
        part = part.strip()
        if "-" in part:
            a, b = part.split("-", 1)
            if a.isdigit() and b.isdigit():
                out += list(range(int(a), int(b) + 1))
        elif part.isdigit():
            out.append(int(part))
    return [i for i in dict.fromkeys(out) if 1 <= i <= n]


def option_tipsme():
    con = db()
    tm_db(con)
    if not tm_key() and os.environ.get("TIPSME_NOAUTH") != "1":
        con.close()
        return
    tm_rebuild(con)
    print("\n" + tm_quota_text(con))
    hk_now = datetime.now().astimezone(timezone(timedelta(hours=8)))
    d = input("日期 YYYY-MM-DD (香港時間；Enter = 今日 + 聽日未開/走地場次)：").strip()
    dates = [d] if d else [hk_now.strftime("%Y-%m-%d"), (hk_now + timedelta(days=1)).strftime("%Y-%m-%d")]
    games, cached, seen = [], True, set()
    for dd in dates:
        try:
            fx, c = tm_get(con, "/matches", {"date": dd, "tz": 480, "locale": "zh-HK"}, ttl=TM_TTL["fixtures"])
        except TmError as e:
            print(f"讀取 {dd} 賽程失敗：{e}")
            continue
        cached = cached and c
        for m in (fx or {}).get("data") or []:
            if m.get("isHkjc", True) and m.get("id") not in seen:
                seen.add(m.get("id"))
                games.append(m)
    now_utc = datetime.now(timezone.utc)
    for m in games:
        k = parse_kick(m.get("kickoffUtc") or "")
        m["_done"] = (m.get("status") in ("finished", "unknown", "ended") and k is not None
                      and (now_utc - k).total_seconds() > 2.5 * 3600)
    if not d:
        games = [m for m in games if not m["_done"]]
    if not games:
        print("搵唔到馬會場次" + ("" if d else " (已完場嘅可以喺選項 18 補充歷史數據)"))
        con.close()
        return
    print(("(用緊快取，冇扣額度) " if cached else "") + tm_quota_text(con))
    allm, hdc_map, hil_map = tm_hkjc_data()
    done = {x[0] for x in con.execute("SELECT DISTINCT tm_id FROM tm_raw WHERE kind='odds'")}
    tz = datetime.now().astimezone().tzinfo
    games.sort(key=lambda m: m.get("kickoffUtc") or "")
    print(f"\n{len(games)} 場馬會賽事：")
    for i, m in enumerate(games, 1):
        hk = tm_map_hkjc(m, allm)
        m["hkjc_id"], m["front_id"] = (hk["id"], hk.get("frontEndId")) if hk else (None, None)
        k = parse_kick(m.get("kickoffUtc") or "")
        st = "走地" if m.get("status") == "live" else ("完場" if m["_done"] else "")
        print(f"  {i:>2}. {k.astimezone(tz).strftime('%m-%d %H:%M') if k else '?':<11} {m['front_id'] or '':<7}"
              f"{(m.get('competition') or {}).get('name', '')[:8]:<8} {m['home']['name']} vs {m['away']['name']}"
              f"  {st}{' ✓已查過' if str(m['id']) in done else ''}")
    pick = tm_parse_pick(input("\n揀邊幾場? (例如 3,5 或 2-4；Enter 取消)：").strip(), len(games))
    if not pick:
        con.close()
        return
    want_lu = input("要埋陣容/傷停? 每場多用 1 次 (Y/n)：").strip().lower() not in ("n", "no")
    want_ts = input("要馬會盤口走勢 (誘盤時序特徵：低水鎖盤、臨場升水、開陣後變化)? 每場多用 1 次 (Y/n)：").strip().lower() not in ("n", "no")
    want_pin = input("要平博讓球完整走勢? 每場多用 1 次 (y/N)：").strip().lower() in ("y", "yes")
    no_plus = con.execute("SELECT value FROM settings WHERE key='tm_no_plus'").fetchone()
    want_plus = False
    if not (no_plus and no_plus[0] == 1):
        want_plus = input("帳戶係 Plus/Pro? 要 AI 深度分析 + 貼士分佈 + Betfair? 每場多用 3 次 (y/N)：").strip().lower() in ("y", "yes")
    cost = len(pick) * (1 + want_lu + want_ts + want_pin + 3 * want_plus)
    left = tm_quota_left(con)
    print(f"最多用 {cost} 次 (快取內嘅唔計)" + (f"，今日剩 {left} 次" if left is not None else ""))
    if left is not None and cost > left and input("額度可能唔夠，照做? (y/N)：").strip().lower() not in ("y", "yes"):
        con.close()
        return
    for i in pick:
        m = games[i - 1]
        tid = str(m["id"])
        con.execute("INSERT OR REPLACE INTO tm_matches VALUES (?,?,?,?,?,?,?,?)",
                    (tid, m.get("kickoffUtc"), (m.get("competition") or {}).get("name"), m["home"]["name"],
                     m["away"]["name"], m.get("hkjc_id"), m.get("front_id"), datetime.now().isoformat(timespec="seconds")))
        try:
            odds, _ = tm_get(con, f"/matches/{tid}/odds", {"locale": "zh-HK"}, ttl=TM_TTL["odds"], raw=(tid, "odds"))
            if not odds or not odds.get("data"):
                print(f"\n{m['home']['name']} vs {m['away']['name']}：未有賠率")
                continue
            lu = None
            if want_lu:
                lu, _ = tm_get(con, f"/matches/{tid}/lineups", {"locale": "zh-HK"}, ttl=TM_TTL["lineups"],
                               raw=(tid, "lineups"))
            extras = {}
            if want_plus:
                for kind, path in (("betfair", "odds/betfair"), ("tips", "analysis/tips-distribution"),
                                   ("ai", "analysis/ai-deep")):
                    try:
                        x, _ = tm_get(con, f"/matches/{tid}/{path}", {"locale": "zh-HK"}, ttl=TM_TTL["extra"],
                                      raw=(tid, kind))
                        if x:
                            extras[kind] = x
                    except TmPlanError:
                        print("  (你嘅方案冇 Plus/Pro 功能，之後唔再問)")
                        con.execute("INSERT OR REPLACE INTO settings VALUES ('tm_no_plus', 1)")
                        con.commit()
                        want_plus = False
                        break
            hist = None
            if want_ts:
                hist, _ = tm_get(con, f"/matches/{tid}/odds/hkjc", {"locale": "zh-HK"}, ttl=TM_TTL["odds"],
                                 raw=(tid, "hkjc_hist"))
            pin_hist = None
            if want_pin:
                pin_hist, _ = tm_get(con, f"/matches/{tid}/odds/hdp/17", {"locale": "zh-HK"}, ttl=TM_TTL["odds"],
                                     raw=(tid, "hdp17"))
        except TmError as e:
            print(f"\n讀取失敗：{e}")
            break
        hk = None
        if m.get("hkjc_id"):
            hk = tm_hk_lines(hdc_map.get(m["hkjc_id"]), hil_map.get(m["hkjc_id"]))
            if hk["ah"] or hk["ou"]:
                tm_save_raw(con, tid, "hkjc", hk)        # 同時保存馬會當刻盤口，日後學習用
        r = tm_analyse(m, odds["data"], lu, extras, hk)
        if not r:
            print(f"\n{m['home']['name']} vs {m['away']['name']}：公司賠率唔夠，分析唔到")
            continue
        r["lu_asked"] = want_lu
        tm_traj_feats(r, tm_series(con, m.get("hkjc_id"), hist))
        tm_verdict(con, r)
        tm_print(con, r)
        if pin_hist:
            tm_print_hist(pin_hist)
        if extras.get("ai"):
            tm_print_ai(extras["ai"])
        tm_save_samples(con, r)
    print("\n" + tm_quota_text(con))
    con.close()


def tm_print_hist(h):
    d = (h or {}).get("data") or {}
    pts = ([d["opening"]] if d.get("opening") else []) + list(d.get("history") or [])
    if not pts:
        return
    tz = datetime.now().astimezone().tzinfo
    print("【平博讓球走勢】")
    last = None
    for p in pts:
        k = parse_kick(p.get("recordedUtc") or "")
        line = p.get("line") or p.get("homeLine") or p.get("handicap") or ""
        cur = (line, p.get("home"), p.get("away"))
        if cur == last:
            continue
        last = cur
        print(f"  {k.astimezone(tz).strftime('%m-%d %H:%M') if k else '?'}  {line}  主 {p.get('home')} / 客 {p.get('away')}")


def tm_print_ai(a):
    d = (a or {}).get("data") or {}
    txt = None
    for k in ("summary", "conclusion", "content", "analysis", "text"):
        if isinstance(d.get(k), str) and d[k].strip():
            txt = d[k].strip()
            break
    if txt:
        print("【Tipsme AI 深度分析 (節錄)】")
        print("  " + txt[:500].replace("\n", " ") + ("…" if len(txt) > 500 else ""))


# ---------------- 選項 18：學習報告 / 補充歷史 ----------------
def tm_report(con):
    header("誘盤學習報告 (Tipsme 多公司數據)")
    print(tm_quota_text(con))
    for kind, nm in (("AH", "亞盤"), ("OU", "大細")):
        tot = con.execute("SELECT COUNT(DISTINCT tm_id) FROM tm_samples WHERE market=?", (kind,)).fetchone()[0]
        rows = ml_rows(con, kind)
        st = ml_state(con, kind)
        nts = sum(1 for r_ in rows if r_["f"].get("lock_h") is not None) // 2
        print(f"\n【{nm}】{tot} 場，已結算 {st['n_match']} 場 (有走勢數據 {nts} 場)")
        if st["n_match"] < WF_MIN:
            print(f"  要 {WF_MIN} 場已結算先開始 walk-forward 驗證")
            continue
        print(f"  Walk-forward 樣本外 {st['oos_n']} 場 (每次只用之前嘅比賽訓練)")
        print(f"  殘差模型 log-loss 差 (ML − 市場，負數 = ML 好啲)：累計 {st['cum']:+.4f}"
              + (f"，最近 {WF_ROLL} 場 {st['roll']:+.4f}" if st.get("roll") is not None else f" (未夠 {WF_ROLL} 場做滾動檢查)"))
        if st["w"]:
            print(f"  ✓ ML 權重 {st['w'] * 100:.0f}% (最近 3 個檢查點都勝過市場)")
        else:
            why = (f"要 {ML_UNLOCK} 場 (而家 {st['n_match']})" if st["n_match"] < ML_UNLOCK
                   else "最近 100 場未持續勝過市場")
            print(f"  ML 權重 0%：{why}。而家只用市場機率 + 誘盤規則")
        if st.get("res"):
            print("  殘差係數 (標準化，正 = 呢種情況嗰邊贏多過市場預期；🔒 = 方向鎖死)：")
            for k, b in sorted(zip(ML_RES[kind], st["res"]["b"]), key=lambda t: -abs(t[1])):
                lock = " 🔒" if k in ML_MONO else ""
                print(f"    {ML_FEAT_NAME.get(k, k):<18} {b:+.3f}{lock}")
        print(f"  誘盤偵測：候選 (市場偏向嗰邊) 樣本外 {st.get('trap_cand', 0)} 次，P(誘盤) > {TRAP_TH * 100:.0f}% 有 {st.get('trap_flag', 0)} 次")
        if st.get("trap_ll"):
            a_, b_ = st["trap_ll"]
            print(f"    log-loss：偵測器 {a_:.4f} vs 基本率 {b_:.4f} ({'有分辨力' if a_ < b_ else '暫時未有分辨力'})")
        if st.get("flag_stats"):
            yb, qb, roi = st["flag_stats"]
            print(f"    被標記嗰批：實際贏面 {yb * 100:.0f}% vs 市場預期 {qb * 100:.0f}%，買咗 ROI {roi * 100:+.0f}%")
        print("    懲罰：" + (f"{st['pen']:+.2f} logit (只用喺 P > {TRAP_TH * 100:.0f}% 嗰邊)" if st["pen"]
                               else f"未啟用 (要 {TRAP_MIN_FLAG} 次樣本外標記、偵測器勝過基本率，而且真係輸多過預期)"))
        lured = [r_ for r_ in rows if r_["lure"] >= TM_LURE_WARN and (r_["f"].get("gap") or 0) > 0]
        if lured:
            win = sum(r_["y"] for r_ in lured) / len(lured)
            exp = sum(r_["q"] for r_ in lured) / len(lured)
            roi = sum(r_["pnl"] for r_ in lured) / len(lured)
            print(f"  規則誘盤分 ≥ {TM_LURE_WARN} 嗰邊 {len(lured)} 次：實際贏面 {win * 100:.0f}% vs 預期 {exp * 100:.0f}%，"
                  f"ROI {roi * 100:+.0f}% (樣本內)")
        for tag in ("STAR", "LEAN"):
            pk = con.execute("""SELECT COUNT(*), AVG(pnl), AVG(y) FROM tm_samples
                                WHERE market=? AND pick=? AND y IS NOT NULL""", (kind, tag)).fetchone()
            if pk[0]:
                print(f"  {TAG_TXT[tag]} {pk[0]} 次：贏面 {pk[2] * 100:.0f}%，ROI {pk[1] * 100:+.1f}%")


def tm_backfill(con):
    """用剩低嘅額度補充已完場比賽 (每場 1 次，連走勢 2 次)，令 ML 快啲有足夠樣本"""
    print("\n" + tm_quota_text(con))
    y = (datetime.now().astimezone(timezone(timedelta(hours=8))) - timedelta(days=1)).strftime("%Y-%m-%d")
    d = input(f"補邊日? (香港時間，Enter = {y})：").strip() or y
    try:
        fx, _ = tm_get(con, "/matches", {"date": d, "tz": 480, "locale": "zh-HK"}, ttl=TM_TTL["past"])
    except TmError as e:
        print(f"讀取賽程失敗：{e}")
        return
    games = [m for m in (fx or {}).get("data") or [] if m.get("isHkjc", True)]
    try:
        dd = datetime.strptime(d, "%Y-%m-%d")
        res = HKJCFootball().fetch_results(start_date=(dd - timedelta(days=1)).strftime("%Y-%m-%d"),
                                           end_date=(dd + timedelta(days=1)).strftime("%Y-%m-%d"))
        hk_res = res.get("matches") or []
    except Exception as e:
        print(f"下載馬會賽果失敗：{e}")
        return
    done = {x[0] for x in con.execute("SELECT DISTINCT tm_id FROM tm_samples")}
    cand = []
    for m in games:
        if str(m["id"]) in done:
            continue
        hk = tm_map_hkjc(m, hk_res)
        if not hk:
            continue
        ft = next((x for x in hk.get("results") or [] if x.get("resultType") == 1 and x.get("stageId") == 5), None)
        if ft and isinstance(ft.get("homeResult"), int) and ft["homeResult"] >= 0:
            m.update({"hkjc_id": str(hk["id"]), "front_id": hk.get("frontEndId"), "ft": (ft["homeResult"], ft["awayResult"])})
            cand.append(m)
    left = tm_quota_left(con)
    print(f"{d}：{len(cand)} 場有馬會賽果、未補過" + (f"；今日剩 {left} 次" if left is not None else ""))
    if not cand:
        return
    want_ts = input("連埋馬會盤口走勢 (訓練時序特徵用)? 每場 2 次而唔係 1 次 (Y/n)：").strip().lower() not in ("n", "no")
    per = 2 if want_ts else 1
    dflt = min(len(cand), max(0, ((left if left is not None else 10) - 3) // per))
    t = input(f"補幾多場? (Enter = {dflt} 場，留返 3 次備用)：").strip()
    n = int(t) if t.isdigit() else dflt
    got = 0
    for m in cand[:n]:
        tid = str(m["id"])
        try:
            odds, _ = tm_get(con, f"/matches/{tid}/odds", {"locale": "zh-HK"}, ttl=TM_TTL["past"], raw=(tid, "odds"))
        except TmError as e:
            print(f"停止：{e}")
            break
        if not odds or not odds.get("data"):
            continue
        con.execute("INSERT OR REPLACE INTO tm_matches VALUES (?,?,?,?,?,?,?,?)",
                    (tid, m.get("kickoffUtc"), (m.get("competition") or {}).get("name"), m["home"]["name"],
                     m["away"]["name"], m["hkjc_id"], m["front_id"], datetime.now().isoformat(timespec="seconds")))
        save_result(con, m["hkjc_id"], m["ft"][0], m["ft"][1], "hkjc")
        hist = None
        if want_ts:
            try:
                hist, _ = tm_get(con, f"/matches/{tid}/odds/hkjc", {"locale": "zh-HK"}, ttl=TM_TTL["past"],
                                 raw=(tid, "hkjc_hist"))
            except TmError as e:
                print(f"  (走勢讀取失敗：{e})")
        r = tm_analyse(m, odds["data"])
        if not r:
            continue
        tm_traj_feats(r, tm_series(con, m["hkjc_id"], hist), parse_kick(m.get("kickoffUtc") or ""))
        tm_verdict(con, r)
        tm_save_samples(con, r, "backfill")
        got += 1
        print(f"  ✓ {m['front_id']} {m['home']['name']} {m['ft'][0]}-{m['ft'][1]} {m['away']['name']}")
    lab = tm_label(con, fetch=False)
    ML_CACHE.clear()
    print(f"補充咗 {got} 場 ({lab} 個樣本加咗賽果)。" + tm_quota_text(con))


def tm_fill_hist(con):
    """為已經有樣本、但未有馬會走勢嘅比賽補返走勢 (每場 1 次)，之後自動重算特徵"""
    rows = con.execute("""SELECT m.tm_id, m.home, m.away, m.kick FROM tm_matches m
                          WHERE NOT EXISTS (SELECT 1 FROM tm_raw r WHERE r.tm_id=m.tm_id AND r.kind='hkjc_hist')
                          ORDER BY m.kick DESC""").fetchall()
    left = tm_quota_left(con)
    print(f"\n{len(rows)} 場未有走勢" + (f"；今日剩 {left} 次" if left is not None else ""))
    if not rows:
        return
    dflt = min(len(rows), max(0, (left if left is not None else 10) - 3))
    t = input(f"補幾多場? (Enter = {dflt}，由最近嗰啲開始，留返 3 次備用)：").strip()
    n = int(t) if t.isdigit() else dflt
    got = 0
    for tid, home, away, _ in rows[:n]:
        try:
            x, _ = tm_get(con, f"/matches/{tid}/odds/hkjc", {"locale": "zh-HK"}, ttl=TM_TTL["past"], raw=(tid, "hkjc_hist"))
        except TmError as e:
            print(f"停止：{e}")
            break
        if x:
            got += 1
            print(f"  ✓ {home} vs {away}")
    if got:
        print(f"補咗 {got} 場，重新計算特徵…")
        tm_rebuild(con, force=True)
    print(tm_quota_text(con))


def option_tipsme_learn():
    con = db()
    tm_db(con)
    tm_rebuild(con)
    n = tm_label(con)
    if n:
        print(f"\n新加咗 {n} 個樣本嘅賽果")
        ML_CACHE.clear()
    print("\n1) 學習報告")
    print("2) 用剩餘額度補充歷史比賽 (每場 1–2 次)")
    print("3) 用全部原始數據重新計算特徵 + 重新學習")
    print("4) 為已有樣本補馬會盤口走勢 (每場 1 次，令時序特徵有數據)")
    c = input("選擇 (Enter = 1)：").strip() or "1"
    if c == "2":
        if tm_key() or os.environ.get("TIPSME_NOAUTH") == "1":
            tm_backfill(con)
    elif c == "4":
        if tm_key() or os.environ.get("TIPSME_NOAUTH") == "1":
            tm_fill_hist(con)
    elif c == "3":
        print(f"重算咗 {tm_rebuild(con, force=True)} 場")
        tm_report(con)
    else:
        tm_report(con)
    con.close()


def main():
    while True:
        print("\n" + "=" * 50)
        print("HKJC 亞盤分析系統 v2")
        print("=" * 50)
        print("1. 全部已開亞盤比賽分析 (EV + 陷阱)")
        print("2. 只顯示價值 / 陷阱場次")
        print("3. 單場詳細 (比分、亞盤階梯、盤口歷史)")
        print("4. 持續監察 (賽前走勢 + 走地 + 半場/全場角球)")
        print("5. 匯出 CSV")
        print("6. SofaScore 陣容 + 球迷投票 (公眾方向)")
        print("7. 手動輸入賽果 (主/客入球)")
        print("8. 自動從馬會下載賽果")
        print("9. 成績報告 (命中率 / ROI / 訊號權重)")
        print("10. 走地分析 (入球盤 + 角球，睇一次)")
        print("11. 記錄投注")
        print("12. 我的投注紀錄 (盈虧 / CLV)")
        print("13. 本金 / 注碼設定")
        print("14. 模型校準 / 偏差檢查")
        print("15. 走地角球成績報告 (自動下載角球賽果)")
        print("16. 入波 / 比數變動追蹤 (VAR 取消、暫停投注)")
        print("17. Tipsme 多公司盤口 + 陣容分析 (自選場次，慳額度)")
        print("18. 誘盤學習報告 / 用剩餘額度補充歷史數據")
        print("0. 離開")
        print("-" * 50)
        choice = input("請選擇: ").strip()
        actions = {"1": show_hkjc_analysis, "2": lambda: show_hkjc_analysis(only_flagged=True),
                   "3": show_detail, "4": monitor, "5": export_csv, "6": option_lineup_auto,
                   "7": option_submit_result, "8": option_fetch_results, "9": option_performance, "10": show_live_analysis,
                   "11": option_log_bet, "12": option_my_bets, "13": option_settings,
                   "14": option_calibration, "15": option_corner_report,
                   "16": option_goal_tracker, "17": option_tipsme, "18": option_tipsme_learn}
        if choice == "0":
            print("Bye!")
            break
        elif choice in actions:
            try:
                actions[choice]()
            except Exception as e:
                print(f"出錯: {e}")
        else:
            print("無效選項")


main()