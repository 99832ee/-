#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
新澳门开奖 + 下注 Telegram 双机器人（v26.18 极速按钮修复版）
修复：同意充值/拒绝/拉黑无反应、BetStore缺confirm/reject、fast_post长连接损坏、parts未定义、启动no_route、2秒内响应
"""

import os, re, io, json, time, gzip, ssl, socket, threading, http.client, random
import urllib.request, urllib.error, urllib.parse
from http.server import HTTPServer, BaseHTTPRequestHandler
from collections import deque
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor, as_completed

try:
    from PIL import Image, ImageDraw, ImageFont
    HAS_PIL = True
except Exception:
    HAS_PIL = False

START_TS = time.time()
RUNNING = True

GRACEFUL_EXIT = threading.Event()
_SHUTDOWN_DONE = threading.Event()
_SHUTTING_DOWN = threading.Lock()
_SHUTDOWN_STARTED = False
EXIT_WAIT_SEC = 3.0

def is_shutting_down():
    return GRACEFUL_EXIT.is_set()

# ==================== 1. 基础配置 ====================
BOTS = {
    "A": {
        "name": "新澳门21:30",
        "title": "新澳門六合彩21:30投注機器人",
        "username": "@aichat8888_bot",
        "token": "9161552313:AAGlK49X7TlMPcZPTA9VkqDALb47LqkS9IY",
        "pool": "A",
    },
    "B": {
        "name": "新澳门22:30",
        "title": "新澳門六合彩22:30投注機器人",
        "username": "@aichat888888_bot",
        "token": "9077202616:AAErcofi_PqRgxZIZJ7qhOg2uwnUWxER00Q",
        "pool": "B",
    },
}
TOKEN_TO_POOL = {BOTS[p]["token"]: p for p in ("A", "B")}

CS_ID = "7568950844"
CS_USERNAME = "cc0549888"
CS_LINK = "https://t.me/cc0549888"
CS_VERIFY_TIP = "⚠️ 请核对仔细客服的用户名 @cc0549888，防止有人冒充客服！"

DEFAULT_GROUPS = {"A": ["-1005712751809"], "B": ["-1005766686564"]}
LEGACY_GROUPS = {"-1005689480402"}

SEAL_IMAGE_URL = "https://s1.tuoguanyun.cn/autoupload/f/r926g/20261219/asGy/2048X1092/IMG_20261219_215155.png"
DRAW_IMAGE_URL = "https://s1.tuoguanyun.cn/autoupload/f/r926g/20261219/EVjK/2844X1440/IMG_20261219_224143.png"

ROOT = os.path.dirname(os.path.abspath(__file__))
DB_FILES = {"A": os.path.join(ROOT, "bet_data_A_v23.json"), "B": os.path.join(ROOT, "bet_data_B_v23.json")}
HISTORY_CACHE_FILES = {"A": os.path.join(ROOT, "history_cache_A.json"), "B": os.path.join(ROOT, "history_cache_B.json")}
LOG_FILE = os.path.join(ROOT, "bot.log")
IMG_CACHE_DIR = os.path.join(ROOT, "img_cache")
IMG_FILE_RE = re.compile(r"/autoupload/[A-Za-z0-9]+/[A-Za-z0-9]+/")
DRAW_IMG_TTL = 600
DRAW_IMG_PRELOAD = 240
DRAW_IMG_STOP = 120
CB_SNAPSHOT_TTL = 900
CB_RESULT_TTL = 120

INIT_BALANCE = 0.0
MIN_DEPOSIT_RMB = 300.0
MIN_WITHDRAW_RMB = 300.0

ODDS = {
    "特码": 48.5, "特大小单双": 2.02, "特肖_马": 9.0, "特肖_其他": 12.0,
    "平特肖_马": 1.80, "平特肖_其他": 2.01, "红波": 2.45, "蓝波": 2.85, "绿波": 2.85,
}
LIANXIAO_ODDS = {2: (4.2, 3.8), 3: (11.5, 9.5), 4: (31.0, 29.8), 5: (100.0, 88.0)}
LIANXIAO_CN = {2: "二连肖", 3: "三连肖", 4: "四连肖", 5: "五连肖"}
SEAL_HM = {"A": (21, 25), "B": (22, 25)}
DRAW_HM = {"A": (21, 34), "B": (22, 34)}
HISTORY_LIMIT = 20
RECORD_LIMIT = 120
_RHI_EXP = ""

# ==================== 2. 工具 / 日志 / 线程池 ====================
BJ_TZ = timezone(timedelta(hours=8))
_log_lock = threading.Lock()
_last_net_log = {}
_SSL_CTX = ssl._create_unverified_context()

PROXY_URL = os.environ.get("TELEGRAM_PROXY", "").strip()
_AUTO_PROXY_CHECKED = False
_AUTO_PROXY_URL = ""
_BG_OPENER = urllib.request.build_opener(urllib.request.HTTPSHandler(context=_SSL_CTX))

try:
    import ackfast as _ackfast_mod
    ackfast = _ackfast_mod
except Exception:
    ackfast = None

def ackfast_is_alive():
    return ackfast is not None

_reply_pool = ThreadPoolExecutor(max_workers=128, thread_name_prefix="reply")
_ack_pool = ThreadPoolExecutor(max_workers=32, thread_name_prefix="ack")
_bg_pool = ThreadPoolExecutor(max_workers=64, thread_name_prefix="bg")
_fetch_pool = ThreadPoolExecutor(max_workers=32, thread_name_prefix="fetch")

TEMP_PWD = {}
TEMP_CHANNEL = {}
TEMP_WITHDRAW = {}

_seen_by_pool = {}
_seen_lock_all = threading.Lock()

def _bucket_key(pool):
    tk = str((BOTS.get(pool) or {}).get("token") or pool)
    return f"{pool}:{tk[-10:]}"

def _get_bucket(pool):
    k = _bucket_key(pool)
    with _seen_lock_all:
        b = _seen_by_pool.get(k)
        if b is None:
            b = {"set": set(), "order": deque(maxlen=20000)}
            _seen_by_pool[k] = b
            if len(_seen_by_pool) > 8:
                for ok0 in list(_seen_by_pool.keys())[:-4]:
                    _seen_by_pool.pop(ok0, None)
        return b

def _iso_bucket(d, pool, factory=None):
    k = str(pool or "?")
    v = d.get(k)
    if v is None:
        v = factory() if factory else {}
        d[k] = v
    return v

ISO_LOCKS = {}
ISO_CFG = {}

def iso_lock(pool):
    return _iso_bucket(ISO_LOCKS, pool, threading.Lock)

def _safe_wait_len(pool):
    for attr in ("_WAIT", "WAIT", "_wait_map", "WAIT_USERS"):
        d = globals().get(attr)
        if isinstance(d, dict):
            v = d.get(str(pool))
            if isinstance(v, dict):
                return len(v)
    return 0

def iso_state_snapshot(pool):
    p = str(pool or "?")
    st = STORES.get(p)
    return {
        "pool": p,
        "bot": (BOTS.get(p) or {}).get("username"),
        "seen": len((_seen_by_pool.get(p) or {}).get("set") or ()),
        "wait_users": _safe_wait_len(p),
        "store_users": len(((st or {}).data or {}).get("users") or {}) if st else 0,
        "store_orders": len(((st or {}).data or {}).get("orders") or {}) if st else 0,
        "file": st.path if st else None,
    }

_seen_lock = threading.Lock()
_seen_cb_ids = {"A": deque(maxlen=5000), "B": deque(maxlen=5000)}
_seen_cb_sets = {"A": set(), "B": set()}
_recent_actions = {"A": {}, "B": {}}
_cb_lock = threading.Lock()

def log_throttle(key, msg, interval=3.0):
    now = time.time()
    last = _last_net_log.get(key, 0)
    if now - last >= interval:
        _last_net_log[key] = now
        log(msg)

def mark_update_once(pool, update_id):
    if not update_id:
        return True
    with _seen_lock:
        bucket = _get_bucket(pool)
        if update_id in bucket["set"]:
            return False
        bucket["set"].add(update_id)
        bucket["order"].append(update_id)
        while len(bucket["order"]) > 20000:
            bucket["set"].discard(bucket["order"].popleft())
        return True

def mark_callback_once(pool, cb_id, uid, chat_id, data, msg_id):
    if cb_id:
        with _cb_lock:
            if cb_id in _seen_cb_sets[pool]:
                return False
            _seen_cb_sets[pool].add(cb_id)
            _seen_cb_ids[pool].append(cb_id)
            while len(_seen_cb_ids[pool]) > 5000:
                _seen_cb_sets[pool].discard(_seen_cb_ids[pool].popleft())
    now = time.time()
    sig = f"{uid}|{chat_id}|{data}|{msg_id}|{int(now * 4)}"
    with _cb_lock:
        if now - _recent_actions[pool].get(sig, 0) < 0.25:
            return False
        _recent_actions[pool][sig] = now
        if len(_recent_actions[pool]) > 3000:
            for k in list(_recent_actions[pool].keys())[:500]:
                if now - _recent_actions[pool].get(k, 0) > 10:
                    _recent_actions[pool].pop(k, None)
    return True

def bj_now():
    return datetime.now(BJ_TZ)

def bj_year():
    return bj_now().year

def bj_str():
    return bj_now().strftime("%Y-%m-%d %H:%M:%S")

def log(*args):
    line = bj_now().strftime("[%Y-%m-%d %H:%M:%S] ") + " ".join(str(x) for x in args)
    with _log_lock:
        print(line, flush=True)
        try:
            with open(LOG_FILE, "a", encoding="utf-8") as f:
                f.write(line + "\n")
        except Exception:
            pass

def _flush_all_data():
    done = []
    try:
        for _k in ("A", "B"):
            try:
                save_history_cache(_k, (SNAP.get(_k) or {}).get("list") or [])
                done.append("history:" + _k)
            except Exception:
                pass
    except Exception:
        pass
    try:
        for _k in ("A", "B"):
            st = STORES.get(_k)
            if not st:
                continue
            ok = False
            for _fn in ("flush", "save", "save_all", "persist", "_save"):
                f = getattr(st, _fn, None)
                if callable(f):
                    try:
                        f()
                        ok = True
                        break
                    except Exception:
                        pass
            if ok:
                done.append("store:" + _k)
    except Exception:
        pass
    return done

def graceful_shutdown(signum=None, frame=None, wait_sec=EXIT_WAIT_SEC):
    global RUNNING, _SHUTDOWN_STARTED
    if GRACEFUL_EXIT.is_set() and _SHUTDOWN_DONE.is_set():
        return
    if not _SHUTTING_DOWN.acquire(blocking=False):
        return
    if _SHUTDOWN_STARTED:
        _SHUTTING_DOWN.release()
        return
    _SHUTDOWN_STARTED = True
    _SHUTTING_DOWN.release()
    RUNNING = False
    GRACEFUL_EXIT.set()
    t0 = time.time()
    try:
        try:
            _reply_pool.shutdown(wait=False, cancel_futures=True)
            _ack_pool.shutdown(wait=False, cancel_futures=True)
        except Exception:
            pass
        deadline = t0 + max(0.0, min(wait_sec, 2.5))
        while time.time() < deadline:
            time.sleep(0.05)
        _flush_all_data()
        for _p in (_bg_pool, _fetch_pool):
            try:
                _p.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
    except Exception:
        pass
    finally:
        _SHUTDOWN_DONE.set()

def _install_signal_handlers():
    import signal as _sig
    def _h(signum, frame):
        GRACEFUL_EXIT.set()
        threading.Thread(target=graceful_shutdown, args=(signum, frame), daemon=True, name="graceful-exit").start()
    for _s in ("SIGTERM", "SIGINT", "SIGBREAK"):
        try:
            _sig.signal(getattr(_sig, _s), _h)
        except Exception:
            pass
    try:
        import atexit as _atexit
        _atexit.register(lambda: graceful_shutdown(signum=0))
    except Exception:
        pass

def esc(s):
    return str(s or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

def mask_uid(uid):
    s = str(uid or "")
    return ("**" + s[-3:]) if len(s) >= 3 else ("**" + s)

def fmt_amount(x):
    v = float(x or 0)
    return str(int(round(v))) if abs(v - round(v)) < 1e-9 else f"{v:.2f}".rstrip("0").rstrip(".")

def parse_amount_value(amt_part):
    s = str(amt_part or "").strip()
    s = re.sub(r"(?i)\s*(?:元|块|圆|人民币|rmb|cny|u|usdt)\s*$", "", s).strip()
    if not re.match(r"^\d+(?:\.\d+)?$", s):
        return None
    v = float(s)
    return v if v > 0 else None

def fmt_currency(amount, currency, is_withdraw=False):
    amt = fmt_amount(amount)
    if currency == "人民币":
        return f"{amt} 人民币"
    return f"{amt} USDT" if is_withdraw else f"{amt} U"

def parse_draw_nums(rec):
    return [int(x) for x in str(rec.get("openCode") or "").split(",") if str(x).strip().isdigit()]

def is_valid_draw(rec):
    if not isinstance(rec, dict):
        return False
    nums = parse_draw_nums(rec)
    if len(nums) != 7 or len(set(nums)) != 7:
        return False
    if not all(1 <= n <= 49 for n in nums):
        return False
    exp = str(rec.get("expect") or "")
    cur_y = bj_year()
    if exp and exp.isdigit() and len(exp) >= 4:
        try:
            if int(exp[:4]) < cur_y:
                return False
        except Exception:
            pass
    yr = rec.get("year")
    if yr is not None:
        try:
            if int(yr) < cur_y:
                return False
        except Exception:
            pass
    return True

def expect_num(v):
    s = str(v or "")
    return int(s) if s.isdigit() else 0

# ==================== 3. 波色 / 生肖 ====================
WAVE_EXACT = {
    1:"red",2:"red",3:"blue",4:"blue",5:"green",6:"green",7:"red",8:"red",9:"blue",10:"blue",
    11:"green",12:"red",13:"red",14:"blue",15:"blue",16:"green",17:"green",18:"red",19:"red",20:"blue",
    21:"green",22:"green",23:"red",24:"red",25:"blue",26:"blue",27:"green",28:"green",29:"red",30:"red",
    31:"blue",32:"blue",33:"green",34:"green",35:"red",36:"blue",37:"blue",38:"green",39:"green",40:"red",
    41:"blue",42:"blue",43:"blue",44:"green",45:"red",46:"red",47:"blue",48:"blue",49:"green"
}
WAVE_CN = {"red":"红","blue":"蓝","green":"绿","n":"?"}
WAVE_FULL = {"red":"红波","blue":"蓝波","green":"绿波","n":"未知"}
WAVE_EMOJI = {"red":"🔴","blue":"🔵","green":"🟢","n":"⚪"}
ZS = ["马","蛇","龙","兔","虎","牛","鼠","猪","狗","鸡","猴","羊"]

def zodiac_of_year(y=2026):
    y = int(y or 2026)
    return ZS[((ZS.index("马") - (y - 2026)) % 12 + 12) % 12]

def num_zodiac(n, y=2026):
    y = int(y or 2026)
    base = ZS.index(zodiac_of_year(y))
    return ZS[(base + (int(n) - 1) % 12) % 12]

def colored_ball_plain(n, year, special=False):
    n = int(n)
    w = WAVE_EXACT.get(n, "n")
    core = f"{n:02d}{WAVE_EMOJI.get(w,'⚪')}{WAVE_CN.get(w,'?')}{num_zodiac(n, year)}"
    return f"<b>{core}★</b>" if special else core

# ==================== v24/v26 极速通道（已修复响应体读取与多token隔离） ====================
FAST_TCP_TIMEOUT = 0.8
FAST_READ_TIMEOUT = 1.2
_fast_lock = threading.Lock()
_fast_conns = {}
FAST_CONN_TTL = 90.0
FAST_METRICS = {"n": 0, "sum": 0.0, "max": 0.0, "slow": 0}
_fast_prewarm_ts = 0.0
_TOK_CACHE = {}

def _fast_new_conn(route_key):
    host = TG_HOST
    ctx = _SSL_CTX
    try:
        use_ip = None
        try:
            ips = TG_IPS or []
            if ips:
                use_ip = ips[int(time.time()) % len(ips)]
        except Exception:
            pass
        p_host = use_ip or host
        sock = socket.create_connection((p_host, TG_PORT), timeout=FAST_TCP_TIMEOUT)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
        except Exception:
            pass
        s = ctx.wrap_socket(sock, server_hostname=host)
        s.settimeout(FAST_READ_TIMEOUT)
        return s
    except Exception:
        return None

def _fast_get_conn(route_key):
    now = time.time()
    with _fast_lock:
        item = _fast_conns.get(route_key)
        if item and (now - item[1]) < FAST_CONN_TTL:
            return item[0]
    c = _fast_new_conn(route_key)
    if c:
        with _fast_lock:
            _fast_conns[route_key] = (c, now)
        return c
    return None

def _fast_drop(route_key):
    with _fast_lock:
        item = _fast_conns.pop(route_key, None)
    if item:
        try:
            item[0].close()
        except Exception:
            pass

def fast_post(method, params, timeout=None, token=None):
    t0 = time.time()
    tok = token or _TOK_CACHE.get("send") or BOTS["A"]["token"]
    route_key = f"send:{tok[-10:]}"
    body = json.dumps(params or {}, ensure_ascii=False).encode("utf-8")
    rl = float(timeout or FAST_READ_TIMEOUT)
    for attempt in (0, 1):
        c = None
        try:
            c = _fast_get_conn(route_key)
            if c is None:
                raise OSError("fast_conn_unavailable")
            c.settimeout(rl)
            req = (
                f"POST /bot{tok}/{method} HTTP/1.1\r\n"
                f"Host: {TG_HOST}\r\n"
                f"Content-Type: application/json\r\n"
                f"Content-Length: {len(body)}\r\n"
                f"Connection: keep-alive\r\n\r\n"
            )
            c.sendall(req.encode("utf-8") + body)
            buf = b""
            while b"\r\n\r\n" not in buf and time.time() - t0 < rl:
                try:
                    chunk = c.recv(512)
                except Exception:
                    chunk = b""
                if not chunk:
                    break
                buf += chunk
            if b"\r\n\r\n" not in buf:
                raise OSError("fast_bad_resp")
            head, rest = buf.split(b"\r\n\r\n", 1)
            head_str = head.decode("latin-1", "ignore")
            lines = head_str.split("\r\n")
            code = 0
            try:
                code = int(lines[0].split(" ")[1])
            except Exception:
                code = 0
            cl = 0
            for line in lines[1:]:
                if line.lower().startswith("content-length:"):
                    try:
                        cl = int(line.split(":", 1)[1].strip())
                    except Exception:
                        cl = 0
            while len(rest) < cl and time.time() - t0 < rl:
                try:
                    chunk = c.recv(min(4096, cl - len(rest)))
                except Exception:
                    break
                if not chunk:
                    break
                rest += chunk
            if 200 <= code < 300:
                dt = time.time() - t0
                FAST_METRICS["n"] += 1
                FAST_METRICS["sum"] += dt
                FAST_METRICS["max"] = max(FAST_METRICS["max"], dt)
                if dt >= 1.0:
                    FAST_METRICS["slow"] += 1
                return True
            _fast_drop(route_key)
            if code in (429, 502, 503, 504) and attempt == 0:
                time.sleep(0.03)
                continue
            return False
        except Exception:
            if c is not None:
                _fast_drop(route_key)
            if attempt == 0:
                time.sleep(0.03)
                continue
            return False
    return False

def fast_prewarm():
    global _fast_prewarm_ts
    now = time.time()
    if now - _fast_prewarm_ts < 20.0:
        return
    _fast_prewarm_ts = now
    for pool in ("A", "B"):
        tok = BOTS[pool]["token"]
        c = _fast_get_conn(f"send:{tok[-10:]}")
        if c:
            log_throttle(f"fast_prewarm_{pool}", f"[FAST] {pool} 极速通道预热OK", 60)

def fast_metrics():
    n = FAST_METRICS["n"]
    if not n:
        return "fast: no data"
    return f"fast n={n} avg={FAST_METRICS['sum']/n:.3f}s max={FAST_METRICS['max']:.3f}s slow={FAST_METRICS['slow']}"

# ==================== 4. 开奖 API ====================
POOLS = {
    "A": {
        "name": "21:34",
        "hosts": ["macaumarksix.com", "history.macaumarksix.com", "api.macaumarksix.com"],
        "paths": {
            "latest": [
                "https://{h}/api/macaujc2.com",
                "https://{h}/api/macaujc2.com?limit=30",
                "https://{h}/api/live2",
                "https://{h}/api/live2?limit=30",
            ],
            "year": [
                "https://{h}/history/macaujc2/y/{v}",
                "https://{h}/api/macaujc2.com?year={v}",
                "https://{h}/api/live2?year={v}",
            ],
        },
        "direct": "https://macaumarksix.com/api/macaujc2.com",
    },
    "B": {
        "name": "22:34",
        "hosts": ["macaujc.lhc2230.com", "www.macaujc.lhc2230.com"],
        "paths": {
            "latest": [
                "https://{h}/api/draw/12/latest/",
                "https://{h}/api/draw/12/latest/?limit=30",
                "https://{h}/api/draw/12/live/",
                "https://{h}/api/draw/12/live/?limit=30",
            ],
            "year": [
                "https://{h}/api/draw/12/history/y/{v}/",
                "https://{h}/api/draw/12/history/?year={v}",
            ],
        },
        "direct": "https://macaujc.lhc2230.com/api/draw/12/latest/",
    },
}
SNAP = {
    "A": {"latest": None, "list": [], "yr": 2026, "updated": 0.0, "error": ""},
    "B": {"latest": None, "list": [], "yr": 2026, "updated": 0.0, "error": ""},
}
_lock = threading.Lock()
_refreshing = {"A": False, "B": False}
TIMEOUT = 4.0
UA = "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1"
HDRS = {
    "User-Agent": UA,
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "zh-CN,zh;q=0.9,zh-TW;q=0.8",
    "Accept-Encoding": "gzip, deflate",
    "Cache-Control": "no-cache",
    "Connection": "close",
}

def http_get(url, timeout=TIMEOUT):
    try:
        req = urllib.request.Request(url, headers=HDRS)
        with _BG_OPENER.open(req, timeout=timeout) as r:
            raw = r.read()
            if raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            return r.getcode(), raw.decode("utf-8", "ignore")
    except urllib.error.HTTPError as e:
        return e.code, ""
    except Exception:
        return 0, ""

def pick(rec, *keys):
    for k in keys:
        v = rec.get(k)
        if v not in (None, "", [], {}):
            return v
    return ""

def to_list(v):
    if isinstance(v, list):
        return [str(x).strip() for x in v if str(x).strip() != ""]
    s = str(v or "").strip()
    if re.fullmatch(r"\d{14}", s):
        return [s[i:i+2] for i in range(0, 14, 2)]
    return [x.strip() for x in re.split(r"[,\s，、\+]+", s) if x.strip()]

def norm(rec):
    if not isinstance(rec, dict):
        return None
    d = dict(rec)
    nums = []
    raw_nums = pick(d, "openCode", "opencode", "open_code", "code", "num", "nums", "number", "drawCode", "result")
    for x in to_list(raw_nums):
        sx = str(x).strip()
        if sx.isdigit() and 1 <= int(sx) <= 49:
            nums.append(str(int(sx)).zfill(2))
    if len(nums) != 7 or len(set(nums)) != 7:
        return None
    d["openCode"] = ",".join(nums)
    yr = str(pick(d, "year", "lunarYear", "y") or "")
    if not yr:
        ot = str(pick(d, "openTime", "time", "date", "open_time"))
        m = re.match(r"^(\d{4})", ot)
        if m:
            yr = m.group(1)
        elif ot.isdigit() and len(ot) >= 10:
            ts = int(ot[:10])
            yr = str(datetime.fromtimestamp(ts, BJ_TZ).year)
        else:
            yr = str(bj_year())
    try:
        y = int(yr)
    except Exception:
        y = bj_year()
    if y < bj_year():
        return None
    d["year"] = y
    d["wave"] = ",".join(WAVE_EXACT.get(int(n), "n") for n in nums)
    d["zodiac"] = ",".join(num_zodiac(int(n), y) for n in nums)
    if not d.get("expect"):
        d["expect"] = str(pick(d, "issue", "expect", "number", "qi", "term", "period", "qishu"))
    exp = str(d.get("expect") or "").strip()
    if exp.isdigit() and len(exp) >= 4 and int(exp[:4]) < bj_year():
        return None
    if not d.get("openTime"):
        d["openTime"] = str(pick(d, "time", "date", "open_time"))
    return d

def build_urls(pool, kind, val=""):
    cfg = POOLS[pool]
    urls = []
    for h in cfg["hosts"]:
        for t in cfg["paths"].get(kind) or cfg["paths"]["latest"]:
            urls.append(t.replace("{h}", h).replace("{v}", str(val)))
    if kind == "latest" and cfg.get("direct"):
        urls.append(cfg["direct"])
    out, seen = [], set()
    for u in urls:
        if u not in seen:
            seen.add(u)
            out.append(u)
    return out

def extract_list(o):
    if isinstance(o, list):
        if o and isinstance(o[0], dict):
            return o
        return []
    if isinstance(o, dict):
        if any(k in o for k in ("openCode", "opencode", "open_code", "drawCode")) and any(k in o for k in ("expect", "issue", "period", "qishu")):
            return [o]
        best = []
        for v in o.values():
            r = extract_list(v)
            if len(r) > len(best):
                best = r
        return best
    return []

def extract_records_from_text(tx):
    if not tx:
        return []
    objs = []
    for m in re.finditer(r'\{[^{}]{0,3000}\}', tx):
        s = m.group(0)
        if any(k in s for k in ("openCode", "opencode", "open_code", "drawCode", "code")):
            try:
                o = json.loads(s)
                if isinstance(o, dict):
                    objs.append(o)
            except Exception:
                pass
    if not objs:
        for m in re.finditer(r'\[[^\[\]]{0,8000}\]', tx, re.S):
            try:
                o = json.loads(m.group(0))
                if isinstance(o, list) and o and isinstance(o[0], dict):
                    objs.extend(o)
            except Exception:
                pass
    return objs

def dedup_sort(lst):
    seen, out = set(), []
    for r in lst:
        if not isinstance(r, dict) or not is_valid_draw(r):
            continue
        k = (str(r.get("expect") or ""), str(r.get("openCode") or ""), str(r.get("openTime") or ""))
        if k in seen:
            continue
        seen.add(k)
        out.append(r)
    out.sort(key=lambda r: (expect_num(r.get("expect")), str(r.get("openTime") or "")), reverse=True)
    return out

def save_history_cache(pool, lst):
    try:
        path = HISTORY_CACHE_FILES[pool]
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(lst[:RECORD_LIMIT], f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, path)
    except Exception:
        pass

def load_history_cache(pool):
    path = HISTORY_CACHE_FILES[pool]
    if not os.path.exists(path):
        return []
    try:
        with open(path, "r", encoding="utf-8") as f:
            arr = json.load(f)
        return dedup_sort(arr)[:RECORD_LIMIT] if isinstance(arr, list) else []
    except Exception:
        return []

def fetch_one_url(url):
    u2 = f"{url}{'&' if '?' in url else '?'}_={int(time.time()*1000)}"
    st, tx = http_get(u2)
    if st != 200 or not tx:
        return []
    obj = None
    try:
        obj = json.loads(tx)
    except Exception:
        obj = None
    raw_list = extract_list(obj) if obj is not None else extract_records_from_text(tx)
    return dedup_sort([norm(x) for x in raw_list if isinstance(x, dict)])

def fetch(pool, kind, val=""):
    urls = build_urls(pool, kind, val)
    all_lists = []
    futures = [_fetch_pool.submit(fetch_one_url, u) for u in urls]
    try:
        for fut in as_completed(futures, timeout=TIMEOUT + 2.0):
            try:
                r = fut.result()
                if r:
                    all_lists.append(r)
            except Exception:
                pass
    except Exception:
        pass
    merged = []
    for r in all_lists:
        merged.extend(r)
    return dedup_sort(merged)[:RECORD_LIMIT]

def prefetch_all_draw_apis():
    yr = str(bj_year())
    jobs = []
    for pool in ("A", "B"):
        for kind, val in (("latest", ""), ("year", yr)):
            for url in build_urls(pool, kind, val):
                jobs.append((pool, kind, val, url))
    results_by_pool = {"A": [], "B": []}
    future_map = {}
    for pool, kind, val, url in jobs:
        fut = _fetch_pool.submit(fetch_one_url, url)
        future_map[fut] = (pool, url)
    try:
        for fut in as_completed(future_map.keys(), timeout=TIMEOUT + 3.0):
            pool, url = future_map[fut]
            try:
                r = fut.result()
                if r:
                    results_by_pool[pool].extend(r)
            except Exception:
                pass
    except Exception:
        pass
    for pool in ("A", "B"):
        cache_list = load_history_cache(pool)
        with _lock:
            old_list = [r for r in (SNAP[pool].get("list") or []) if is_valid_draw(r)]
        merged = dedup_sort(list(results_by_pool[pool]) + old_list + cache_list)[:RECORD_LIMIT]
        lt = merged[0] if merged else None
        if merged and lt:
            y_int = lt["year"] if isinstance(lt.get("year"), int) else bj_year()
            with _lock:
                SNAP[pool] = {"latest": lt, "list": merged, "yr": y_int, "updated": time.time(), "error": ""}
            save_history_cache(pool, merged)

def do_refresh(pool, force=False, min_interval=1.5):
    now = time.time()
    with _lock:
        if _refreshing[pool]:
            return bool(SNAP[pool]["latest"] or SNAP[pool]["list"])
        if not force and SNAP[pool]["updated"] and now - SNAP[pool]["updated"] < min_interval:
            return bool(SNAP[pool]["latest"] or SNAP[pool]["list"])
        _refreshing[pool] = True
    try:
        yr = str(bj_year())
        f_latest = _fetch_pool.submit(fetch, pool, "latest", "")
        f_year = _fetch_pool.submit(fetch, pool, "year", yr)
        latest_list, year_list = [], []
        try:
            latest_list = f_latest.result(timeout=TIMEOUT + 2.0)
        except Exception:
            pass
        try:
            year_list = f_year.result(timeout=TIMEOUT + 2.0)
        except Exception:
            pass
        with _lock:
            old = dict(SNAP[pool])
        old_list = [r for r in (old.get("list") or []) if is_valid_draw(r)]
        cache_list = load_history_cache(pool)
        merged = dedup_sort(list(latest_list) + list(year_list) + old_list + cache_list)[:RECORD_LIMIT]
        lt = merged[0] if merged else None
        if merged and lt and is_valid_draw(lt):
            y_int = lt["year"] if isinstance(lt.get("year"), int) else bj_year()
            with _lock:
                SNAP[pool] = {"latest": lt, "list": merged, "yr": y_int, "updated": time.time(), "error": ""}
            save_history_cache(pool, merged)
            return True
        return bool(old_list)
    finally:
        with _lock:
            _refreshing[pool] = False

# ==================== 5. Telegram 网络层 ====================
TG_HOST = "api.telegram.org"
TG_PORT = 443
TG_IPS = [
    "149.154.167.220", "149.154.167.221", "149.154.175.50", "149.154.175.53",
    "91.108.56.130", "91.108.56.161", "149.154.167.197", "149.154.167.198",
]
TG_TCP_TIMEOUT = 3.0
TG_SSL_TIMEOUT = 4.0
TG_SEND_READ_TIMEOUT = 2.0
TG_POLL_READ_TIMEOUT = 3.0
TG_LONG_POLL = 25
TG_POLL_LONG_READ_TIMEOUT = TG_LONG_POLL + 10
POLL_BACKOFF_BASE = 1.0
POLL_BACKOFF_MAX = 30.0
POLL_MAX_TRIP_PER_ROUND = 4
TG_CONN_TTL = 120.0

_route_lock = threading.Lock()
_route_state = {"A": {"order": [], "best": None}, "B": {"order": [], "best": None}}
GLOBAL_ROUTE = {"route": None, "ts": 0.0, "fail": 0, "last_ok": 0.0}
LINK_HEALTH = {"up": True, "down_since": 0.0, "notified_down": False, "last_log": 0.0}
_conn_lock = threading.Lock()
_poll_conns = {}
_send_pool = {"A": [], "B": []}
_poll_route_idx = {"A": 0, "B": 0}
_route_fail = {"A": {}, "B": {}}

def _close_conn(conn):
    if not conn:
        return
    try:
        conn.close()
    except Exception:
        pass

def detect_local_proxy():
    global _AUTO_PROXY_CHECKED, _AUTO_PROXY_URL
    if PROXY_URL:
        return PROXY_URL
    if _AUTO_PROXY_CHECKED:
        return _AUTO_PROXY_URL
    _AUTO_PROXY_CHECKED = True
    _AUTO_PROXY_URL = ""
    return ""

class FastHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, host, port, conn_timeout, read_timeout, context, ip=None, proxy_url=""):
        super().__init__(host, port, timeout=conn_timeout, context=context)
        self._conn_timeout = conn_timeout
        self._read_timeout = read_timeout
        self._ip = ip
        self._proxy_url = proxy_url

    def connect(self):
        sock = None
        try:
            if self._proxy_url:
                u = urllib.parse.urlparse(self._proxy_url)
                p_host = u.hostname or "127.0.0.1"
                p_port = u.port or 7890
                sock = socket.create_connection((p_host, p_port), timeout=TG_TCP_TIMEOUT)
                connect_req = (
                    f"CONNECT {TG_HOST}:{TG_PORT} HTTP/1.1\r\n"
                    f"Host: {TG_HOST}:{TG_PORT}\r\n"
                    f"Proxy-Connection: keep-alive\r\n\r\n"
                )
                sock.sendall(connect_req.encode("ascii"))
                buf = b""
                while b"\r\n\r\n" not in buf and len(buf) < 8192:
                    chunk = sock.recv(1024)
                    if not chunk:
                        break
                    buf += chunk
                if b"200" not in buf.split(b"\r\n", 1)[0]:
                    raise ConnectionError("Proxy CONNECT failed")
            elif self._ip:
                sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                sock.settimeout(TG_TCP_TIMEOUT)
                sock.connect((self._ip, self.port))
            else:
                sock = socket.create_connection((self.host, self.port), timeout=TG_TCP_TIMEOUT)
            try:
                sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
            except Exception:
                pass
            self.sock = sock
            self.sock.settimeout(TG_SSL_TIMEOUT)
            self.sock = self._context.wrap_socket(sock, server_hostname=TG_HOST)
            self.sock.settimeout(self._read_timeout)
        except Exception:
            try:
                if sock:
                    sock.close()
            except Exception:
                pass
            self.sock = None
            raise

def _build_route_list(pool):
    routes = [{"label": "direct_dns", "kind": "direct", "ip": None, "proxy": ""}]
    ips = list(TG_IPS)
    if pool == "B":
        ips = ips[1:] + ips[:1]
    for ip in ips:
        routes.append({"label": f"direct:{ip}", "kind": "direct", "ip": ip, "proxy": ""})
    proxy_url = detect_local_proxy()
    if proxy_url:
        routes.insert(0, {"label": f"proxy:{proxy_url}", "kind": "proxy", "ip": None, "proxy": proxy_url})
    return routes

def init_routes():
    for pool in ("A", "B"):
        with _route_lock:
            if not _route_state[pool]["order"]:
                _route_state[pool]["order"] = _build_route_list(pool)

def get_routes(pool):
    with _route_lock:
        order = list(_route_state[pool]["order"])
        if not order:
            _route_state[pool]["order"] = _build_route_list(pool)
            order = list(_route_state[pool]["order"])
        best = _route_state[pool]["best"]
        g = GLOBAL_ROUTE.get("route")
    if g:
        gl = g.get("label")
        if gl and not any(r.get("label") == gl for r in order):
            order = [g] + order
        else:
            order = [g] + [x for x in order if x.get("label") != gl]
    if best:
        for r in order:
            if r["label"] == best:
                return [r] + [x for x in order if x["label"] != best]
    return order

def set_best_route(pool, label):
    with _route_lock:
        _route_state[pool]["best"] = label
        try:
            for r in _route_state[pool].get("order", []):
                if r.get("label") == label:
                    GLOBAL_ROUTE["route"] = r
                    GLOBAL_ROUTE["ts"] = time.time()
                    GLOBAL_ROUTE["fail"] = 0
                    break
        except Exception:
            pass

def _new_conn(route, read_timeout):
    return FastHTTPSConnection(
        TG_HOST, TG_PORT, TG_TCP_TIMEOUT, read_timeout, _SSL_CTX,
        ip=route.get("ip"), proxy_url=route.get("proxy") or ""
    )

def _get_poll_conn(pool, route, read_timeout, allow_reuse=True):
    key = (pool, route["label"])
    with _conn_lock:
        if allow_reuse:
            conn = _poll_conns.get(key)
            if conn and getattr(conn, "sock", None) is not None:
                try:
                    conn.sock.settimeout(read_timeout)
                    conn._read_timeout = read_timeout
                    return conn, True
                except Exception:
                    _close_conn(conn)
                    _poll_conns.pop(key, None)
        else:
            old = _poll_conns.pop(key, None)
            if old:
                _close_conn(old)
        return _new_conn(route, read_timeout), False

def _put_poll_conn(pool, route, conn, ok):
    key = (pool, route["label"])
    with _conn_lock:
        old = _poll_conns.pop(key, None)
        if old and old is not conn:
            _close_conn(old)
        if ok and conn and getattr(conn, "sock", None) is not None:
            _poll_conns[key] = conn
        else:
            _close_conn(conn)

def _get_send_conn(pool, route, read_timeout, allow_reuse=True):
    now = time.time()
    with _conn_lock:
        arr = _send_pool[pool]
        if allow_reuse:
            for i in range(len(arr) - 1, -1, -1):
                conn, label, ts = arr[i]
                if label == route["label"]:
                    arr.pop(i)
                    if (now - ts) < TG_CONN_TTL and getattr(conn, "sock", None) is not None:
                        try:
                            conn.sock.settimeout(read_timeout)
                            conn._read_timeout = read_timeout
                            return conn, True
                        except Exception:
                            _close_conn(conn)
                    else:
                        _close_conn(conn)
            while arr:
                conn, label, ts = arr.pop()
                if (now - ts) < TG_CONN_TTL and getattr(conn, "sock", None) is not None:
                    try:
                        conn.sock.settimeout(read_timeout)
                        conn._read_timeout = read_timeout
                        return conn, True
                    except Exception:
                        _close_conn(conn)
                else:
                    _close_conn(conn)
    return _new_conn(route, read_timeout), False

def _put_send_conn(pool, conn, label, ok):
    if not ok or not conn or getattr(conn, "sock", None) is None:
        _close_conn(conn)
        return
    with _conn_lock:
        arr = _send_pool[pool]
        if len(arr) < 16:
            arr.append((conn, label, time.time()))
        else:
            _close_conn(conn)

def _parse_tg(raw):
    if raw is None:
        return None
    txt = raw.strip()
    if not txt:
        return None
    try:
        return json.loads(txt)
    except Exception:
        return {"ok": False, "description": txt[:200]}

def _encode_get(params):
    out = {}
    for k, v in (params or {}).items():
        if v is None:
            continue
        if isinstance(v, (dict, list)):
            out[k] = json.dumps(v, ensure_ascii=False, separators=(",", ":"))
        elif isinstance(v, bool):
            out[k] = "true" if v else "false"
        else:
            out[k] = str(v)
    return out

def _do_direct_request(pool, route, token, method, params, read_timeout, is_poll, allow_reuse=True):
    p = dict(params or {})
    if method == "sendMessage" and "link_preview_options" not in p:
        p["link_preview_options"] = {"is_disabled": True}
    p.setdefault("_", int(time.time() * 1000))
    if method in ("getUpdates", "getMe"):
        qs = urllib.parse.urlencode(_encode_get(p))
        path = f"/bot{token}/{method}" + (("?" + qs) if qs else "")
        body = None
        headers = {"Host": TG_HOST, "User-Agent": "Mozilla/5.0", "Connection": "keep-alive", "Accept-Encoding": "identity"}
        http_method = "GET"
    else:
        body = json.dumps(p, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        path = f"/bot{token}/{method}"
        headers = {
            "Host": TG_HOST, "User-Agent": "Mozilla/5.0",
            "Content-Type": "application/json; charset=utf-8",
            "Connection": "keep-alive", "Accept-Encoding": "identity"
        }
        http_method = "POST"
    if is_poll:
        conn, reused = _get_poll_conn(pool, route, read_timeout, allow_reuse)
    else:
        conn, reused = _get_send_conn(pool, route, read_timeout, allow_reuse)
    try:
        if conn.sock is not None:
            conn.sock.settimeout(read_timeout)
        conn._read_timeout = read_timeout
        conn.request(http_method, path, body=body, headers=headers)
        resp = conn.getresponse()
        raw = resp.read().decode("utf-8", "ignore")
        ok_conn = not getattr(resp, "will_close", False)
        if is_poll:
            _put_poll_conn(pool, route, conn, ok_conn)
        else:
            _put_send_conn(pool, conn, route["label"], ok_conn)
        return _parse_tg(raw), None
    except (socket.timeout, TimeoutError):
        if is_poll:
            _put_poll_conn(pool, route, conn, False)
        else:
            _put_send_conn(pool, conn, route["label"], False)
        return None, ("reused_timeout" if reused else "connect_timeout")
    except (ssl.SSLEOFError, ssl.SSLError, http.client.RemoteDisconnected,
            http.client.BadStatusLine, ConnectionResetError, BrokenPipeError, OSError):
        if is_poll:
            _put_poll_conn(pool, route, conn, False)
        else:
            _put_send_conn(pool, conn, route["label"], False)
        return None, "retry_safe"
    except Exception as e:
        if is_poll:
            _put_poll_conn(pool, route, conn, False)
        else:
            _put_send_conn(pool, conn, route["label"], False)
        return None, f"err:{type(e).__name__}"

def tg_call(token, method, params=None, timeout=None, pool=None):
    if not pool:
        pool = TOKEN_TO_POOL.get(token, "A")
    params = params or {}
    is_poll = (method == "getUpdates")
    if is_poll:
        read_timeout = TG_POLL_LONG_READ_TIMEOUT
    else:
        read_timeout = max(1.0, min(2.2, float(timeout or TG_SEND_READ_TIMEOUT)))
    routes = get_routes(pool)
    if is_poll and routes:
        idx = _poll_route_idx[pool] % len(routes)
        routes = routes[idx:] + routes[:idx]
        tries = routes[:min(len(routes), POLL_MAX_TRIP_PER_ROUND)]
    else:
        tries = routes[:min(len(routes), 2 if method == "answerCallbackQuery" else 3)]
    last_err = "no_route"
    for route in tries:
        res, err = _do_direct_request(pool, route, token, method, params, read_timeout, is_poll, allow_reuse=not is_poll)
        if res is not None:
            if res.get("ok"):
                set_best_route(pool, route["label"])
                try:
                    _route_fail.setdefault(pool, {})[route["label"]] = 0
                except Exception:
                    pass
                try:
                    now = time.time()
                    GLOBAL_ROUTE["last_ok"] = now
                    if not LINK_HEALTH["up"]:
                        LINK_HEALTH["up"] = True
                        LINK_HEALTH["notified_down"] = False
                        log(f"[{pool}] ✅ 网络已恢复，机器人继续正常工作")
                except Exception:
                    pass
                return res
            if res.get("description"):
                last_err = str(res.get("description"))[:80]
            return res
        last_err = err or "fail"
        _el = str(err or "").lower()
        if res is None and any(k in _el for k in ("connect", "timeout", "timed out", "reset", "unreach", "refused", "no_route", "ssl")):
            _rf = _route_fail.setdefault(pool, {})
            _rf[route["label"]] = _rf.get(route["label"], 0) + 1
            if _route_state[pool].get("best") == route["label"] and _rf[route["label"]] >= 2:
                with _route_lock:
                    _route_state[pool]["best"] = None
                    if (GLOBAL_ROUTE.get("route") or {}).get("label") == route["label"]:
                        GLOBAL_ROUTE["fail"] = GLOBAL_ROUTE.get("fail", 0) + 1
                        if GLOBAL_ROUTE["fail"] >= 2:
                            GLOBAL_ROUTE["route"] = None
                            GLOBAL_ROUTE["fail"] = 0
                try:
                    init_routes()
                except Exception:
                    pass
        else:
            try:
                _route_fail.setdefault(pool, {})[route["label"]] = 0
            except Exception:
                pass
        if not is_poll and method != "answerCallbackQuery":
            try:
                res2, err2 = _do_direct_request(pool, route, token, method, params, read_timeout, is_poll, allow_reuse=False)
                if res2 is not None:
                    if res2.get("ok"):
                        set_best_route(pool, route["label"])
                        return res2
                    if res2.get("description"):
                        last_err = str(res2.get("description"))[:80]
                    return res2
                last_err = err2 or last_err
            except Exception:
                pass
        if is_poll:
            _poll_route_idx[pool] = (_poll_route_idx[pool] + 1) % max(1, len(routes))
    log_throttle(f"tgcall_{pool}_{method}", f"[{pool}] tg_call {method} 失败: {last_err}", 3.0)
    return {"ok": False, "description": last_err}

def warm_pool(pool):
    token = BOTS[pool]["token"]
    for route in get_routes(pool)[:6]:
        try:
            res, _ = _do_direct_request(pool, route, token, "getMe", {}, 2.5, False, allow_reuse=False)
            if res and res.get("ok"):
                set_best_route(pool, route["label"])
                return
        except Exception:
            pass

def _send_message_now(token, chat_id, text, reply_markup=None, silent=False):
    pool = TOKEN_TO_POOL.get(token, "A")
    max_len = 3600
    chunks = []
    t = str(text or "")
    while len(t) > max_len:
        cut = t.rfind("\n", 0, max_len)
        if cut < max_len // 3:
            cut = max_len
        chunks.append(t[:cut])
        t = t[cut:].lstrip("\n")
    chunks.append(t)
    last = None
    for idx, ch in enumerate(chunks):
        p = {"chat_id": chat_id, "text": ch, "parse_mode": "HTML", "disable_web_page_preview": True}
        if silent:
            p["disable_notification"] = True
        if reply_markup and idx == len(chunks) - 1:
            p["reply_markup"] = reply_markup
        res = tg_call(token, "sendMessage", p, timeout=TG_SEND_READ_TIMEOUT, pool=pool)
        last = res
    return last

def tg_send(token, chat_id, text, reply_markup=None, silent=False, priority=0):
    return _send_message_now(token, chat_id, text, reply_markup, silent)

def tg_send_async(token, chat_id, text, reply_markup=None, priority=1):
    _bg_pool.submit(_send_message_now, token, chat_id, text, reply_markup, False)

def tg_send_photo(token, chat_id, photo, caption=None, reply_markup=None):
    pool = TOKEN_TO_POOL.get(token, "A")
    p = {"chat_id": chat_id, "photo": photo}
    if caption:
        p["caption"] = caption[:1024]
        p["parse_mode"] = "HTML"
    if reply_markup:
        p["reply_markup"] = reply_markup
    return tg_call(token, "sendPhoto", p, timeout=2.2, pool=pool)

def tg_delete_message(token, chat_id, message_id):
    if not chat_id or not message_id:
        return
    pool = TOKEN_TO_POOL.get(token, "A")
    try:
        tg_call(token, "deleteMessage", {"chat_id": chat_id, "message_id": message_id}, timeout=1.2, pool=pool)
    except Exception:
        pass

def tg_send_photo_bytes(token, chat_id, png_bytes, filename="history.png", caption=None, reply_markup=None):
    pool = TOKEN_TO_POOL.get(token, "A")
    boundary = "----TGBotBoundary" + str(int(time.time() * 1000))
    def field(name, value):
        return (f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n{value}\r\n").encode("utf-8")
    parts = [field("chat_id", str(chat_id))]
    if caption:
        parts.append(field("caption", caption[:1024]))
        parts.append(field("parse_mode", "HTML"))
    if reply_markup:
        parts.append(field("reply_markup", json.dumps(reply_markup, ensure_ascii=False, separators=(",", ":"))))
    parts.append((
        f"--{boundary}\r\nContent-Disposition: form-data; name=\"photo\"; filename=\"{filename}\"\r\n"
        f"Content-Type: image/png\r\n\r\n"
    ).encode("utf-8"))
    parts.append(png_bytes)
    parts.append(f"\r\n--{boundary}--\r\n".encode("utf-8"))
    body = b"".join(parts)
    headers = {
        "Host": TG_HOST, "User-Agent": "Mozilla/5.0",
        "Content-Type": f"multipart/form-data; boundary={boundary}",
        "Content-Length": str(len(body)),
        "Connection": "keep-alive", "Accept-Encoding": "identity"
    }
    for route in get_routes(pool)[:2]:
        conn = None
        try:
            conn, _ = _get_send_conn(pool, route, 4.0, allow_reuse=True)
            conn.request("POST", f"/bot{token}/sendPhoto", body=body, headers=headers)
            resp = conn.getresponse()
            raw = resp.read().decode("utf-8", "ignore")
            ok_conn = not getattr(resp, "will_close", False)
            _put_send_conn(pool, conn, route["label"], ok_conn)
            res = _parse_tg(raw)
            if res is not None:
                if res.get("ok"):
                    set_best_route(pool, route["label"])
                return res
        except Exception:
            try:
                _put_send_conn(pool, conn, route["label"], False)
            except Exception:
                pass
    return {"ok": False, "description": "send_failed"}

def _tg_answer_cb_sync(token, cb_id, text="", alert=False, cache_time=0):
    if not cb_id:
        return False
    params = {
        "callback_query_id": cb_id,
        "text": text or "",
        "show_alert": bool(alert),
        "cache_time": int(cache_time),
    }
    if token:
        _TOK_CACHE["send"] = token
    try:
        if fast_post("answerCallbackQuery", params, timeout=1.1, token=token):
            return True
    except Exception:
        pass
    try:
        pool = TOKEN_TO_POOL.get(token, "A")
        return tg_call(token, "answerCallbackQuery", params, timeout=1.2, pool=pool)
    except Exception:
        return False

def tg_answer_cb(token, cb_id, text="", alert=False, cache_time=0):
    if not cb_id:
        return False
    try:
        _ack_pool.submit(_tg_answer_cb_sync, token, cb_id, text, alert, cache_time)
    except Exception:
        try:
            _tg_answer_cb_sync(token, cb_id, text, alert, cache_time)
        except Exception:
            pass
    return True

def tg_edit_message(token, chat_id, msg_id, text=None, reply_markup=None):
    if not chat_id or not msg_id:
        return None
    pool = TOKEN_TO_POOL.get(token, "A")
    params = {"chat_id": chat_id, "message_id": msg_id}
    if text:
        params["text"] = text[:3800]
        params["parse_mode"] = "HTML"
        params["disable_web_page_preview"] = True
    if reply_markup is not None:
        params["reply_markup"] = reply_markup
    try:
        return tg_call(token, "editMessageText", params, timeout=1.6, pool=pool)
    except Exception:
        return None

def tg_edit_reply_markup(token, chat_id, msg_id, reply_markup):
    if not chat_id or not msg_id:
        return None
    pool = TOKEN_TO_POOL.get(token, "A")
    try:
        return tg_call(
            token, "editMessageReplyMarkup",
            {"chat_id": chat_id, "message_id": msg_id, "reply_markup": reply_markup},
            timeout=1.5, pool=pool
        )
    except Exception:
        return None

# ==================== 图片缓存 ====================
IMG_META = {
    "A": {"seal": SEAL_IMAGE_URL, "draw": DRAW_IMAGE_URL, "minute": DRAW_HM["A"][0] * 60 + DRAW_HM["A"][1]},
    "B": {"seal": SEAL_IMAGE_URL, "draw": DRAW_IMAGE_URL, "minute": DRAW_HM["B"][0] * 60 + DRAW_HM["B"][1]},
}
IMG_STATE = {
    "A": {"draw_file_id": "", "seal_file_id": "", "draw_url": "", "local": "", "ts": 0.0, "exp": "", "num": 0},
    "B": {"draw_file_id": "", "seal_file_id": "", "draw_url": "", "local": "", "ts": 0.0, "exp": "", "num": 0},
}
IMG_LOCK = threading.Lock()
URL_RE = re.compile("https?://[^\\s'\"<>\\]]+", re.I)

def _img_name(url):
    m = IMG_FILE_RE.search(str(url or ""))
    tail = m.group(0) if m else ""
    name = (tail.replace("/", "_") if tail else re.sub(r"[^A-Za-z0-9]+", "_", str(url))[-40:])
    return (name or "img") + ".img"

def img_local_path(url):
    if not url:
        return ""
    try:
        if not os.path.isdir(IMG_CACHE_DIR):
            os.makedirs(IMG_CACHE_DIR, exist_ok=True)
    except Exception:
        pass
    return os.path.join(IMG_CACHE_DIR, _img_name(url))

def download_image(url, timeout=3.0):
    url = str(url or "").strip()
    if not url:
        return b""
    path = img_local_path(url)
    try:
        if os.path.exists(path) and os.path.getsize(path) > 1024:
            with open(path, "rb") as f:
                return f.read()
    except Exception:
        pass
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Encoding": "identity"})
        with _BG_OPENER.open(req, timeout=timeout) as r:
            raw = r.read()
        if raw and len(raw) > 1024:
            try:
                tmp = path + ".tmp"
                with open(tmp, "wb") as f:
                    f.write(raw)
                os.replace(tmp, path)
            except Exception:
                pass
            return raw
    except Exception:
        pass
    return b""

def api_latest_draw_url(pool):
    try:
        with _lock:
            lt = SNAP[pool].get("latest") or {}
            lst = list(SNAP[pool].get("list") or [])
        cands = [lt] + lst[:3]
        for rec in cands:
            if not isinstance(rec, dict):
                continue
            for k in ("drawImg", "draw_img", "img", "image", "pic", "picture", "imgUrl", "imageUrl", "photo", "url"):
                v = rec.get(k)
                if isinstance(v, str) and v.startswith("http"):
                    return v.strip()
            blob = json.dumps(rec, ensure_ascii=False)
            for u in URL_RE.findall(blob):
                lu = u.lower()
                if any(t in lu for t in (".jpg", ".jpeg", ".png", ".webp", ".gif")):
                    return u.split("&")[0]
    except Exception:
        pass
    return ""

def refresh_draw_image_cache(pool, expect="", force_download=False):
    url = api_latest_draw_url(pool) or IMG_META[pool]["draw"]
    with IMG_LOCK:
        st = IMG_STATE[pool]
        if not force_download and st.get("draw_url") == url and st.get("local") and os.path.exists(st["local"]):
            return st.get("draw_file_id") or st["local"], False
        if force_download or not st.get("local") or not os.path.exists(st.get("local") or ""):
            data = download_image(url, timeout=2.5)
            if not data:
                return st.get("draw_file_id") or st.get("local") or url, False
            path = img_local_path(url)
            st["draw_url"] = url
            st["local"] = path
            st["ts"] = time.time()
            st["exp"] = str(expect or "")
            st["draw_file_id"] = ""
            return path, True
        return st.get("draw_file_id") or st["local"], False

def remember_draw_file_id(pool, resp):
    try:
        if isinstance(resp, dict) and resp.get("ok"):
            ph = (resp.get("result") or {}).get("photo") or []
            if ph:
                fid = ph[-1].get("file_id")
                if fid:
                    with IMG_LOCK:
                        IMG_STATE[pool]["draw_file_id"] = fid
                    return fid
    except Exception:
        pass
    return ""

def is_after_draw(pool, margin=0):
    return now_minutes() >= IMG_META[pool]["minute"] + margin

def seconds_to_draw(pool):
    dh, dm = DRAW_HM[pool]
    target = dh * 60 + dm
    now = bj_now()
    cur_sec = now.hour * 3600 + now.minute * 60 + now.second
    tgt_sec = target * 60
    delta = tgt_sec - cur_sec
    if delta < -12 * 3600:
        delta += 24 * 3600
    return delta

def get_draw_photo(pool, use_cache=True):
    to_draw = seconds_to_draw(pool)
    if use_cache and not is_sealed(pool) and to_draw > DRAW_IMG_STOP and not is_after_draw(pool, 0):
        with IMG_LOCK:
            st = IMG_STATE[pool]
            if st.get("draw_file_id"):
                return st["draw_file_id"]
            if st.get("local") and os.path.exists(st["local"]):
                return st["local"]
    force_api = (to_draw <= DRAW_IMG_STOP) or is_after_draw(pool, 0)
    if force_api:
        try:
            do_refresh(pool, force=True, min_interval=0.0)
        except Exception:
            pass
        photo, _ = refresh_draw_image_cache(pool, force_download=True)
        return photo
    if use_cache:
        with IMG_LOCK:
            st = IMG_STATE[pool]
            if st.get("draw_file_id"):
                return st["draw_file_id"]
            if st.get("local") and os.path.exists(st["local"]):
                return st["local"]
    photo, _ = refresh_draw_image_cache(pool)
    return photo

def preload_draw_images():
    for pool in ("A", "B"):
        try:
            refresh_draw_image_cache(pool, force_download=True)
            download_image(IMG_META[pool]["seal"])
        except Exception:
            pass

def sealed_sync_loop(pool):
    while RUNNING and not GRACEFUL_EXIT.is_set():
        try:
            if is_sealed(pool) or is_after_draw(pool, 0):
                try:
                    do_refresh(pool, force=True, min_interval=0.0)
                except Exception:
                    pass
                try:
                    refresh_draw_image_cache(pool, force_download=False)
                except Exception:
                    pass
        except Exception:
            pass
        time.sleep(2.0)

def img_cache_loop():
    while RUNNING and not GRACEFUL_EXIT.is_set():
        try:
            for pool in ("A", "B"):
                to = seconds_to_draw(pool)
                if to <= DRAW_IMG_PRELOAD or is_after_draw(pool, 0):
                    try:
                        do_refresh(pool, force=True, min_interval=0.0)
                    except Exception:
                        pass
                refresh_draw_image_cache(pool, force_download=(to <= DRAW_IMG_PRELOAD))
                time.sleep(0.2)
        except Exception:
            pass
        time.sleep(10.0 if any(seconds_to_draw(p) <= DRAW_IMG_PRELOAD for p in ("A", "B")) else 30.0)

def send_draw_photo(token, pool, chat_id):
    photo = get_draw_photo(pool, use_cache=True)
    resp = tg_send_photo(token, chat_id, photo)
    if not (isinstance(resp, dict) and resp.get("ok")):
        url = api_latest_draw_url(pool) or IMG_META[pool].get("draw")
        if url:
            resp = tg_send_photo(token, chat_id, url)
    remember_draw_file_id(pool, resp)
    return resp

def send_seal_photo(token, pool, chat_id):
    with IMG_LOCK:
        fid = IMG_STATE[pool].get("seal_file_id")
    if fid:
        return tg_send_photo(token, chat_id, fid)
    resp = tg_send_photo(token, chat_id, IMG_META[pool]["seal"])
    try:
        if isinstance(resp, dict) and resp.get("ok"):
            ph = (resp.get("result") or {}).get("photo") or []
            if ph:
                with IMG_LOCK:
                    IMG_STATE[pool]["seal_file_id"] = ph[-1].get("file_id")
    except Exception:
        pass
    return resp

CB_SNAP = {"A": {}, "B": {}}
CB_SNAP_LOCK = threading.Lock()

def cb_snapshot_save(pool, order):
    try:
        with CB_SNAP_LOCK:
            CB_SNAP[pool][str(order.get("id"))] = {
                "id": order.get("id"), "pool": pool, "type": order.get("type"),
                "user_id": str(order.get("user_id")), "username": order.get("username") or "",
                "name": order.get("name") or "", "amount": float(order.get("amount") or 0),
                "channel": order.get("channel") or "", "receipt": order.get("receipt") or "",
                "status": order.get("status"), "chat_id": order.get("chat_id"),
                "created": order.get("created") or "", "ts": time.time(),
            }
            if len(CB_SNAP[pool]) > 800:
                for k in sorted(CB_SNAP[pool], key=lambda x: CB_SNAP[pool][x].get("ts", 0))[:300]:
                    CB_SNAP[pool].pop(k, None)
    except Exception:
        pass

def cb_snapshot_get(pool, oid):
    with CB_SNAP_LOCK:
        return dict(CB_SNAP[pool].get(str(oid)) or {})

def order_text_view(order):
    tcn = "充值" if order.get("type") == "deposit" else "提现"
    amt = fmt_currency(order.get("amount"), "人民币", is_withdraw=(order.get("type") == "withdraw"))
    stcn = {"pending": "⏳待确认", "confirmed": "✅已确认", "rejected": "❌已拒绝"}.get(order.get("status"), order.get("status"))
    return (
        f"<b>{tcn}订单 #{order.get('id')}</b> | {amt} | {stcn}\n"
        f"客户：{esc(client_display_name(order))} (@{esc(order.get('username') or '-')}) ID:{order.get('user_id')}\n"
        f"渠道：{esc(order.get('channel') or '-')} | 收款：{esc(order.get('receipt') or '-')}\n"
        f"时间：{esc(order.get('created') or '-')}"
    )

def blacklist_keyboard(pool, page=0):
    s = STORES[pool]
    items = []
    try:
        with s.lock:
            bl = s.data.get("blacklist", {}) or {}
            for uid, v in bl.items():
                items.append((str(uid), (v or {}).get("reason") or "", (v or {}).get("time") or ""))
    except Exception:
        pass
    items.sort(key=lambda x: str(x[2]), reverse=True)
    total = len(items)
    per = 8
    pages = max(1, (total + per - 1) // per)
    page = max(0, min(int(page), pages - 1))
    cur = items[page * per:(page + 1) * per]
    rows = [[{"text": f"🚫 {u} {r[:8]}", "callback_data": f"cs_blview:{pool}:{u}"}] for u, r, _t in cur]
    nav = []
    if pages > 1:
        if page > 0:
            nav.append({"text": "⬅️上一页", "callback_data": f"cs_blist:{pool}:{page-1}"})
        nav.append({"text": f"{page+1}/{pages}", "callback_data": "noop"})
        if page < pages - 1:
            nav.append({"text": "下一页➡️", "callback_data": f"cs_blist:{pool}:{page+1}"})
    if nav:
        rows.append(nav)
    rows.append([
        {"text": "🔄 刷新列表", "callback_data": f"cs_blist:{pool}:{page}"},
        {"text": "✖️ 关闭", "callback_data": f"cs_blclose:{pool}"}
    ])
    txt = f"🚫 <b>用户黑名单（{pool}盘 · 共{total}人）</b>\n点击某个用户可【解除拉黑】。\n" + ("（暂无黑名单用户）" if not cur else "")
    return txt, {"inline_keyboard": rows}

def send_blacklist_panel(pool, chat_id, page=0, msg_id=None):
    txt, kb = blacklist_keyboard(pool, page)
    if msg_id:
        return tg_edit_message(BOTS[pool]["token"], chat_id, msg_id, txt, kb)
    return tg_send(BOTS[pool]["token"], chat_id, txt, kb, priority=0)

# ==================== 6. 数据存储 ====================
def bet_cost(bet):
    c = bet.get("cost")
    if c is not None:
        return float(c)
    if bet.get("bet_type") == "特码" and bet.get("num_amounts"):
        return float(sum(float(v) for v in bet["num_amounts"].values()))
    return float(bet.get("amount") or 0.0)

class BetStore:
    def __init__(self, path, pool):
        self.path = path
        self.pool = pool
        self.lock = threading.RLock()
        self._dirty = False
        self._flush_running = False
        self._last_offset_save = 0.0
        self._pending_by_id = {}
        self._pending_merge_map = {}
        self.data = {
            "users": {}, "bets": [], "orders": [], "blacklist": {},
            "next_id": 1, "order_next_id": 1,
            "announce": list(DEFAULT_GROUPS[pool]),
            "last_seal_key": "", "wait_state": {},
            "last_expect": "", "announced_expect": "", "announced_sp": "",
            "last_update_id": 0,
        }
        self._load()
        self.consolidate_pending()

    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    self.data = json.load(f)
            except Exception:
                pass
        for k, v in [
            ("users", {}), ("bets", []), ("orders", []), ("blacklist", {}),
            ("next_id", 1), ("order_next_id", 1), ("announce", list(DEFAULT_GROUPS[self.pool])),
            ("last_seal_key", ""), ("wait_state", {}), ("last_expect", ""),
            ("announced_expect", ""), ("announced_sp", ""), ("last_update_id", 0),
        ]:
            self.data.setdefault(k, v)
        other_pool = "B" if self.pool == "A" else "A"
        other_default = set(DEFAULT_GROUPS[other_pool])
        own_default = set(DEFAULT_GROUPS[self.pool])
        cleaned = []
        for x in [str(x) for x in self.data.get("announce", [])]:
            if not x.startswith("-") or x == str(CS_ID) or x in LEGACY_GROUPS:
                continue
            if x in other_default and x not in own_default:
                continue
            if x not in cleaned:
                cleaned.append(x)
        for g in DEFAULT_GROUPS[self.pool]:
            if g not in cleaned:
                cleaned.append(g)
        self.data["announce"] = cleaned
        self._rebuild_pending_indexes()
        self._schedule_save()

    def _merge_key(self, b):
        uid = str(b.get("user_id"))
        base = str(b.get("base_expect") or "")
        bt = b.get("bet_type")
        tg = str(b.get("target") or "")
        if bt == "特码":
            return (uid, base, "特码", "")
        return (uid, base, bt, tg)

    def _index_bet(self, b):
        bid = b.get("id")
        if not bid or b.get("status") != "pending":
            return
        self._pending_by_id[bid] = b
        self._pending_merge_map[self._merge_key(b)] = bid

    def _unindex_bet(self, b):
        bid = b.get("id")
        self._pending_by_id.pop(bid, None)
        key = self._merge_key(b)
        if self._pending_merge_map.get(key) == bid:
            self._pending_merge_map.pop(key, None)

    def _rebuild_pending_indexes(self):
        self._pending_by_id = {}
        self._pending_merge_map = {}
        for b in self.data.get("bets", []):
            if b.get("status") == "pending":
                self._index_bet(b)

    def consolidate_pending(self):
        with self.lock:
            pending = [b for b in self.data["bets"] if b.get("status") == "pending"]
            if not pending:
                self._rebuild_pending_indexes()
                return
            groups = {}
            for b in pending:
                groups.setdefault((str(b.get("user_id")), str(b.get("base_expect") or "")), []).append(b)
            changed = False
            for arr in groups.values():
                tc = [b for b in arr if b.get("bet_type") == "特码"]
                others = [b for b in arr if b.get("bet_type") != "特码"]
                merged_map = {}
                for b in others:
                    k = (b.get("bet_type"), str(b.get("target") or ""))
                    if k in merged_map:
                        f = merged_map[k]
                        f["amount"] = round(float(f.get("amount") or 0) + float(b.get("amount") or 0), 2)
                        f["cost"] = round(bet_cost(f) + bet_cost(b), 2)
                        b["status"] = "merged"
                        changed = True
                    else:
                        b["cost"] = round(bet_cost(b), 2)
                        merged_map[k] = b
                if tc:
                    tc.sort(key=lambda x: int(x.get("id") or 0))
                    first = tc[0]
                    na = {}
                    total_cost = 0.0
                    for b in tc:
                        if b.get("num_amounts"):
                            for n, v in b["num_amounts"].items():
                                n2 = str(n).zfill(2)
                                na[n2] = round(na.get(n2, 0.0) + float(v), 2)
                            total_cost += bet_cost(b)
                        else:
                            nums = [x.zfill(2) for x in str(b.get("target") or "").split(",") if x.strip().isdigit()]
                            amt = float(b.get("amount") or 0)
                            for n in nums:
                                na[n] = round(na.get(n, 0.0) + amt, 2)
                            total_cost += bet_cost(b)
                    first["num_amounts"] = na
                    first["target"] = ",".join(sorted(na.keys()))
                    first["cost"] = round(total_cost, 2)
                    vals = list(na.values())
                    first["amount"] = vals[0] if (vals and len(set(vals)) == 1) else round(sum(vals) / max(1, len(vals)), 2)
                    for b in tc[1:]:
                        b["status"] = "merged"
                        changed = True
                    if len(tc) > 1:
                        changed = True
            self._rebuild_pending_indexes()
            if changed:
                self._schedule_save()

    def _save(self):
        with self.lock:
            self._dirty = False
            self._last_offset_save = time.time()
            try:
                txt = json.dumps(self.data, ensure_ascii=False, separators=(",", ":"))
            except Exception as e:
                log(f"[{self.pool}] 序列化失败:", e)
                return
        try:
            tmp = self.path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(txt)
            os.replace(tmp, self.path)
        except Exception as e:
            log(f"[{self.pool}] 保存失败:", e)

    def _schedule_save(self):
        with self.lock:
            self._dirty = True
            if not self._flush_running:
                self._flush_running = True
                _bg_pool.submit(self._delayed_flush)

    def _delayed_flush(self):
        try:
            time.sleep(0.08)
            with self.lock:
                need = self._dirty
            if need:
                self._save()
        finally:
            with self.lock:
                self._flush_running = False
                if self._dirty:
                    self._flush_running = True
                    _bg_pool.submit(self._delayed_flush)

    def get_offset(self):
        with self.lock:
            return int(self.data.get("last_update_id") or 0)

    def set_offset_mem(self, offset):
        with self.lock:
            self.data["last_update_id"] = int(offset)
            now = time.time()
            if now - self._last_offset_save > 5.0:
                self._last_offset_save = now
                self._schedule_save()

    def is_blacklisted(self, uid):
        with self.lock:
            return str(uid) in self.data.get("blacklist", {})

    def ban_user(self, uid, reason="", by=CS_USERNAME):
        with self.lock:
            self.data.setdefault("blacklist", {})[str(uid)] = {"reason": reason, "by": by, "time": bj_str()}
            self._schedule_save()

    def unban_user(self, uid):
        with self.lock:
            bl = self.data.setdefault("blacklist", {})
            if str(uid) in bl:
                bl.pop(str(uid), None)
                self._schedule_save()
                return True
            return False

    def set_wait(self, uid, chat_id, state):
        key = f"{uid}|{chat_id}"
        with self.lock:
            if state:
                self.data["wait_state"][key] = state
            else:
                self.data["wait_state"].pop(key, None)
            self._schedule_save()

    def get_wait(self, uid, chat_id):
        with self.lock:
            return self.data["wait_state"].get(f"{uid}|{chat_id}")

    def add_announce(self, chat_id):
        cid = str(chat_id)
        if not cid.startswith("-") or cid == str(CS_ID):
            return
        with self.lock:
            lst = self.data.setdefault("announce", [])
            if cid not in [str(x) for x in lst]:
                lst.append(cid)
                self._schedule_save()

    def get_announce(self):
        with self.lock:
            lst = []
            for x in self.data.get("announce", []):
                sx = str(x)
                if sx.startswith("-") and sx != str(CS_ID) and sx not in LEGACY_GROUPS:
                    if sx not in lst:
                        lst.append(sx)
            for g in DEFAULT_GROUPS[self.pool]:
                if g not in lst:
                    lst.append(g)
            return lst

    def ensure_user(self, uid, name="", username=""):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].get(uid)
            if not u:
                u = {"id": uid, "name": name, "username": username, "balance": INIT_BALANCE, "created": bj_str()}
                self.data["users"][uid] = u
                self._schedule_save()
            else:
                ch = False
                if name and u.get("name") != name:
                    u["name"] = name
                    ch = True
                if username and u.get("username") != username:
                    u["username"] = username
                    ch = True
                if ch:
                    self._schedule_save()
            return dict(u)

    def set_pay_pwd(self, uid, pwd):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].setdefault(uid, {"id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()})
            u["pay_pwd"] = str(pwd)
            self._schedule_save()

    def get_pay_pwd(self, uid):
        with self.lock:
            return str(self.data["users"].get(str(uid), {}).get("pay_pwd") or "")

    def clear_pay_pwd(self, uid):
        with self.lock:
            u = self.data["users"].get(str(uid))
            if u and "pay_pwd" in u:
                u.pop("pay_pwd", None)
                self._schedule_save()

    def get_balance(self, uid):
        with self.lock:
            return float(self.data["users"].get(str(uid), {}).get("balance", 0.0))

    def deduct_balance(self, uid, total_cost):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].get(uid)
            if not u:
                return False, 0.0
            bal = float(u.get("balance", 0.0))
            if bal < total_cost:
                return False, bal
            u["balance"] = round(bal - total_cost, 2)
            self._schedule_save()
            return True, u["balance"]

    def add_balance(self, uid, delta):
        uid = str(uid)
        with self.lock:
            u = self.data["users"].setdefault(uid, {"id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()})
            u["balance"] = round(float(u.get("balance", 0.0)) + float(delta), 2)
            self._schedule_save()
            return u["balance"]

    def add_bets_merged(self, bet_list):
        with self.lock:
            ids = []
            for bet in bet_list:
                uid = str(bet.get("user_id"))
                base = str(bet.get("base_expect") or "")
                bt = bet.get("bet_type")
                tg = str(bet.get("target") or "")
                amt = float(bet.get("amount") or 0)
                cost = float(bet.get("cost") or amt)
                mkey = (uid, base, "特码", "") if bt == "特码" else (uid, base, bt, tg)
                existing_id = self._pending_merge_map.get(mkey)
                existing = self._pending_by_id.get(existing_id) if existing_id else None
                if existing:
                    if bt == "特码":
                        na = existing.setdefault("num_amounts", {})
                        if not na:
                            nums = [x.zfill(2) for x in str(existing.get("target") or "").split(",") if x.strip().isdigit()]
                            old_amt = float(existing.get("amount") or 0)
                            for n in nums:
                                na[n] = old_amt
                        for n, v in (bet.get("num_amounts") or {}).items():
                            n2 = str(n).zfill(2)
                            na[n2] = round(na.get(n2, 0.0) + float(v), 2)
                        existing["target"] = ",".join(sorted(na.keys()))
                        existing["cost"] = round(bet_cost(existing) + cost, 2)
                        vals = list(na.values())
                        existing["amount"] = vals[0] if (vals and len(set(vals)) == 1) else round(sum(vals) / max(1, len(vals)), 2)
                    else:
                        existing["amount"] = round(float(existing.get("amount") or 0) + amt, 2)
                        existing["cost"] = round(bet_cost(existing) + cost, 2)
                    ids.append(existing["id"])
                else:
                    bet["id"] = self.data["next_id"]
                    self.data["next_id"] += 1
                    bet["created"] = bj_str()
                    bet["status"] = "pending"
                    bet["cost"] = round(cost, 2)
                    self.data["bets"].append(bet)
                    self._index_bet(bet)
                    ids.append(bet["id"])
            self._schedule_save()
            return ids

    def pending_bets(self, base_expect=None):
        with self.lock:
            out = []
            for b in self._pending_by_id.values():
                if base_expect is not None and str(b.get("base_expect") or "") != str(base_expect):
                    continue
                out.append(dict(b))
            return out

    def cancel_user_bets(self, uid):
        uid = str(uid)
        with self.lock:
            cancelled = []
            total = 0.0
            for b in list(self._pending_by_id.values()):
                if str(b.get("user_id")) == uid:
                    b["status"] = "cancelled"
                    b["cancelled_at"] = bj_str()
                    total += bet_cost(b)
                    cancelled.append(b["id"])
                    self._unindex_bet(b)
            if cancelled:
                u = self.data["users"].setdefault(uid, {"id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()})
                u["balance"] = round(float(u.get("balance", 0.0)) + total, 2)
                self._schedule_save()
            return len(cancelled), round(total, 2)

    def mark_settled(self, bet_id, status, result):
        with self.lock:
            b = self._pending_by_id.get(bet_id)
            if b and b.get("status") == "pending":
                b["status"] = status
                b["result"] = result
                b["settled_at"] = bj_str()
                self._unindex_bet(b)
                self._schedule_save()
                return True
            return False

    def user_bets(self, uid, limit=10):
        uid = str(uid)
        with self.lock:
            out = []
            for b in reversed(self.data["bets"]):
                if str(b.get("user_id")) == uid and b.get("status") != "merged":
                    out.append(dict(b))
                    if len(out) >= limit:
                        break
            return out

    def user_orders(self, uid, limit=10):
        uid = str(uid)
        with self.lock:
            out = []
            for o in reversed(self.data["orders"]):
                if str(o.get("user_id")) == uid:
                    out.append(dict(o))
                    if len(out) >= limit:
                        break
            return out

    def user_stats(self, uid):
        uid = str(uid)
        with self.lock:
            arr = [b for b in self.data["bets"] if str(b.get("user_id")) == uid and b.get("status") != "merged"]
            profit = 0.0
            for b in arr:
                if b.get("status") in ("won", "lost", "push"):
                    profit += float((b.get("result") or {}).get("net_profit", 0.0))
            return {
                "total": len(arr),
                "won": sum(1 for b in arr if b.get("status") == "won"),
                "pending": sum(1 for b in arr if b.get("status") == "pending"),
                "profit": round(profit, 2),
            }

    def get_bet_by_id(self, bid):
        with self.lock:
            b = self._pending_by_id.get(bid)
            if b:
                return dict(b)
            for x in reversed(self.data["bets"]):
                if x.get("id") == bid:
                    return dict(x)
            return None

    def create_order(self, order):
        with self.lock:
            orders = self.data["orders"]
            pending_ids = {o.get("id") for o in orders if o.get("status") == "pending"}
            if len(pending_ids) < 20000:
                pool_free = [x for x in range(1, 20001) if x not in pending_ids]
                new_id = random.choice(pool_free) if pool_free else (max({o.get("id") for o in orders} or {0}) + 1)
            else:
                new_id = max({o.get("id") for o in orders} or {0}) + 1
            order["id"] = new_id
            self.data["order_next_id"] = max(self.data.get("order_next_id", 1), new_id + 1)
            order["created"] = bj_str()
            order["status"] = "pending"
            order["notified"] = False
            orders.append(order)
            self._schedule_save()
            return order["id"]

    def get_order(self, oid):
        try:
            oid_i = int(oid)
        except Exception:
            return None
        with self.lock:
            for o in reversed(self.data["orders"]):
                if o.get("id") == oid_i:
                    return dict(o)
            return None

    def update_order(self, oid, status, extra=None):
        try:
            oid_i = int(oid)
        except Exception:
            return None
        with self.lock:
            for o in self.data["orders"]:
                if o.get("id") == oid_i:
                    o["status"] = status
                    o["updated"] = bj_str()
                    if extra:
                        o.update(extra)
                    self._schedule_save()
                    return dict(o)
            return None

    def confirm_order(self, oid, by=""):
        try:
            oid_i = int(oid)
        except Exception:
            return False, "订单号无效"
        with self.lock:
            order = None
            for o in self.data["orders"]:
                if o.get("id") == oid_i:
                    order = o
                    break
            if not order:
                return False, "找不到该订单"
            if order.get("status") == "confirmed":
                return False, "该订单已是「已确认」状态"
            old_status = order.get("status")
            uid = str(order.get("user_id") or "")
            amt = float(order.get("amount") or 0.0)
            u = self.data["users"].setdefault(
                uid,
                {"id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()}
            )
            if order.get("type") == "deposit":
                if old_status != "confirmed":
                    u["balance"] = round(float(u.get("balance", 0.0)) + amt, 2)
            else:
                if old_status == "rejected":
                    u["balance"] = round(float(u.get("balance", 0.0)) - amt, 2)
            order["status"] = "confirmed"
            order["updated"] = bj_str()
            order["confirmed_by"] = by or CS_USERNAME
            self._schedule_save()
            return True, f"订单 #{oid_i} 已确认"

    def reject_order(self, oid, by=""):
        try:
            oid_i = int(oid)
        except Exception:
            return False, "订单号无效"
        with self.lock:
            order = None
            for o in self.data["orders"]:
                if o.get("id") == oid_i:
                    order = o
                    break
            if not order:
                return False, "找不到该订单"
            if order.get("status") == "rejected":
                return False, "该订单已是「已拒绝」状态"
            old_status = order.get("status")
            uid = str(order.get("user_id") or "")
            amt = float(order.get("amount") or 0.0)
            u = self.data["users"].setdefault(
                uid,
                {"id": uid, "name": "", "username": "", "balance": INIT_BALANCE, "created": bj_str()}
            )
            if order.get("type") == "withdraw":
                if old_status != "rejected":
                    u["balance"] = round(float(u.get("balance", 0.0)) + amt, 2)
            else:
                if old_status == "confirmed":
                    u["balance"] = round(float(u.get("balance", 0.0)) - amt, 2)
            order["status"] = "rejected"
            order["updated"] = bj_str()
            order["rejected_by"] = by or CS_USERNAME
            self._schedule_save()
            return True, f"订单 #{oid_i} 已拒绝"

    def mark_order_notified(self, oid):
        try:
            oid_i = int(oid)
        except Exception:
            return False
        with self.lock:
            for o in self.data["orders"]:
                if o.get("id") == oid_i:
                    if o.get("notified"):
                        return False
                    o["notified"] = True
                    self._schedule_save()
                    return True
            return False

    def all_orders(self, limit=50):
        with self.lock:
            arr = [dict(o) for o in reversed(self.data.get("orders", []))]
            return arr[:limit]

STORES = {"A": BetStore(DB_FILES["A"], "A"), "B": BetStore(DB_FILES["B"], "B")}
SEALED_STATE = {"A": False, "B": False}

def is_cs(user):
    return str(user.get("id") or "") == CS_ID or str(user.get("username") or "").lower() == CS_USERNAME.lower()

def broadcast(pool, text, reply_markup=None):
    token = BOTS[pool]["token"]
    targets = set(STORES[pool].get_announce())
    if not targets:
        return
    def _do():
        for cid in targets:
            try:
                tg_send(token, cid, text, reply_markup, priority=3)
            except Exception:
                pass
    _bg_pool.submit(_do)

def broadcast_photo_pool(pool, caption=None):
    token = BOTS[pool]["token"]
    targets = set(STORES[pool].get_announce())
    if not targets:
        return
    photo = get_draw_photo(pool, use_cache=True)
    def _do():
        ok_resp = None
        for cid in targets:
            try:
                r = tg_send_photo(token, cid, photo, caption=caption)
                if isinstance(r, dict) and r.get("ok") and not ok_resp:
                    ok_resp = r
            except Exception:
                pass
        if ok_resp:
            remember_draw_file_id(pool, ok_resp)
    _bg_pool.submit(_do)

def broadcast_photo(pool, photo, caption=None):
    token = BOTS[pool]["token"]
    targets = set(STORES[pool].get_announce())
    if not targets:
        return
    def _do():
        for cid in targets:
            try:
                tg_send_photo(token, cid, photo, caption=caption)
            except Exception:
                pass
    _bg_pool.submit(_do)

def client_display_name(order):
    return str(order.get("name") or order.get("username") or order.get("user_id") or "老板").strip()

def broadcast_recharge(pool, order):
    name = client_display_name(order)
    amt_str = fmt_currency(order.get("amount"), "人民币", False)
    ch = order.get("channel") or ""
    broadcast(pool, f"(●♡◡♡●)👍👍👍\n欢迎老板：{name}\n成功充值：{amt_str}" + (f"（{ch}）" if ch else "") + "\n祝老板好运连连，期期中特！")

def broadcast_withdraw(pool, order):
    name = client_display_name(order)
    amt_str = fmt_currency(order.get("amount"), "人民币", True)
    ch = order.get("channel") or ""
    broadcast(pool, f"꒰^ↀωↀ^꒱❤❤\n恭喜老板：{name}\n成功提现：{amt_str}" + (f"（{ch}）" if ch else "") + "\n祝老板生活愉快！！")

# ==================== 7. 时间判断 ====================
def now_minutes():
    n = bj_now()
    return n.hour * 60 + n.minute

def in_seal_window(pool):
    cur = now_minutes()
    sh, sm = SEAL_HM[pool]
    dh, dm = DRAW_HM[pool]
    return sh * 60 + sm <= cur < dh * 60 + dm + 2

def is_sealed(pool):
    return SEALED_STATE[pool] or in_seal_window(pool)

def after_draw_time(pool):
    cur = now_minutes()
    dh, dm = DRAW_HM[pool]
    return cur >= dh * 60 + dm

# ==================== 8. 开奖格式化 + 图片生成 ====================
def build_history_text(pool, records):
    valid = [r for r in records if is_valid_draw(r)][:HISTORY_LIMIT]
    if not valid:
        return "❌ 暂时无法获取完整开奖数据，请稍后再试。"
    yr = valid[0].get("year") if valid[0].get("year") else bj_year()
    lines = [
        f"📜 <b>{BOTS[pool]['name']} 最近 {len(valid)} 期开奖</b>",
        f"🐎 {yr}年（{zodiac_of_year(yr)}年）| 🔴红波 🔵蓝波 🟢绿波",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    for i, r in enumerate(valid, 1):
        exp = r.get("expect") or "----"
        nums = parse_draw_nums(r)
        sp = nums[-1]
        w = WAVE_EXACT.get(sp, "n")
        big = "和" if sp == 49 else ("大" if sp >= 25 else "小")
        odd = "单" if sp % 2 == 1 else "双"
        nums_str = " ".join(f"{n:02d}{WAVE_EMOJI.get(WAVE_EXACT.get(n,'n'),'⚪')}" for n in nums)
        lines.append(f"{i}. {esc(exp)} | {nums_str} | 特{sp:02d}{WAVE_EMOJI.get(w,'⚪')}{WAVE_CN.get(w,'?')}{num_zodiac(sp,yr)}{big}{odd}")
    lines.append("━━━━━━━━━━━━━━━━━━━━")
    lines.append("✅ 已开奖，请下注下一期")
    return "\n".join(lines)

_FONT_PATHS = [
    "/system/fonts/NotoSansCJK-Regular.ttc", "/system/fonts/NotoSansSC-Regular.otf",
    "/system/fonts/DroidSansFallbackFull.ttf", "/system/fonts/DroidSansFallback.ttf",
    "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
    "/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc", "/usr/share/fonts/truetype/wqy/wqy-microhei.ttc",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "C:/Windows/Fonts/msyh.ttc", "C:/Windows/Fonts/simhei.ttf", "/System/Library/Fonts/PingFang.ttc",
]
_FONT_CACHE = {}

def get_font(size, bold=False):
    if not HAS_PIL:
        return None
    key = (size, bold)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    for p in _FONT_PATHS:
        if os.path.exists(p):
            try:
                f = ImageFont.truetype(p, size=size)
                _FONT_CACHE[key] = f
                return f
            except Exception:
                pass
    try:
        f = ImageFont.load_default()
    except Exception:
        f = None
    _FONT_CACHE[key] = f
    return f

def _draw_center_text(draw, cx, cy, text, font, fill):
    if font is None:
        return
    try:
        bb = draw.textbbox((0, 0), text, font=font)
        tw, th = bb[2] - bb[0], bb[3] - bb[1]
        x, y = cx - tw / 2 - bb[0], cy - th / 2 - bb[1]
    except Exception:
        x, y = cx - len(text) * 5, cy - 8
    draw.text((x, y), text, font=font, fill=fill)

def render_history_image(pool, records):
    if not HAS_PIL:
        return None
    try:
        valid = [r for r in records if is_valid_draw(r)][:HISTORY_LIMIT]
        if not valid:
            return None
        yr = valid[0].get("year") if valid[0].get("year") else bj_year()
        width, header_h, row_h, pad = 820, 44, 44, 8
        height = header_h + row_h * len(valid) + pad * 2
        img = Image.new("RGB", (width, height), "#ffffff")
        draw = ImageDraw.Draw(img)
        font_header, font_exp, font_ball, font_res = get_font(20), get_font(18), get_font(15), get_font(19)
        draw.rectangle([0, 0, width, header_h], fill="#17a2b8")
        col1_end, col2_end, col3_end = 125, 585, 695
        for x in (col1_end, col2_end, col3_end):
            draw.line([(x, 0), (x, header_h)], fill="#ffffff", width=2)
        _draw_center_text(draw, col1_end / 2, header_h / 2, "期数", font_header, "#ffffff")
        _draw_center_text(draw, (col1_end + col2_end) / 2, header_h / 2, "正码", font_header, "#ffffff")
        _draw_center_text(draw, (col2_end + col3_end) / 2, header_h / 2, "特码", font_header, "#ffffff")
        _draw_center_text(draw, (col3_end + width) / 2, header_h / 2, "特码结果", font_header, "#ffffff")
        color_map = {"red": "#e0242a", "blue": "#1f6fd0", "green": "#1aa65b", "n": "#8c8c8c"}
        ball_w, ball_h, gap = 56, 28, 5
        total_balls_w = 6 * ball_w + 5 * gap
        start_ball_x = col1_end + ((col2_end - col1_end) - total_balls_w) / 2
        special_ball_x = col2_end + ((col3_end - col2_end) - ball_w) / 2
        for idx, r in enumerate(valid):
            y0 = header_h + pad + idx * row_h
            y1 = y0 + row_h
            draw.rectangle([0, y0, width, y1], fill="#ffffff" if idx % 2 == 0 else "#f4fbfd")
            draw.rectangle([0, y0, col1_end, y1], fill="#eaf8fb" if idx % 2 == 0 else "#e1f4f8")
            for x in (0, col1_end, col2_end, col3_end):
                draw.line([(x, y0), (x, y1)], fill="#d5e8ee", width=1)
            draw.line([(0, y1), (width, y1)], fill="#d5e8ee", width=1)
            exp = str(r.get("expect") or "----")
            nums = parse_draw_nums(r)
            if len(nums) != 7:
                continue
            sp, cy = nums[-1], (y0 + y1) / 2
            _draw_center_text(draw, col1_end / 2, cy, exp, font_exp, "#222222")
            for j, n in enumerate(nums[:-1]):
                fill = color_map.get(WAVE_EXACT.get(n, "n"), "#8c8c8c")
                bx0, by0 = start_ball_x + j * (ball_w + gap), cy - ball_h / 2
                draw.rounded_rectangle([bx0, by0, bx0 + ball_w, by0 + ball_h], radius=14, fill=fill)
                _draw_center_text(draw, bx0 + ball_w / 2, cy, f"{n:02d}{num_zodiac(n, yr)}", font_ball, "#ffffff")
            fill_sp = color_map.get(WAVE_EXACT.get(sp, "n"), "#8c8c8c")
            sx0, sy0 = special_ball_x, cy - ball_h / 2
            draw.rounded_rectangle([sx0, sy0, sx0 + ball_w, sy0 + ball_h], radius=14, fill=fill_sp)
            _draw_center_text(draw, sx0 + ball_w / 2, cy, f"{sp:02d}{num_zodiac(sp, yr)}", font_ball, "#ffffff")
            res_text = "和局" if sp == 49 else ("大" if sp >= 25 else "小") + ("单" if sp % 2 == 1 else "双")
            _draw_center_text(draw, (col3_end + width) / 2, cy, res_text, font_res, "#222222")
        draw.rectangle([0, 0, width - 1, height - 1], outline="#a8dce6", width=2)
        buf = io.BytesIO()
        img.save(buf, format="PNG", compress_level=1)
        return buf.getvalue()
    except Exception as e:
        log(f"[{pool}] render_history_image 异常: {e}")
        return None

# ==================== 9. 下注解析 ====================
ZODIAC_CHARS = "鼠牛虎兔龙蛇马羊猴鸡狗猪"
ZODIAC_RE = re.compile(f"[{ZODIAC_CHARS}]")
CN_NUM = {"二": 2, "三": 3, "四": 4, "五": 5, "2": 2, "3": 3, "4": 4, "5": 5}

UNKNOWN_FORMAT_TIP = (
    "无法识别下注格式，支持：\n"
    "⚠️ <b>重点提醒：特码多个号码中间必须留空格！</b>\n"
    "例如：<code>特码09 10 19押50</code>（09、10、19中间都要打空格）\n"
    "<code>特码08 押10</code> / <code>特08 押10</code>\n"
    "<code>特双 押88</code> / <code>特大 押88</code> / <code>特小 押88</code> / <code>特单 押88</code>\n"
    "<code>特肖龙 押10</code> / <code>特肖马 狗押50</code>\n"
    "<code>一肖蛇 押100</code> / <code>一肖狗 马押500</code> / <code>平特一肖兔 1000</code>\n"
    "<code>红波 押10</code> / <code>红 蓝波押50</code> / <code>红波押50 蓝波押60</code>\n"
    "<b>连肖：</b>\n"
    "<code>二连肖猪狗押50</code>（4.2倍，含马3.8）\n"
    "<code>三连肖猪狗马押50</code>（11.5倍，含马9.5）\n"
    "<code>四连肖猪狗马兔押50</code>（31倍，含马29.8）\n"
    "<code>五连肖猪狗马兔龙押50</code>（100倍，含马88）\n"
    f"💬 <b>如果不会下注，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a></b>"
)

def normalize_bet_text(text):
    s = str(text or "").strip()
    s = s.replace("：", " ").replace(":", " ").replace("，", " ").replace(",", " ")
    s = s.replace("；", " ").replace(";", " ")
    s = re.sub(r"\s*(?:元|块|圆|人民币|RMB|rmb|CNY|cny)\s*$", "", s)
    return re.sub(r"\s+", " ", s)

def extract_zodiacs(s):
    out = []
    for z in ZODIAC_RE.findall(str(s or "")):
        if z not in out:
            out.append(z)
    return out

def split_target_amount(rest):
    rest = str(rest or "").strip().replace("：", " ").replace(":", " ")
    if not rest:
        return None, None
    if "押" in rest or "压" in rest:
        parts = re.split(r"[押压]", rest, maxsplit=1)
        target_part = parts[0].strip()
        amt_part = parts[1].strip()
    else:
        m = re.search(r"(\d+(?:\.\d+)?)(?:\s*(?:元|块|圆|人民币|RMB|rmb|CNY|cny|U|USDT|u|usdt))?\s*$", rest)
        if not m:
            return None, None
        amt_part = m.group(1)
        target_part = rest[:m.start()].strip()
    amt = parse_amount_value(amt_part)
    if amt is None:
        amt = parse_amount_value(re.sub(r"\s+", "", amt_part))
    return target_part, amt

def parse_lianxiao(line):
    s = normalize_bet_text(line)
    s = re.sub(r"^(下注|投注|押注|bet)\s*", "", s, flags=re.I).strip()
    m = re.match(r"^([二三四五2-5])连肖\s*(.+)$", s)
    if not m:
        return None, None
    cnt = CN_NUM.get(m.group(1))
    if not cnt:
        return None, "连肖格式错误"
    rest = m.group(2).strip()
    target_part, amt = split_target_amount(rest)
    if target_part is None or amt is None:
        return None, f"格式：{m.group(1)}连肖{'猪狗' if cnt == 2 else '猪狗马'}押50"
    zs = extract_zodiacs(target_part)
    if len(zs) != cnt:
        return None, f"❌ {LIANXIAO_CN[cnt]}必须正好选择 {cnt} 个生肖，您输入了 {len(zs)} 个。"
    rem = re.sub(f"[{ZODIAC_CHARS}\\s,，、/]+", "", target_part)
    if rem:
        return None, "生肖格式有误，例如：二连肖猪狗押50\n不会下注请联系客服"
    return ("连肖", ",".join(zs), amt), None

def _parse_tema_nums(nums_part, amt):
    nums_part = str(nums_part or "").strip()
    rem = re.sub(r"[\d\s,，、/]+", "", nums_part)
    if rem:
        return [], "特码号码格式有误"
    if re.fullmatch(r"\d{3,}", nums_part):
        return [], (
            "❌ 特码多个号码中间必须留空格！\n"
            "正确格式例如：<code>特码09 10 19押50</code>\n"
            f"不会下注请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a>"
        )
    nums = re.findall(r"\d{1,2}", nums_part)
    if not nums:
        return [], "请输入特码号码01-49，中间用空格隔开"
    clean = []
    for x in nums:
        v = int(x)
        if not (1 <= v <= 49):
            return [], "特码号码必须在01-49之间"
        c = f"{v:02d}"
        if c not in clean:
            clean.append(c)
    return [("特码", ",".join(sorted(clean)), amt)], None

def split_bet_segments(line):
    s = normalize_bet_text(line)
    s = re.sub(r"^(下注|投注|押注|bet)\s*", "", s, flags=re.I).strip()
    if not s:
        return []
    if "押" in s or "压" in s:
        segs = []
        pos = 0
        pat = re.compile(r"([^押压]+?[押压]\s*\d+(?:\.\d+)?(?:\s*(?:元|块|圆|人民币|RMB|rmb|CNY|cny|U|USDT|u|usdt))?)")
        matches = list(pat.finditer(s))
        if matches:
            for m in matches:
                seg = m.group(1).strip()
                if seg:
                    segs.append(seg)
                pos = m.end()
            tail = s[pos:].strip()
            if tail:
                segs.append(tail)
            return segs
        return [s]
    kw_pat = re.compile(
        r"(?:特码\s*\d[\d\s]*|特\s*\d[\d\s]*|特肖\s*[鼠牛虎兔龙蛇马羊猴鸡狗猪\s,，、]+|"
        r"(?:平特一肖|平特肖|一肖)\s*[鼠牛虎兔龙蛇马羊猴鸡狗猪\s,，、]+|"
        r"特[大小单双]|(?:[红蓝绿]波?\s*)+|[二三四五2-5]连肖\s*[鼠牛虎兔龙蛇马羊猴鸡狗猪\s,，、]+)"
        r"\s*\d+(?:\.\d+)?(?:\s*(?:元|块|圆|人民币|RMB|rmb|CNY|cny|U|USDT|u|usdt))?"
    )
    matches = [m.group(0).strip() for m in kw_pat.finditer(s) if m.group(0).strip()]
    return matches if matches else [s]

def parse_segment(seg):
    s = re.sub(r"^(下注|投注|押注|bet)\s*", "", str(seg or "").strip(), flags=re.I).strip()
    if not s:
        return [], ""
    lx_res, lx_err = parse_lianxiao(s)
    if lx_res:
        return [lx_res], None
    if lx_err:
        return [], lx_err
    tp, amt = split_target_amount(s)
    if tp is None or amt is None:
        return [], UNKNOWN_FORMAT_TIP
    m = re.match(r"^特码\s*(.+)$", tp)
    if m:
        return _parse_tema_nums(m.group(1), amt)
    if re.match(r"^特\s*\d", tp):
        return _parse_tema_nums(re.sub(r"^特\s*", "", tp), amt)
    m = re.match(r"^特\s*(大|小|单|双)$", tp)
    if m:
        return [("特大小单双", m.group(1), amt)], None
    m = re.match(r"^特肖\s*(.+)$", tp)
    if m:
        zpart = m.group(1).strip()
        zs = extract_zodiacs(zpart)
        rem = re.sub(f"[{ZODIAC_CHARS}\\s,，、/]+", "", zpart)
        if zs and not rem:
            return [("特肖", z, amt) for z in zs], None
        return [], "特肖格式错误，例如：特肖龙 押10"
    m = re.match(r"^(?:平特一肖|平特肖|一肖)\s*(.+)$", tp)
    if m:
        zpart = m.group(1).strip()
        zs = extract_zodiacs(zpart)
        rem = re.sub(f"[{ZODIAC_CHARS}\\s,，、/]+", "", zpart)
        if zs and not rem:
            return [("平特肖", z, amt) for z in zs], None
        return [], "一肖格式错误，例如：一肖蛇 押100"
    tp_no = re.sub(r"^特\s*", "", tp).strip()
    if re.match(r"^[红蓝绿波\s,，、/]+$", tp_no) and re.search(r"[红蓝绿]", tp_no):
        colors = []
        for ch in re.findall(r"[红蓝绿]", tp_no):
            c = ch + "波"
            if c not in colors:
                colors.append(c)
        if colors:
            return [("波色", c, amt) for c in colors], None
    return [], UNKNOWN_FORMAT_TIP

def parse_bets_from_line(line):
    segs = split_bet_segments(line)
    out, errs = [], []
    for seg in segs:
        res, err = parse_segment(seg)
        if res:
            out.extend(res)
        elif err:
            errs.append(err)
    return out, errs

def parse_bets_from_text(text):
    parsed_list, errors = [], []
    for ln in str(text or "").splitlines():
        ln = ln.strip()
        if not ln:
            continue
        bets, errs = parse_bets_from_line(ln)
        if bets:
            parsed_list.extend(bets)
        if errs:
            errors.extend(errs)
    return parsed_list, errors

def bet_odds(bet_type, target):
    if bet_type == "特码":
        return ODDS["特码"]
    if bet_type == "特大小单双":
        return ODDS["特大小单双"]
    if bet_type == "特肖":
        return ODDS["特肖_马"] if target == "马" else ODDS["特肖_其他"]
    if bet_type == "平特肖":
        return ODDS["平特肖_马"] if target == "马" else ODDS["平特肖_其他"]
    if bet_type == "波色":
        return ODDS.get(target, ODDS["蓝波"])
    if bet_type == "连肖":
        zs = [z for z in str(target or "").split(",") if z]
        normal, horse = LIANXIAO_ODDS.get(len(zs), (0.0, 0.0))
        return horse if "马" in zs else normal
    return 0.0

def bet_label(bet):
    bt = bet.get("bet_type")
    tg = str(bet.get("target") or "")
    if bt == "平特肖":
        return f"平特一肖{tg}"
    if bt == "特肖":
        return f"特肖{tg}"
    if bt == "特大小单双":
        return f"特{tg}"
    if bt == "特码":
        res = bet.get("result") or {}
        if res.get("win") == "won" and res.get("sp"):
            return f"特码{res['sp']}"
        return "特码"
    if bt == "波色":
        return tg
    if bt == "连肖":
        zs = [z for z in tg.split(",") if z]
        return f"{LIANXIAO_CN.get(len(zs), str(len(zs)) + '连肖')}{''.join(zs)}"
    return f"{bt}{tg}"

def bet_amount_text(bet, prefix="押"):
    cost = bet_cost(bet)
    if bet.get("bet_type") == "特码" and bet.get("num_amounts"):
        na = bet["num_amounts"]
        if na:
            return " ".join(f"{n}押{fmt_amount(na[n])}" for n in sorted(na.keys()))
    return f"{prefix}{fmt_amount(cost)}"

def build_bet_orders(pool, uid, chat_id, bet_type, target, amount, base_expect):
    base = {"pool": pool, "user_id": str(uid), "chat_id": chat_id, "base_expect": str(base_expect or "")}
    if bet_type == "特码":
        clean = [f"{int(x):02d}" for x in target.split(",") if x.strip().isdigit()]
        na = {n: float(amount) for n in clean}
        o = dict(base)
        o.update({"bet_type": "特码", "target": ",".join(sorted(na.keys())),
                  "num_amounts": na, "amount": float(amount), "cost": float(amount) * len(na)})
        return [o], float(amount) * len(na)
    o = dict(base)
    o.update({"bet_type": bet_type, "target": target, "amount": float(amount), "cost": float(amount)})
    return [o], float(amount)

# ==================== 10. 结算 ====================
def judge_bet(bet, rec):
    yr = rec.get("year") or bj_year()
    nums = parse_draw_nums(rec)
    if not is_valid_draw(rec):
        return "lost", 0.0, "开奖无效", 0.0
    sp = nums[-1]
    w_sp = WAVE_EXACT.get(sp, "n")
    z_sp = num_zodiac(sp, yr)
    all_z = set(num_zodiac(n, yr) for n in nums)
    bt = str(bet.get("bet_type") or "")
    tg = str(bet.get("target") or "")
    amt = float(bet.get("amount") or 0.0)

    if bt == "特码":
        na = bet.get("num_amounts")
        if na:
            total_cost = sum(float(v) for v in na.values())
            sp_key = f"{sp:02d}"
            if sp_key in na or str(sp) in na:
                win_amt = float(na.get(sp_key, na.get(str(sp), 0.0)))
                payout = win_amt * ODDS["特码"]
                return "won", payout, f"特码命中 {colored_ball_plain(sp, yr, True)}", payout - total_cost
            return "lost", 0.0, f"特码未命中，开奖特码 {sp:02d}", -total_cost
        if int(tg) == sp:
            payout = amt * ODDS["特码"]
            return "won", payout, f"特码命中 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特码 {sp:02d} 未命中", -amt

    if bt == "特大小单双":
        if sp == 49:
            return "push", amt, "特码49和局，退回本金", 0.0
        win = ((tg == "大" and 25 <= sp <= 48) or (tg == "小" and 1 <= sp <= 24)
               or (tg == "单" and sp % 2 == 1) or (tg == "双" and sp % 2 == 0))
        if win:
            payout = amt * ODDS["特大小单双"]
            return "won", payout, f"特{tg}命中，特码 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特{tg}未中，特码 {sp:02d}", -amt

    if bt == "特肖":
        if z_sp == tg:
            mult = ODDS["特肖_马"] if tg == "马" else ODDS["特肖_其他"]
            payout = amt * mult
            return "won", payout, f"特肖{tg}命中，{colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"特肖{tg}未中，特码 {sp:02d} 属{z_sp}", -amt

    if bt == "平特肖":
        if tg in all_z:
            mult = ODDS["平特肖_马"] if tg == "马" else ODDS["平特肖_其他"]
            payout = amt * mult
            return "won", payout, f"平特肖{tg}命中", payout - amt
        return "lost", 0.0, f"平特肖{tg}未中", -amt

    if bt == "波色":
        want = {"红波": "red", "蓝波": "blue", "绿波": "green"}.get(tg, "")
        if w_sp == want:
            payout = amt * ODDS[tg]
            return "won", payout, f"{tg}命中，特码 {colored_ball_plain(sp, yr, True)}", payout - amt
        return "lost", 0.0, f"{tg}未中，特码 {sp:02d} 为{WAVE_FULL.get(w_sp, '?')}", -amt

    if bt == "连肖":
        zs = [z for z in tg.split(",") if z]
        label = f"{LIANXIAO_CN.get(len(zs), '连肖')}{''.join(zs)}"
        if zs and all(z in all_z for z in zs):
            payout = amt * bet_odds("连肖", tg)
            return "won", payout, f"{label}命中", payout - amt
        return "lost", 0.0, f"{label}未中", -amt

    return "lost", 0.0, "未知类型", -amt

# ==================== 11. 封盘 / 开奖播报 ====================
def build_seal_broadcast(pool, base_expect=None):
    s = STORES[pool]
    if base_expect is None:
        with _lock:
            lt = SNAP[pool].get("latest")
        base_expect = str((lt or {}).get("expect") or s.data.get("last_expect") or "")
    bets = s.pending_bets(base_expect if base_expect else None)
    users = set(str(b.get("user_id")) for b in bets)
    total = sum(bet_cost(b) for b in bets)
    lines = [BOTS[pool]["title"], f"盘口：{BOTS[pool]['name']}",
             f"本期人数：{len(users)}", f"列表总分：{total:.0f}"]
    if base_expect:
        lines.append(f"期号基准：{esc(base_expect)}")
    lines.append("-----本期下注玩家-----")
    if not bets:
        lines.append("本期暂无下注")
    else:
        for b in bets:
            lines.append(
                f"私 [{mask_uid(b.get('user_id'))}] {bet_label(b)} "
                f"{bet_amount_text(b, '')}({bet_odds(b.get('bet_type'), str(b.get('target') or ''))}赔率)"
            )
    return "\n".join(lines)

def send_seal_broadcast(pool, base_expect):
    text = f"本期已封盘\n\n期号：{esc(base_expect or '-')}\n状态：本期已停止接收下注。\n\n祝所有老板今晚爆庄（中大奖发大财）"
    token = BOTS[pool]["token"]
    targets = set(STORES[pool].get_announce())
    if not targets:
        return
    def _do():
        for cid in targets:
            try:
                send_seal_photo(token, pool, cid)
                tg_send(token, cid, text, priority=1)
                tg_send(token, cid, build_seal_broadcast(pool, base_expect), priority=1)
            except Exception:
                pass
    _bg_pool.submit(_do)

def announce_and_settle_pool(pool, rec):
    if not is_valid_draw(rec):
        return
    exp = str(rec.get("expect") or "")
    if not exp or not exp.startswith(str(bj_year())):
        return
    s = STORES[pool]
    nums = parse_draw_nums(rec)
    sp = nums[-1]
    sp_str = str(sp)
    exp_n = expect_num(exp)
    with s.lock:
        if str(s.data.get("announced_expect") or "") == exp and str(s.data.get("announced_sp") or "") == sp_str:
            return

    by_chat = {}
    for bet in s.pending_bets():
        base = str(bet.get("base_expect") or "")
        if base == exp:
            continue
        base_n = expect_num(base)
        if base_n and exp_n and exp_n <= base_n:
            continue
        win, payout, detail, net = judge_bet(bet, rec)
        if payout > 0:
            s.add_balance(bet["user_id"], payout)
        if s.mark_settled(bet["id"], win, {
            "expect": exp, "win": win, "payout": round(payout, 2),
            "net_profit": round(net, 2), "detail": detail, "sp": sp_str,
        }):
            by_chat.setdefault((bet["user_id"], bet["chat_id"]), []).append((bet, win, payout, detail, net))

    with s.lock:
        s.data["announced_expect"] = exp
        s.data["last_expect"] = exp
        s.data["announced_sp"] = sp_str
        s._schedule_save()

    cfg = BOTS[pool]
    token = cfg["token"]
    yr = rec.get("year") or bj_year()
    w_sp = WAVE_EXACT.get(sp, "n")
    emoji_sp = WAVE_EMOJI.get(w_sp, "⚪")
    wcn_sp = WAVE_CN.get(w_sp, "?")
    colored_line = " ".join(colored_ball_plain(n, yr) for n in nums)
    big = "和" if sp == 49 else ("大" if sp >= 25 else "小")
    odd = "单" if sp % 2 == 1 else "双"
    wave_line = f"{emoji_sp}{wcn_sp}{big}{odd}"

    winners = []
    with s.lock:
        for b in s.data["bets"]:
            if b.get("status") != "won":
                continue
            res = b.get("result") or {}
            if str(res.get("expect") or "") != exp:
                continue
            payout = float(res.get("payout") or 0.0)
            o = bet_odds(b.get("bet_type"), str(b.get("target") or ""))
            winners.append(f"私 [{mask_uid(b.get('user_id'))}] {bet_label(b)} {payout:.1f} (赔率：{o})")

    bcast = [cfg["title"], f"盘口：{cfg['name']}", f"◆期号：{esc(exp)}",
             f"◆本期结果：{colored_line}", wave_line, "", "本期中奖玩家："]
    bcast.extend(winners if winners else ["无"])
    broadcast_photo_pool(pool)
    broadcast(pool, "\n".join(bcast))

    for (uid, chat_id), items in by_chat.items():
        bal = s.get_balance(uid)
        total_payout = sum(x[2] for x in items)
        total_net = sum(x[4] for x in items)
        lines = [
            f"🔔 开奖结算 · {cfg['name']}",
            f"期号：<b>{esc(exp)}</b>",
            f"开奖：{' '.join(colored_ball_plain(n, yr) for n in nums[:-1])} + {colored_ball_plain(sp, yr, True)}",
            f"特码：<b>{sp:02d}{emoji_sp}{wcn_sp}{num_zodiac(sp, yr)}</b>",
            "━━━━━━━━━━━━━━━━━━━━",
        ]
        for bet, st, payout, detail, net in items:
            icon = "🎉 中奖" if st == "won" else ("↩️ 和局" if st == "push" else "📉 未中")
            lines.append(
                f"{icon} | {esc(bet_label(bet))} | {bet_amount_text(bet, '押')}\n"
                f"  {esc(detail)} | 派彩 {payout:.2f} | 净盈亏 {net:+.2f}"
            )
        lines.extend([
            "━━━━━━━━━━━━━━━━━━━━",
            f"💰 本次派彩合计：<b>{total_payout:.2f}</b> | 净盈亏：<b>{total_net:+.2f}</b>",
            f"当前余额：<b>{bal:.2f}</b>",
        ])
        tg_send_async(token, chat_id, "\n".join(lines), priority=0)
        try:
            _bg_pool.submit(send_draw_photo, token, chat_id, pool)
        except Exception:
            pass

# ==================== 12. 菜单与键盘 ====================
def grid_keyboard(is_cs_user=False, pool="A"):
    kb = [
        [{"text": "🟢 开始"}, {"text": "📋 近期投注账单"}, {"text": "🥇 个人中心"}],
        [{"text": "🏦 余额"}, {"text": "📜 历史开奖"}, {"text": "🧾 流水"}],
        [{"text": "💰 充值"}, {"text": "💸 提现"}, {"text": "💬 客服"}],
        [{"text": "❌ 取消下注/改单"}],
    ]
    if is_cs_user:
        kb.append([{"text": "📦 客服订单查询"}, {"text": "📋 黑名单列表", "callback_data": f"cs_blist:{pool}:0"}])
        kb.append([{"text": "🚫 查看用户黑名单", "callback_data": f"cs_blist:{pool}:0"}])
    return {"keyboard": kb, "resize_keyboard": True, "is_persistent": True, "one_time_keyboard": False}

def remove_keyboard():
    return {"remove_keyboard": True}

def send_welcome(pool, chat_id, is_group=False, cs_flag=False):
    if is_group:
        tg_send(BOTS[pool]["token"], chat_id,
                "群里直接发「历史记录」查看近20期开奖图片，发「客服」联系官方客服。",
                remove_keyboard(), priority=0)
        return
    sh, sm = SEAL_HM[pool]
    dh, dm = DRAW_HM[pool]
    text = (
        f"🟢 <b>{BOTS[pool]['title']}</b>\n\n"
        f"⏰ 封盘时间：<b>{sh:02d}:{sm:02d}</b>\n"
        f"🎯 开奖时间：<b>{dh:02d}:{dm:02d}</b>\n\n"
        "波色标记：🔴红波 🔵蓝波 🟢绿波\n━━━━━━━━━━━━━━━━━━━━\n"
        "⚠️ <b>重点提醒：特码多个号码中间必须留空格！</b>\n"
        "例如：<code>特码09 10 19押50</code>（09、10、19中间必须打空格）\n"
        "<code>特码08 押10</code> / <code>特08 押10</code>\n"
        "【特大小单双】<code>特双 押88</code>（2.02倍）\n"
        "【特肖】<code>特肖龙 押10</code> / <code>特肖马 狗押50</code>\n"
        "【平特肖】<code>一肖蛇 押100</code> / <code>一肖狗 马押500</code>\n"
        "【波色】<code>红波押50 蓝波押60</code>\n"
        "【连肖】<code>二连肖猪狗押50</code>（4.2倍）/ <code>三连肖猪狗马押50</code>（11.5倍）\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"💰 充值最低：<b>{MIN_DEPOSIT_RMB:.0f} 人民币</b> 起（支持微信/支付宝/USDT）\n"
        f"💸 提现最低：<b>{MIN_WITHDRAW_RMB:.0f} 人民币</b> 起（支持微信/支付宝/USDT）\n"
        f"每次充值请先联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 获取最新充值通道。\n"
        "USDT 充/提请联系客服获取最新汇率，按人民币折算。\n"
        f"官方客服：<a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n{CS_VERIFY_TIP}\n\n"
        f"💬 <b>如果不会下注，请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a></b>"
    )
    tg_send(BOTS[pool]["token"], chat_id, text, grid_keyboard(cs_flag), priority=0)

def send_bill(pool, chat_id, uid, cs_flag=False):
    s = STORES[pool]
    bets = s.user_bets(uid, limit=15)
    bal = s.get_balance(uid)
    with _lock:
        lt = SNAP[pool].get("latest")
    base_exp = str((lt or {}).get("expect") or s.data.get("last_expect") or "-") if is_valid_draw(lt) else str(s.data.get("last_expect") or "-")
    pending = [b for b in bets if b.get("status") == "pending"]
    pending_total = sum(bet_cost(b) for b in pending)
    lines = [
        "📋 <b>近期投注账单</b>", f"盘口：{BOTS[pool]['name']}",
        f"当前基准期号：<b>{esc(base_exp)}</b>",
        f"待开奖注单：{len(pending)}笔 / 共 <b>{pending_total:.0f}</b>",
        f"当前余额：<b>{bal:.2f}</b>", "━━━━━━━━━━━━━━━━━━━━",
    ]
    if not bets:
        lines.append("暂无投注记录")
    else:
        st_map = {"pending": "⏳待开奖", "won": "🎉中奖", "lost": "📉未中", "push": "↩️和局", "cancelled": "❌已取消"}
        for b in bets:
            st = st_map.get(b.get("status"), "?")
            res = b.get("result") or {}
            extra = f" | 开奖:{esc(res.get('expect'))} 派彩:{float(res.get('payout') or 0):.2f}" if res else ""
            lines.append(
                f"#{b['id']} {bet_label(b)} {bet_amount_text(b, '押')} [{st}]\n"
                f"  基准期:{esc(b.get('base_expect') or '-')} | {b.get('created')}{extra}"
            )
    tg_send(BOTS[pool]["token"], chat_id, "\n".join(lines), grid_keyboard(cs_flag), priority=0)

def send_profile(pool, chat_id, uid, cs_flag=False):
    s = STORES[pool]
    bal = s.get_balance(uid)
    st = s.user_stats(uid)
    with s.lock:
        u = dict(s.data["users"].get(str(uid), {}))
    has_pwd = "已设置" if s.get_pay_pwd(uid) else "未设置"
    text = (
        f"🥇 <b>个人中心</b>\n用户名：@{esc(u.get('username') or '-')}\n昵称：{esc(u.get('name') or '-')}\n"
        f"盘口：{BOTS[pool]['name']} ({pool})\n提现密码：{has_pwd}\n━━━━━━━━━━━━━━━━━━━━\n"
        f"💰 当前余额：<b>{bal:.2f}</b>\n📋 总注单：{st['total']} | 中奖：{st['won']} | 待开奖：{st['pending']}\n"
        f"📈 累计净盈亏：<b>{st['profit']:+.2f}</b>"
    )
    tg_send(BOTS[pool]["token"], chat_id, text, grid_keyboard(cs_flag), priority=0)

def send_balance(pool, chat_id, uid, cs_flag=False):
    s = STORES[pool]
    tg_send(BOTS[pool]["token"], chat_id,
            f"🏦 <b>我的余额</b>\n当前余额：<b>{s.get_balance(uid):.2f}</b>",
            grid_keyboard(cs_flag), priority=0)

def send_history(pool, chat_id, is_group=False, cs_flag=False):
    kb = remove_keyboard() if is_group else grid_keyboard(cs_flag)
    token = BOTS[pool]["token"]
    try:
        do_refresh(pool, force=True, min_interval=0.0)
    except Exception:
        pass
    with _lock:
        snap = dict(SNAP[pool])
    lst = [r for r in (snap.get("list") or []) if is_valid_draw(r)]
    if not lst and is_valid_draw(snap.get("latest")):
        lst = [snap["latest"]]
    if not lst:
        tg_send(token, chat_id, "❌ 暂时无法获取完整开奖数据，请稍后再试。", kb, priority=0)
        return
    lst.sort(key=lambda r: (expect_num(r.get("expect")), str(r.get("openTime") or "")), reverse=True)
    valid = lst[:HISTORY_LIMIT]
    png = render_history_image(pool, valid)
    if png:
        res = tg_send_photo_bytes(token, chat_id, png, filename=f"history_{pool}.png", reply_markup=kb)
        if res and res.get("ok"):
            return
    tg_send(token, chat_id, build_history_text(pool, valid), kb, priority=0)

def send_flow(pool, chat_id, uid, cs_flag=False):
    s = STORES[pool]
    bets = s.user_bets(uid, 10)
    orders = s.user_orders(uid, 10)
    lines = ["🧾 <b>最近流水（投注/充提）</b>", "━━━━━━━━━━━━━━━━━━━━"]
    if orders:
        lines.append("<b>【充提订单】</b>")
        for o in orders:
            tcn = "充值" if o["type"] == "deposit" else "提现"
            amt_str = fmt_currency(o.get("amount"), "人民币", is_withdraw=(o["type"] == "withdraw"))
            stcn = {"pending": "待客服确认", "confirmed": "已确认", "rejected": "已拒绝"}.get(o.get("status"), o.get("status"))
            ch = o.get("channel") or "-"
            lines.append(f"#{o['id']} {tcn} {amt_str} [{ch}] [{stcn}] {o.get('created')}")
    else:
        lines.append("暂无充提订单")
    lines.append("───")
    if bets:
        lines.append("<b>【最近投注】</b>")
        for b in bets:
            st_cn = {"pending": "待开奖", "won": "中奖", "lost": "未中", "push": "和局", "cancelled": "已取消"}.get(b.get("status"), "?")
            lines.append(f"#{b['id']} {bet_label(b)} {bet_amount_text(b, '押')} [{st_cn}] {b.get('created')}")
    else:
        lines.append("暂无投注记录")
    tg_send(BOTS[pool]["token"], chat_id, "\n".join(lines), grid_keyboard(cs_flag), priority=0)

def send_service(pool, chat_id, is_group=False, cs_flag=False):
    kb = remove_keyboard() if is_group else grid_keyboard(cs_flag)
    extra_btn = [[{"text": "📦 查看全部充提订单（客服专属）", "callback_data": f"cs_orders:{pool}"}]] if cs_flag else []
    reply_markup = {"inline_keyboard": [[{"text": "💬 联系客服 @cc0549888", "url": CS_LINK}]] + extra_btn} if not is_group else kb
    tg_send(
        BOTS[pool]["token"], chat_id,
        f"💬 <b>官方客服</b>\n\n客服飞机用户名：<a href=\"{CS_LINK}\">@{CS_USERNAME}</a>\n"
        f"{CS_VERIFY_TIP}\n\n"
        f"⚠️ 充值时请优先联系客服获取最新充值通道。\n"
        f"USDT 充/提请联系客服获取最新汇率，按人民币折算。\n"
        + ("\n👑 您是客服，点击下方按钮或底部【📦 客服订单查询】查看全部玩家充提订单。" if cs_flag else
           "\n如需帮助请点击上方联系客服。"),
        reply_markup, priority=0
    )

def send_history_cached_first(pool, chat_id, is_group=False, cs_flag=False):
    global _RHI_EXP
    with _lock:
        snap = dict(SNAP[pool])
    lst = [r for r in (snap.get("list") or []) if is_valid_draw(r)]
    cache_list = load_history_cache(pool)
    merged = dedup_sort(lst + cache_list)[:HISTORY_LIMIT]
    kb = remove_keyboard() if is_group else grid_keyboard(cs_flag)
    _RHI_EXP = str((merged[0] or {}).get("expect") or "") if merged else ""
    try:
        png = render_history_image(pool, merged) if merged else None
    finally:
        _RHI_EXP = ""
    if png:
        tg_send_photo_bytes(BOTS[pool]["token"], chat_id, png, filename=f"history_{pool}.png", reply_markup=kb)
    else:
        tg_send(BOTS[pool]["token"], chat_id, "⏳ 正在获取开奖数据…", kb, priority=0)
    def _sync():
        try:
            do_refresh(pool, force=True, min_interval=0.0)
        except Exception:
            pass
        with _lock:
            new_list = [r for r in (SNAP[pool].get("list") or []) if is_valid_draw(r)]
        new_list = dedup_sort(new_list + cache_list)[:HISTORY_LIMIT]
        old_exp = str((merged[0] or {}).get("expect") or "") if merged else ""
        new_exp = str((new_list[0] or {}).get("expect") or "") if new_list else ""
        global _RHI_EXP
        _RHI_EXP = str((new_list[0] or {}).get("expect") or "") if new_list else ""
        try:
            p2 = render_history_image(pool, new_list) if new_list else None
        finally:
            _RHI_EXP = ""
        if p2 and (new_exp != old_exp or not png) and not is_group:
            tg_send_photo_bytes(
                BOTS[pool]["token"], chat_id, p2, filename=f"history_{pool}.png",
                caption=(f"🆕 检测到新开奖期号 {esc(new_exp)}，已更新" if new_exp != old_exp else None),
                reply_markup=kb
            )
    _bg_pool.submit(_sync)

def send_cs_orders(pool, chat_id):
    s = STORES[pool]
    orders = s.all_orders(limit=30)
    token = BOTS[pool]["token"]
    if not orders:
        tg_send(token, chat_id, "📦 <b>全部充提订单</b>\n当前暂无订单记录。", grid_keyboard(True), priority=0)
        return
    lines = [f"📦 <b>客服专属 · 全部充提订单（{BOTS[pool]['name']}）</b>", "━━━━━━━━━━━━━━━━━━━━"]
    pending_orders = []
    for o in orders:
        tcn = "充值" if o.get("type") == "deposit" else "提现"
        amt_str = fmt_currency(o.get("amount"), "人民币", is_withdraw=(o.get("type") == "withdraw"))
        stcn = {"pending": "⏳待确认", "confirmed": "✅已确认", "rejected": "❌已拒绝"}.get(o.get("status"), o.get("status"))
        ch = o.get("channel") or "-"
        receipt = o.get("receipt") or "-"
        if o.get("photo_file_id"):
            receipt = (receipt + "（已转发收款码图片）") if receipt and receipt != "-" else "收款码图片（已转发）"
        lines.append(
            f"#{o['id']} {tcn} | {amt_str} | 渠道：{ch} | {stcn}\n"
            f"  玩家：{esc(client_display_name(o))} (@{esc(o.get('username') or '-')}) ID:{o.get('user_id')}\n"
            f"  收款/地址：{esc(receipt)}\n"
            f"  时间：{o.get('created')}"
        )
        if o.get("status") in ("pending", "rejected"):
            pending_orders.append(o)
    lines.append("━━━━━━━━━━━━━━━━━━━━")
    tg_send(token, chat_id, "\n".join(lines), grid_keyboard(True), priority=0)
    for o in pending_orders[:10]:
        tcn = "充值" if o.get("type") == "deposit" else "提现"
        amt_str = fmt_currency(o.get("amount"), "人民币", is_withdraw=(o.get("type") == "withdraw"))
        stcn = {"pending": "⏳待确认", "rejected": "❌已拒绝"}.get(o.get("status"), o.get("status"))
        short = (
            f"<b>未完成订单 #{o['id']}</b> | {tcn} | <b>{amt_str}</b> | {stcn}\n"
            f"客户：{esc(client_display_name(o))} (@{esc(o.get('username') or '-')}) ID:{o.get('user_id')}\n"
            f"渠道：{esc(o.get('channel') or '-')} | 收款：{esc(o.get('receipt') or '-')}"
        )
        tg_send(token, chat_id, short, cs_order_keyboard(o), priority=0)

# ==================== 13. 充值 / 提现 渠道流程 ====================
def prompt_recharge(pool, chat_id, cs_flag=False):
    kb = {
        "inline_keyboard": [
            [{"text": "💬 联系客服获取最新通道", "url": CS_LINK}],
            [{"text": "💚 微信充值", "callback_data": f"dep_ch:{pool}:微信"},
             {"text": "💙 支付宝充值", "callback_data": f"dep_ch:{pool}:支付宝"}],
            [{"text": "💲 USDT充值", "callback_data": f"dep_ch:{pool}:USDT"}],
        ]
    }
    tg_send(
        BOTS[pool]["token"], chat_id,
        f"💰 <b>充值申请</b>\n\n"
        f"⚠️ 每次充值请优先联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 获取最新充值通道！\n"
        f"{CS_VERIFY_TIP}\n"
        f"• 支持：微信 / 支付宝 / USDT\n"
        f"• 最低充值：人民币 <b>{MIN_DEPOSIT_RMB:.0f}</b> 起\n"
        f"• USDT 充值请联系客服获取最新汇率，折算成人民币入账\n\n"
        f"请点击下方选择充值渠道：",
        kb, priority=0
    )

def prompt_withdraw(pool, chat_id, cs_flag=False):
    kb = {
        "inline_keyboard": [
            [{"text": "💚 微信提现", "callback_data": f"wd_ch:{pool}:微信"},
             {"text": "💙 支付宝提现", "callback_data": f"wd_ch:{pool}:支付宝"}],
            [{"text": "💲 USDT提现", "callback_data": f"wd_ch:{pool}:USDT"}],
            [{"text": "🔑 忘记密码/重置提现密码", "callback_data": f"wd_reset_pwd:{pool}"}],
            [{"text": "💬 联系客服 @cc0549888", "url": CS_LINK}],
        ]
    }
    tg_send(
        BOTS[pool]["token"], chat_id,
        f"💸 <b>提现申请</b>\n\n"
        f"• 支持：微信 / 支付宝 / USDT\n"
        f"• 最低提现：人民币 <b>{MIN_WITHDRAW_RMB:.0f}</b> 起\n"
        f"• 微信/支付宝提现：需要发收款码或收款账户\n"
        f"• USDT提现：需要发USDT地址 + 网络通道（如TRC20/ERC20），联系客服按最新汇率折算人民币\n"
        f"• 提现需验证 6 位纯数字密码；输入密码后机器人会自动删除您的密码聊天记录\n"
        f"• 忘记密码可点下方【🔑 忘记密码/重置提现密码】\n{CS_VERIFY_TIP}\n\n"
        f"请点击下方选择提现渠道：",
        kb, priority=0
    )

def do_cancel_all(pool, chat_id, uid, cs_flag=False):
    if is_sealed(pool):
        tg_send(BOTS[pool]["token"], chat_id,
                f"⛔ 已到封盘时间（{SEAL_HM[pool][0]:02d}:{SEAL_HM[pool][1]:02d}），禁止取消或修改下注。",
                grid_keyboard(cs_flag), priority=0)
        return
    s = STORES[pool]
    cnt, refund = s.cancel_user_bets(uid)
    if cnt == 0:
        tg_send(BOTS[pool]["token"], chat_id, "当前没有可取消的待开奖下注。", grid_keyboard(cs_flag), priority=0)
    else:
        tg_send(
            BOTS[pool]["token"], chat_id,
            f"✅ 已全部取消 {cnt} 笔下注，退回 <b>{refund:.2f}</b>。\n"
            f"当前余额：<b>{s.get_balance(uid):.2f}</b>\n请重新发送下注指令改单。",
            grid_keyboard(cs_flag), priority=0
        )

def cs_order_keyboard(order):
    order = order or {}
    oid = order.get("id") or 0
    uid = str(order.get("user_id") or "")
    pool = order.get("pool") or order.get("p") or "A"
    s = STORES.get(pool) or STORES["A"]
    if oid:
        cb_snapshot_save(pool, order)
    otype = order.get("type")
    agree_txt = "✅ 同意充值" if otype == "deposit" else "✅ 同意提现"
    if uid and s.is_blacklisted(uid):
        ban_row = [{"text": f"✅ 解除拉黑 {uid}", "callback_data": f"cs_unban:{pool}:{uid}"}]
    elif uid:
        ban_row = [{"text": "🚫 拉黑该用户", "callback_data": f"cs_ban:{pool}:{uid}"}]
    else:
        ban_row = [{"text": "🚫 拉黑该用户", "callback_data": f"cs_ban:{pool}:{oid}"}]
    st = order.get("status")
    if st == "confirmed":
        action_row = [{"text": "✅ 已确认", "callback_data": "noop"}]
    elif st == "rejected":
        action_row = [
            {"text": "✅ 补单确认", "callback_data": f"cs_ok:{pool}:{oid}"},
            {"text": "❌ 保持拒绝", "callback_data": "noop"},
        ]
    else:
        action_row = [
            {"text": agree_txt, "callback_data": f"cs_ok:{pool}:{oid}"},
            {"text": "❌ 拒绝", "callback_data": f"cs_no:{pool}:{oid}"},
        ]
    return {"inline_keyboard": [action_row, ban_row]}

def create_and_notify_order(pool, uid, chat_id, username, full_name, otype, amount, channel="微信", receipt="", photo_file_id=""):
    s = STORES[pool]
    order = {
        "pool": pool, "user_id": str(uid), "chat_id": chat_id, "username": username,
        "name": full_name, "type": otype, "amount": float(amount),
        "currency": "人民币", "channel": channel, "receipt": receipt,
        "photo_file_id": photo_file_id, "status": "pending",
    }
    oid = s.create_order(order)
    o = s.get_order(oid)
    type_cn = "充值" if otype == "deposit" else "提现"
    amt_str = fmt_currency(amount, "人民币", is_withdraw=(otype == "withdraw"))
    token = BOTS[pool]["token"]
    msg = (
        f"🆕 <b>客服待确认 · {type_cn}申请</b>\n订单号：#{oid}\n盘口：{BOTS[pool]['name']} ({pool})\n"
        f"用户：{esc(full_name or '')} (@{esc(username or '-')}) / ID: {uid}\n"
        f"金额：<b>{amt_str}</b>\n渠道：<b>{esc(channel)}</b>\n"
        + (f"收款/地址信息：{esc(receipt)}\n" if receipt else "")
        + f"状态：等待客服 @{CS_USERNAME} 手动确认"
    )
    caption = (
        f"订单#{oid} 客户收款码\n"
        f"客户：{esc(full_name or '')} (@{esc(username or '-')}) ID:{uid}\n"
        f"类型：{type_cn} | 金额：{amt_str} | 渠道：{esc(channel)}"
    )
    def _notify():
        if not s.mark_order_notified(oid):
            return
        try:
            cid = int(CS_ID)
        except Exception:
            cid = CS_ID
        kb = cs_order_keyboard(o)
        try:
            tg_send(token, cid, msg, kb, priority=0)
        except Exception:
            pass
        if photo_file_id:
            try:
                tg_send_photo(token, cid, photo_file_id, caption=caption, reply_markup=kb)
            except Exception:
                pass
    _bg_pool.submit(_notify)
    return o

def submit_deposit(pool, uid, chat_id, username, full_name, amt, channel="微信"):
    if amt < MIN_DEPOSIT_RMB:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ 人民币充值最低 {MIN_DEPOSIT_RMB:.0f} 起，您输入的是 {fmt_amount(amt)} 人民币。",
                grid_keyboard(is_cs({"id": uid, "username": username})), priority=0)
        return
    o = create_and_notify_order(pool, uid, chat_id, username, full_name, "deposit", amt, channel=channel, receipt=f"通道:{channel}")
    tg_send(
        BOTS[pool]["token"], chat_id,
        f"✅ <b>充值申请已提交</b>\n订单号：#{o['id']}\n渠道：<b>{esc(channel)}</b>\n金额：<b>{fmt_amount(amt)} 人民币</b>\n"
        f"状态：⏳等待客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 核对最新通道/汇率并手动确认。\n{CS_VERIFY_TIP}",
        grid_keyboard(is_cs({"id": uid, "username": username})), priority=0
    )

def submit_withdraw(pool, uid, chat_id, username, full_name, amt, channel, receipt, photo_file_id=""):
    s = STORES[pool]
    bal = s.get_balance(uid)
    if amt < MIN_WITHDRAW_RMB:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ 提现最低 {MIN_WITHDRAW_RMB:.0f} 人民币起，您输入的是 {fmt_amount(amt)} 人民币。",
                grid_keyboard(is_cs({"id": uid, "username": username})), priority=0)
        return
    if amt > bal:
        tg_send(BOTS[pool]["token"], chat_id,
                f"❌ 余额不足，当前 {bal:.2f}，无法提现 {fmt_amount(amt)} 人民币。",
                grid_keyboard(is_cs({"id": uid, "username": username})), priority=0)
        return
    ok, new_bal = s.deduct_balance(uid, amt)
    if not ok:
        tg_send(BOTS[pool]["token"], chat_id, "❌ 扣减余额失败。", grid_keyboard(is_cs({"id": uid, "username": username})), priority=0)
        return
    o = create_and_notify_order(pool, uid, chat_id, username, full_name, "withdraw", amt, channel=channel, receipt=receipt, photo_file_id=photo_file_id)
    tg_send(
        BOTS[pool]["token"], chat_id,
        f"✅ <b>提现申请已提交</b>\n订单号：#{o['id']}\n渠道：<b>{esc(channel)}</b>\n金额：<b>{fmt_amount(amt)} 人民币</b>（已冻结）\n"
        f"收款信息：{esc(receipt)}\n当前可用余额：<b>{new_bal:.2f}</b>\n"
        f"状态：⏳等待客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 手动确认。",
        grid_keyboard(is_cs({"id": uid, "username": username})), priority=0
    )

# ==================== 14. 等待输入状态处理 ====================
PWD_WAIT_STATES = {
    "withdraw_pwd_verify",
    "withdraw_set_pwd_1",
    "withdraw_set_pwd_2",
    "withdraw_reset_pwd_1",
    "withdraw_reset_pwd_2",
}

def handle_wait_state(pool, token, s, uid, chat_id, uname, name, text, ws, cs_flag=False, msg_id=None):
    if ws in PWD_WAIT_STATES and msg_id:
        _bg_pool.submit(tg_delete_message, token, chat_id, msg_id)

    if ws == "deposit_amount":
        amt = parse_amount_value(text)
        if amt is None:
            tg_send(token, chat_id, f"❌ 金额格式错误。请输入纯数字（最低 {MIN_DEPOSIT_RMB:.0f}），例如：<code>500</code>", priority=0)
            return
        if amt < MIN_DEPOSIT_RMB:
            tg_send(token, chat_id, f"❌ 最低充值 {MIN_DEPOSIT_RMB:.0f} 人民币起，请重新输入。", priority=0)
            return
        ch = TEMP_CHANNEL.get((pool, str(uid)), "微信")
        s.set_wait(uid, chat_id, None)
        TEMP_CHANNEL.pop((pool, str(uid)), None)
        submit_deposit(pool, uid, chat_id, uname, name, amt, channel=ch)
        return

    if ws == "withdraw_pwd_verify":
        pwd = s.get_pay_pwd(uid)
        if str(text).strip() == pwd:
            s.clear_pay_pwd(uid)
            s.set_wait(uid, chat_id, "withdraw_amount")
            tg_send(token, chat_id,
                    f"✅ 密码验证通过（本次有效）。\n请输入提现金额（人民币，最低 {MIN_WITHDRAW_RMB:.0f} 起）：\n例如：<code>500</code>",
                    priority=0)
        else:
            kb = {"inline_keyboard": [[{"text": "🔑 忘记密码/重置提现密码", "callback_data": f"wd_reset_pwd:{pool}"}]]}
            tg_send(token, chat_id, "❌ 密码错误，请重试。忘记密码可点击下方按钮重置。", kb, priority=0)
        return

    if ws == "withdraw_set_pwd_1":
        if not re.match(r"^\d{6}$", str(text).strip()):
            tg_send(token, chat_id, "❌ 密码必须是 6 位纯数字，请重新输入（第 1 次）：", priority=0)
            return
        TEMP_PWD[(pool, str(uid))] = str(text).strip()
        s.set_wait(uid, chat_id, "withdraw_set_pwd_2")
        tg_send(token, chat_id, "请再次输入相同的 6 位密码（第 2 次确认，输入后自动删除密码消息）：", priority=0)
        return

    if ws == "withdraw_set_pwd_2":
        temp = TEMP_PWD.get((pool, str(uid)))
        if str(text).strip() == temp:
            s.set_pay_pwd(uid, temp)
            TEMP_PWD.pop((pool, str(uid)), None)
            ch = TEMP_WITHDRAW.get((pool, str(uid)), "微信")
            s.set_wait(uid, chat_id, "withdraw_amount")
            tg_send(token, chat_id,
                    f"✅ 提现密码设置成功！\n当前渠道：{ch}\n请输入提现金额（人民币，最低 {MIN_WITHDRAW_RMB:.0f} 起）：",
                    priority=0)
        else:
            TEMP_PWD.pop((pool, str(uid)), None)
            s.set_wait(uid, chat_id, "withdraw_set_pwd_1")
            tg_send(token, chat_id, "❌ 两次密码不一致，请重新输入第 1 次密码（输入后自动删除）：", priority=0)
        return

    if ws == "withdraw_reset_pwd_1":
        if not re.match(r"^\d{6}$", str(text).strip()):
            tg_send(token, chat_id, "❌ 新密码必须是 6 位纯数字，请重新输入（第 1 次，输入后自动删除）：", priority=0)
            return
        TEMP_PWD[(pool, str(uid))] = str(text).strip()
        s.set_wait(uid, chat_id, "withdraw_reset_pwd_2")
        tg_send(token, chat_id, "请再次输入相同的新密码（第 2 次确认，输入后自动删除）：", priority=0)
        return

    if ws == "withdraw_reset_pwd_2":
        temp = TEMP_PWD.get((pool, str(uid)))
        if str(text).strip() == temp:
            s.set_pay_pwd(uid, temp)
            TEMP_PWD.pop((pool, str(uid)), None)
            s.set_wait(uid, chat_id, None)
            tg_send(token, chat_id, "✅ 提现密码已重置成功！请重新点击【💸 提现】选择渠道。", grid_keyboard(cs_flag), priority=0)
        else:
            TEMP_PWD.pop((pool, str(uid)), None)
            s.set_wait(uid, chat_id, "withdraw_reset_pwd_1")
            tg_send(token, chat_id, "❌ 两次新密码不一致，请重新输入第 1 次新密码（输入后自动删除）：", priority=0)
        return

    if ws == "withdraw_amount":
        amt = parse_amount_value(text)
        if amt is None:
            tg_send(token, chat_id, f"❌ 金额格式错误，请输入纯数字（最低 {MIN_WITHDRAW_RMB:.0f}）：", priority=0)
            return
        if amt < MIN_WITHDRAW_RMB:
            tg_send(token, chat_id, f"❌ 最低提现 {MIN_WITHDRAW_RMB:.0f} 人民币起，请重新输入。", priority=0)
            return
        bal = s.get_balance(uid)
        if amt > bal:
            tg_send(token, chat_id, f"❌ 余额不足，当前 {bal:.2f}，无法提现 {amt:.2f}。", priority=0)
            return
        ch = TEMP_WITHDRAW.get((pool, str(uid)), "微信")
        TEMP_WITHDRAW[(pool, str(uid))] = (ch, amt)
        s.set_wait(uid, chat_id, "withdraw_receipt")
        if ch in ("微信", "支付宝"):
            tg_send(token, chat_id,
                    f"请发送您的 <b>{ch}</b> 收款码图片，或直接发送收款账号/手机号：",
                    priority=0)
        else:
            tg_send(token, chat_id,
                    f"请发送您的 <b>USDT 收款地址 + USDT 网络通道（如 TRC20 / ERC20）</b>：\n"
                    f"（USDT 提现请联系客服 <a href=\"{CS_LINK}\">@{CS_USERNAME}</a> 获取最新汇率，折算成人民币）",
                    priority=0)
        return

    if ws == "withdraw_receipt":
        val = TEMP_WITHDRAW.get((pool, str(uid)))
        if isinstance(val, tuple) and len(val) == 2:
            ch, amt = val
        else:
            ch, amt = "微信", 0.0
        receipt = str(text or "").strip()
        if not receipt:
            tg_send(token, chat_id, "❌ 收款信息不能为空，请发送收款码/账号或USDT地址+网络。", priority=0)
            return
        s.set_wait(uid, chat_id, None)
        TEMP_WITHDRAW.pop((pool, str(uid)), None)
        submit_withdraw(pool, uid, chat_id, uname, name, amt, ch, receipt, photo_file_id="")
        return

    s.set_wait(uid, chat_id, None)

# ==================== 15. 批量下注 ====================
def process_batch_bets(pool, token, s, uid, chat_id, uname, name, parsed_list, cs_flag=False):
    if is_sealed(pool):
        tg_send(token, chat_id,
                f"⛔ 已到封盘时间（{SEAL_HM[pool][0]:02d}:{SEAL_HM[pool][1]:02d}），禁止下注。",
                grid_keyboard(cs_flag), priority=0)
        return
    with _lock:
        lt = SNAP[pool].get("latest")
    base_expect = str((lt or {}).get("expect") or s.data.get("last_expect") or "")
    if not base_expect:
        tg_send(token, chat_id, "❌ 暂时无法获取期号，请稍后再试。", grid_keyboard(cs_flag), priority=0)
        return
    all_orders = []
    total_cost = 0.0
    for bet_type, target, amount in parsed_list:
        orders, cost = build_bet_orders(pool, uid, chat_id, bet_type, target, amount, base_expect)
        all_orders.extend(orders)
        total_cost += cost
    bal = s.get_balance(uid)
    if bal < total_cost:
        tg_send(token, chat_id,
                f"❌ 余额不足！当前 {bal:.2f}，本次需要 {total_cost:.2f}。请先充值。",
                grid_keyboard(cs_flag), priority=0)
        return
    ok2, new_bal = s.deduct_balance(uid, total_cost)
    if not ok2:
        tg_send(token, chat_id, "❌ 扣款失败，请重试。", grid_keyboard(cs_flag), priority=0)
        return
    ids = s.add_bets_merged(all_orders)
    merged_show = []
    for bid in dict.fromkeys(ids):
        b = s.get_bet_by_id(bid)
        if b:
            merged_show.append(b)
    lines = [
        "✅ <b>下注成功（已自动合并）</b>",
        f"盘口：{BOTS[pool]['name']}",
        f"基准期号：<b>{esc(base_expect)}</b>",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    for b in merged_show:
        oo = bet_odds(b["bet_type"], b["target"])
        lines.append(f"#{b['id']} {esc(bet_label(b))} | {bet_amount_text(b, '押')} | 赔率{oo}")
    lines.extend([
        "━━━━━━━━━━━━━━━━━━━━",
        f"本次合计扣款：<b>{total_cost:.2f}</b>",
        f"当前余额：<b>{new_bal:.2f}</b>",
    ])
    tg_send(token, chat_id, "\n".join(lines), grid_keyboard(cs_flag), priority=0)

# ==================== 16. 客服文字指令与通知 ====================
def cs_confirm_order(store, oid, by=CS_USERNAME):
    return store.confirm_order(oid, by=by)

def cs_reject_order(store, oid, by=CS_USERNAME):
    return store.reject_order(oid, by=by)

def cs_notify_client(pool, order, status):
    if not order:
        return
    opool = order.get("pool") or pool
    s = STORES.get(opool) or STORES[pool]
    otok = BOTS[opool]["token"]
    otype = order.get("type")
    oid = order.get("id")
    uid = str(order.get("user_id") or "")
    chat_id = order.get("chat_id")
    amt = float(order.get("amount") or 0)
    if status == "confirmed":
        if otype == "deposit":
            _reply_pool.submit(broadcast_recharge, opool, order)
            if chat_id:
                _reply_pool.submit(
                    tg_send, otok, chat_id,
                    f"✅ 客服已确认您的充值订单 #{oid}，金额 <b>{fmt_amount(amt)} 人民币</b> 已到账。\n"
                    f"当前余额：<b>{s.get_balance(uid):.2f}</b>",
                    grid_keyboard(is_cs({"id": uid, "username": order.get("username")})),
                    priority=0
                )
        else:
            _reply_pool.submit(broadcast_withdraw, opool, order)
            if chat_id:
                _reply_pool.submit(
                    tg_send, otok, chat_id,
                    f"✅ 客服已确认您的提现订单 #{oid}，金额 <b>{fmt_amount(amt)} 人民币</b> 已处理。",
                    grid_keyboard(is_cs({"id": uid, "username": order.get("username")})),
                    priority=0
                )
    elif status == "rejected":
        if chat_id:
            _reply_pool.submit(
                tg_send, otok, chat_id,
                f"❌ 客服已拒绝您的订单 #{oid}。\n" + ("余额已退回。" if otype == "withdraw" else "如有疑问请联系客服。"),
                grid_keyboard(is_cs({"id": uid, "username": order.get("username")})),
                priority=0
            )

def cs_text_command(pool, token, store, uid, chat_id, uname, text):
    t = re.sub(r"[\s\u3000]+", "", str(text or ""))
    if not t:
        return False
    low = t.lower()

    if t in ("黑名单列表", "📋黑名单列表", "查看黑名单", "黑名单", "📋黑名单"):
        try:
            send_blacklist_panel(pool, chat_id, 0)
        except Exception as _e:
            tg_send(token, chat_id, f"⚠️ 打开黑名单失败：{esc(str(_e)[:120])}", grid_keyboard(True), priority=0)
        return True
    if t in ("客服订单查询", "📦客服订单查询", "订单查询"):
        _bg_pool.submit(send_cs_orders, pool, chat_id)
        return True

    oid_m = re.search(r"#\s*(\d+)", text or "")
    oid = int(oid_m.group(1)) if oid_m else 0

    ban_m = re.search(r"(?:拉黑|解除拉黑|黑名单|拉黑该用户|解除拉黑用户|取消拉黑|解禁|移除黑名单)[^\d]{0,8}(\d{4,})", t)
    if re.search(r"(解除拉黑|取消拉黑|解禁|移除黑名单|恢复)", t) and ban_m:
        tgt = ban_m.group(1)
        try:
            if store.unban_user(tgt):
                store.set_wait(uid, chat_id, None)
                tg_send(token, chat_id,
                        f"✅ <b>解除拉黑成功</b>\n用户ID：<code>{esc(tgt)}</code>\n操作人：@{esc(uname or CS_USERNAME)}\n时间：{bj_str()}",
                        grid_keyboard(True), priority=0)
            else:
                tg_send(token, chat_id, f"⚠️ 用户 <code>{esc(tgt)}</code> 不在黑名单中。", grid_keyboard(True), priority=0)
        except Exception as _e:
            tg_send(token, chat_id, f"⚠️ 解除拉黑失败：{esc(str(_e)[:120])}", grid_keyboard(True), priority=0)
        return True
    if re.search(r"(拉黑|黑名单)", t) and ban_m and oid == 0:
        tgt = ban_m.group(1)
        try:
            if store.is_blacklisted(tgt):
                tg_send(token, chat_id, f"⚠️ 用户 <code>{esc(tgt)}</code> 已在黑名单中。", grid_keyboard(True), priority=0)
            else:
                store.ban_user(tgt, reason=f"客服@{uname or CS_USERNAME} 文字指令拉黑", by=uname or CS_USERNAME)
                store.set_wait(uid, chat_id, None)
                tg_send(token, chat_id,
                        f"🚫 <b>拉黑成功</b>\n用户ID：<code>{esc(tgt)}</code>\n操作人：@{esc(uname or CS_USERNAME)}\n时间：{bj_str()}\n\n可回复【黑名单列表】随时解除。",
                        grid_keyboard(True), priority=0)
        except Exception as _e:
            tg_send(token, chat_id, f"⚠️ 拉黑失败：{esc(str(_e)[:120])}", grid_keyboard(True), priority=0)
        return True

    if oid <= 0:
        return False
    order = None
    try:
        order = store.get_order(oid)
    except Exception:
        order = None
    if not order:
        tg_send(token, chat_id, f"⚠️ 未找到订单 #{oid}，请核对订单号。", grid_keyboard(True), priority=0)
        return True

    otype = "充值" if order.get("type") == "deposit" else "提现"
    ostatus = order.get("status")
    tgt_uid = str(order.get("user_id") or "")

    if re.search(r"(拉黑|黑名单)", t) and not re.search(r"(解除|取消|解禁|移除)", t):
        if not tgt_uid:
            tg_send(token, chat_id, f"⚠️ 订单 #{oid} 无用户ID，无法拉黑。", grid_keyboard(True), priority=0)
            return True
        try:
            if store.is_blacklisted(tgt_uid):
                tg_send(token, chat_id, f"⚠️ 用户 <code>{esc(tgt_uid)}</code> 已在黑名单中。", grid_keyboard(True), priority=0)
            else:
                store.ban_user(tgt_uid, reason=f"客服@{uname or CS_USERNAME} 针对订单#{oid}拉黑", by=uname or CS_USERNAME)
                tg_send(token, chat_id,
                        f"🚫 <b>拉黑成功</b>\n用户ID：<code>{esc(tgt_uid)}</code>\n关联订单：#{oid}（{otype}）\n操作人：@{esc(uname or CS_USERNAME)}\n时间：{bj_str()}\n\n回复【黑名单列表】可随时解除。",
                        grid_keyboard(True), priority=0)
        except Exception as _e:
            tg_send(token, chat_id, f"⚠️ 拉黑失败：{esc(str(_e)[:120])}", grid_keyboard(True), priority=0)
        return True

    if re.search(r"(同意|确认|通过|批准|放行|补单|已收|收款|到账|ok|yes|√(✅)?(同意|确认|通过))", low) or "✅" in text:
        if re.search(r"(拒绝|驳回|不通过|否决|拒)", t):
            tg_send(token, chat_id, "⚠️ 指令含糊（同时出现同意与拒绝），请明确发送：✅同意充值 #订单号　或　❌拒绝 #订单号",
                    grid_keyboard(True), priority=0)
            return True
        if ostatus == "confirmed":
            tg_send(token, chat_id, f"ℹ️ 订单 #{oid}（{otype}）此前已确认，无需重复操作。", grid_keyboard(True), priority=0)
            return True
        try:
            ok, msg = cs_confirm_order(store, oid, by=uname or CS_USERNAME)
        except Exception as _e:
            ok, msg = False, f"处理异常：{_e}"
        order = store.get_order(oid) or order
        tg_send(token, chat_id,
                f"{'✅' if ok else '⚠️'} {esc(str(msg))}\n\n订单：#{oid} | {otype} | 操作人：@{esc(uname or CS_USERNAME)}",
                grid_keyboard(True), priority=0)
        if ok:
            cs_notify_client(pool, order, "confirmed")
        return True

    if re.search(r"(拒绝|驳回|不通过|否决|拒)", t):
        if ostatus == "rejected":
            tg_send(token, chat_id, f"ℹ️ 订单 #{oid}（{otype}）此前已拒绝。如需改为通过，请发：✅同意{otype} #{oid}",
                    grid_keyboard(True), priority=0)
            return True
        try:
            ok, msg = cs_reject_order(store, oid, by=uname or CS_USERNAME)
        except Exception as _e:
            ok, msg = False, f"处理异常：{_e}"
        order = store.get_order(oid) or order
        tg_send(token, chat_id,
                f"{'❌' if ok else '⚠️'} {esc(str(msg))}\n\n订单：#{oid} | {otype} | 操作人：@{esc(uname or CS_USERNAME)}",
                grid_keyboard(True), priority=0)
        if ok:
            cs_notify_client(pool, order, "rejected")
        return True

    tg_send(token, chat_id,
            f"⚠️ 未能识别针对订单 #{oid}（{otype}）的指令。\n可用：✅同意{otype} #{oid}　❌拒绝 #{oid}　🚫拉黑 #{oid}",
            grid_keyboard(True), priority=0)
    return True

# ==================== 17. 消息与回调处理 ====================
def handle_message(pool, msg):
    token = BOTS[pool]["token"]
    s = STORES[pool]
    chat = msg.get("chat") or {}
    chat_id = chat.get("id")
    if not chat_id:
        return
    from_user = msg.get("from") or {}
    uid = str(from_user.get("id") or "")
    if not uid:
        return
    uname = from_user.get("username") or ""
    name = ((from_user.get("first_name") or "") + (from_user.get("last_name") or "")).strip()
    text = msg.get("text") or ""
    msg_id = msg.get("message_id")
    is_group = str(chat_id).startswith("-")
    photo_list = msg.get("photo") or []
    photo_file_id = photo_list[-1].get("file_id") if photo_list else ""

    if is_group:
        s.add_announce(chat_id)
        t = text.strip()
        if t in ("历史记录", "历史开奖", "开奖记录", "历史"):
            _bg_pool.submit(send_history_cached_first, pool, chat_id, True, False)
        elif t in ("客服", "联系客服"):
            _bg_pool.submit(send_service, pool, chat_id, True, False)
        elif t in ("开始", "/start"):
            _bg_pool.submit(send_welcome, pool, chat_id, True, False)
        return

    if s.is_blacklisted(uid) and not is_cs(from_user):
        try:
            tg_send(token, chat_id,
                    "❌\n❌\n<b>你已被拉黑</b>\n请联系客服处理，谢谢。",
                    reply_markup={"inline_keyboard": [[{"text": "💬 联系客服", "url": CS_LINK}]]},
                    priority=0)
        except Exception:
            pass
        return

    s.ensure_user(uid, name, uname)
    cs_flag = is_cs(from_user)

    ws = s.get_wait(uid, chat_id)
    if ws:
        if ws == "withdraw_receipt" and photo_file_id:
            val = TEMP_WITHDRAW.get((pool, str(uid)))
            ch, amt = val if isinstance(val, tuple) and len(val) == 2 else ("微信", 0.0)
            s.set_wait(uid, chat_id, None)
            TEMP_WITHDRAW.pop((pool, str(uid)), None)
            submit_withdraw(pool, uid, chat_id, uname, name, amt, ch, "收款码图片", photo_file_id=photo_file_id)
            return
        handle_wait_state(pool, token, s, uid, chat_id, uname, name, text, ws, cs_flag, msg_id)
        return

    t = text.strip()
    if t in ("/start", "开始", "🟢 开始"):
        _bg_pool.submit(send_welcome, pool, chat_id, False, cs_flag)
        return
    if t in ("余额", "🏦 余额"):
        _bg_pool.submit(send_balance, pool, chat_id, uid, cs_flag)
        return
    if t in ("近期投注账单", "📋 近期投注账单", "注单", "账单"):
        _bg_pool.submit(send_bill, pool, chat_id, uid, cs_flag)
        return
    if t in ("个人中心", "🥇 个人中心"):
        _bg_pool.submit(send_profile, pool, chat_id, uid, cs_flag)
        return
    if t in ("历史开奖", "📜 历史开奖", "历史记录"):
        _bg_pool.submit(send_history_cached_first, pool, chat_id, False, cs_flag)
        return
    if t in ("流水", "🧾 流水"):
        _bg_pool.submit(send_flow, pool, chat_id, uid, cs_flag)
        return
    if t in ("充值", "💰 充值"):
        _bg_pool.submit(prompt_recharge, pool, chat_id, cs_flag)
        return
    if t in ("提现", "💸 提现"):
        _bg_pool.submit(prompt_withdraw, pool, chat_id, cs_flag)
        return
    if t in ("客服", "💬 客服", "联系客服"):
        _bg_pool.submit(send_service, pool, chat_id, False, cs_flag)
        return
    if t in ("取消下注/改单", "❌ 取消下注/改单", "取消下注"):
        _bg_pool.submit(do_cancel_all, pool, chat_id, uid, cs_flag)
        return
    if t in ("客服订单查询", "📦 客服订单查询") and cs_flag:
        _bg_pool.submit(send_cs_orders, pool, chat_id)
        return

    if cs_flag:
        try:
            if cs_text_command(pool, token, s, uid, chat_id, uname, t):
                return
        except Exception as _e:
            try:
                tg_send(token, chat_id, f"⚠️ 指令处理异常：{esc(str(_e)[:120])}", grid_keyboard(True), priority=0)
            except Exception:
                pass

    if not t:
        return
    parsed_list, errors = parse_bets_from_text(t)
    if parsed_list:
        _bg_pool.submit(process_batch_bets, pool, token, s, uid, chat_id, uname, name, parsed_list, cs_flag)
    elif errors:
        tg_send(token, chat_id, "\n".join(errors), grid_keyboard(cs_flag), priority=0)
    else:
        tg_send(token, chat_id, UNKNOWN_FORMAT_TIP, grid_keyboard(cs_flag), priority=0)

CS_PANEL = {}
RE_OID = r"#\s*(\d+)"

def _cb_ctx(pool, chat_id, msg_id):
    ctx = CS_PANEL.get((pool, str(chat_id), int(msg_id or 0))) or {}
    o = ctx.get("order") or {}
    if o.get("id"):
        return dict(o)
    try:
        m = re.search(RE_OID, str(ctx.get("text") or ""))
        if m:
            o = cb_snapshot_get(pool, int(m.group(1)))
            if o:
                return o
    except Exception:
        pass
    return {}

# 兼容保留倒计时变量（当前直接执行业务，按钮2秒内响应）
import threading as _cd_threading
_CD_LOCK = _cd_threading.Lock()
CD_CANCEL = {}
CD_SKIP = set()
CD_SECONDS = 10

def _cd_key(pool, chat_id, msg_id, data):
    return (pool, str(chat_id), msg_id, data)

def handle_callback(pool, cb):
    token = BOTS[pool]["token"]
    s = STORES[pool]
    cb_id = cb.get("id")
    from_user = cb.get("from") or {}
    uid = str(from_user.get("id") or "")
    uname = from_user.get("username") or ""
    msg = cb.get("message") or {}
    chat_id = msg.get("chat", {}).get("id")
    msg_id = msg.get("message_id")
    data = cb.get("data") or ""
    cs_flag = is_cs(from_user)
    parts = (data or "").split(":")
    _ACT_TAG = parts[0] if parts else ""

    def _finish(text, alert=False):
        tg_answer_cb(token, cb_id, text, alert=alert)

    if not data:
        tg_answer_cb(token, cb_id, "")
        return

    if _ACT_TAG == "noop":
        tg_answer_cb(token, cb_id, "")
        return

    if _ACT_TAG == "cd_cancel":
        try:
            _act = parts[1] if len(parts) > 1 else ""
            key = _cd_key(pool, chat_id, msg_id, f"{_act}:{pool}:{parts[2] if len(parts)>2 else ''}")
            with _CD_LOCK:
                ev = CD_CANCEL.get(key)
            if ev:
                ev.set()
            else:
                with _CD_LOCK:
                    for k, e in list(CD_CANCEL.items()):
                        if k[1] == str(chat_id) and k[2] == msg_id:
                            e.set()
            tg_answer_cb(token, cb_id, "已取消操作")
        except Exception:
            pass
        return

    _CS_ONLY = not cs_flag and not (data or "").startswith(("dep_ch", "wd_ch", "wd_reset_pwd"))
    if _CS_ONLY:
        tg_answer_cb(token, cb_id, "⚠️ 该按钮仅客服可用", alert=True)
        return

    if _ACT_TAG == "cs_input":
        tg_answer_cb(token, cb_id, "")
        try:
            _o = None
            try:
                _o = s.get_order(int(parts[2])) if len(parts) > 2 and str(parts[2]).isdigit() else None
            except Exception:
                _o = None
            _ty = "充值" if (_o or {}).get("type") == "deposit" else "提现"
            _oid = (_o or {}).get("id") or (int(parts[2]) if len(parts) > 2 and str(parts[2]).isdigit() else "订单号")
            _uid = str((_o or {}).get("user_id") or "")
            _bg_pool.submit(
                tg_send, token, chat_id,
                f"⌨️ 请输入指令（{_ty}订单 #{_oid}）\n\n"
                f"同意{_ty}：✅ 同意{_ty} #{_oid}\n"
                f"拒绝：❌ 拒绝 #{_oid}\n"
                f"拉黑客户：🚫 拉黑 {_uid or '用户ID'}\n"
                f"解除拉黑：✅ 解除拉黑 {_uid or '用户ID'}\n\n"
                f"👇 直接在下方输入框打字回复即可",
                reply_markup={"force_reply": True, "selective": True},
                priority=0,
            )
        except Exception:
            pass
        return

    if _ACT_TAG == "cs_help":
        tg_answer_cb(token, cb_id, "⌨️ 请用文字指令操作", alert=False)
        try:
            _o = None
            try:
                _o = s.get_order(int(parts[2])) if len(parts) > 2 and str(parts[2]).isdigit() else None
            except Exception:
                _o = None
            _ty = "充值" if (_o or {}).get("type") == "deposit" else "提现"
            _oid = (_o or {}).get("id") or (int(parts[2]) if len(parts) > 2 and str(parts[2]).isdigit() else "订单号")
            _uid = str((_o or {}).get("user_id") or "")
            _bg_pool.submit(
                tg_send, token, chat_id,
                f"⌨️ <b>文字指令操作（{_ty}订单 #{_oid}）</b>\n\n"
                f"<b>同意{_ty}</b>：\n  ✅ 同意{_ty} #{_oid}\n  ✅ 通过 #{_oid}\n\n"
                f"<b>拒绝</b>：\n  ❌ 拒绝 #{_oid}\n  ❌ 驳回 #{_oid}\n\n"
                f"<b>拉黑该客户</b>（ID {_uid}）：\n  🚫 拉黑 {_uid or '<用户ID>'}\n\n"
                f"<b>解除拉黑</b>：\n  ✅ 解除拉黑 {_uid or '<用户ID>'}\n\n"
                f"<b>其他</b>：📋 黑名单列表　📦 客服订单查询\n",
                reply_markup={"inline_keyboard": [[{"text": "✖️ 关闭", "callback_data": "cs_help_close"}]]},
                priority=0
            )
        except Exception:
            pass
        return

    if _ACT_TAG == "cs_help_close":
        try:
            tg_edit_message(token, chat_id, msg_id, text=None, reply_markup=None)
        except Exception:
            pass
        tg_answer_cb(token, cb_id, "")
        return

    try:
        with _log_lock:
            with open(LOG_FILE, "a", encoding="utf-8") as _f:
                _f.write(
                    bj_now().strftime("[%Y-%m-%d %H:%M:%S] ")
                    + f"[{pool}] 按钮点击 data={data} uid={uid} cs={cs_flag}\n"
                )
    except Exception:
        pass

    if not mark_callback_once(pool, cb_id, uid, chat_id, data, msg_id):
        tg_answer_cb(token, cb_id, "")
        return

    try:
        s.ensure_user(uid, (from_user.get("first_name") or ""), uname)
    except Exception:
        pass

    action = parts[0]

    def _get_order(oid):
        o = None
        try:
            o = s.get_order(oid)
        except Exception:
            o = None
        if not o:
            o = cb_snapshot_get(pool, oid)
        if o:
            cb_snapshot_save(pool, o)
        return o

    def _kb_now(kb):
        if not (chat_id and msg_id and kb):
            return
        try:
            tg_edit_reply_markup(token, chat_id, msg_id, kb)
        except Exception:
            pass

    def _order_from_args():
        oid_i = int(parts[2]) if len(parts) > 2 and str(parts[2]).isdigit() else 0
        if oid_i:
            return _get_order(oid_i)
        c = _cb_ctx(pool, chat_id, msg_id)
        if c.get("id"):
            return _get_order(int(c["id"]))
        return None

    # 缓存面板上下文
    if chat_id and msg_id and action in ("cs_ok", "cs_no", "cs_ban", "cs_unban", "cs_view"):
        try:
            txt = str(msg.get("text") or msg.get("caption") or "")
            m = re.search(RE_OID, txt)
            key = (pool, str(chat_id), int(msg_id))
            if m and key not in CS_PANEL:
                CS_PANEL[key] = {"order": cb_snapshot_get(pool, int(m.group(1))), "text": txt}
                if len(CS_PANEL) > 600:
                    for k in list(CS_PANEL.keys())[:200]:
                        CS_PANEL.pop(k, None)
        except Exception:
            pass

    # ===== 玩家：充值 / 提现渠道 =====
    if action == "dep_ch":
        ch = parts[2] if len(parts) > 2 else "微信"
        TEMP_CHANNEL[(pool, str(uid))] = ch
        s.set_wait(uid, chat_id, "deposit_amount")
        _finish(f"已选择{ch}充值，请输入金额")
        _reply_pool.submit(
            tg_send, token, chat_id,
            f"您已选择 <b>{esc(ch)}</b> 充值。\n请输入充值金额（人民币，最低 {MIN_DEPOSIT_RMB:.0f} 起）：\n例如：<code>500</code>",
            priority=0
        )
        return

    if action == "wd_ch":
        ch = parts[2] if len(parts) > 2 else "微信"
        TEMP_WITHDRAW[(pool, str(uid))] = ch
        pwd = s.get_pay_pwd(uid)
        if not pwd:
            s.set_wait(uid, chat_id, "withdraw_set_pwd_1")
            _reply_pool.submit(tg_send, token, chat_id, "请设置 6 位纯数字提现密码（第 1 次输入，输入后自动删除）：", priority=0)
        else:
            s.set_wait(uid, chat_id, "withdraw_pwd_verify")
            _reply_pool.submit(tg_send, token, chat_id, "请输入您的 6 位提现密码进行验证（输入后自动删除）：", priority=0)
        _finish(f"已选择{ch}提现")
        return

    if action == "wd_reset_pwd":
        s.set_wait(uid, chat_id, "withdraw_reset_pwd_1")
        _finish("请设置新密码")
        _reply_pool.submit(tg_send, token, chat_id, "请设置新的 6 位纯数字提现密码（第 1 次输入，输入后自动删除）：", priority=0)
        return

    # ===== 同意充值 / 同意提现（核心修复） =====
    if action in ("cs_ok", "ok"):
        order = _order_from_args()
        if not order:
            _finish("⚠️ 订单不存在或已过期，请刷新订单列表", alert=True)
            return
        if str(order.get("status")) == "confirmed":
            _finish("该订单已是「已确认」状态")
            _kb_now(cs_order_keyboard(order))
            return
        opool = order.get("pool") or pool
        ok2, m2 = s.confirm_order(order["id"], by=uname or CS_USERNAME)
        if not ok2:
            _finish(f"⚠️ {m2 or '确认失败'}", alert=True)
            return
        order = s.get_order(order["id"]) or order
        order["status"] = "confirmed"
        cb_snapshot_save(opool, order)
        _finish(f"✅ 确认成功 · 订单#{order['id']} · 用户{order.get('user_id')}", alert=True)
        _kb_now(cs_order_keyboard(order))
        _reply_pool.submit(
            tg_edit_message, token, chat_id, msg_id,
            order_text_view(order) + "\n\n✅ <b>已确认成功</b>",
            cs_order_keyboard(order)
        )
        cs_notify_client(pool, order, "confirmed")
        return

    # ===== 拒绝（核心修复） =====
    if action in ("cs_no", "no"):
        order = _order_from_args()
        if not order:
            _finish("⚠️ 订单不存在或已过期，请刷新订单列表", alert=True)
            return
        if str(order.get("status")) == "rejected":
            _finish("该订单已是「已拒绝」状态")
            _kb_now(cs_order_keyboard(order))
            return
        opool = order.get("pool") or pool
        ok2, m2 = s.reject_order(order["id"], by=uname or CS_USERNAME)
        if not ok2:
            _finish(f"⚠️ {m2 or '拒绝失败'}", alert=True)
            return
        order = s.get_order(order["id"]) or order
        order["status"] = "rejected"
        cb_snapshot_save(opool, order)
        _finish(f"❌ 拒绝成功 · 订单#{order['id']}", alert=True)
        _kb_now(cs_order_keyboard(order))
        _reply_pool.submit(
            tg_edit_message, token, chat_id, msg_id,
            order_text_view(order) + "\n\n❌ <b>已拒绝</b>",
            cs_order_keyboard(order)
        )
        cs_notify_client(pool, order, "rejected")
        return

    # ===== 拉黑 =====
    if action in ("cs_ban", "ban"):
        target_uid = parts[2] if len(parts) > 2 and str(parts[2]).isdigit() else ""
        order = _order_from_args()
        if not target_uid and order:
            target_uid = str(order.get("user_id") or "")
        if not target_uid:
            c = _cb_ctx(pool, chat_id, msg_id)
            target_uid = str(c.get("user_id") or "")
        if not target_uid:
            _finish("⚠️ 找不到要拉黑的用户", alert=True)
            return
        had = s.is_blacklisted(target_uid)
        s.ban_user(target_uid, "客服手动拉黑")
        _finish("✅ 已拉黑成功" if not had else "⚠️ 该用户原本已在黑名单", alert=True)
        if order:
            order["user_id"] = target_uid
            _kb_now(cs_order_keyboard(order))
            _reply_pool.submit(tg_edit_message, token, chat_id, msg_id, order_text_view(order), cs_order_keyboard(order))
        else:
            _kb_now({"inline_keyboard": [[{"text": f"✅ 解除拉黑 {target_uid}", "callback_data": f"cs_unban:{pool}:{target_uid}"}]]})
        _reply_pool.submit(
            tg_send, token, chat_id,
            f"🚫 <b>拉黑成功</b>\n用户ID：<code>{esc(target_uid)}</code>\n操作人：@{esc(uname or CS_USERNAME)}\n时间：{bj_str()}\n\n可点【📋 黑名单列表】随时解除。",
            priority=0
        )
        return

    # ===== 解除拉黑 =====
    if action in ("cs_unban", "unban"):
        target_uid = parts[2] if len(parts) > 2 and str(parts[2]).isdigit() else ""
        order = _order_from_args()
        if not target_uid and order:
            target_uid = str(order.get("user_id") or "")
        if not target_uid:
            c = _cb_ctx(pool, chat_id, msg_id)
            target_uid = str(c.get("user_id") or "")
        if not target_uid:
            _finish("⚠️ 找不到要解除的用户", alert=True)
            return
        ok = s.unban_user(target_uid)
        _finish("✅ 已解除拉黑" if ok else "该用户不在黑名单", alert=True)
        if order:
            order["user_id"] = target_uid
            _kb_now(cs_order_keyboard(order))
            _reply_pool.submit(tg_edit_message, token, chat_id, msg_id, order_text_view(order), cs_order_keyboard(order))
        else:
            _kb_now({"inline_keyboard": [[{"text": f"🚫 拉黑该用户", "callback_data": f"cs_ban:{pool}:{target_uid}"}]]})
        _reply_pool.submit(
            tg_send, token, chat_id,
            f"✅ <b>解除拉黑成功</b>\n用户ID：<code>{esc(target_uid)}</code>\n时间：{bj_str()}",
            priority=0
        )
        _reply_pool.submit(send_blacklist_panel, pool, chat_id, 0, None)
        return

    # ===== 黑名单列表 / 查看 / 关闭 =====
    if action == "cs_blist":
        page = int(parts[2]) if len(parts) > 2 and str(parts[2]).isdigit() else 0
        _finish("📋 黑名单列表")
        if msg_id:
            _reply_pool.submit(send_blacklist_panel, pool, chat_id, page, msg_id)
        else:
            _reply_pool.submit(send_blacklist_panel, pool, chat_id, page, None)
        return

    if action == "cs_blview":
        target_uid = parts[2] if len(parts) > 2 else ""
        info = {}
        try:
            with s.lock:
                info = dict((s.data.get("blacklist", {}) or {}).get(str(target_uid)) or {})
        except Exception:
            pass
        txt = (
            f"🚫 <b>黑名单用户</b>\nID：<code>{esc(target_uid)}</code>\n"
            f"原因：{esc(info.get('reason') or '-')}\n拉黑时间：{esc(info.get('time') or '-')}\n操作人：{esc(info.get('by') or '-')}"
        )
        kb = {
            "inline_keyboard": [
                [{"text": "✅ 解除拉黑该用户", "callback_data": f"cs_unban:{pool}:{target_uid}"}],
                [{"text": "⬅️ 返回黑名单", "callback_data": f"cs_blist:{pool}:0"},
                 {"text": "✖️ 关闭", "callback_data": f"cs_blclose:{pool}"}],
            ]
        }
        _finish("查看黑名单用户")
        if msg_id:
            _reply_pool.submit(tg_edit_message, token, chat_id, msg_id, txt, kb)
        else:
            _reply_pool.submit(tg_send, token, chat_id, txt, kb, priority=0)
        return

    if action == "cs_blclose":
        if msg_id:
            tg_edit_message(token, chat_id, msg_id, "🚫 黑名单面板已关闭。", None)
        _finish("已关闭")
        return

    # ===== 订单列表 / 查看 =====
    if action in ("cs_orders", "orders"):
        _finish("📦 正在拉取订单…")
        _reply_pool.submit(send_cs_orders, pool, chat_id)
        return

    if action == "cs_view":
        o = _order_from_args()
        if not o:
            _finish("⚠️ 订单不存在或已过期", alert=True)
            return
        _finish("查看订单")
        _reply_pool.submit(tg_send, token, chat_id, order_text_view(o), cs_order_keyboard(o), priority=0)
        return

    _finish("")

# ==================== 18. 启动自检 / 轮询 / 主循环 ====================
def _force_clear_webhook(token, pool="?"):
    for _a in (1, 2):
        try:
            r = tg_call(token, "deleteWebhook", {"drop_pending_updates": False}, timeout=6.0, pool=pool)
            if r and r.get("ok"):
                log(f"[{pool}] ✅ deleteWebhook 成功")
                return True
        except Exception:
            pass
    return False

def _startup_selfcheck(pool):
    token = BOTS[pool]["token"]
    tag = f"{pool}({BOTS[pool]['name']})"
    try:
        me = tg_call(token, "getMe", {}, timeout=6.0, pool=pool)
    except Exception as e:
        log(f"[{tag}] ❌ getMe 异常: {e}")
        return False
    if not me or not me.get("ok"):
        log(f"[{tag}] ❌❌ Token 无效！{str(me)[:220]}")
        return False
    u = me.get("result") or {}
    log(f"[{tag}] ✅ Token 有效: @{u.get('username')} name={u.get('first_name')}")
    try:
        wi = tg_call(token, "getWebhookInfo", {}, timeout=5.0, pool=pool)
        res = (wi or {}).get("result") or {}
        wurl = res.get("url") or ""
        if wurl:
            log(f"[{tag}] ⚠️ webhook 占用: {wurl} -> 自动清除")
            _force_clear_webhook(token, pool)
        else:
            log(f"[{tag}] ✅ webhook 未占用，getUpdates 可用")
    except Exception as e:
        log(f"[{tag}] webhook 检查异常（忽略）: {e}")
    return True

def poll_loop(pool):
    token = BOTS[pool]["token"]
    s = STORES[pool]
    offset = s.get_offset()
    fails = 0
    while RUNNING and not GRACEFUL_EXIT.is_set():
        try:
            res = tg_call(token, "getUpdates", {
                "offset": offset + 1,
                "timeout": TG_LONG_POLL,
                "allowed_updates": ["message", "callback_query"],
            }, timeout=TG_POLL_READ_TIMEOUT + 1.0, pool=pool)
            if not res or not res.get("ok"):
                fails += 1
                _desc = str((res or {}).get("description") or "")
                if "conflict" in _desc.lower() and "webhook" in _desc.lower():
                    if not getattr(poll_loop, "_wh_fixed", False):
                        poll_loop._wh_fixed = True
                        if _force_clear_webhook(token, pool):
                            fails = 0
                            time.sleep(0.5)
                            continue
                if fails == 3:
                    now = time.time()
                    if LINK_HEALTH["up"] or not LINK_HEALTH["notified_down"]:
                        LINK_HEALTH["up"] = False
                        LINK_HEALTH["down_since"] = LINK_HEALTH["down_since"] or now
                        LINK_HEALTH["notified_down"] = True
                        log(f"[{pool}] ⏳ 网络波动，已进入后台静默重连")
                time.sleep(min(POLL_BACKOFF_MAX, POLL_BACKOFF_BASE * (2 ** min(fails, 5))))
                continue
            fails = 0
            LINK_HEALTH["up"] = True
            LINK_HEALTH["notified_down"] = False
            LINK_HEALTH["down_since"] = 0.0
            updates = res.get("result") or []
            _idle = 0
            for up in updates:
                uid = up.get("update_id")
                if uid:
                    offset = max(offset, int(uid))
                    _idle = 0
                    s.set_offset_mem(offset)
                if not mark_update_once(pool, uid):
                    continue
                msg = up.get("message")
                cb = up.get("callback_query")
                if msg:
                    _reply_pool.submit(handle_message, pool, msg)
                if cb:
                    _reply_pool.submit(handle_callback, pool, cb)
            if not updates:
                _idle += 1
                if _idle >= 200:
                    _idle = 0
                    s.set_offset_mem(offset)
                    s._save()
                time.sleep(0.15)
        except Exception as e:
            log_throttle(f"poll_err_{pool}", f"[{pool}] poll_loop 异常: {e}", 5.0)
            time.sleep(0.3)

def start_sealed_sync():
    for _p in ("A", "B"):
        try:
            t = threading.Thread(target=sealed_sync_loop, args=(_p,), daemon=True, name=f"sealed_sync_{_p}")
            t.start()
        except Exception:
            pass

def draw_watcher_loop(pool):
    s = STORES[pool]
    while RUNNING and not GRACEFUL_EXIT.is_set():
        try:
            do_refresh(pool, force=True, min_interval=2.0)
            with _lock:
                lt = SNAP[pool].get("latest")
            cur = now_minutes()
            sh, sm = SEAL_HM[pool]
            dh, dm = DRAW_HM[pool]
            seal_min = sh * 60 + sm
            draw_min = dh * 60 + dm
            if seal_min <= cur < draw_min + 2:
                key = f"{bj_now().strftime('%Y-%m-%d')}_{seal_min}"
                if str(s.data.get("last_seal_key") or "") != key:
                    SEALED_STATE[pool] = True
                    base_expect = str((lt or {}).get("expect") or s.data.get("last_expect") or "")
                    with s.lock:
                        s.data["last_seal_key"] = key
                        s._schedule_save()
                    send_seal_broadcast(pool, base_expect)
            else:
                SEALED_STATE[pool] = False
            if cur >= draw_min and lt and is_valid_draw(lt):
                announce_and_settle_pool(pool, lt)
        except Exception as e:
            log_throttle(f"watch_err_{pool}", f"[{pool}] draw_watcher 异常: {e}", 5.0)
        time.sleep(3.0)

EXIT_FLAG_FILE = os.path.join(ROOT, "RESTART_FLAG")

def _exit_watch():
    try:
        base = 0
        if os.path.exists(EXIT_FLAG_FILE):
            try:
                base = int(open(EXIT_FLAG_FILE, encoding="utf-8").read().strip() or 0)
            except Exception:
                base = 0
        while RUNNING and not GRACEFUL_EXIT.is_set():
            time.sleep(2.0)
            try:
                if os.path.exists(EXIT_FLAG_FILE):
                    v = int(open(EXIT_FLAG_FILE, encoding="utf-8").read().strip() or 0)
                    if v and v != base:
                        graceful_shutdown(signum="RESTART_FLAG")
                        return
            except Exception:
                pass
    except Exception:
        pass

def _bg_bootstrap():
    init_routes()
    try:
        prefetch_all_draw_apis()
    except Exception as _e:
        log(f"预拉取后台异常（忽略）: {_e}")
    for pool in ("A", "B"):
        try:
            warm_pool(pool)
        except Exception:
            pass
    for pool in ("A", "B"):
        try:
            _startup_selfcheck(pool)
        except Exception as _e:
            log(f"[{pool}] 启动自检异常（忽略继续启动）: {_e}")
    try:
        preload_draw_images()
    except Exception:
        pass

class _HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        try:
            body = b'{"ok":true,"v":"26.18"}'
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        except Exception:
            pass
    def log_message(self, *a):
        pass

def _start_health_server():
    port = int(os.environ.get("PORT") or os.environ.get("HEALTH_PORT") or 8080)
    try:
        srv = HTTPServer(("0.0.0.0", port), _HealthHandler)
        threading.Thread(target=srv.serve_forever, daemon=True, name="health").start()
        log(f"✅ 健康检查已监听 0.0.0.0:{port}")
        return True
    except Exception as ex:
        log(f"⚠️ 健康检查监听{port}失败（不影响机器人）: {ex}")
        return False

def main():
    _t0 = time.time()
    global RUNNING
    # 关键修复：启动轮询前先初始化路由，避免 no_route
    init_routes()
    try:
        log("机器人启动 v26.18 极速按钮修复版" + " [FAST] 极速应答通道: " + ("就绪" if ackfast_is_alive() else "降级同步"))
    except Exception:
        pass
    _start_health_server()
    for pool in ("A", "B"):
        threading.Thread(target=poll_loop, args=(pool,), daemon=True, name=f"poll-{pool}").start()
        threading.Thread(target=draw_watcher_loop, args=(pool,), daemon=True, name=f"watch-{pool}").start()
    threading.Thread(target=img_cache_loop, args=(), daemon=True, name="img-cache").start()
    _install_signal_handlers()
    threading.Thread(target=_exit_watch, args=(), daemon=True, name="exit-watch").start()
    _bg_pool.submit(_bg_bootstrap)
    _cost = time.time() - _t0
    log(f"所有线程已启动 · 就绪耗时 {_cost:.2f}s")
    try:
        start_sealed_sync()
    except Exception:
        pass
    log("✅ 更新完毕 v26.18 · 按钮直接执行·2秒内应答·订单只私发客服·A/B独立库")
    try:
        while RUNNING and not GRACEFUL_EXIT.is_set():
            time.sleep(1)
    except KeyboardInterrupt:
        log("收到 KeyboardInterrupt")
    finally:
        graceful_shutdown(signum=0)
    log("进程已退出")

if __name__ == "__main__":
    main()
