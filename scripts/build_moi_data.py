#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
HomeVal 屋值通 — 內政部實價登錄 ETL 自動清洗腳本 (零外部相依)
相容 Schema v1.0，輸出分區 JSON 與 manifest.json 供 GitHub Pages / APK 讀取
"""

import argparse
import collections
import csv
import datetime
import hashlib
import io
import json
import os
import pathlib
import re
import statistics
import sys
import urllib.error
import urllib.request
import zipfile

# =========================
# 可自行調整的預設參數
# =========================
DEFAULT_MOI_ZIP_URL = "https://plvr.land.moi.gov.tw/Download?type=zip&fileName=lvr_landcsv.zip"
M2_TO_PING = 0.3025  # 台灣法定換算 1 平方公尺 ≈ 0.3025 坪
TAIPEI_TZ = datetime.timezone(datetime.timedelta(hours=8))

# 預設縣市代碼：e=高雄市, a=臺北市, f=新北市, b=臺中市, d=臺南市, h=桃園市
CITY_NAMES = {
    "a": "臺北市", "b": "臺中市", "c": "基隆市", "d": "臺南市",
    "e": "高雄市", "f": "新北市", "g": "宜蘭縣", "h": "桃園市",
    "i": "嘉義市", "j": "新竹縣", "k": "苗栗縣", "m": "南投縣",
    "n": "彰化縣", "o": "新竹市", "p": "雲林縣", "q": "嘉義縣",
    "t": "屏東縣", "u": "花蓮縣", "v": "臺東縣", "w": "金門縣",
    "x": "澎湖縣", "z": "連江縣",
}

# 常見行政區英文檔名對照（未列出的自動用短雜湊，避免網址出現中文亂碼）
DISTRICT_SLUGS = {
    "小港區": "xiaogang", "前鎮區": "qianzhen", "鳳山區": "fengshan",
    "苓雅區": "lingya", "三民區": "sanmin", "左營區": "zuoying",
    "鼓山區": "gushan", "楠梓區": "nanzi", "新興區": "xinxing",
    "前金區": "qianjin", "鹽埕區": "yancheng", "仁武區": "renwu",
}

# 賣方未單獨揭露車位價格時的預設扣除估計表（依縣市可再擴充）
PARKING_DEFAULTS = {
    "e": {  # 高雄市參考初始值（元 / 坪），建議依區域與屋齡微調
        "坡道平面": (1800000, 9.5),
        "一樓平面": (1600000, 8.5),
        "升降平面": (1300000, 8.0),
        "坡道機械": (1100000, 7.0),
        "升降機械": (950000, 6.5),
        "塔式車位": (850000, 5.5),
        "其他": (1200000, 7.5),
    },
    "default": {
        "坡道平面": (2200000, 9.5),
        "一樓平面": (1900000, 8.5),
        "升降平面": (1500000, 8.0),
        "坡道機械": (1300000, 7.0),
        "升降機械": (1100000, 6.5),
        "塔式車位": (1000000, 5.5),
        "其他": (1400000, 7.5),
    },
}

# 台灣絕對條件 3：備註欄異常交易關鍵字（不硬刪，保留旗標供前後端比對）
NOTE_EXCLUDE_PATTERNS = {
    "excluded_family_deal": r"親友|員工|關係人|特殊關係|二親等|母子|父子|夫妻|兄弟|姊妹",
    "excluded_top_addition": r"頂加|增建|未登記|二次施工|夾層|違建|陽台外推",
    "excluded_bare_or_deco": r"毛胚|含裝潢|裝潢費|附裝潢|含家具|含家電",
    "excluded_partial_share": r"持分|畸零地|公設地|未辦保存登記|借名",
    "excluded_special_trade": r"法拍|急售|受災|瑕疵|凶宅|非自然|海砂|輻射|協議價購|合建|都更|危老|政府|標售",
    "excluded_with_lease": r"帶租|含租約|租賃中|現況出租",
}

CN_NUM_MAP = {"零": 0, "一": 1, "二": 2, "兩": 2, "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9}


# =========================
# 工具函式
# =========================
def detect_dataset_version(explicit_ver: str = "") -> str:
    if explicit_ver and re.match(r"^\d{4}-\d{2}-\d{2}$", explicit_ver):
        return explicit_ver
    now = datetime.datetime.now(TAIPEI_TZ)
    snap_day = 21 if now.day >= 21 else (11 if now.day >= 11 else 1)
    return f"{now.year:04d}-{now.month:02d}-{snap_day:02d}"


def normalize_fullwidth(text: str) -> str:
    if not text:
        return ""
    out = []
    for ch in str(text):
        code = ord(ch)
        if code == 0x3000:
            out.append(" ")
        elif 0xFF01 <= code <= 0xFF5E:
            out.append(chr(code - 0xFEE0))
        else:
            out.append(ch)
    return re.sub(r"\s+", "", "".join(out))


def to_float(val, default=0.0) -> float:
    s = str(val or "").replace(",", "").strip()
    if not s:
        return default
    try:
        return float(s)
    except ValueError:
        return default


def to_int(val, default=0) -> int:
    return int(round(to_float(val, float(default))))


def parse_roc_date(raw: str) -> str:
    d = re.sub(r"\D", "", str(raw or ""))
    try:
        if len(d) == 7:
            y, m, day = int(d[:3]) + 1911, int(d[3:5]), int(d[5:7])
        elif len(d) == 6:
            y, m, day = int(d[:2]) + 1911, int(d[2:4]), int(d[4:6])
        elif len(d) == 5:
            y, m, day = int(d[:3]) + 1911, int(d[3:5]), 0
        elif len(d) == 4:
            y, m, day = int(d[:2]) + 1911, int(d[2:4]), 0
        else:
            return ""
        if not (1950 <= y <= 2100 and 1 <= m <= 12):
            return ""
        if day == 0:
            return f"{y:04d}-{m:02d}"
        if not (1 <= day <= 31):
            return f"{y:04d}-{m:02d}"
        return f"{y:04d}-{m:02d}-{day:02d}"
    except ValueError:
        return ""


def parse_floor_int(raw: str) -> int:
    s = normalize_fullwidth(str(raw or ""))
    if not s or s.startswith("地下") or s.startswith("B"):
        return 0
    m = re.search(r"\d+", s)
    if m:
        return int(m.group(0))
    s = s.replace("層", "")
    total, current = 0, 0
    for ch in s:
        if ch == "百":
            total += (current if current > 0 else 1) * 100
            current = 0
        elif ch == "十":
            total += (current if current > 0 else 1) * 10
            current = 0
        elif ch in CN_NUM_MAP:
            current = CN_NUM_MAP[ch]
    return total + current


def normalize_building_type(raw: str) -> str:
    s = str(raw or "").strip()
    if "住宅大樓" in s:
        return "住宅大樓"
    if "華廈" in s:
        return "華廈"
    if "公寓" in s:
        return "公寓"
    if "透天厝" in s:
        return "透天厝"
    if "套房" in s:
        return "套房"
    if "店面" in s:
        return "店面"
    if "辦公" in s or "商辦" in s:
        return "辦公商業"
    return "其他"


def normalize_address_range(raw_addr: str, city: str, district: str) -> str:
    s = normalize_fullwidth(raw_addr)
    if city and s.startswith(city):
        s = s[len(city):]
    if district and s.startswith(district):
        s = s[len(district):]
    return s or "未揭露路段"


def extract_note_flags(note_text: str) -> list:
    if not note_text:
        return []
    flags = []
    for flag, pattern in NOTE_EXCLUDE_PATTERNS.items():
        if re.search(pattern, note_text):
            flags.append(flag)
    return flags


def district_slug(district: str) -> str:
    if district in DISTRICT_SLUGS:
        return DISTRICT_SLUGS[district]
    return "d" + hashlib.md5(district.encode("utf-8")).hexdigest()[:6]


def make_stable_ids(city_code: str, district: str, addr_range: str, built_ym: str, total_floors: int, b_type: str):
    key = f"{city_code}|{district}|{addr_range}|{built_ym}|{total_floors}|{b_type}"
    h = hashlib.sha1(key.encode("utf-8")).hexdigest()[:10]
    d_slug = district_slug(district)
    case_id = f"{city_code}-{d_slug}-{h}"
    cluster_id = f"cls_{h}"  # 不含日期版本，確保跨旬/跨月為同一群集
    return case_id, cluster_id


def estimate_parking(city_code: str, parking_type: str, raw_park_m2: float, raw_park_price: int):
    p_type = (parking_type or "").strip()
    has_parking = bool(p_type and p_type != "無") or raw_park_m2 > 0 or raw_park_price > 0
    if not has_parking:
        return "", 0.0, 0, "none"

    table = PARKING_DEFAULTS.get(city_code, PARKING_DEFAULTS["default"])
    matched_key = "其他"
    for k in table:
        if k != "其他" and k in p_type:
            matched_key = k
            break
    est_price_default, est_ping_default = table[matched_key]

    park_ping = round(raw_park_m2 * M2_TO_PING, 2) if raw_park_m2 > 0 else est_ping_default
    if raw_park_price > 0:
        return p_type or matched_key, park_ping, raw_park_price, "moi_disclosed"
    return p_type or matched_key, park_ping, est_price_default, "heuristic_estimated"


def read_zip_csv_dicts(zf: zipfile.ZipFile, target_basename: str):
    target_lower = target_basename.lower()
    matched = [n for n in zf.namelist() if pathlib.PurePosixPath(n).name.lower() == target_lower]
    if not matched:
        return []
    raw_bytes = zf.read(matched[0])
    text = None
    for enc in ("utf-8-sig", "utf-8", "cp950"):
        try:
            text = raw_bytes.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    if text is None:
        raise ValueError(f"無法解碼檔案：{matched[0]}")

    reader = csv.reader(io.StringIO(text))
    rows = list(reader)
    if not rows:
        return []
    headers = [normalize_fullwidth(h).replace("\ufeff", "") for h in rows[0]]
    start_idx = 1
    if len(rows) > 1:
        row1_join = " ".join(rows[1]).lower()
        if "urban district" in row1_join or "transaction sign" in row1_join:
            start_idx = 2  # 跳過內政部 CSV 第二列英文欄位說明

    records = []
    for r in rows[start_idx:]:
        if not any(cell.strip() for cell in r):
            continue
        item = {}
        for idx, h in enumerate(headers):
            if h:
                item[h] = r[idx].strip() if idx < len(r) else ""
        records.append(item)
    return records


def build_sample_zip_bytes() -> bytes:
    """產生管線測試用最小模擬 ZIP（會明確標註 sample_demo，不冒充真實成交）"""
    headers = [
        "鄉鎮市區", "交易標的", "土地位置建物門牌", "土地移轉總面積平方公尺",
        "建物型態", "主要用途", "交易年月日", "總樓層數", "移轉層次",
        "建物移轉總面積平方公尺", "建築完成年月", "總價元", "單價元平方公尺",
        "車位類別", "車位移轉總面積平方公尺", "車位總價元", "備註", "編號",
        "主建物面積", "附屬建物面積", "陽台面積",
    ]
    eng = ["The villages and towns urban district", "transaction sign"] + [""] * (len(headers) - 2)
    sample_rows = [
        ["小港區", "房地(土地+建物)+車位", "高雄市小港區中安路721~750號", "18.5", "住宅大樓(11層含以上有電梯)", "住家用", "1151115", "十五層", "八層", "107.50", "1000512", "15800000", "146977", "坡道平面", "32.40", "1800000", "", "SMPL01", "66.50", "1.20", "6.82"],
        ["小港區", "房地(土地+建物)+車位", "高雄市小港區中安路721~750號", "18.2", "住宅大樓(11層含以上有電梯)", "住家用", "1151008", "十五層", "十層", "106.80", "1000512", "16100000", "150749", "坡道平面", "32.40", "0", "", "SMPL02", "66.10", "1.10", "6.70"],
        ["小港區", "房地(土地+建物)+車位", "高雄市小港區中安路721~750號", "18.5", "住宅大樓(11層含以上有電梯)", "住家用", "1150902", "十五層", "五層", "107.50", "1000512", "11800000", "109767", "坡道平面", "32.40", "1800000", "親友、員工、共有人或其他特殊關係間之交易", "SMPL03", "66.50", "1.20", "6.82"],
        ["小港區", "房地(土地+建物)", "高雄市小港區山明路211~240號", "78.0", "透天厝", "住家用", "1151102", "四層", "全", "185.00", "0950310", "21500000", "116216", "", "0", "0", "", "SMPL04", "160.00", "10.00", "15.00"],
        ["小港區", "房地(土地+建物)", "高雄市小港區宏平路121~150號", "20.1", "華廈(10層含以下有電梯)", "住家用", "1150820", "七層", "四層", "89.20", "0980715", "11200000", "125561", "", "0", "0", "含頂加增建未登記部分", "SMPL05", "61.00", "2.10", "6.10"],
    ]
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        out = io.StringIO()
        w = csv.writer(out)
        w.writerow(headers)
        w.writerow(eng)
        w.writerows(sample_rows)
        zf.writestr("e_lvr_land_a.csv", out.getvalue().encode("utf-8-sig"))
    return buf.getvalue()


def download_moi_zip(url: str) -> bytes:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36",
            "Accept": "application/zip,application/octet-stream,*/*;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=60) as resp:
        data = resp.read()
    if len(data) < 200 or data[:2] != b"PK":
        raise RuntimeError(f"下載內容不是有效 ZIP 檔（收到 {len(data)} bytes）")
    return data


def load_zip_source(args):
    if args.sample:
        return build_sample_zip_bytes(), "sample_demo"
    if args.input_zip and pathlib.Path(args.input_zip).exists():
        return pathlib.Path(args.input_zip).read_bytes(), f"local_zip:{args.input_zip}"
    local_default = pathlib.Path("raw_data/lvr_landcsv.zip")
    if local_default.exists() and not args.force_download:
        return local_default.read_bytes(), f"repo_zip:{local_default.as_posix()}"
    data = download_moi_zip(args.url)
    return data, f"moi_download:{args.url}"


def main():
    parser = argparse.ArgumentParser(description="HomeVal 實價登錄自動清洗腳本")
    parser.add_argument("--cities", default=os.getenv("TARGET_CITY_CODES", "e"), help="縣市代碼逗號分隔，如 e 或 e,f")
    parser.add_argument("--districts", default=os.getenv("TARGET_DISTRICTS", "小港區"), help="行政區逗號分隔，設 ALL 為全縣市")
    parser.add_argument("--max-months", type=int, default=int(os.getenv("MAX_MONTHS", "24")), help="保留最近幾個月交易")
    parser.add_argument("--dataset-version", default=os.getenv("DATASET_VERSION", ""), help="強制指定 YYYY-MM-DD")
    parser.add_argument("--input-zip", default="", help="指定本機 ZIP 路徑")
    parser.add_argument("--url", default=os.getenv("MOI_ZIP_URL", DEFAULT_MOI_ZIP_URL))
    parser.add_argument("--out-dir", default="data/latest")
    parser.add_argument("--force-download", action="store_true")
    parser.add_argument("--sample", action="store_true", help="產生模擬測試 ZIP 以驗證管線")
    args = parser.parse_args()

    dataset_version = detect_dataset_version(args.dataset_version)
    now_iso = datetime.datetime.now(TAIPEI_TZ).isoformat(timespec="seconds")
    target_cities = [c.strip().lower() for c in args.cities.split(",") if c.strip()]
    target_districts = None if args.districts.strip().upper() == "ALL" else {d.strip() for d in args.districts.split(",") if d.strip()}

    try:
        zip_bytes, data_origin = load_zip_source(args)
    except (urllib.error.URLError, RuntimeError, OSError) as exc:
        print(f"[ERROR] 取得實價登錄 ZIP 失敗：{exc}", file=sys.stderr)
        print("[HINT] 若政府網站阻擋雲端 IP，請手動下載 lvr_landcsv.zip 放進 raw_data/ 目錄，或加上 --sample 先測試管線。", file=sys.stderr)
        sys.exit(2)

    cutoff_date = (datetime.datetime.now(TAIPEI_TZ) - datetime.timedelta(days=args.max_months * 31)).strftime("%Y-%m-%d")
    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    manifest_files = []
    total_raw, total_kept, total_excluded_flagged = 0, 0, 0

    with zipfile.ZipFile(io.BytesIO(zip_bytes), "r") as zf:
        for city_code in target_cities:
            city_name = CITY_NAMES.get(city_code, city_code.upper())
            rows = read_zip_csv_dicts(zf, f"{city_code}_lvr_land_a.csv")
            if not rows:
                print(f"[WARN] ZIP 內找不到 {city_code}_lvr_land_a.csv，略過。")
                continue

            # 讀取車位明細檔做輔助補齊
            park_rows = read_zip_csv_dicts(zf, f"{city_code}_lvr_land_a_park.csv")
            park_map = collections.defaultdict(lambda: [0.0, 0])
            for pr in park_rows:
                serial = pr.get("編號", "")
                if serial:
                    park_map[serial][0] += to_float(pr.get("車位面積平方公尺"))
                    park_map[serial][1] += to_int(pr.get("車位價格"))

            by_district = collections.defaultdict(list)
            for row in rows:
                total_raw += 1
                tx_target = row.get("交易標的", "")
                # 排除純土地與純車位交易
                if "建物" not in tx_target:
                    continue

                district = row.get("鄉鎮市區", "").strip()
                if not district:
                    continue
                if target_districts is not None and district not in target_districts:
                    continue

                tx_date = parse_roc_date(row.get("交易年月日", ""))
                if tx_date and len(tx_date) >= 7 and tx_date[:7] < cutoff_date[:7]:
                    continue

                total_price = to_int(row.get("總價元"))
                raw_total_m2 = to_float(row.get("建物移轉總面積平方公尺"))
                raw_total_ping = round(raw_total_m2 * M2_TO_PING, 2)
                if total_price <= 0 or raw_total_ping <= 0:
                    continue

                serial = row.get("編號", "")
                park_m2 = to_float(row.get("車位移轉總面積平方公尺")) or (park_map[serial][0] if serial in park_map else 0.0)
                park_price_raw = to_int(row.get("車位總價元")) or (park_map[serial][1] if serial in park_map else 0)
                park_type, park_ping, park_price, park_src = estimate_parking(city_code, row.get("車位類別", ""), park_m2, park_price_raw)

                pure_ping = round(raw_total_ping - park_ping, 2)
                pure_price = total_price - park_price
                if pure_ping < 3.0 or pure_price <= 0:
                    continue

                main_m2 = to_float(row.get("主建物面積"))
                balcony_m2 = to_float(row.get("陽台面積"))
                real_ping = round((main_m2 + balcony_m2) * M2_TO_PING, 2)

                pure_unit_twd = int(round(pure_price / pure_ping))
                real_unit_twd = int(round(pure_price / real_ping)) if real_ping >= 3.0 else 0

                note_text = row.get("備註", "")
                flags = extract_note_flags(note_text)
                if flags:
                    total_excluded_flagged += 1

                b_type = normalize_building_type(row.get("建物型態", ""))
                built_ym = parse_roc_date(row.get("建築完成年月", ""))[:7]
                total_floors = parse_floor_int(row.get("總樓層數", ""))
                addr_range = normalize_address_range(row.get("土地位置建物門牌", ""), city_name, district)

                tx_item = {
                    "serial": serial,
                    "tx_date": tx_date,
                    "addr_range": addr_range,
                    "building_type": b_type,
                    "built_ym": built_ym,
                    "total_floors": total_floors,
                    "target_floor_raw": row.get("移轉層次", ""),
                    "total_price_twd": total_price,
                    "raw_total_ping": raw_total_ping,
                    "parking_type": park_type,
                    "parking_ping": park_ping,
                    "parking_price_twd": park_price,
                    "parking_price_source": park_src,
                    "pure_house_ping": pure_ping,
                    "main_plus_balcony_ping": real_ping,
                    "pure_house_unit_price_twd": pure_unit_twd,
                    "real_ping_unit_price_twd": real_unit_twd,
                    "note": note_text,
                    "excluded_flags": flags,
                    "is_clean": len(flags) == 0,
                }
                by_district[district].append(tx_item)
                total_kept += 1

            # 依行政區與社區複合鍵彙整為 HomeVal Schema v1.0 案卷
            for district, tx_list in sorted(by_district.items()):
                groups = collections.defaultdict(list)
                for t in tx_list:
                    gkey = (t["addr_range"], t["built_ym"], t["total_floors"], t["building_type"])
                    groups[gkey].append(t)

                cases = []
                for (addr_range, built_ym, total_floors, b_type), deals in groups.items():
                    deals.sort(key=lambda x: x["tx_date"], reverse=True)
                    clean_deals = [d for d in deals if d["is_clean"]]
                    stat_pool = clean_deals if clean_deals else deals
                    pure_units = [d["pure_house_unit_price_twd"] for d in stat_pool]
                    real_units = [d["real_ping_unit_price_twd"] for d in stat_pool if d["real_ping_unit_price_twd"] > 0]
                    med_pure_unit = int(round(statistics.median(pure_units)))
                    med_real_unit = int(round(statistics.median(real_units))) if real_units else 0

                    latest = deals[0]
                    case_id, cluster_id = make_stable_ids(city_code, district, addr_range, built_ym, total_floors, b_type)
                    all_flags = sorted({f for d in deals for f in d["excluded_flags"]})

                    # 計算保守~樂觀估價區間（單筆預設 ±5%，多筆用實際離散區間）
                    base_ping = latest["pure_house_ping"]
                    if len(pure_units) >= 2:
                        low_unit = int(round(min(pure_units) * 0.98))
                        high_unit = int(round(max(pure_units) * 1.02))
                    else:
                        low_unit = int(round(med_pure_unit * 0.95))
                        high_unit = int(round(med_pure_unit * 1.05))
                    park_est = latest["parking_price_twd"]
                    cases.append({
                        "schema_version": "1.0",
                        "case_id": case_id,
                        "cluster_id": cluster_id,
                        "sync": {
                            "rev": 1,
                            "dataset_version": dataset_version,
                            "updated_at": now_iso,
                            "updated_by_device": "github-actions-etl",
                            "sync_status": "synced",
                        },
                        "snapshot_readonly": {
                            "city_district": f"{city_name}{district}",
                            "community_or_range": addr_range,
                            "building_type": b_type,
                            "built_year_month": built_ym,
                            "total_floors": total_floors,
                            "raw_total_ping": latest["raw_total_ping"],
                            "parking_type": latest["parking_type"],
                            "parking_ping": latest["parking_ping"],
                            "parking_price_source": latest["parking_price_source"],
                            "main_plus_balcony_ping": latest["main_plus_balcony_ping"],
                            "estimated_parking_price_twd": park_est,
                            "avm_price_low_twd": int(round(low_unit * base_ping + park_est)),
                            "avm_price_high_twd": int(round(high_unit * base_ping + park_est)),
                            "pure_house_unit_price_twd": med_pure_unit,
                            "real_ping_unit_price_twd": med_real_unit,
                            "filtered_notes_flags": all_flags,
                            "deal_count_total": len(deals),
                            "deal_count_clean": len(clean_deals),
                            "latest_tx_date": latest["tx_date"],
                            "comparables": deals[:10],
                        },
                        "case_state_mutable": {
                            "user_parking_deduct_twd": park_est,
                            "use_real_ping_mode": False,
                            "match_evidence": {"match_score": 0, "sources": [], "reasons": []},
                            "dedup_overrides": {},
                            "nuisance_reports": [],
                            "notes": [],
                            "ai_brief_history": [],
                        },
                    })

                cases.sort(key=lambda c: c["snapshot_readonly"]["latest_tx_date"], reverse=True)
                fname = f"{city_code}_{district_slug(district)}.json"
                fpath = out_dir / fname
                payload = {
                    "schema_version": "1.0",
                    "dataset_version": dataset_version,
                    "data_origin": data_origin,
                    "generated_at": now_iso,
                    "city_district": f"{city_name}{district}",
                    "case_count": len(cases),
                    "cases": cases,
                }
                fpath.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
                manifest_files.append({
                    "city_code": city_code,
                    "city_name": city_name,
                    "district": district,
                    "file": fname,
                    "case_count": len(cases),
                    "tx_count": len(tx_list),
                })
                print(f"[OK] {city_name}{district} -> {fname}（{len(cases)} 社區/門牌群，{len(tx_list)} 筆交易）")

    manifest = {
        "schema_version": "1.0",
        "dataset_version": dataset_version,
        "data_origin": data_origin,
        "generated_at": now_iso,
        "source_credit": "內政部不動產交易實價查詢服務網開放資料（經車位拆算與異常旗標處理）",
        "stats": {
            "raw_rows_scanned": total_raw,
            "house_tx_kept": total_kept,
            "tx_with_exclude_flags": total_excluded_flagged,
            "district_files": len(manifest_files),
        },
        "files": manifest_files,
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"[DONE] manifest.json 產生完成，版本：{dataset_version}，來源：{data_origin}")


if __name__ == "__main__":
    main()
