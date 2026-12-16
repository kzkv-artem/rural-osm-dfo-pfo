# %% [markdown]
# # Подгруппа 4: «Сельские поселения и малые формы» (ДФО, ПФО)
#
# Что делает ноутбук:
# 1. Находит субъекты РФ, которые входят в ПФО и ДФО (по коду ISO3166-2, внутри bbox округов).
# 2. Для каждого субъекта получает список муниципальных районов/округов (admin_level=6) — лёгкий запрос.
# 3. Для каждого района отдельно выгружает с геометрией (`out geom`):
#    * населённые пункты `place=village|hamlet|isolated_dwelling|locality`;
#    * жилую застройку `landuse=residential` — чтобы дать площадь сёлам, у которых в OSM есть только точка;
#    * границы сельских поселений / сельсоветов (`boundary=administrative`, `admin_level=8`).
# 4. Собирает полигоны из way/relation, сливает дубли «точка + полигон одного и того же села»,
#    считает площадь, разбирает `population`.
# 5. Сохраняет: общий CSV, а Shapefile и KML — **отдельно по каждому субъекту**.
#
# Приёмы из лекции: декомпозиция запроса по районам, `requests.Session` + retry с экспоненциальным backoff,
# кэш по SHA-256 нормализованного запроса, перебор зеркал, пауза между запросами, явный `[timeout:..]`.
#
# По заданию «много данных пока не выгружаем», поэтому по умолчанию включён тестовый режим (`TEST_MODE`):
# 2 субъекта и по 2 района в каждом.

# %%
# В Colab раскомментировать:
# !pip install -q geopandas shapely pyogrio

import hashlib
import json
import re
import time
from pathlib import Path

import geopandas as gpd
import pandas as pd
import requests
from requests.adapters import HTTPAdapter
from shapely.geometry import LineString, MultiPolygon, Point, Polygon
from shapely.ops import polygonize, unary_union
from shapely.validation import make_valid
from urllib3.util.retry import Retry

# Overpass просит User-Agent, по которому можно связаться с автором — допишите свою почту.
# Не оставляйте заглушки вида example.com: overpass-api.de на них отвечает 406 Not Acceptable (проверено).
USER_AGENT = "RuralOSMStudent/0.2 (subgroup 4, DFO+PFO)"

# Зеркала Overpass: первым — mail.ru (советовали на паре), остальные — запасные
ENDPOINTS = [
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
    "https://overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]
# Ещё три зеркала со слайда лекции проверили 08.12.2026 запросом по Татарстану — для нас не годятся:
#   "https://overpass.kumi.systems/api/interpreter"    — сломан: "runtime error: open64 ... osm3s_osm_base" (нет базы)
#   "https://overpass.osm.ch/api/interpreter"          — только Швейцария: по РФ отдаёт пустой JSON,
#                                                        который код принял бы за успех и закэшировал пустой район
#   "https://overpass.openstreetmap.ru/api/interpreter" — не устанавливает TLS-соединение, висит
# Если какое-то из них починят, проверьте его на маленьком квадрате в РФ и только потом добавляйте в ENDPOINTS.

OVERPASS_TIMEOUT = 90                  # лимит внутри запроса, с
HTTP_TIMEOUT = OVERPASS_TIMEOUT + 30   # клиент ждёт чуть дольше сервера
PAUSE = 2                              # пауза после реального запроса к API, с

CACHE_DIR = Path("osm_cache")
OUTPUT_DIR = Path("output")
CACHE_DIR.mkdir(exist_ok=True)
OUTPUT_DIR.mkdir(exist_ok=True)

# --- Режим выгрузки ---
TEST_MODE = True
TEST_REGIONS = ["RU-TA", "RU-PRI"]     # Татарстан (ПФО) и Приморье (ДФО)
TEST_DISTRICTS_PER_REGION = 2

# Сельские и малые формы расселения (https://wiki.openstreetmap.org/wiki/RU:Key:place)
RURAL_PLACES = ["village", "hamlet", "isolated_dwelling", "locality"]
PLACE_RU = {
    "village": "село/деревня",
    "hamlet": "деревня (малая)",
    "isolated_dwelling": "хутор/отдельное жильё",
    "locality": "урочище/нежилой",
}

# %% [markdown]
# ## Регионы округов
#
# Состав округов фиксирован, поэтому субъекты задаём кодами ISO3166-2 — это надёжнее, чем искать
# по названию. ДФО пересекает 180-й меридиан (Чукотка), поэтому у него два bbox.
# Bbox формата (south, west, north, east) — взяты из вашего первого ноутбука.

# %%
FEDERAL_DISTRICTS = {
    "ПФО": {
        "bboxes": [(49.0, 41.0, 62.0, 63.0)],
        "iso": ["RU-BA", "RU-ME", "RU-MO", "RU-TA", "RU-UD", "RU-CU", "RU-PER",
                "RU-KIR", "RU-NIZ", "RU-ORE", "RU-PNZ", "RU-SAM", "RU-SAR", "RU-ULY"],
    },
    "ДФО": {
        "bboxes": [(42.0, 98.0, 77.0, 180.0), (60.0, -180.0, 73.0, -168.0)],
        "iso": ["RU-BU", "RU-SA", "RU-ZAB", "RU-KAM", "RU-PRI", "RU-KHA",
                "RU-AMU", "RU-MAG", "RU-SAK", "RU-YEV", "RU-CHU"],
    },
}

# %% [markdown]
# ## Сессия, кэш, запросы
#
# * `Retry` в сессии делает экспоненциальный backoff на 429/500/502/503 (3 → 6 → 12 с).
# * Если зеркало так и не ответило — переходим к следующему.
# * Ответ с `remark` (сработал timeout/лимит памяти внутри Overpass) **не кэшируем** — данные в нём неполные.
# * 504 и `remark` про timeout/память значат «запрос слишком тяжёлый». Как сказано в лекции, backoff
#   тут не поможет — нужна декомпозиция. Поэтому 504 не повторяем, а если ни одно зеркало не справилось,
#   бросаем `QueryTooHeavy`: по этому сигналу район режется на квадраты (шаг 3б).

# %%
session = requests.Session()
session.headers.update({"User-Agent": USER_AGENT, "Accept": "application/json"})
session.mount("https://", HTTPAdapter(max_retries=Retry(
    total=4,
    backoff_factor=3,
    status_forcelist=[429, 500, 502, 503],
    allowed_methods=["GET", "POST"],
)))


class QueryTooHeavy(RuntimeError):
    """Сервер не осилил объём запроса (504 или remark про timeout/память). Лечится только разбиением."""


HEAVY_REMARKS = ("timed out", "timeout", "out of memory", "too much memory")


def normalize_query(query: str) -> str:
    return " ".join(query.lower().split())


def cache_path(query: str) -> Path:
    return CACHE_DIR / f"{hashlib.sha256(normalize_query(query).encode('utf-8')).hexdigest()}.json"


def overpass(query: str, description: str) -> dict:
    path = cache_path(query)
    if path.exists():
        print(f"  [кэш] {description}")
        return json.loads(path.read_text(encoding="utf-8"))

    last_error, heavy = None, False
    for url in ENDPOINTS:
        print(f"  [API] {description} -> {url.split('/')[2]}")
        try:
            response = session.post(url, data={"data": query}, timeout=HTTP_TIMEOUT)
            if response.status_code == 504:
                heavy, last_error = True, "504 Gateway Timeout"
                print("     504: сервер не успел")
                continue
            response.raise_for_status()
            data = response.json()
        except (requests.RequestException, ValueError) as error:
            last_error = error
            print(f"     ошибка: {str(error)[:150]}")
            continue

        if "remark" in data:
            last_error = data["remark"]
            heavy = heavy or any(word in data["remark"].lower() for word in HEAVY_REMARKS)
            print(f"     неполный ответ: {data['remark'][:150]}")
            continue

        path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        time.sleep(PAUSE)
        return data

    if heavy:
        raise QueryTooHeavy(f"«{description}»: {str(last_error)[:150]}")
    raise RuntimeError(f"Все зеркала отказали для «{description}»: {str(last_error)[:150]}")

# %% [markdown]
# ## Шаг 1. Субъекты РФ в ПФО и ДФО

# %%
def get_regions() -> list[dict]:
    regions = []
    for fd, cfg in FEDERAL_DISTRICTS.items():
        iso_regex = "^(" + "|".join(cfg["iso"]) + ")$"
        parts = "\n".join(
            f'  relation["boundary"="administrative"]["admin_level"="4"]["ISO3166-2"~"{iso_regex}"]({s},{w},{n},{e});'
            for s, w, n, e in cfg["bboxes"]
        )
        query = f"[out:json][timeout:{OVERPASS_TIMEOUT}];\n(\n{parts}\n);\nout tags;"
        data = overpass(query, f"субъекты {fd}")
        for el in data["elements"]:
            tags = el.get("tags", {})
            regions.append({
                "fd": fd,
                "iso": tags.get("ISO3166-2"),
                "region_id": el["id"],
                "region": tags.get("name:ru") or tags.get("name"),
            })
    regions = list({r["region_id"]: r for r in regions}.values())  # дубли из двух bbox ДФО
    return sorted(regions, key=lambda r: (r["fd"], r["region"]))


regions = get_regions()
print(f"Найдено субъектов: {len(regions)}")
print(pd.DataFrame(regions).to_string(index=False))

missing = {iso for cfg in FEDERAL_DISTRICTS.values() for iso in cfg["iso"]} - {r["iso"] for r in regions}
if missing:
    print("Не нашлись:", sorted(missing))

# %% [markdown]
# ## Шаг 2. Районы внутри субъекта (admin_level=6)
#
# Запрос лёгкий (`out tags`, без геометрии и без `bb` — с рамками он для Татарстана уже падает по 504).
# Внутри area субъекта иногда попадают районы соседей, лежащие на границе; их объекты потом
# отсекаются дедупликацией по (тип, id), но лишние запросы остаются — известное ограничение.
# Если у субъекта нет admin_level=6 (бывает в малых субъектах) — работаем по субъекту целиком.

# %%
def get_districts(region: dict) -> list[dict]:
    query = f"""
[out:json][timeout:{OVERPASS_TIMEOUT}];
area(id:{3600000000 + region['region_id']})->.reg;
relation["boundary"="administrative"]["admin_level"="6"](area.reg);
out tags;
"""
    data = overpass(query, f"районы: {region['region']}")
    districts = [{
        "district_id": el["id"],
        "district": el.get("tags", {}).get("name:ru") or el.get("tags", {}).get("name") or f"район_{el['id']}",
    } for el in data["elements"]]
    if not districts:
        districts = [{"district_id": region["region_id"], "district": region["region"]}]
    return sorted(districts, key=lambda d: d["district"])

# %% [markdown]
# ## Шаг 3. Выгрузка сельских объектов по району
#
# `out geom` отдаёт координаты сразу у way и у каждого члена relation — дополнительно
# догружать узлы не нужно. Для точек (node) отдаётся просто lat/lon.

#
# Если район целиком не влезает (огромные районы Якутии, Чукотки), `fetch_district` переключается
# на квадраты — см. шаг 3б.

# %%
def district_query(district: dict, bbox=None) -> str:
    """Запрос по району. С bbox — только та часть района, что попала в квадрат."""
    places = "|".join(RURAL_PLACES)
    # (area.d)(s,w,n,e) — два фильтра сразу: «внутри района» И «внутри квадрата».
    # Поэтому квадраты не цепляют соседние районы, хоть и выходят за границу.
    b = "" if bbox is None else "({},{},{},{})".format(*bbox)
    return f"""
[out:json][timeout:{OVERPASS_TIMEOUT}];
area(id:{3600000000 + district['district_id']})->.d;
(
  nwr["place"~"^({places})$"](area.d){b};
  way["landuse"="residential"](area.d){b};
  relation["landuse"="residential"](area.d){b};
  relation["boundary"="administrative"]["admin_level"="8"](area.d){b};
);
out geom;
"""


def fetch_district(district: dict) -> list[dict]:
    try:
        return overpass(district_query(district), f"объекты: {district['district']}")["elements"]
    except QueryTooHeavy as error:
        print(f"     район целиком не выгружается ({error}) -> режем на квадраты")
        return fetch_district_tiled(district)

# %% [markdown]
# ## Шаг 3б. Запасной режим: квадраты (идея из ноутбука коллег)
#
# В ноутбуке коллег территория резалась на сетку квадратов 0,05°. На весь округ так нельзя
# (больше 100 тыс. запросов), но как запасной вариант для одного тяжёлого района — то, что нужно.
#
# Делаем сетку **адаптивной** (quadtree):
# 1. отдельным лёгким запросом `rel(id); out bb;` берём рамку только этого района и делим её на 4 квадрата;
# 2. каждый квадрат запрашиваем с фильтром `(area.d)(s,w,n,e)`;
# 3. если квадрат снова «слишком тяжёлый» — делим его ещё на 4, и так до 0,05° (размер у коллег);
# 4. пустые квадраты (тайга, море) отвечают мгновенно, так что запросов столько, сколько нужно данным.
#
# Как у коллег, ведём список квадратов, которые не скачались (`failed_tiles`), чтобы дозагрузить их позже.
# Объекты на стыке квадратов приходят несколько раз — убираем дубли по (тип, id).
# Если у района bbox «перевёрнут» (minlon > maxlon — район пересекает 180° меридиан, Чукотка),
# режем его на две части: до 180° и после −180°.

# %%
MIN_TILE = 0.05          # самый мелкий квадрат, градусы (как tile_size у коллег)
MAX_TILE_QUERIES = 300   # предохранитель: не больше стольких запросов на один район

failed_tiles = []


def split_bbox(s, w, n, e):
    lat, lon = round((s + n) / 2, 5), round((w + e) / 2, 5)
    return [(s, w, lat, lon), (s, lon, lat, e), (lat, w, n, lon), (lat, lon, n, e)]


def bounds_to_boxes(bounds: dict):
    s, w, n, e = (round(bounds[k], 5) for k in ("minlat", "minlon", "maxlat", "maxlon"))
    if w <= e:
        return [(s, w, n, e)]
    return [(s, w, n, 180.0), (s, -180.0, n, e)]  # через 180-й меридиан


def get_bounds(relation_id: int, name: str):
    query = f"[out:json][timeout:{OVERPASS_TIMEOUT}];\nrel(id:{relation_id});\nout bb;"
    elements = overpass(query, f"рамка: {name}")["elements"]
    return elements[0].get("bounds") if elements else None


def fetch_district_tiled(district: dict) -> list[dict]:
    try:
        bounds = get_bounds(district["district_id"], district["district"])
    except RuntimeError as error:
        print(f"     рамка района не получена: {error}")
        bounds = None
    if not bounds:
        failed_tiles.append((district["district"], "нет рамки района"))
        return []

    elements, queries = {}, 0
    stack = [tile for box in bounds_to_boxes(bounds) for tile in split_bbox(*box)]
    while stack:
        box = stack.pop()
        if queries >= MAX_TILE_QUERIES:
            failed_tiles.append((district["district"], box, "лимит запросов на район"))
            continue
        queries += 1
        label = f"{district['district']} квадрат {box[0]:.2f},{box[1]:.2f} ({box[2] - box[0]:.2f}°)"
        try:
            data = overpass(district_query(district, box), label)
        except QueryTooHeavy:
            if (box[2] - box[0]) / 2 >= MIN_TILE:
                stack.extend(split_bbox(*box))
            else:
                failed_tiles.append((district["district"], box, "тяжёлый даже минимальный квадрат"))
            continue
        except RuntimeError as error:
            failed_tiles.append((district["district"], box, str(error)[:80]))
            continue
        for el in data["elements"]:
            elements[(el["type"], el["id"])] = el

    print(f"     квадратов запрошено: {queries}, объектов: {len(elements)}")
    return list(elements.values())

# %% [markdown]
# ## Шаг 4. Геометрия
#
# * node → `Point`;
# * замкнутый way → `Polygon` (у `place` иногда рисуют незамкнутую линию — такое отбрасываем);
# * relation (multipolygon / boundary) → склеиваем линии ролей `outer` и `inner` через `linemerge`
#   и `polygonize`, затем вычитаем внутренние кольца.

# %%
def way_to_polygon(coords: list[dict]):
    pts = [(p["lon"], p["lat"]) for p in coords if p]
    if len(pts) < 4 or pts[0] != pts[-1]:
        return None
    return make_valid(Polygon(pts))


def relation_to_polygon(members: list[dict]):
    rings = {"outer": [], "inner": []}
    for m in members:
        if m.get("type") != "way" or "geometry" not in m:
            continue
        role = "inner" if m.get("role") == "inner" else "outer"
        pts = [(p["lon"], p["lat"]) for p in m["geometry"] if p]
        if len(pts) >= 2:
            rings[role].append(LineString(pts))
    if not rings["outer"]:
        return None
    # unary_union «сшивает» отрезки в общих узлах, polygonize собирает из них замкнутые кольца
    outer = unary_union(list(polygonize(unary_union(rings["outer"]))))
    if outer.is_empty:
        return None
    if rings["inner"]:
        inner = unary_union(list(polygonize(unary_union(rings["inner"]))))
        outer = outer.difference(inner)
    return make_valid(outer)


def element_geometry(el: dict):
    if el["type"] == "node":
        return Point(el["lon"], el["lat"])
    if el["type"] == "way":
        return way_to_polygon(el.get("geometry", []))
    return relation_to_polygon(el.get("members", []))


def only_polygons(geom):
    """make_valid иногда возвращает GeometryCollection с линиями — оставляем только площадные части."""
    if geom is None or geom.is_empty:
        return None
    if isinstance(geom, (Polygon, MultiPolygon)):
        return geom
    polys = [g for g in getattr(geom, "geoms", []) if isinstance(g, (Polygon, MultiPolygon))]
    return unary_union(polys) if polys else None

# %% [markdown]
# ## Население
#
# В OSM `population` — свободная строка: `"1 234"`, `"~300"`, `"1200 (2010)"`, `"0"`.
# Берём первое число; год переписи, если есть, — из `population:date`.

# %%
def parse_population(value):
    if not value:
        return None
    match = re.search(r"\d[\d\s.,]*", str(value))
    if not match:
        return None
    digits = re.sub(r"\D", "", match.group().split(",")[0].split(".")[0])
    return int(digits) if digits else None


assert parse_population("1 234") == 1234
assert parse_population("~300") == 300
assert parse_population("1200 (2010)") == 1200
assert parse_population("нет") is None

# %% [markdown]
# ## Шаг 5. Разбор района в таблицы
#
# Особенность «малых форм»: большинство деревень в OSM — **только точка** `place=*`, а площадь есть у
# отдельного полигона `landuse=residential` (часто без имени). Поэтому:
# 1. если у населённого пункта есть свой полигон (way/relation с `place`) — берём его;
# 2. если это точка и рядом есть такой же пункт полигоном с тем же именем — сливаем (дубль);
# 3. если это точка внутри `landuse=residential` — берём площадь этого полигона (`geom_source = landuse`);
# 4. иначе площадь неизвестна (`geom_source = point`). Для таких точек — грубая оценка кругом
#    (приём из части 3 лекции) в **отдельной** колонке `area_approx_km2`, чтобы не смешивать
#    оценку с измеренной площадью. В лекции радиус 1 км для всех; для «малых форм» это слишком много
#    (круг 1 км = 3,1 км² — больше иного села), поэтому радиус зависит от типа.
#    Нежилым урочищам (`locality`) оценку не даём. Площадь точки в CSV — пусто, а не 0: 0 читается как «измерили, вышел ноль».
#
# Про проекцию (часть 3 лекции): площадь в градусах смысла не имеет, а одна зона UTM на ДФО/ПФО
# не годится — округа покрывают больше десяти зон. Поэтому, как советуют для больших территорий,
# считаем в равноплощадной EPSG:6933. Невалидные полигоны чиним `make_valid` — это современная
# замена `buffer(0)`, которая не теряет части фигуры при самопересечениях.

# %%
EQUAL_AREA_CRS = "EPSG:6933"  # равновеликая проекция для подсчёта площади в км²
APPROX_RADIUS_M = {"village": 500, "hamlet": 200, "isolated_dwelling": 50}  # для оценки площади точки


def process_district(elements: list[dict], region: dict, district: dict):
    places, residential, municipal = [], [], []

    for el in elements:
        tags = el.get("tags", {})
        geom = element_geometry(el)
        if geom is None:
            continue
        base = {"osm_type": el["type"], "osm_id": el["id"]}

        if tags.get("place") in RURAL_PLACES:
            places.append({
                **base,
                "name": tags.get("name:ru") or tags.get("name"),
                "place": tags["place"],
                "place_ru": PLACE_RU[tags["place"]],
                "population": parse_population(tags.get("population")),
                "pop_date": tags.get("population:date"),
                "geometry": geom if el["type"] == "node" else only_polygons(geom),
            })
        elif tags.get("landuse") == "residential":
            poly = only_polygons(geom)
            if poly is not None:
                residential.append({**base, "res_name": tags.get("name"), "geometry": poly})
        elif tags.get("boundary") == "administrative" and tags.get("admin_level") == "8":
            poly = only_polygons(geom)
            if poly is not None:
                municipal.append({
                    **base,
                    "name": tags.get("name:ru") or tags.get("name"),
                    "mun_type": tags.get("official_status") or tags.get("municipality_type"),
                    "population": parse_population(tags.get("population")),
                    "geometry": poly,
                })

    meta = {"fd": region["fd"], "iso": region["iso"], "region": region["region"], "district": district["district"]}

    def make_gdf(rows):
        # пустой список -> пустой GeoDataFrame с колонкой geometry (иначе geopandas падает)
        if not rows:
            return gpd.GeoDataFrame({"geometry": []}, geometry="geometry", crs="EPSG:4326")
        return gpd.GeoDataFrame(rows, geometry="geometry", crs="EPSG:4326")

    places_gdf = make_gdf(places).dropna(subset=["geometry"])
    res_gdf = make_gdf(residential)
    mun_gdf = make_gdf(municipal)

    if places_gdf.empty:
        return places_gdf, mun_gdf.assign(**meta)

    is_point = places_gdf.geometry.geom_type == "Point"
    points, polys = places_gdf[is_point].copy(), places_gdf[~is_point].copy()
    polys["geom_source"] = "place_polygon"

    # (2) точка внутри полигона того же пункта с тем же именем -> дубль, переносим population
    if not polys.empty and not points.empty:
        j = gpd.sjoin(points, polys[["name", "population", "geometry"]], predicate="within", how="inner")
        same = j[j["name_left"].notna() & (j["name_left"] == j["name_right"])]
        for point_idx, row in same.iterrows():
            poly_idx = row["index_right"]
            if pd.isna(polys.at[poly_idx, "population"]) and pd.notna(row["population_left"]):
                polys.at[poly_idx, "population"] = row["population_left"]
                polys.at[poly_idx, "pop_date"] = row["pop_date"]
        points = points.drop(index=same.index.unique())

    # (3) точка внутри landuse=residential -> площадь берём у застройки
    points["geom_source"] = "point"
    points["area_geom"] = None
    if not res_gdf.empty and not points.empty:
        j = gpd.sjoin(points[["geometry"]], res_gdf[["res_name", "geometry"]], predicate="within", how="inner")
        j = j[~j.index.duplicated()]  # если вложенных полигонов несколько — берём первый
        for point_idx, row in j.iterrows():
            points.at[point_idx, "area_geom"] = res_gdf.at[row["index_right"], "geometry"]
            points.at[point_idx, "geom_source"] = "landuse"

    # площадь
    polys["area_km2"] = polys.to_crs(EQUAL_AREA_CRS).area / 1e6
    has_area = points["area_geom"].notna()
    points["area_km2"] = None
    if has_area.any():
        area_series = gpd.GeoSeries(points.loc[has_area, "area_geom"], crs="EPSG:4326").to_crs(EQUAL_AREA_CRS).area / 1e6
        points.loc[has_area, "area_km2"] = area_series
    points = points.drop(columns="area_geom")

    # (4) оценка кругом для точек без площади. В равноплощадной проекции площадь буфера
    # радиуса r равна π·r², поэтому считаем формулой, без построения буфера
    radius = points["place"].map(APPROX_RADIUS_M)
    no_area = points["geom_source"] == "point"
    points["area_approx_km2"] = None
    points.loc[no_area, "area_approx_km2"] = (3.14159265 * radius[no_area] ** 2 / 1e6).round(4)

    result = pd.concat([polys, points], ignore_index=True)
    result = gpd.GeoDataFrame(result, geometry="geometry", crs="EPSG:4326").assign(**meta)
    if not mun_gdf.empty:
        mun_gdf = mun_gdf.assign(**meta)
        mun_gdf["area_km2"] = mun_gdf.to_crs(EQUAL_AREA_CRS).area / 1e6
    return result, mun_gdf

# %% [markdown]
# ## Шаг 6. Основной цикл
#
# Ошибка в одном районе не роняет весь прогон: район попадает в `failed` и его можно
# перезапустить позже — удачные районы возьмутся из кэша.

# %%
selected = [r for r in regions if not TEST_MODE or r["iso"] in TEST_REGIONS]

all_places, all_mun, failed = [], [], []
for i, region in enumerate(selected, 1):
    print(f"\n=== [{i}/{len(selected)}] {region['fd']} / {region['region']} ({region['iso']})")
    try:
        districts = get_districts(region)
    except RuntimeError as error:  # сюда же попадает QueryTooHeavy
        print(f"  [ОШИБКА] список районов не получен: {error}")
        failed.append((region["iso"], "весь субъект", region["region_id"]))
        continue
    if TEST_MODE:
        districts = districts[:TEST_DISTRICTS_PER_REGION]
    print(f"  районов к обработке: {len(districts)}")

    for district in districts:
        try:
            elements = fetch_district(district)
            places_gdf, mun_gdf = process_district(elements, region, district)
            print(f"     {district['district']}: элементов {len(elements)}, "
                  f"пунктов {len(places_gdf)}, сельских поселений {len(mun_gdf)}")
            if not places_gdf.empty:
                all_places.append(places_gdf)
            if not mun_gdf.empty:
                all_mun.append(mun_gdf)
        except Exception as error:
            print(f"     [ОШИБКА] {district['district']}: {error}")
            failed.append((region["iso"], district["district"], district["district_id"]))

places = gpd.GeoDataFrame(pd.concat(all_places, ignore_index=True), crs="EPSG:4326")
municipal = gpd.GeoDataFrame(pd.concat(all_mun, ignore_index=True), crs="EPSG:4326") if all_mun else gpd.GeoDataFrame()

# Районы граничат, area() захватывает пограничные объекты -> один пункт может прийти дважды
places = places.drop_duplicates(subset=["osm_type", "osm_id"]).reset_index(drop=True)
places["osm_id"] = places["osm_id"].astype("int64")
places["population"] = places["population"].astype("Int64")
if not municipal.empty:
    municipal = municipal.drop_duplicates(subset=["osm_type", "osm_id"]).reset_index(drop=True)

print(f"\nИтого пунктов: {len(places)}, сельских поселений (admin_level=8): {len(municipal)}")
if failed:
    print("Не выгрузились районы (перезапустите ячейку позже):", failed)
if failed_tiles:
    print(f"Не выгрузились квадраты ({len(failed_tiles)}) — данные по этим районам неполные:")
    for tile in failed_tiles:
        print("  ", tile)

# %% [markdown]
# ## Шаг 7. Проверка качества данных

# %%
print(places.groupby(["region", "place"]).size().unstack(fill_value=0))
print()
print("Откуда площадь:")
print(places["geom_source"].value_counts())
print()
print(f"Без названия: {places['name'].isna().sum()}")
print(f"С населением: {places['population'].notna().sum()} из {len(places)}")

doubles = places[places["name"].notna() & places.duplicated(subset=["district", "name"], keep=False)]
print(f"Одноимённые пункты в одном районе (проверить руками): {len(doubles)}")

# %% [markdown]
# ## Шаг 8. Экспорт
#
# * **CSV** — один общий файл: название, тип, площадь, население (+ служебные поля).
# * **Shapefile** — по субъектам. Shapefile хранит один тип геометрии на файл, поэтому на каждый
#   субъект три слоя: `*_places_poly`, `*_places_pt`, `*_rural_mun`. Имена полей ≤ 10 символов.
# * **KML** — по субъектам, один файл со всеми слоями (папками), пишем сами без внешних драйверов.

# %%
csv_cols = ["fd", "region", "district", "name", "place", "place_ru", "area_km2", "area_approx_km2", "population",
            "pop_date", "geom_source", "osm_type", "osm_id"]
csv_df = places.copy()
csv_df["lat"] = csv_df.geometry.representative_point().y.round(6)
csv_df["lon"] = csv_df.geometry.representative_point().x.round(6)
csv_df["area_km2"] = pd.to_numeric(csv_df["area_km2"]).round(4)
csv_df["area_approx_km2"] = pd.to_numeric(csv_df["area_approx_km2"])
csv_df["population"] = csv_df["population"].astype("Int64")
csv_df["osm_url"] = "https://www.openstreetmap.org/" + csv_df["osm_type"] + "/" + csv_df["osm_id"].astype(str)
csv_df = csv_df[csv_cols + ["lat", "lon", "osm_url"]].sort_values(["fd", "region", "district", "name"])
csv_path = OUTPUT_DIR / "rural_settlements_dfo_pfo.csv"
csv_df.to_csv(csv_path, index=False, encoding="utf-8-sig")
print("CSV:", csv_path, len(csv_df))

# %%
SHP_RENAME = {"place_ru": "place_ru", "population": "populat", "pop_date": "pop_date",
              "geom_source": "geom_src", "osm_type": "osm_type", "osm_id": "osm_id",
              "area_km2": "area_km2", "area_approx_km2": "area_apx", "district": "district", "mun_type": "mun_type"}


def to_shp(gdf: gpd.GeoDataFrame, path: Path, cols: list[str]):
    if gdf.empty:
        return
    out = gdf[cols + ["geometry"]].rename(columns=SHP_RENAME).copy()
    if "area_km2" in out:
        out["area_km2"] = pd.to_numeric(out["area_km2"])
    if "area_apx" in out:
        out["area_apx"] = pd.to_numeric(out["area_apx"])
    out.to_file(path, driver="ESRI Shapefile", encoding="utf-8")


def esc(text) -> str:
    return "" if text is None or (isinstance(text, float) and pd.isna(text)) else (
        str(text).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


def kml_geometry(geom) -> str:
    def coords(seq):
        return " ".join(f"{x:.6f},{y:.6f}" for x, y in seq)

    def polygon(p):
        inner = "".join(f"<innerBoundaryIs><LinearRing><coordinates>{coords(r.coords)}</coordinates></LinearRing></innerBoundaryIs>"
                        for r in p.interiors)
        return (f"<Polygon><outerBoundaryIs><LinearRing><coordinates>{coords(p.exterior.coords)}"
                f"</coordinates></LinearRing></outerBoundaryIs>{inner}</Polygon>")

    if geom.geom_type == "Point":
        return f"<Point><coordinates>{geom.x:.6f},{geom.y:.6f}</coordinates></Point>"
    if geom.geom_type == "Polygon":
        return polygon(geom)
    return "<MultiGeometry>" + "".join(polygon(p) for p in geom.geoms) + "</MultiGeometry>"


def kml_folder(title: str, gdf: gpd.GeoDataFrame, fields: list[str], style: str) -> str:
    marks = []
    for _, row in gdf.iterrows():
        desc = "<br/>".join(f"{f}: {esc(row[f])}" for f in fields if f in row and pd.notna(row[f]))
        marks.append(f"<Placemark><name>{esc(row['name']) or '(без названия)'}</name>"
                     f"<styleUrl>#{style}</styleUrl><description><![CDATA[{desc}]]></description>"
                     f"{kml_geometry(row.geometry)}</Placemark>")
    return f"<Folder><name>{esc(title)}</name>{''.join(marks)}</Folder>"


KML_STYLES = """
<Style id="place"><LineStyle><color>ff0055ff</color><width>2</width></LineStyle>
  <PolyStyle><color>550055ff</color></PolyStyle><IconStyle><scale>0.6</scale></IconStyle></Style>
<Style id="mun"><LineStyle><color>ffff8800</color><width>1.5</width></LineStyle>
  <PolyStyle><fill>0</fill></PolyStyle></Style>
"""


def write_kml(path: Path, title: str, folders: list[str]):
    path.write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n<kml xmlns="http://www.opengis.net/kml/2.2"><Document>'
        f"<name>{esc(title)}</name>{KML_STYLES}{''.join(folders)}</Document></kml>",
        encoding="utf-8",
    )


place_fields = ["name", "place", "place_ru", "district", "area_km2", "area_approx_km2", "population", "pop_date", "geom_source", "osm_type", "osm_id"]
mun_fields = ["name", "mun_type", "district", "area_km2", "population", "osm_type", "osm_id"]

for iso, reg_places in places.groupby("iso"):
    region_name = reg_places["region"].iloc[0]
    folder = OUTPUT_DIR / iso
    folder.mkdir(exist_ok=True)
    reg_mun = municipal[municipal["iso"] == iso] if not municipal.empty else gpd.GeoDataFrame()

    is_pt = reg_places.geometry.geom_type == "Point"
    to_shp(reg_places[~is_pt], folder / f"{iso}_places_poly.shp", place_fields)
    to_shp(reg_places[is_pt], folder / f"{iso}_places_pt.shp", place_fields)
    to_shp(reg_mun, folder / f"{iso}_rural_mun.shp", mun_fields)

    folders = [
        kml_folder("Населённые пункты (полигоны)", reg_places[~is_pt], place_fields, "place"),
        kml_folder("Населённые пункты (точки)", reg_places[is_pt], place_fields, "place"),
    ]
    if not reg_mun.empty:
        folders.append(kml_folder("Сельские поселения (admin_level=8)", reg_mun, mun_fields, "mun"))
    write_kml(folder / f"{iso}.kml", region_name, folders)
    print(f"{iso} {region_name}: пунктов {len(reg_places)}, поселений {len(reg_mun)} -> {folder}")

# %% [markdown]
# ## Что дальше
#
# * Выключить `TEST_MODE` и прогнать все субъекты — с кэшем прогон можно прерывать и продолжать.
# * Огромные районы ДФО (Якутия, Чукотка, Камчатка) автоматически уходят в режим квадратов (шаг 3б).
#   Если и он упирается в `MAX_TILE_QUERIES`, для такого субъекта проще скачать дамп Geofabrik.
# * В ряде регионов ПФО/ДФО после реформы 2019–2025 сельские поселения упразднены (муниципальные округа),
#   поэтому слой admin_level=8 там будет пустым — это особенность данных, а не ошибка.
