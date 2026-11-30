#!/usr/bin/env python3
"""Apartment finder: one daily email of new Chicago listings near the Brown Line or Metra.

Sources
  1. Domu neighbourhood pages, read with a headless browser.
  2. Saved-search alert emails (Zillow, Redfin, Apartments.com, Domu, Craigslist,
     Zumper) read from Gmail.

On GitHub Actions it also rewrites the project's README.md as a results dashboard.

Every listing is filtered by rent and bedrooms, placed on the map, measured against
the nearest Brown Line / north side Metra station, deduplicated across sources and
against earlier runs, then sent as one digest.

Commands
  python3 apartment_finder.py --setup             save Gmail address + app password
  python3 apartment_finder.py --dry-run           build the digest, save it as a file, send nothing
  python3 apartment_finder.py                     normal run (emails you if there is news)
  python3 apartment_finder.py --install-schedule  run every day at 8:00 am (macOS)
  add --debug to any run to save the raw pages and emails it read
"""
from __future__ import annotations

import argparse
import base64
import email
import email.policy
import getpass
import html
import imaplib
import json
import math
import os
import plistlib
import re
import smtplib
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import date, datetime, timedelta
from email.message import EmailMessage
from pathlib import Path
from urllib.parse import urljoin

import requests
from bs4 import BeautifulSoup

# ----------------------------------------------------------------------------
# Settings: edit these
# ----------------------------------------------------------------------------
MAX_RENT = 1500            # dollars per month, inclusive
BEDROOMS = 1               # 0 = studio
MAX_WALK_MINUTES = 10      # walking time to the nearest station
NEAR_MISS_MINUTES = 2      # also show listings up to this much over, marked "just over"
                           # (map positions and walk times are estimates, so the edge is fuzzy)
MIN_LATITUDE = 41.9104     # North Ave (1600 N): nothing south of this counts as north side
WALK_MINUTES_PER_MILE = 20  # 3 mph
LOOKBACK_DAYS = 3          # how far back to read alert emails
SEND_EMAIL = False          # heads-up email...
SEND_WHEN_NOTHING_NEW = False   # ...only on days with a new listing (the page shows the rest)
EMAIL_ON_PROBLEMS = False  # also email when a source has a problem (the page shows a red dot)
WORK_NAME = "Accenture Tower"
WORK_LAT, WORK_LON = 41.8822, -87.6403   # 500 W Madison St, above Ogilvie
RUN_HOUR, RUN_MINUTE = 8, 0  # used by --install-schedule

# Domu shows about 21 results per page, so the tool reads each north side
# neighbourhood's own 1-bedroom page (newest first) instead of one citywide page.
DOMU_NEIGHBORHOODS = [
    # Brown Line
    "old-town", "lincoln-park", "depaul", "lakeview", "roscoe-village", "north-center",
    "st-bens", "ravenswood", "lincoln-square", "ravenswood-manor", "albany-park",
    # Metra (UP-North, UP-Northwest, Milwaukee District North)
    "irving-park", "old-irving-park", "mayfair", "jefferson-park", "norwood-park",
    "edison-park", "forest-glen", "edgebrook", "rogers-park", "west-ridge", "portage-park",
]
DOMU_URLS = [f"https://www.domu.com/chicago/neighborhoods/{n}/1-bedroom-apartments-in-{n}"
             for n in DOMU_NEIGHBORHOODS]

# Alert emails are recognised by the sender's domain.
ALERT_SENDERS = {
    "zillow.com": "Zillow",
    "redfin.com": "Redfin",
    "apartments.com": "Apartments.com",
    "domu.com": "Domu",
    "craigslist.org": "Craigslist",
    "zumper.com": "Zumper",
}

# name, line, latitude, longitude
# Brown Line: City of Chicago data portal, "CTA - System Information - List of 'L' Stops".
# Metra: coordinates published on each station's Wikipedia page.
STATIONS = [
    ("Sedgwick", "Brown Line", 41.910409, -87.639302),
    ("Armitage", "Brown Line", 41.918217, -87.652644),
    ("Fullerton", "Brown Line", 41.925051, -87.652866),
    ("Diversey", "Brown Line", 41.932732, -87.653131),
    ("Wellington", "Brown Line", 41.936033, -87.653266),
    ("Belmont", "Brown Line", 41.939751, -87.653380),
    ("Southport", "Brown Line", 41.943744, -87.663619),
    ("Paulina", "Brown Line", 41.943623, -87.670907),
    ("Addison", "Brown Line", 41.947028, -87.674642),
    ("Irving Park", "Brown Line", 41.954521, -87.674868),
    ("Montrose", "Brown Line", 41.961756, -87.675047),
    ("Damen", "Brown Line", 41.966286, -87.678639),
    ("Western", "Brown Line", 41.966163, -87.688502),
    ("Rockwell", "Brown Line", 41.966115, -87.694100),
    ("Francisco", "Brown Line", 41.966046, -87.701644),
    ("Kedzie", "Brown Line", 41.965996, -87.708821),
    ("Kimball", "Brown Line", 41.967901, -87.713065),
    ("Clybourn", "Metra UP-N / UP-NW", 41.91716, -87.66824),
    ("Ravenswood", "Metra UP-N", 41.9684, -87.6743),
    ("Peterson/Ridge", "Metra UP-N", 41.991484, -87.67489),
    ("Rogers Park", "Metra UP-N", 42.0093, -87.6755),
    ("Irving Park", "Metra UP-NW", 41.9525, -87.7301),
    ("Jefferson Park", "Metra UP-NW", 41.970766, -87.761232),
    ("Gladstone Park", "Metra UP-NW", 41.9798, -87.7779),
    ("Norwood Park", "Metra UP-NW", 41.9918, -87.7989),
    ("Edison Park", "Metra UP-NW", 42.0025, -87.8180),
    ("Healy", "Metra MD-N", 41.9248, -87.7280),
    ("Grayland", "Metra MD-N", 41.9488, -87.7405),
    ("Mayfair", "Metra MD-N", 41.9602, -87.7463),
    ("Forest Glen", "Metra MD-N", 41.9781, -87.7556),
    ("Edgebrook", "Metra MD-N", 41.9979, -87.7657),
]

# Commute to work: approximate train ride from each station to the downtown stop, plus the
# walk from that stop to the office. These are estimates from typical schedules, not live data.
# Brown Line -> Washington/Wells (about 8 min walk to 500 W Madison, plus ~4 min average wait).
# UP-N and UP-NW -> Ogilvie, directly under Accenture Tower (about 2 min).
# MD-N -> Union Station (about 7 min walk).
RIDE_MINUTES = {
    "Brown Line": {"Sedgwick": 8, "Armitage": 10, "Fullerton": 12, "Diversey": 14, "Wellington": 15,
                   "Belmont": 17, "Southport": 19, "Paulina": 21, "Addison": 22, "Irving Park": 24,
                   "Montrose": 26, "Damen": 27, "Western": 29, "Rockwell": 30, "Francisco": 32,
                   "Kedzie": 33, "Kimball": 35},
    "Metra UP-N / UP-NW": {"Clybourn": 8},
    "Metra UP-N": {"Ravenswood": 13, "Peterson/Ridge": 17, "Rogers Park": 20},
    "Metra UP-NW": {"Irving Park": 13, "Jefferson Park": 16, "Gladstone Park": 19, "Norwood Park": 21,
                    "Edison Park": 24},
    "Metra MD-N": {"Healy": 11, "Grayland": 14, "Mayfair": 16, "Forest Glen": 19, "Edgebrook": 21},
}
LINE_LEG = {   # line: (average wait, walk from the downtown stop, how often trains run)
    "Brown Line": (4, 8, "Brown Line trains every 5–8 min at rush hour"),
    "Metra UP-N / UP-NW": (0, 2, "Metra: about every 20–30 min at rush hour, hourly off-peak; check the schedule"),
    "Metra UP-N": (0, 2, "Metra: about every 20–30 min at rush hour, hourly off-peak; check the schedule"),
    "Metra UP-NW": (0, 2, "Metra: about every 20–30 min at rush hour, hourly off-peak; check the schedule"),
    "Metra MD-N": (0, 7, "Metra: about every 30 min at rush hour, hourly off-peak; check the schedule"),
}


def commute(lat, lon):
    """Best estimated door-to-desk time over every station within a 20-minute walk."""
    if lat is None or lon is None:
        return None
    miles_per_lon = 69.17 * math.cos(math.radians(lat))
    best = None
    for name, line, s_lat, s_lon in STATIONS:
        walk = (abs(lat - s_lat) * 69.05 + abs(lon - s_lon) * miles_per_lon) * WALK_MINUTES_PER_MILE
        ride = RIDE_MINUTES.get(line, {}).get(name)
        if ride is None or walk > 20:
            continue
        wait, egress, freq = LINE_LEG[line]
        total = walk + wait + ride + egress
        if best is None or total < best["minutes"]:
            best = {"minutes": round(total), "station": name, "line": line, "freq": freq}
    return best


def commute_text(c):
    return f"~{c['minutes']} min to {WORK_NAME} via {c['station']} ({c['line']})"


EXPLAIN = False             # set by --explain
# APARTMENT_FINDER_HOME lets a cloud run keep its data inside the project folder
HOME = Path(os.environ.get("APARTMENT_FINDER_HOME") or Path.home() / ".apartment_finder")
STATE_FILE = HOME / "state.json"
CRED_FILE = HOME / "credentials.json"
DEBUG_DIR = HOME / "debug"
USER_AGENT = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 "
              "(KHTML, like Gecko) Version/17.0 Safari/605.1.15")

# ----------------------------------------------------------------------------
# Pulling listings out of a page or an email
# ----------------------------------------------------------------------------
# "$610K" or "$1.2M" is a sale price, not rent, so a K/M right after the number rules it out
PRICE_RE = re.compile(r"\$\s?(\d{1,2},\d{3}|\d{3,5})(?![\d,]|\.(?!00\b)\d|\s?[kKmM]\b)")
ADDR_RE = re.compile(
    r"(?<![\d,$.#])\b(\d{2,5})\s+(?:(N|S|E|W|North|South|East|West)\.?\s+)?"
    r"((?:[A-Za-z][\w.'’-]*\s+){0,3}?)"
    r"(Avenue|Ave|Street|St|Boulevard|Blvd|Road|Rd|Drive|Dr|Place|Pl|Court|Ct|"
    r"Parkway|Pkwy|Terrace|Ter|Lane|Ln|Way|Broadway)\b",
    re.I,
)
ZIP_RE = re.compile(r"\b(60[0-9]{3})\b")
BED_RANGE_RE = re.compile(r"(studio|\d)\s*(?:-|–|to)\s*(\d)\s*(?:bedrooms?|beds?|bds?|brs?)\b", re.I)
BED_RE = re.compile(r"(\d)\s*(?:bedrooms?|beds?|bds?|brs?)\b", re.I)


@dataclass
class Listing:
    source: str
    url: str
    address: str            # "4532 N Damen Ave"
    key: str                # normalised address used for matching duplicates
    price: int
    beds: tuple | None      # (low, high) or None when not stated
    zip: str = ""
    lat: float | None = None
    lon: float | None = None
    station: str = ""
    walk_min: float | None = None
    links: dict = field(default_factory=dict)   # source -> url
    notes: list = field(default_factory=list)
    photo: str = ""         # listing photo URL, from the alert email or Domu page
    features: list = field(default_factory=list)   # "650 sq ft", "Pets OK", ...
    was: int | None = None  # earlier rent for the same address, when it changed


FOREIGN_ZIP_RE = re.compile(r"\b(?!60)\d{5}\b")


def local_matches(text):
    """Street addresses in text, minus ones followed by a non-Chicago ZIP code, such as
    'Zillow, 1301 Second Avenue, Seattle, WA 98101' in an email footer."""
    return [m for m in ADDR_RE.finditer(text)
            if not FOREIGN_ZIP_RE.search(text[m.end():m.end() + 60])]


def parse_address(text):
    """Return (display address, match key) for the first local street address in text."""
    found = local_matches(text)
    if not found:
        return None
    m = found[0]
    num, direction, name, suffix = m.group(1), (m.group(2) or ""), m.group(3).strip(), m.group(4)
    direction = direction[:1].upper()
    display = " ".join(p for p in (num, direction, name.title(), suffix.title()) if p)
    first_word = (name.split() or [suffix])[0]
    key = re.sub(r"[^a-z0-9 ]", "", f"{num} {direction} {first_word}".lower())
    return display, " ".join(key.split())


def parse_beds(text):
    m = BED_RANGE_RE.search(text)
    if m:
        low = 0 if m.group(1).lower() == "studio" else int(m.group(1))
        return (low, int(m.group(2)))
    m = BED_RE.search(text)
    if m:
        return (int(m.group(1)), int(m.group(1)))
    if re.search(r"\bstudio\b", text, re.I):
        return (0, 0)
    return None


PAIR_RE = re.compile(r"\$\s?(\d{1,2},\d{3}|\d{3,5})\+?\s*(?:/\s*mo\w*)?\s*"
                     r"(studio|\d\s*(?:bedrooms?|beds?|bds?|brs?))\b", re.I)


def price_for_bedrooms(text):
    """Pick the right rent when one listing shows several unit sizes,
    e.g. "$1,740+ Studio  $2,019+ 1 Bed  $3,267+ 2 Beds".
    Returns (price, beds), or None when the wanted size is not offered."""
    pairs = []
    for m in PAIR_RE.finditer(text):
        size = 0 if m.group(2).lower().startswith("studio") else int(m.group(2)[0])
        pairs.append((int(m.group(1).replace(",", "")), size))
    if len(pairs) < 2:
        return None if not PRICE_RE.search(text) else (
            int(PRICE_RE.search(text).group(1).replace(",", "")), parse_beds(text))
    wanted = [price for price, size in pairs if size == BEDROOMS]
    return (min(wanted), (BEDROOMS, BEDROOMS)) if wanted else None


SKIP_IMAGE_RE = re.compile(r"logo|icon|pixel|spacer|track|beacon|badge|avatar|open\.|/o/|staticmap|"
                           r"maps\.googleapis|social|facebook|twitter|instagram|app-?store|google-?play", re.I)


def good_image(src, base_url="", keep_query=False):
    """A usable listing photo URL, or ''. Logos, icons and tracking pixels are skipped, and
    the query string (where email tokens can live) is dropped unless the site needs it."""
    from urllib.parse import urlsplit, urlunsplit
    if not src or src.startswith("data:"):
        return ""
    src = urljoin(base_url, src.strip().split()[0])
    parts = urlsplit(src)
    if parts.scheme not in ("http", "https") or SKIP_IMAGE_RE.search(src):
        return ""
    if TRACKING_HOST_RE.search(parts.netloc):
        return ""
    return src if keep_query else urlunsplit((parts.scheme, parts.netloc, parts.path, "", ""))


BG_URL_RE = re.compile(r"background(?:-image)?\s*:[^;]*url\(\s*['\"]?([^'\")]+)", re.I)


def _img_src(img):
    """Photo URL of an <img>, or of a cell whose photo is its background (Zillow emails
    put listing photos in table-cell backgrounds, not <img> tags)."""
    if img.name == "img":
        for attr in ("src", "data-src", "data-lazy-src", "srcset", "data-srcset"):
            if img.get(attr):
                return img[attr]
        return ""
    if img.get("background"):
        return img["background"]
    m = BG_URL_RE.search(img.get("style", "") or "")
    return m.group(1) if m else ""


def _image_tags(tag):
    """<img> tags and elements with a background image, in page order."""
    return [t for t in tag.find_all(True)
            if t.name == "img" or t.get("background") or "url(" in (t.get("style") or "")]


def _small(img):
    for attr in ("width", "height"):
        try:
            if int(str(img.get(attr, "999")).rstrip("px")) <= 80:
                return True
        except ValueError:
            pass
    return False


def photo_from(*tags, base_url="", keep_query=False):
    for tag in tags:
        if tag is None:
            continue
        for img in _image_tags(tag):
            if _small(img):
                continue
            src = good_image(_img_src(img), base_url, keep_query)
            if src:
                return src
    return ""


def listing_photo(card, base_url=""):
    """Photo for a listing card. Some emails (Zillow) keep the photo in a neighbouring cell,
    so look outward from the card for as long as the block still holds just this listing."""
    pic = photo_from(card, card.find_parent("a"), base_url=base_url)
    block, keys = card, {parse_address(m.group(0))[1] for m in local_matches(card.get_text(" ", strip=True))}
    for _ in range(8):
        if pic:
            return pic
        block = block.parent
        if block is None or block.name in ("body", "html", "[document]"):
            return ""
        found = {parse_address(m.group(0))[1] for m in local_matches(block.get_text(" ", strip=True))}
        if found - keys:                    # reached a block holding another listing
            return ""
        pic = photo_from(block, base_url=base_url)
    return pic


FEATURE_PATTERNS = [
    (re.compile(r"\b(\d{3,4})\s*(?:sq\.?\s*ft|sqft|square feet|ft²)", re.I), None),
    (re.compile(r"\bno pets\b|\bpets? not allowed\b", re.I), "No pets"),
    (re.compile(r"\bpets? (?:ok|allowed|friendly|welcome)\b|\bpet[- ]friendly\b|\bcats? (?:and dogs )?ok\b|"
                r"\bdogs? ok\b|\|\s*pets\b|\bpets\s*$", re.I), "Pets OK"),
    (re.compile(r"in[- ]unit (?:laundry|washer)|washer\s*/?\s*dryer in unit|w/d in unit|"
                r"laundry in unit", re.I), "In-unit laundry"),
    (re.compile(r"laundry (?:in|on site|on-site)|on[- ]site laundry|shared laundry|laundry in bldg|"
                r"laundry in building", re.I), "Laundry in building"),
    (re.compile(r"heat (?:is )?included|heating included", re.I), "Heat included"),
    (re.compile(r"utilities included", re.I), "Utilities included"),
    (re.compile(r"\bparking\b(?! not)", re.I), "Parking"),
    (re.compile(r"air conditioning|central air|\bA/C\b", re.I), "A/C"),
]


def unit_details(text):
    """Short labels for features stated in a listing: size, pets, laundry, heat..."""
    out = []
    for pattern, label in FEATURE_PATTERNS:
        m = pattern.search(text or "")
        if not m:
            continue
        if label is None:
            out.append(f"{int(m.group(1)):,} sq ft")
        elif label == "Pets OK" and "No pets" in out:
            continue
        elif label == "Laundry in building" and "In-unit laundry" in out:
            continue
        else:
            out.append(label)
    return out


def make_listing(source, text, link_titles, link, base_url, photo=""):
    parsed = parse_address(text)
    picked = price_for_bedrooms(text)
    if not parsed or not picked:
        return None
    price, beds = picked
    if not 300 <= price <= 20000:
        return None
    if beds is None:
        beds = parse_beds(text + " " + link_titles)
    url = urljoin(base_url, link) if link else base_url
    zip_match = ZIP_RE.search(text)
    return Listing(source=source, url=url, address=parsed[0], key=parsed[1], price=price,
                   beds=beds, zip=zip_match.group(1) if zip_match else "", links={source: url},
                   photo=photo, features=unit_details(text + " " + link_titles))


def usable_link(href):
    return href and not href.startswith(("#", "mailto:", "tel:"))


def split_by_address(block):
    """For a block holding several listings, cut it into one chunk per street address.

    Emails differ in whether a listing's price comes after its address or before it, so
    both cuts are tried and the one where more chunks contain a price wins (ties go to
    price-after-address). Returns (text, lead text, link, ids of the text pieces)."""
    events = []
    for el in block.descendants:
        if getattr(el, "name", None) == "a" and usable_link(el.get("href")):
            events.append(("a", el["href"], None))
        elif (getattr(el, "name", None) and (el.name == "img" or el.get("background")
              or "url(" in (el.get("style") or "")) and not _small(el) and good_image(_img_src(el))):
            events.append(("i", good_image(_img_src(el)), None))
        elif isinstance(el, str) and el.strip() and getattr(el.parent, "name", "") not in ("script", "style"):
            events.append(("s", el.strip(), id(el)))
    starts = [i for i, (kind, val, _) in enumerate(events) if kind == "s" and local_matches(val)]

    def chunk(lo, hi, addr):
        piece = events[lo:hi]
        text = " ".join(val for kind, val, _ in piece if kind == "s")
        links_before = [val for kind, val, _ in events[lo:addr] if kind == "a"]
        links_after = [val for kind, val, _ in events[addr:hi] if kind == "a"]
        link = (links_before[-1:] or links_after[:1] or [""])[0]
        return text, link, {ref for kind, _, ref in piece if kind == "s"}

    def photo(lo, start, hi):
        after = [v for k, v, _ in events[start:hi] if k == "i"]
        before = [v for k, v, _ in events[lo:start] if k == "i"]
        return (after[:1] or before[-1:] or [""])[0]

    forward, backward = [], []
    for n, start in enumerate(starts):
        prev = starts[n - 1] if n else -1
        nxt = starts[n + 1] if n + 1 < len(starts) else len(events)
        lead = " ".join(val for kind, val, _ in events[prev + 1:start] if kind == "s")
        text, link, ids = chunk(start, nxt, start)          # price after the address
        before_links = [v for k, v, _ in events[prev + 1:start] if k == "a"]
        if before_links:
            link = before_links[-1]
        forward.append((text, lead, link, ids, photo(prev + 1, start, nxt)))
        text, link, ids = chunk(prev + 1, start + 1, start + 1)   # price before the address
        later = [v for k, v, _ in events[start + 1:nxt] if k == "a"]
        before = [v for k, v, _ in events[prev + 1:start + 1] if k == "a"]
        backward.append((text, "", (before[-1:] or later[:1] or [""])[0], ids, photo(prev + 1, start + 1, start + 1)))

    def score(chunks):
        return sum(1 for text, *_ in chunks if PRICE_RE.search(text))
    return backward if score(backward) > score(forward) else forward


def find_card(node):
    """The smallest block around a price that also holds a street address and a link."""
    card = node.parent
    for _ in range(10):
        if card is None or card.name in ("body", "html", "[document]"):
            return None
        if local_matches(card.get_text(" ", strip=True)) and (
                card.find("a", href=True) or card.find_parent("a", href=True)):
            return card
        card = card.parent
    return None


def extract_listings(markup, source, base_url=""):
    """Find listings in HTML without relying on class names, so it survives redesigns.

    Pass 1: a listing is the smallest block holding a price, one street address and a link.
    Pass 2: prices left over sit in a block holding several listings (some alert emails
    put them all in one table); that block is cut into one piece per address, and only the
    piece containing the price is used, so a stray promo price is never paired up wrongly.
    """
    soup = BeautifulSoup(markup, "html.parser")
    for tag in soup(["script", "style", "head"]):
        tag.decompose()
    found, covered, leftovers, used = [], set(), [], set()
    price_nodes = soup.find_all(string=PRICE_RE)
    for node in price_nodes:
        card = find_card(node)
        if card is None:
            continue
        text = card.get_text(" ", strip=True)
        keys = {parse_address(m.group(0))[1] for m in local_matches(text)}
        if len(keys) != 1:
            leftovers.append((node, card))
            continue
        covered.update(id(s) for s in card.find_all(string=PRICE_RE))
        if id(card) in used:
            continue
        used.add(id(card))
        titles = " ".join(a.get("title", "") for a in card.find_all("a"))
        link = next((a["href"] for a in card.find_all("a", href=True) if usable_link(a["href"])), "")
        if not link and card.find_parent("a", href=True):      # the whole card is one link
            link = card.find_parent("a", href=True)["href"]
        item = make_listing(source, text, titles, link, base_url,
                            listing_photo(card, base_url))
        if item:
            found.append(item)
    split_cache, done = {}, set()
    for node, card in leftovers:
        if id(node) in covered:
            continue
        chunks = split_cache.setdefault(id(card), split_by_address(card))
        for n, (text, lead, link, ids, pic) in enumerate(chunks):
            # skip pieces that overlap a listing already read in pass 1
            if id(node) in ids and (id(card), n) not in done and not ids & covered:
                done.add((id(card), n))
                item = make_listing(source, text, lead, link, base_url, pic)
                if item:
                    found.append(item)
    unique = {}
    for item in found:                     # the same listing can be reached twice
        unique.setdefault((item.key, item.price), item)
    return list(unique.values())


# ----------------------------------------------------------------------------
# Sources
# ----------------------------------------------------------------------------
def save_debug(name, content):
    DEBUG_DIR.mkdir(parents=True, exist_ok=True)
    (DEBUG_DIR / name).write_text(content, encoding="utf-8", errors="replace")


NAME_ADDR_RE = re.compile(r"^(\d{2,5})\s+(N|S|E|W|North|South|East|West)\.?\s+([A-Za-z]+)", re.I)


def parse_domu(markup, base_url):
    """Read Domu's result cards. Each card carries its own map coordinates, so these
    listings never need the geocoder. Domu often shows a building name, not a street address."""
    soup = BeautifulSoup(markup, "html.parser")
    found = []
    for card in soup.select(".domu-search-listing"):
        price = PRICE_RE.search(card.get("data-price", ""))
        addr_tag = card.select_one(".listing-address")
        title_tag = card.select_one(".listing-title")
        link = card.select_one(".listing-price a[href], a.listing-title[href]")
        if not (price and addr_tag and link):
            continue
        address = " ".join(addr_tag.get_text(" ", strip=True).split())
        name = address.split(",")[0]
        parsed = parse_address(address)
        named = NAME_ADDR_RE.match(name)
        if parsed:
            key = parsed[1]
        elif named:      # "5500 South Cornell": a street address without "Ave"/"St"
            key = f"{named.group(1)} {named.group(2)[0]} {named.group(3)}".lower()
        else:
            key = "domu " + card.get("data-nid", name.lower())
        url = urljoin(base_url, link["href"])
        item = Listing(source="Domu", url=url, address=address.replace(", Chicago, IL", ","),
                       key=key, price=int(price.group(1).replace(",", "")),
                       beds=parse_beds(title_tag.get_text(" ", strip=True) if title_tag else ""),
                       links={"Domu": url},
                       photo=photo_from(card, base_url=base_url, keep_query=True),
                       features=unit_details(card.get_text(" ", strip=True)))
        try:
            lat, lon = card.get("data-position", "").split(",")
            item.lat, item.lon = float(lat), float(lon)
        except ValueError:
            pass
        if "+" in card.get("data-price", ""):
            item.notes.append("rent starts at this price: confirm the unit")
        found.append(item)
    return found


# Advertising and tracking scripts Domu loads; none are needed to show listings.
BLOCKED_HOSTS = ("googletagmanager.com", "google-analytics.com", "analytics.google.com",
                 "doubleclick.net", "googlesyndication.com", "googleadservices.com",
                 "facebook.net", "facebook.com", "reddit.com", "redditstatic.com",
                 "hotjar.com", "clarity.ms", "tiktok.com", "bing.com", "pinterest.com")


def _filter_request(route):
    req = route.request
    host = req.url.split("/")[2] if "://" in req.url else ""
    if req.resource_type in ("image", "media", "font") or any(host.endswith(h) for h in BLOCKED_HOSTS):
        return route.abort()
    return route.continue_()


def render_pages(urls):
    """Load pages one at a time in a headless browser, because Domu fills in its results
    with JavaScript. Yields (url, html or the Exception that stopped it).

    Memory is kept low for small machines: a brand-new browser for every page (so nothing
    builds up), no pictures, fonts, ads or trackers, one page process, and a small window.
    """
    from playwright.sync_api import sync_playwright
    args = ["--disable-dev-shm-usage", "--disable-gpu", "--disable-extensions",
            "--renderer-process-limit=1", "--disable-features=site-per-process,IsolateOrigins"]
    with sync_playwright() as p:
        for url in urls:
            browser = p.chromium.launch(args=args)
            try:
                context = browser.new_context(user_agent=USER_AGENT,
                                              viewport={"width": 1024, "height": 700})
                context.route("**/*", _filter_request)
                page = context.new_page()
                page.goto(url, wait_until="domcontentloaded", timeout=60000)
                try:
                    page.wait_for_selector(".domu-search-listing", timeout=15000)
                    try:                      # ask for newest first, then let the list reload
                        if page.input_value("#edit-sort-clone", timeout=2000) != "acttime":
                            page.select_option("#edit-sort-clone", "acttime", timeout=3000)
                            page.wait_for_timeout(4000)
                            page.wait_for_selector(".domu-search-listing", timeout=15000)
                    except Exception:
                        pass
                except Exception:
                    pass                      # no results on this page
                result = page.content()
            except Exception as exc:
                result = exc
            finally:
                browser.close()
            yield url, result


def wait_for_network(max_wait=300):
    """Right after the computer starts, the network can take a minute to come up.
    Wait for it (up to 5 minutes) instead of failing every page."""
    deadline = datetime.now() + timedelta(seconds=max_wait)
    while True:
        try:
            requests.head("https://www.domu.com", headers={"User-Agent": USER_AGENT}, timeout=10)
            return True
        except requests.RequestException:
            if datetime.now() > deadline:
                return False
            print("  waiting for the network...", flush=True)
            import time
            time.sleep(10)


def fetch_domu(debug=False):
    listings, loaded, failed = {}, 0, []

    def read(urls, attempt):
        nonlocal loaded
        missed = []
        for i, (url, page) in enumerate(render_pages(urls)):
            print(f"  Domu page {i + 1} of {len(urls)}" + (" (retry)" if attempt else ""), flush=True)
            if isinstance(page, Exception):
                missed.append(url)
                continue
            loaded += 1
            if debug:
                save_debug(f"domu_{attempt}_{i}.html", page)
            for item in parse_domu(page, url):
                listings.setdefault(item.key, item)
        return missed

    try:
        missed = read(DOMU_URLS, 0)
        if missed:                       # one more try for pages that failed to load
            missed = read(missed, 1)
        failed = [u.rsplit("-in-", 1)[-1] for u in missed]
    except ImportError:
        return [], [(False, "Domu: skipped, Playwright is not installed")]
    except Exception as exc:
        failed.append(f"the remaining pages ({type(exc).__name__}: {exc})")
    status = [(bool(listings), f"Domu: {len(listings)} listings read from {loaded} neighbourhood pages")]
    if failed:
        status.append((False, "Domu: could not load " + ", ".join(failed)))
    return list(listings.values()), status


def html_part(msg):
    body = msg.get_body(preferencelist=("html", "plain"))
    if body is None:
        return ""
    content = body.get_content()
    if body.get_content_type() == "text/plain":
        content = "<pre>" + html.escape(content) + "</pre>"
    return content


def fetch_alert_emails(creds, debug=False):
    listings, status = [], []
    since = (date.today() - timedelta(days=LOOKBACK_DAYS)).strftime("%d-%b-%Y")
    try:
        box = imaplib.IMAP4_SSL("imap.gmail.com")
        box.login(creds["address"], creds["app_password"])
        box.select('"[Gmail]/All Mail"', readonly=True)   # read-only: nothing gets marked as read
    except Exception as exc:
        return [], [(False, f"Gmail: could not sign in ({type(exc).__name__}: {exc})")]
    for domain, source in ALERT_SENDERS.items():
        try:
            _, data = box.search(None, "SINCE", since, "FROM", f'"{domain}"')
            ids = data[0].split()
            count, unread_with_prices = 0, 0
            for n, msg_id in enumerate(ids):
                _, parts = box.fetch(msg_id, "(BODY.PEEK[])")
                msg = email.message_from_bytes(parts[0][1], policy=email.policy.default)
                body = html_part(msg)
                if debug:
                    save_debug(f"{source.lower().replace('.', '')}_{n}.html", body)
                got = extract_listings(body, source)
                # an email with rent-like prices but no listings read means the reader
                # missed something; one with no prices is marketing and is not a problem
                text = BeautifulSoup(body, "html.parser").get_text(" ")
                if not got and any(300 <= int(m.group(1).replace(",", "")) <= 20000
                                   for m in PRICE_RE.finditer(text)):
                    unread_with_prices += 1
                if EXPLAIN:
                    print(f"  {source} email '{msg.get('Subject', '')[:70]}': {len(got)} listings found")
                    for item in got:
                        print(f"      {item.address}, ${item.price:,}, {beds_label(item.beds) or 'beds ?'}")
                count += len(got)
                listings += got
            if not ids:
                status.append((True, f"{source}: no alert emails in the last {LOOKBACK_DAYS} days"))
            elif unread_with_prices:
                status.append((False, f"{source}: {len(ids)} emails, {count} listings read; "
                                      f"{unread_with_prices} email(s) had prices the tool could not read"))
            else:
                note = "" if count else " (no listing emails yet)"
                status.append((True, f"{source}: {len(ids)} emails, {count} listings read{note}"))
        except Exception as exc:
            status.append((False, f"{source}: error reading emails ({type(exc).__name__}: {exc})"))
    box.logout()
    return listings, status


# ----------------------------------------------------------------------------
# Location
# ----------------------------------------------------------------------------
def geocode(listing, cache):
    """Street address -> coordinates using the free US Census geocoder. Results are cached."""
    if listing.key in cache:
        return cache[listing.key]
    query = f"{listing.address}, Chicago, IL {listing.zip}".strip()
    result = None
    try:
        resp = requests.get(
            "https://geocoding.geo.census.gov/geocoder/locations/onelineaddress",
            params={"address": query, "benchmark": "Public_AR_Current", "format": "json"},
            timeout=30)
        matches = resp.json()["result"]["addressMatches"]
        if matches:
            result = [matches[0]["coordinates"]["y"], matches[0]["coordinates"]["x"]]
        cache[listing.key] = result       # a lookup error is not cached, so it is retried next run
    except Exception:
        pass
    return result


def nearest_station(lat, lon):
    """Walking minutes to the closest station.

    Uses street-grid distance (north-south blocks plus east-west blocks), which matches
    how you actually walk in Chicago better than a straight line does.
    """
    miles_per_lon = 69.17 * math.cos(math.radians(lat))
    best = None
    for name, line, s_lat, s_lon in STATIONS:
        miles = abs(lat - s_lat) * 69.05 + abs(lon - s_lon) * miles_per_lon
        if best is None or miles < best[0]:
            best = (miles, f"{name} ({line})")
    return best[0] * WALK_MINUTES_PER_MILE, best[1]


# ----------------------------------------------------------------------------
# Filtering and merging
# ----------------------------------------------------------------------------
def previous_price(state, key):
    """The most recent earlier rent seen for this address, or None."""
    prior = [(day, int(k.rpartition("|")[2])) for k, day in state.get("seen", {}).items()
             if k.rpartition("|")[0] == key]
    return max(prior)[1] if prior else None


def why(item, reason):
    if EXPLAIN:
        print(f"  [{item.source}] {item.address}, ${item.price:,}, {beds_label(item.beds) or 'beds ?'}: {reason}")


def select(listings, state):
    """Apply every filter. Returns (new listings on the map, new listings not placed)."""
    if EXPLAIN:
        print("\nWHY EACH LISTING WAS KEPT OR DROPPED")
    merged = {}
    for item in listings:
        if item.price > MAX_RENT:
            why(item, f"dropped, over ${MAX_RENT:,}")
            continue
        if item.beds and not item.beds[0] <= BEDROOMS <= item.beds[1]:
            why(item, "dropped, wrong number of bedrooms")
            continue
        kept = merged.get(item.key)
        if kept is None:
            merged[item.key] = item
        else:                                     # same address from another site
            kept.links.update(item.links)
            kept.price = min(kept.price, item.price)
            kept.beds = kept.beds or item.beds
            kept.zip = kept.zip or item.zip
            kept.notes = kept.notes or item.notes
            kept.photo = kept.photo or item.photo
            kept.features = kept.features + [f for f in item.features if f not in kept.features]
            if kept.lat is None:
                kept.lat, kept.lon = item.lat, item.lon
    placed, unplaced = [], []
    for item in merged.values():
        if f"{item.key}|{item.price}" in state["seen"]:
            why(item, "dropped, already emailed to you")
            continue
        earlier = previous_price(state, item.key)
        if earlier and earlier != item.price:
            item.was = earlier
            item.notes.insert(0, f"Price {'drop' if item.price < earlier else 'increase'}: "
                                 f"was ${earlier:,}")
        if item.beds is None:
            item.notes.append("bedrooms not stated")
        elif item.beds[0] != item.beds[1]:
            item.notes.append("building with several unit sizes: confirm the 1-bedroom rent")
        if item.lat is None:
            coords = geocode(item, state["geocode"])
            if coords is None:
                why(item, "kept, but the address could not be placed on the map")
                unplaced.append(item)
                continue
            item.lat, item.lon = coords
        if item.lat < MIN_LATITUDE:
            why(item, "dropped, south of North Ave")
            continue
        item.walk_min, item.station = nearest_station(item.lat, item.lon)
        if item.walk_min <= MAX_WALK_MINUTES + NEAR_MISS_MINUTES:
            if item.walk_min > MAX_WALK_MINUTES:
                item.notes.append(f"just over your {MAX_WALK_MINUTES}-minute limit")
            why(item, f"KEPT, {item.walk_min:.0f} min walk to {item.station}")
            placed.append(item)
        else:
            why(item, f"dropped, {item.walk_min:.0f} min walk to {item.station}")
    placed.sort(key=lambda x: (x.walk_min, x.price))
    unplaced.sort(key=lambda x: x.price)
    return placed, unplaced


# ----------------------------------------------------------------------------
# Digest
# ----------------------------------------------------------------------------
def beds_label(beds):
    if beds is None:
        return ""
    names = ["Studio" if b == 0 else f"{b} bed" for b in sorted(set(beds))]
    return " to ".join(names)


def build_digest(placed, unplaced, status):
    esc = html.escape
    rows, text = [], []

    def card(item, where):
        links = " · ".join(f'<a href="{esc(u)}">{esc(s)}</a>' for s, u in item.links.items())
        note = f'<br><span style="color:#a15c00">{esc("; ".join(item.notes))}</span>' if item.notes else ""
        com = commute(item.lat, item.lon)
        if com:
            note += f'<br><span style="color:#555;font-size:13px">{esc(commute_text(com))}</span>'
        if item.features:
            note += f'<br><span style="color:#555;font-size:13px">{esc(" · ".join(item.features))}</span>'
        crime = crime_for(item.lat, item.lon)
        if crime:
            note += f'<br><span style="color:#555;font-size:13px">{esc(crime_text(crime))}</span>'
        rows.append(
            f'<tr><td style="padding:10px 0;border-bottom:1px solid #ddd">'
            f'<b>${item.price:,}</b> · {esc(beds_label(item.beds) or "beds ?")} · {esc(item.address)}'
            f'{" · " + esc(neighborhood(item.lat, item.lon)) if neighborhood(item.lat, item.lon) else ""}'
            f'<br>{esc(where)}<br>{links}{note}</td></tr>')
        text.append(f"${item.price:,}  {beds_label(item.beds)}  {item.address}\n  {where}\n  "
                    + "\n  ".join(f"{s}: {u}" for s, u in item.links.items())
                    + (f"\n  Note: {'; '.join(item.notes)}" if item.notes else "")
                    + (f"\n  {commute_text(com)}" if com else "")
                    + (f"\n  {' · '.join(item.features)}" if item.features else "")
                    + (f"\n  {crime_text(crime_for(item.lat, item.lon))}" if crime_for(item.lat, item.lon) else ""))

    parts = []
    if placed:
        rows.append(f'<tr><td><h3>New listings within a {MAX_WALK_MINUTES}-minute walk</h3></td></tr>')
        text.append(f"NEW LISTINGS WITHIN A {MAX_WALK_MINUTES}-MINUTE WALK")
        for item in placed:
            card(item, f"About {max(1, round(item.walk_min))} min walk to {item.station}")
    if unplaced:
        rows.append('<tr><td><h3>Could not place on the map (check the location yourself)</h3></td></tr>')
        text.append("COULD NOT PLACE ON THE MAP (check the location yourself)")
        for item in unplaced:
            card(item, "Address not found by the geocoder")
    problems = [msg for ok, msg in status if not ok]
    check = "".join(f'<li style="color:{"#333" if ok else "#b00020"}">{esc(msg)}</li>' for ok, msg in status)
    parts.append(f'<table style="font-family:Helvetica,Arial,sans-serif;font-size:15px;width:100%;max-width:640px">'
                 f'{"".join(rows)}</table>'
                 f'<p style="font-family:Helvetica,Arial,sans-serif;font-size:13px"><b>Source check</b></p>'
                 f'<ul style="font-family:Helvetica,Arial,sans-serif;font-size:13px">{check}</ul>'
                 f'<p style="font-family:Helvetica,Arial,sans-serif;font-size:12px;color:#666">'
                 f'Filters: {BEDROOMS} bedroom, ${MAX_RENT:,} or less, north of North Ave, '
                 f'{MAX_WALK_MINUTES} min walk to the Brown Line or Metra.</p>')
    text.append("SOURCE CHECK\n" + "\n".join(("  " if ok else "  PROBLEM: ") + msg for ok, msg in status))
    count = len(placed) + len(unplaced)
    if count:
        subject = f"{count} new apartment{'s' if count != 1 else ''} near the Brown Line / Metra"
    elif problems:
        subject = "Apartment finder: a source needs attention"
    else:
        subject = "Apartment finder: nothing new today"
    return subject, "\n\n".join(text), "".join(parts), bool(problems)


# ----------------------------------------------------------------------------
# Dashboard (README.md, shown on the GitHub project's front page)
# ----------------------------------------------------------------------------
RUNS_KEPT = 90

# Chicago neighbourhood boundaries from the City of Chicago data portal, tried in order:
# the city's 98 neighbourhoods (Andersonville, Ravenswood...), then its 77 community areas.
NEIGHBORHOOD_SOURCES = [
    "https://data.cityofchicago.org/resource/bbvz-uum9.geojson?$limit=1000",
    "https://data.cityofchicago.org/api/geospatial/bbvz-uum9?method=export&format=GeoJSON",
    "https://data.cityofchicago.org/resource/igwz-8jzy.geojson?$limit=1000",
]
NAME_FIELDS = ("pri_neigh", "PRI_NEIGH", "community", "COMMUNITY", "name", "NAME")
_HOODS = None


def _load_neighborhoods():
    """[(name, [polygon rings...]), ...] or [] if the boundaries could not be downloaded."""
    global _HOODS
    if _HOODS is not None:
        return _HOODS
    _HOODS = []
    for url in NEIGHBORHOOD_SOURCES:
        try:
            data = requests.get(url, timeout=60, headers={"User-Agent": USER_AGENT}).json()
            for feat in data.get("features", []):
                props, geom = feat.get("properties") or {}, feat.get("geometry") or {}
                name = next((props[f] for f in NAME_FIELDS if props.get(f)), None)
                if not name or geom.get("type") not in ("Polygon", "MultiPolygon"):
                    continue
                polys = [geom["coordinates"]] if geom["type"] == "Polygon" else geom["coordinates"]
                name = str(name).strip()
                _HOODS.append((name.title() if name.isupper() else name, polys))
            if _HOODS:
                break
        except Exception:
            _HOODS = []
    return _HOODS


def _inside(lon, lat, ring):
    hit, j = False, len(ring) - 1
    for i in range(len(ring)):
        xi, yi = ring[i][0], ring[i][1]
        xj, yj = ring[j][0], ring[j][1]
        if (yi > lat) != (yj > lat) and lon < (xj - xi) * (lat - yi) / (yj - yi) + xi:
            hit = not hit
        j = i
    return hit


# ----------------------------------------------------------------------------
# Crime compared with the city average, per community area (City of Chicago data portal)
# ----------------------------------------------------------------------------
CRIME_URL = "https://data.cityofchicago.org/resource/ijzp-q8t2.json"
COMMUNITY_AREA_URLS = [
    "https://data.cityofchicago.org/resource/cauq-8yn6.geojson?$limit=1000",
    "https://data.cityofchicago.org/resource/igwz-8jzy.geojson?$limit=1000",
]
POPULATION_URL = "https://data.cityofchicago.org/resource/t68z-cikk.json?$limit=5000"
VIOLENT_TYPES = ("HOMICIDE", "CRIMINAL SEXUAL ASSAULT", "CRIM SEXUAL ASSAULT", "ROBBERY",
                 "ASSAULT", "BATTERY")
PROPERTY_TYPES = ("BURGLARY", "THEFT", "MOTOR VEHICLE THEFT", "ARSON")
_CRIME = None          # {"areas": [(number, name, polys)], "rates": {number: {...}}, "city": {...}}


def _norm(name):
    return re.sub(r"[^a-z]", "", str(name).lower())


def load_crime():
    """Download the past year's violent and property crime counts per community area,
    plus population, once per run. Returns (ok, message) for the source check."""
    global _CRIME
    _CRIME = None
    try:
        areas = []
        for url in COMMUNITY_AREA_URLS:
            try:
                data = requests.get(url, timeout=60, headers={"User-Agent": USER_AGENT}).json()
            except Exception:
                continue
            for feat in data.get("features", []):
                props, geom = feat.get("properties") or {}, feat.get("geometry") or {}
                num = next((props[k] for k in props if "area_num" in k.lower() and props[k]), None)
                name = props.get("community") or props.get("COMMUNITY")
                if num is None or not name or geom.get("type") not in ("Polygon", "MultiPolygon"):
                    continue
                polys = [geom["coordinates"]] if geom["type"] == "Polygon" else geom["coordinates"]
                areas.append((str(int(float(num))), str(name).title(), polys))
            if areas:
                break
        if not areas:
            return False, "Crime data: could not download the community area map"

        rows = requests.get(POPULATION_URL, timeout=60, headers={"User-Agent": USER_AGENT}).json()
        keys = rows[0].keys() if rows else []
        name_key = next((k for k in keys if "community" in k.lower()), None)
        pop_key = (next((k for k in keys if k.lower() == "total_population"), None)
                   or next((k for k in keys if "population" in k.lower() and "total" in k.lower()), None)
                   or next((k for k in keys if "population" in k.lower()), None))
        year_key = next((k for k in keys if "year" in k.lower()), None)
        if not (name_key and pop_key):
            return False, "Crime data: population table not in the expected format"
        latest = {}
        for r in rows:
            if not r.get(name_key) or not r.get(pop_key):
                continue
            year = str(r.get(year_key, "")) if year_key else ""
            key = _norm(r[name_key])
            if key not in latest or year > latest[key][0]:
                latest[key] = (year, float(r[pop_key]))
        population = {num: latest[_norm(name)][1] for num, name, _ in areas if _norm(name) in latest}

        since = (date.today() - timedelta(days=365)).isoformat()
        wanted = "','".join(VIOLENT_TYPES + PROPERTY_TYPES)
        counts = requests.get(CRIME_URL, timeout=120, headers={"User-Agent": USER_AGENT}, params={
            "$select": "community_area, primary_type, count(*) AS n",
            "$where": f"date >= '{since}T00:00:00' AND primary_type in ('{wanted}')",
            "$group": "community_area, primary_type", "$limit": "50000"}).json()
        if not isinstance(counts, list) or not counts:
            return False, "Crime data: no crime records returned"
        tally = {}
        for r in counts:
            try:
                num = str(int(float(r["community_area"])))
            except (KeyError, TypeError, ValueError):
                continue
            kind = "violent" if r.get("primary_type") in VIOLENT_TYPES else "property"
            tally.setdefault(num, {"violent": 0, "property": 0})[kind] += int(r["n"])
        nums = [n for n in population if n in tally]
        total_pop = sum(population[n] for n in nums)
        if not nums or not total_pop:
            return False, "Crime data: could not match crime counts to population"
        city = {k: sum(tally[n][k] for n in nums) / total_pop for k in ("violent", "property")}
        rates = {n: {k: tally[n][k] / population[n] for k in ("violent", "property")} for n in nums}
        _CRIME = {"areas": areas, "rates": rates, "city": city}
        return True, f"Crime data: past 12 months for {len(nums)} community areas"
    except Exception as exc:
        return False, f"Crime data: could not load ({type(exc).__name__})"


def _compare(rate, city):
    diff = rate / city - 1 if city else 0
    if abs(diff) < 0.05:
        return ["about", "average"]
    return [f"{abs(round(diff * 100))}%", "below" if diff < 0 else "above"]


def crime_for(lat, lon):
    """{'area': name, 'violent': ['55%', 'below'], 'property': [...]} or None."""
    if not _CRIME or lat is None or lon is None:
        return None
    for num, name, polys in _CRIME["areas"]:
        if any(p and _inside(lon, lat, p[0]) and not any(_inside(lon, lat, h) for h in p[1:])
               for p in polys):
            rate = _CRIME["rates"].get(num)
            if not rate:
                return None
            return {"area": name,
                    "violent": _compare(rate["violent"], _CRIME["city"]["violent"]),
                    "property": _compare(rate["property"], _CRIME["city"]["property"])}
    return None


def crime_text(c):
    return (f"Crime vs city average, {c['area']} community area: "
            f"violent {' '.join(c['violent'])}, property {' '.join(c['property'])}")


def crime_html(c):
    def part(v):
        cls = "lo" if v[1] == "below" else "hi" if v[1] == "above" else ""
        return f'<span class="{cls}">{html.escape(" ".join(v))}</span>'
    return (f'<div class="crime"><span class="lbl">Crime vs city average, '
            f'{html.escape(c["area"])} community area:</span><br>'
            f'Violent: {part(c["violent"])}<br>Property: {part(c["property"])}</div>')


def neighborhood(lat, lon):
    """Name of the Chicago neighbourhood containing the point, or ''."""
    if lat is None or lon is None:
        return ""
    for name, polys in _load_neighborhoods():
        for poly in polys:          # first ring is the outline, the rest are holes
            if poly and _inside(lon, lat, poly[0]) and not any(_inside(lon, lat, h) for h in poly[1:]):
                return name
    return ""
TRACKING_HOST_RE = re.compile(r"^(click|clicks|e|em|email|mail|link|links|trk|track|t|go|url\d*)\.|"
                              r"sendgrid|mailchimp|list-manage|ct\.sendgrid|awstrack", re.I)


def public_link(url):
    """Turn a personal email tracking link into the plain listing page, or None.

    Alert-email links go through a click tracker and carry tokens tied to your account,
    so they are never published as-is. The real listing address is taken from inside the
    link where possible, otherwise by following the redirect once; any query string
    (where tokens live) is removed."""
    from urllib.parse import parse_qs, unquote, urlsplit, urlunsplit
    if not url:
        return None
    for _ in range(4):                     # unwrap links nested inside other links
        zpid = re.search(r"(\d{5,})_zpid", unquote(unquote(url)))
        if zpid and "zillow" in unquote(url).lower():
            return f"https://www.zillow.com/homedetails/{zpid.group(1)}_zpid/"
        query = parse_qs(urlsplit(url).query)
        inner = next((v[0] for v in query.values() if v and v[0].startswith("http")), None)
        if not inner or inner == url:
            break
        url = inner
    if TRACKING_HOST_RE.search(urlsplit(url).netloc):
        try:
            resp = requests.get(url, allow_redirects=True, timeout=15, stream=True,
                                headers={"User-Agent": USER_AGENT})
            url = resp.url
            resp.close()
        except requests.RequestException:
            return None
        zpid = re.search(r"(\d{5,})_zpid", url)
        if zpid:
            return f"https://www.zillow.com/homedetails/{zpid.group(1)}_zpid/"
    parts = urlsplit(url)
    if parts.scheme not in ("http", "https") or TRACKING_HOST_RE.search(parts.netloc):
        return None
    return urlunsplit((parts.scheme, parts.netloc, parts.path, "", ""))


GONE_TEXT = {   # wording a site uses on a removed listing; anything unclear counts as still listed
    "craigslist.org": re.compile(r"posting has been deleted|posting has expired|flagged for removal", re.I),
    "domu.com": re.compile(r"no longer available|has been rented|listing (?:is )?(?:inactive|not available)", re.I),
}
CHECK_DAYS, CHECK_MAX = 30, 40


def check_still_listed(state):
    """Look up recent listings and mark the ones clearly taken down. Sites that block
    automated visits (Zillow often does) just stay unknown, never marked as gone."""
    from urllib.parse import urlsplit
    cutoff = (date.today() - timedelta(days=CHECK_DAYS)).isoformat()
    today = date.today().isoformat()
    todo = [d for d in state.get("listings", {}).values()
            if d.get("date", "") >= cutoff and not d.get("gone") and d.get("checked") != today]
    gone = checked = 0
    for d in todo[:CHECK_MAX]:
        urls = [u for src, u in d.get("links", {}).items() if src == "Domu"]
        urls += [u for u in (d.get("public_links") or {}).values() if u]
        for url in urls:
            try:
                resp = requests.get(url, timeout=15, headers={"User-Agent": USER_AGENT}, allow_redirects=True)
            except requests.RequestException:
                continue
            host = urlsplit(resp.url).netloc
            pattern = next((p for h, p in GONE_TEXT.items() if host.endswith(h)), None)
            if resp.status_code in (404, 410) or (
                    resp.status_code == 200 and pattern and pattern.search(resp.text[:300000])):
                d["gone"] = today
                gone += 1
                break
        d["checked"] = today
        checked += 1
    return True, f"Still-listed check: {checked} recent listings checked, {gone} newly taken down"


def record_run(state, placed, unplaced, status, subject):
    """Remember this run and the details of each new listing, for the dashboard."""
    today = date.today().isoformat()
    details = state.setdefault("listings", {})
    for item in placed + unplaced:
        details[f"{item.key}|{item.price}"] = {
            "date": today, "address": item.address, "price": item.price,
            "beds": beds_label(item.beds), "station": item.station,
            "walk": round(item.walk_min) if item.walk_min is not None else None,
            "links": item.links, "notes": item.notes, "lat": item.lat, "lon": item.lon,
            "hood": neighborhood(item.lat, item.lon), "crime": crime_for(item.lat, item.lon),
            "public_links": {src: public_link(url) for src, url in item.links.items()},
            "photo": item.photo, "features": item.features, "was": item.was,
            "commute": commute(item.lat, item.lon)}
    runs = state.setdefault("runs", [])
    runs.insert(0, {"time": datetime.now().strftime("%Y-%m-%d %H:%M"),
                    "new": len(placed) + len(unplaced), "subject": subject,
                    "status": [[ok, msg] for ok, msg in status]})
    del runs[RUNS_KEPT:]


def _md(text):
    return str(text).replace("|", "\\|").replace("\n", " ")


def _row(key, d, coords=None):
    """One table row for a listing; older listings only have their address key and rent."""
    addr_key, _, price = key.rpartition("|")
    if d:
        walk = f"{d['walk']} min to {d['station']}" if d.get("walk") is not None else "not placed on map"
        links = " · ".join(f"[{_md(src)}](<{url}>)" for src, url in d.get("links", {}).items())
        notes = "; ".join(d.get("notes", []))
        return (f"| {d['date']} | ${d['price']:,} | {_md(d.get('beds') or '?')} | {_md(d['address'])} "
                f"| {_md(walk)} | {links or '–'} | {_md(notes) or '–'} |")
    address = (f"Domu listing #{addr_key.split()[1]}" if addr_key.startswith("domu ")
               else addr_key.title())
    walk = "–"
    if coords:                         # older listings: work the walk out from the saved map position
        minutes, station = nearest_station(*coords)
        walk = f"{round(minutes)} min to {station}"
    return f"| {{date}} | ${int(price):,} | 1 bed | {_md(address)} | {_md(walk)} | – | – |"


def write_dashboard(state, path):
    runs, details = state.get("runs", []), state.get("listings", {})
    filters = (f"{BEDROOMS} bedroom, ${MAX_RENT:,} or less, north of North Ave, "
               f"{MAX_WALK_MINUTES}-minute walk to the Brown Line or Metra")
    out = ["# Apartment finder", "",
           f"Daily results for: {filters}. This page is rewritten after every run.", ""]
    if runs:
        last = runs[0]
        when = datetime.strptime(last["time"], "%Y-%m-%d %H:%M")
        problems = [msg for ok, msg in last["status"] if not ok]
        health = ("all sources OK" if not problems else
                  f"{len(problems)} source problem{'s' if len(problems) > 1 else ''}")
        out += [f"**Last run:** {when:%a %b %-d, %Y at %-I:%M %p}: {_md(last['subject'])} ({health})", ""]

        run_day = last["time"][:10]
        todays = [(k, d) for k, d in details.items() if d["date"] == run_day]
        out += [f"## New on {when:%b %-d}", ""]
        if todays:
            out += ["| Found | Rent | Beds | Address | Walk | Links | Notes |",
                    "|---|---|---|---|---|---|---|"]
            out += [_row(k, d) for k, d in sorted(todays, key=lambda kd: kd[1]["price"])]
        else:
            out += ["Nothing new matched your filters on this day."]
        out += ["", "## Source check (last run)", "", "| | Source | Result |", "|---|---|---|"]
        for ok, msg in last["status"]:
            source, _, result = msg.partition(": ")
            out.append(f"| {'OK' if ok else '**Problem**'} | {_md(source)} | {_md(result)} |")
        out += ["", "## Recent runs", "", "| Date | New listings | Result |", "|---|---|---|"]
        for run in runs[:14]:
            t = datetime.strptime(run["time"], "%Y-%m-%d %H:%M")
            bad = [m.split(":")[0] for ok, m in run["status"] if not ok]
            result = "all sources OK" if not bad else "problem: " + ", ".join(bad)
            out.append(f"| {t:%a %b %-d, %-I:%M %p} | {run['new']} | {_md(result)} |")
    out += ["", "## Every listing found", "",
            "| Found | Rent | Beds | Address | Walk | Links | Notes |", "|---|---|---|---|---|---|---|"]
    seen = sorted(state.get("seen", {}).items(), key=lambda kv: kv[1], reverse=True)
    for key, day in seen:
        coords = state.get("geocode", {}).get(key.rpartition("|")[0])
        out.append(_row(key, details.get(key), coords).replace("{date}", day))
    if not seen:
        out.append("| – | – | – | Nothing yet | – | – | – |")
    Path(path).write_text("\n".join(out) + "\n", encoding="utf-8")


# ----------------------------------------------------------------------------
# Web page (published with GitHub Pages)
# ----------------------------------------------------------------------------
SITE_CSS = """
:root{--bgart:.12;--bg:#f6f5f1;--card:#fff;--ink:#1d1d1b;--muted:#6b6a64;--line:#e4e2da;--brown:#7a4a1e;
--ok:#2f7d4f;--bad:#b3261e;--warn:#9a5b00;--chip:#efe9df}
@media (prefers-color-scheme:dark){:root{--bg:#141412;--card:#1e1d1b;--ink:#ecebe6;--muted:#a3a19a;
--line:#34322e;--bgart:.14;--brown:#d9a066;--ok:#6cc58f;--bad:#f2867d;--warn:#e3a94b;--chip:#2b2925}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);
font:16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif}
main{max-width:960px;margin:0 auto;padding:28px 16px 60px}
h1{font-size:28px;margin:0 0 4px;letter-spacing:-.02em}h2{font-size:18px;margin:34px 0 12px}
.sub{color:var(--muted);margin:0 0 18px}
.status{display:flex;gap:12px;align-items:center;flex-wrap:wrap;background:var(--card);
border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.dot{width:12px;height:12px;border-radius:50%;flex:none}.dot.ok{background:var(--ok)}.dot.bad{background:var(--bad)}
.status b{font-size:17px}.status span{color:var(--muted)}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:12px}
.card{overflow:hidden;background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.price{font-size:22px;font-weight:700}.addr{font-weight:600;margin:2px 0 6px}
.walk{color:var(--brown);font-weight:600}
.runbtn{margin-left:auto;font:inherit;font-size:14px;font-weight:600;border:0;border-radius:8px;
padding:7px 14px;background:var(--brown);color:var(--bg);cursor:pointer}.runbtn:disabled{opacity:.5;cursor:default}
.runmsg{color:var(--muted);font-size:14px;margin:8px 2px 0;min-height:1em}
.setup{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px 16px;margin-top:10px;font-size:14px}
.setup p{margin:6px 0 10px}.setup input{font:inherit;width:100%;max-width:420px;padding:8px 10px;border-radius:8px;
border:1px solid var(--line);background:var(--bg);color:var(--ink);margin-right:8px;margin-bottom:8px}
.setup .runbtn{margin-left:0}.small{font-size:13px;color:var(--muted)}
.photo{display:block;width:100%;aspect-ratio:4/3;object-fit:cover;background:var(--chip)}
.card{padding:0;display:flex;flex-direction:column}.card .body{padding:14px 16px;display:flex;flex-direction:column;flex:1}
.toprow{display:flex;justify-content:space-between;align-items:baseline;gap:8px}.found{color:var(--muted);font-size:12px}
.num{display:inline-flex;align-items:center;justify-content:center;width:22px;height:22px;border-radius:50%;
background:var(--brown);color:var(--bg);font-size:12px;margin-right:8px;vertical-align:4px}
.badges{display:flex;gap:6px;flex-wrap:wrap;margin:4px 0}.badge{font-size:12px;font-weight:700;padding:2px 8px;border-radius:999px}
.badge.drop{background:color-mix(in srgb,var(--ok) 18%,transparent);color:var(--ok)}
.badge.up{background:color-mix(in srgb,var(--bad) 18%,transparent);color:var(--bad)}
.badge.gone{background:var(--bad);color:var(--bg)}
.commute{margin-top:4px;font-weight:600;font-size:15px}.commute span{font-weight:400;color:var(--muted);font-size:13px}
.freq{font-weight:400;color:var(--muted);font-size:12px}
.feats{display:flex;gap:5px;flex-wrap:wrap;margin-top:8px}.feat{font-size:12px;border:1px solid var(--line);padding:1px 8px;border-radius:999px}
.acts{display:flex;gap:8px;margin-top:auto;padding-top:12px}
.acts button,.linkbtn{font:inherit;font-size:13px;background:none;border:1px solid var(--line);color:var(--ink);
border-radius:8px;padding:5px 10px;cursor:pointer}.acts button:hover,.linkbtn:hover{border-color:var(--brown)}
.card.is-starred{border-color:var(--brown);box-shadow:0 0 0 1px var(--brown)}
.card.is-hidden{display:none}body.show-hidden .card.is-hidden{display:flex;opacity:.55}
.linkbtn{margin-top:12px}
.bgart{position:fixed;inset:0;z-index:-1;pointer-events:none;color:var(--muted);opacity:var(--bgart)}
.bgart svg{width:100%;height:100%;display:block}
.earlier{margin-top:26px}.earlier summary{cursor:pointer;font-weight:700;font-size:18px;padding:4px 0;list-style-position:inside}
.earlier summary span{font-weight:400;font-size:14px;color:var(--muted);margin-left:6px}.earlier .cards{margin-top:12px}
#map{height:360px;border-radius:12px;border:1px solid var(--line);z-index:0}
.pin span{display:flex;align-items:center;justify-content:center;width:26px;height:26px;border-radius:50%;
background:#7a4a1e;color:#fff;font:700 13px/1 sans-serif;border:2px solid #fff;box-shadow:0 1px 4px rgba(0,0,0,.4)}
.crime{margin-top:10px;font-size:13px;line-height:1.5;border-top:1px solid var(--line);padding-top:8px}
.crime .lbl{color:var(--muted)}.lo{color:var(--ok);font-weight:600}.hi{color:var(--bad);font-weight:600}
.hood{font-size:13px;font-weight:600;text-transform:uppercase;letter-spacing:.06em;color:var(--muted);margin-top:2px}.note{color:var(--warn);font-size:14px;margin-top:6px}
.links{margin-top:8px;display:flex;gap:6px;flex-wrap:wrap}
.links a,.chip{font-size:13px;text-decoration:none;background:var(--chip);color:var(--ink);
padding:3px 9px;border-radius:999px}.links a:hover{text-decoration:underline}
.empty{color:var(--muted);background:var(--card);border:1px dashed var(--line);border-radius:12px;padding:16px}
table{width:100%;border-collapse:collapse;background:var(--card);border:1px solid var(--line);
border-radius:12px;overflow:hidden;font-size:14px}
th,td{text-align:left;padding:9px 12px;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--muted);font-weight:600;font-size:13px}tr:last-child td{border-bottom:0}
td.num{white-space:nowrap;font-variant-numeric:tabular-nums}
.okt{color:var(--ok);font-weight:600}.badt{color:var(--bad);font-weight:600}
.wrap{overflow-x:auto}footer{color:var(--muted);font-size:13px;margin-top:36px}
a{color:var(--brown)}
@media (max-width:600px){.hide-sm{display:none}h1{font-size:24px}}
"""


def _site_links(d, address):
    """Domu links are public pages. Links from alert emails are personal tracking links tied
    to your accounts, so the public page offers a map search instead of them."""
    esc = html.escape
    links = []
    public = (d or {}).get("public_links")
    if d and public is None:               # listings saved before clean links existed
        public = d["public_links"] = {src: public_link(u) for src, u in d.get("links", {}).items()}
    for src, url in (d or {}).get("links", {}).items():
        clean = url if src == "Domu" else public.get(src)
        if clean:
            links.append(f'<a href="{esc(clean)}" target="_blank" rel="noopener">{esc(src)}</a>')
        else:
            links.append(f'<span class="chip">{esc(src)} (link in your email)</span>')
    maps = "https://www.google.com/maps/search/?api=1&query=" + requests.utils.quote(f"{address}, Chicago, IL")
    links.append(f'<a href="{esc(maps)}" target="_blank" rel="noopener">Map</a>')
    return " ".join(links)


WORKFLOW_FILE = "apartment-finder.yml"

# "Run now" button. The page is public, so it holds no password: the button uses a GitHub
# token that you paste in once and that stays in your own browser (localStorage). Without a
# token, it opens the workflow on GitHub, where "Run workflow" works when signed in.
RUN_JS = r"""
(function(){
  var REPO = "__REPO__", WF = "__WF__", KEY = "af_token";
  var btn = document.getElementById("runbtn"), msg = document.getElementById("runmsg");
  var setup = document.getElementById("setup"), field = document.getElementById("tok");
  var actions = "https://github.com/" + REPO + "/actions/workflows/" + WF;
  function get(){ try { return localStorage.getItem(KEY) || ""; } catch (e) { return ""; } }
  function put(v){ try { v ? localStorage.setItem(KEY, v) : localStorage.removeItem(KEY); } catch (e) {} }
  function say(t){ msg.textContent = t; }
  function api(path, opts){
    opts = opts || {};
    opts.headers = {"Authorization": "Bearer " + get(), "Accept": "application/vnd.github+json"};
    return fetch("https://api.github.com/repos/" + REPO + path, opts);
  }
  function watch(startedAt){
    api("/actions/workflows/" + WF + "/runs?per_page=1&event=workflow_dispatch").then(function(r){ return r.json(); })
    .then(function(d){
      var run = d.workflow_runs && d.workflow_runs[0];
      if (run && new Date(run.created_at) >= startedAt) {
        if (run.status === "completed") {
          if (run.conclusion === "success") { say("Done. Loading the new results..."); setTimeout(function(){ location.reload(); }, 20000); }
          else { say("The run failed. Open GitHub Actions to see why."); btn.disabled = false; }
          return;
        }
        say("Running... (about 4 minutes, this page reloads by itself when it's done)");
      }
      setTimeout(function(){ watch(startedAt); }, 20000);
    }).catch(function(){ setTimeout(function(){ watch(startedAt); }, 20000); });
  }
  function run(){
    if (!get()) { setup.hidden = false; return; }
    btn.disabled = true; say("Starting...");
    var startedAt = new Date(Date.now() - 60000);
    api("/actions/workflows/" + WF + "/dispatches", {method: "POST", body: JSON.stringify({ref: "main"})})
    .then(function(r){
      if (r.status === 204) { say("Started. Running... (about 4 minutes)"); setTimeout(function(){ watch(startedAt); }, 15000); }
      else if (r.status === 401 || r.status === 403 || r.status === 404) {
        say("GitHub didn't accept the saved token (it may have expired). Paste a new one."); btn.disabled = false;
        put(""); setup.hidden = false;
      } else { say("GitHub answered with an error (" + r.status + "). Try again in a minute."); btn.disabled = false; }
    }).catch(function(){ say("Couldn't reach GitHub. Check your connection."); btn.disabled = false; });
  }
  btn.addEventListener("click", run);
  document.getElementById("save").addEventListener("click", function(){
    var v = field.value.trim();
    if (!v) return;
    put(v); field.value = ""; setup.hidden = true; run();
  });
  document.getElementById("forget").addEventListener("click", function(e){
    e.preventDefault(); put(""); say("Token removed from this browser.");
  });
  document.getElementById("ghlink").href = actions;
})();
"""


PAGE_JS = r"""
(function(){
  function load(k){ try { return JSON.parse(localStorage.getItem(k) || "[]"); } catch (e) { return []; } }
  function save(k, v){ try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) {} }
  var star = load("af_star"), hide = load("af_hide");
  var pool = {};
  document.querySelectorAll("#pool .card").forEach(function(c){ pool[c.dataset.key] = c; });

  function paint(){
    document.querySelectorAll("#today .card, #earlier .card").forEach(function(c){
      var k = c.dataset.key, h = hide.indexOf(k) >= 0, s = star.indexOf(k) >= 0;
      c.classList.toggle("is-hidden", h);
      c.classList.toggle("is-starred", s);
      c.querySelector("[data-act=star]").textContent = s ? "★ Shortlisted" : "☆ Shortlist";
      c.querySelector("[data-act=hide]").textContent = h ? "Unhide" : "Hide";
    });
    var nh = document.querySelectorAll("#today .card.is-hidden, #earlier .card.is-hidden").length;
    var tog = document.getElementById("showhidden");
    tog.hidden = nh === 0;
    tog.textContent = document.body.classList.contains("show-hidden")
      ? "Hide the " + nh + " hidden listing" + (nh > 1 ? "s" : "")
      : "Show " + nh + " hidden listing" + (nh > 1 ? "s" : "");
    var box = document.getElementById("shortlist"), sec = document.getElementById("shortsec");
    box.innerHTML = "";
    star.forEach(function(k){
      if (!pool[k]) return;
      var c = pool[k].cloneNode(true);
      c.classList.add("is-starred");
      c.querySelector("[data-act=star]").textContent = "★ Remove from shortlist";
      c.querySelector("[data-act=hide]").remove();
      box.appendChild(c);
    });
    sec.hidden = box.children.length === 0;
  }
  document.addEventListener("click", function(e){
    var b = e.target.closest("[data-act]");
    if (!b) return;
    var k = b.closest(".card").dataset.key;
    if (b.dataset.act === "star") {
      star = star.indexOf(k) >= 0 ? star.filter(function(x){ return x !== k; }) : star.concat([k]);
      save("af_star", star);
    } else {
      hide = hide.indexOf(k) >= 0 ? hide.filter(function(x){ return x !== k; }) : hide.concat([k]);
      save("af_hide", hide);
    }
    paint();
  });
  document.getElementById("showhidden").addEventListener("click", function(){
    document.body.classList.toggle("show-hidden"); paint();
  });
  paint();

  // map
  var data = JSON.parse(document.getElementById("mapdata").textContent);
  if (window.L && data.listings.length) {
    var map = L.map("map", {scrollWheelZoom: false});
    L.tileLayer("https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png", {
      maxZoom: 18, attribution: "&copy; OpenStreetMap contributors"}).addTo(map);
    var pts = [];
    data.stations.forEach(function(s){
      L.circleMarker([s.lat, s.lon], {radius: 5, weight: 2, color: s.brown ? "#7a4a1e" : "#1f5fa8",
        fillColor: "#fff", fillOpacity: 1}).bindTooltip(s.name).addTo(map);
    });
    data.listings.forEach(function(l, i){
      var m = L.marker([l.lat, l.lon], {icon: L.divIcon({className: "pin", html: "<span>" + (i + 1) + "</span>",
        iconSize: [26, 26], iconAnchor: [13, 13]})}).addTo(map);
      m.bindPopup("<b>" + l.price + "</b><br>" + l.address);
      pts.push([l.lat, l.lon]);
    });
    map.fitBounds(L.latLngBounds(pts).pad(0.6), {maxZoom: 15});
  } else {
    document.getElementById("mapsec").hidden = true;
  }
})();
"""


def _coords(key, d, geo):
    if d.get("lat") is not None:
        return d["lat"], d["lon"]
    return tuple(geo.get(key.rpartition("|")[0]) or (None, None))


def _fill_in(key, d, state):
    """Work out details for listings saved before a feature existed."""
    geo = state.get("geocode", {})
    lat, lon = _coords(key, d, geo)
    if "hood" not in d:
        d["hood"] = neighborhood(lat, lon)
    if not d.get("crime"):
        d["crime"] = crime_for(lat, lon)
    if not d.get("commute"):
        d["commute"] = commute(lat, lon)
    if "was" not in d:
        addr, _, price = key.rpartition("|")
        earlier = [(day, int(k.rpartition("|")[2])) for k, day in state.get("seen", {}).items()
                   if k.rpartition("|")[0] == addr and day < d["date"]]
        d["was"] = max(earlier)[1] if earlier else None
    return lat, lon


def card_html(key, d, number=None):
    esc = html.escape
    walk = (f'{d["walk"]} min walk to {esc(d["station"])}' if d.get("walk") is not None
            else "Not placed on the map: check the location")
    badges = ""
    if d.get("gone"):
        badges += '<span class="badge gone">Taken down</span>'
    if d.get("was") and d["was"] != d["price"]:
        diff = d["was"] - d["price"]
        cls, arrow = ("drop", "↓") if diff > 0 else ("up", "↑")
        badges += f'<span class="badge {cls}">{arrow} ${abs(diff):,} · was ${d["was"]:,}</span>'
    notes = "".join(f'<div class="note">{esc(n)}</div>' for n in d.get("notes", [])
                    if not n.startswith("Price "))
    hood = f'<div class="hood">{esc(d["hood"])}</div>' if d.get("hood") else ""
    num = f'<span class="num">{number}</span>' if number else ""
    pic = (f'<img class="photo" src="{esc(d["photo"])}" alt="" loading="lazy" '
           f'referrerpolicy="no-referrer" onerror="this.remove()">' if d.get("photo") else "")
    com = d.get("commute")
    commute_line = (f'<div class="commute">~{com["minutes"]} min to {esc(WORK_NAME)} '
                    f'<span>via {esc(com["station"])}, {esc(com["line"])}</span>'
                    f'<div class="freq">{esc(com["freq"])}</div></div>' if com else "")
    feats = "".join(f'<span class="feat">{esc(f)}</span>' for f in d.get("features", []))
    feats = f'<div class="feats">{feats}</div>' if feats else ""
    found = datetime.strptime(d["date"], "%Y-%m-%d")
    return (f'<div class="card" data-key="{esc(key)}">{pic}<div class="body">'
            f'<div class="toprow"><div class="price">{num}${d["price"]:,}</div>'
            f'<div class="found">found {found:%b %-d}</div></div>{badges and f"<div class=badges>{badges}</div>"}{hood}'
            f'<div class="addr">{esc(d["address"])} · {esc(d.get("beds") or "beds ?")}</div>'
            f'<div class="walk">{walk}</div>{commute_line}{feats}{notes}'
            f'<div class="links">{_site_links(d, d["address"])}</div>'
            f'{crime_html(d["crime"]) if d.get("crime") else ""}'
            f'<div class="acts"><button data-act="star" type="button">☆ Shortlist</button>'
            f'<button data-act="hide" type="button">Hide</button></div></div></div>')


# Browser-tab and home-screen icon: a house on a transit line with a station marker.
FAVICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">
  <rect width="64" height="64" rx="14" fill="#7a4a1e"/>
  <path d="M32 8 L52 25 V40 H12 V25 Z" fill="#fff"/>
  <rect x="27" y="28" width="10" height="12" rx="1.5" fill="#7a4a1e"/>
  <rect x="0" y="49" width="64" height="5" fill="#f2c98f"/>
  <circle cx="32" cy="51.5" r="6.5" fill="#fff" stroke="#f2c98f" stroke-width="3.5"/>
</svg>"""
FAVICON_PNG_32 = "iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAADhklEQVR4AexUW0gUURj+zswuW5J2seyCF4p6qIgKKW+t3SCzy1P10kNZQSRFYE9qISooZuTlJSWSQoggCdMHb5CgPWcQGRJJYRJWYLq7JbvRTOc/6w6jznFn13xrmX/ON9/5/u//mJkdBaZf6YEVK4pyk8uKcpO6+fq1+Fiy/i+KvKY9y2iGaSSMAMW5ibn+pbGDjKGEMXaEMSSYhQvB5MWCniU0g2aF/ESA4qNJOWBKB2NsQ2hjsVYxg88KhVAKjyevBGMPF2ugzFcHe1Cak7hKYRrOg2G9TCjjmaLgxJUyUYRlOhlPd8KvKOf4I9DTZSIZ74qJxfnSR8g4mSeKMHEyvZzX0xWeJKIAcfFrceVuK7ak7jd8CRNHewZpA9BsfgeQYkMrJBs270B+bTsSkreIa/OJONojjZkPg1MoQBhNcHtb5lFcrm5BXPy6IGFxpj3SkNZi25KyFSD7TD7OFjfC6VpqaWImSUNa6jHzMjxvANXhxOkbNcjJKwR/XjKPOTxpqYd6yWOOwERIA8TErcSlyifYffiUSR4ZpF7yIC9ZpzRAfk0bUrbvkfXZ5smDvGQN0gCr1tv+c8i8DX4+L2kAo9sCvOlrx62TG3HzeIoowq9fPLNQhqeiCvB9dBi6phnuhMfHRozrSEBUASIZEE77P0BUd2B14qYZHyb68BAX7nZb7UsDhN5wq/Vp9XXoum74ESbOShviDPEsIA0wSzfnUlVVrEmIF6WqUdsgqs4sdxoKCq/iUv45UQWF15Dp3jsnpB0i4gBpmalwH8qEwxUD5+qtoghnH8rC3oxUOzNnaJR9BzIQSbkPZnEDhthdF7FkU46oZTsvCM59MDIvmqvs258Ou5WVnQaHQ4W6PAlQXXxo8GCOJYJzOp3cK42XfU8laGHvzFhQp039CALTWZsaN13Zh0pVae3tqrJa2Ks6DA2+hx7wIjA2AOh/RAXGXnHOh3dvh7hPHS+bfny2oumBRp53gpeto7enD4HAb/hH+uEbuA/vQCPHL+H3B9Db3W/LY1o0QbOVqq6xT0zTLk6TYRePx4eme80Y/vARv3yTmPJ6BG5qaIbP9zNsf0jAoOfRbPEOVHSNtkLXjvEv2peQYL51ctKDlsfPUV/dgPo7jQJ7Jr3ztRh7YgafVdHxuY1IEYBAZedop2vKu51/Ycu5qIev34hfaFE/eU17ltMMmkU81V8AAAD//yi2O68AAAAGSURBVAMAznl/ZnemANAAAAAASUVORK5CYII="
FAVICON_PNG_180 = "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"


def favicon_tags():
    svg = base64.b64encode(FAVICON_SVG.encode()).decode()
    return (f'<link rel="icon" type="image/svg+xml" href="data:image/svg+xml;base64,{svg}">'
            f'<link rel="icon" type="image/png" sizes="32x32" href="data:image/png;base64,{FAVICON_PNG_32}">'
            f'<link rel="apple-touch-icon" href="data:image/png;base64,{FAVICON_PNG_180}">'
            '<meta name="theme-color" content="#7a4a1e">')


def grid_background_svg():
    """Faint Chicago street grid for the page background: half-mile streets plus the big
    diagonals (Milwaukee, Lincoln, Clark, Elston). Drawn in currentColor, so CSS sets the
    colour for light and dark mode."""
    lon0, lon1, lat0, lat1 = -87.86, -87.60, 41.895, 42.035
    w = 1000
    h = int(w * (lat1 - lat0) * 69.05 / ((lon1 - lon0) * 51.4))

    def xy(lat, lon):
        return (lon - lon0) / (lon1 - lon0) * w, (lat1 - lat) / (lat1 - lat0) * h

    parts = []
    lat = lat0
    while lat < lat1:                         # east-west streets every half mile
        y = xy(lat, lon0)[1]
        parts.append(f'<line x1="0" y1="{y:.1f}" x2="{w}" y2="{y:.1f}" stroke-width="1.2"/>')
        lat += 0.5 / 69.05
    lon = lon0
    while lon < lon1:                         # north-south streets every half mile
        x = xy(lat0, lon)[0]
        parts.append(f'<line x1="{x:.1f}" y1="0" x2="{x:.1f}" y2="{h}" stroke-width="1.2"/>')
        lon += 0.5 / 51.4
    diagonals = [
        [(41.885, -87.648), (41.93, -87.705), (41.97, -87.765), (42.0, -87.80)],   # Milwaukee
        [(41.91, -87.635), (41.94, -87.66), (41.975, -87.695), (41.995, -87.71)],  # Lincoln
        [(41.90, -87.632), (41.95, -87.66), (42.0, -87.668), (42.03, -87.676)],    # Clark
        [(41.90, -87.66), (41.94, -87.705), (41.97, -87.745), (41.99, -87.765)],   # Elston
    ]
    for line in diagonals:
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in (xy(*q) for q in line))
        parts.append(f'<polyline points="{pts}" fill="none" stroke-width="3"/>')
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" '
            f'preserveAspectRatio="xMidYMid slice" stroke="currentColor" aria-hidden="true">'
            + "".join(parts) + '</svg>')


def write_site(state, folder):
    esc = html.escape
    runs, details = state.get("runs", []), state.get("listings", {})
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    body = ['<main><h1>Apartment finder</h1>',
            f'<p class="sub">New Chicago listings: {BEDROOMS} bedroom, ${MAX_RENT:,} or less, '
            f'north of North Ave, within a {MAX_WALK_MINUTES}-minute walk of the Brown Line or Metra.</p>']
    map_points = []
    if runs:
        last = runs[0]
        when = datetime.strptime(last["time"], "%Y-%m-%d %H:%M")
        problems = [m for ok, m in last["status"] if not ok]
        health = ("all sources OK" if not problems else
                  f"{len(problems)} source problem{'s' if len(problems) > 1 else ''}: "
                  + ", ".join(m.split(":")[0] for m in problems))
        body.append(f'<div class="status"><div class="dot {"bad" if problems else "ok"}"></div>'
                    f'<b>{esc(last["subject"])}</b><span>Last run {when:%a %b %-d at %-I:%M %p} · {esc(health)}</span>'
                    '<button id="runbtn" class="runbtn" type="button">Run now</button></div>')
        body.append('<p id="runmsg" class="runmsg" role="status"></p>'
                    '<div id="setup" class="setup" hidden><b>One-time setup for the Run now button</b>'
                    '<p>The button needs a GitHub token that can start this workflow. It is saved only in this '
                    'browser, never on the page. Create one at '
                    '<a href="https://github.com/settings/personal-access-tokens/new" target="_blank" rel="noopener">'
                    'GitHub token settings</a>: choose <i>Only select repositories</i>, pick apartment-finder, '
                    'and under Repository permissions set <i>Actions</i> to <i>Read and write</i>.</p>'
                    '<input id="tok" type="password" autocomplete="off" placeholder="Paste the token (github_pat_...)">'
                    '<button id="save" class="runbtn" type="button">Save and run</button>'
                    '<p class="small">No token? <a id="ghlink" href="#" target="_blank" rel="noopener">Open the workflow on GitHub</a> '
                    'and click Run workflow there. <a id="forget" href="#">Remove the saved token</a></p></div>')
        run_day = last["time"][:10]
        todays = sorted(((k, d) for k, d in details.items() if d["date"] == run_day),
                        key=lambda kd: kd[1]["price"])
        body.append(f'<h2>New on {when:%A, %B %-d}</h2>')
        if todays:
            cards = []
            for k, d in todays:
                lat, lon = _fill_in(k, d, state)
                pin = None
                if lat is not None:
                    pin = len(map_points) + 1
                    map_points.append({"lat": lat, "lon": lon, "price": f"${d['price']:,}",
                                       "address": d["address"]})
                cards.append(card_html(k, d, pin))
            body.append('<div class="cards" id="today">' + "".join(cards) + '</div>')
        else:
            body.append('<div class="empty">Nothing new matched your filters on this run.</div>'
                        '<div id="today"></div>')
    else:
        body.append('<div class="empty">No runs yet.</div><div id="today"></div>')

    if runs:
        week_ago = (datetime.strptime(run_day, "%Y-%m-%d") - timedelta(days=7)).strftime("%Y-%m-%d")
        earlier = sorted(((k, d) for k, d in details.items() if week_ago <= d["date"] < run_day),
                         key=lambda kd: (kd[1]["date"], -kd[1]["price"]), reverse=True)
        if earlier:
            for k, d in earlier:
                _fill_in(k, d, state)
            body.append(f'<details class="earlier"><summary>Earlier this week '
                        f'<span>{len(earlier)} listing{"s" if len(earlier) != 1 else ""}</span></summary>'
                        '<div class="cards" id="earlier">'
                        + "".join(card_html(k, d) for k, d in earlier) + '</div></details>')
    body.append('<button id="showhidden" class="linkbtn" type="button" hidden></button>')
    body.append('<section id="mapsec"><h2>Map</h2><div id="map"></div>'
                '<p class="small">Numbers match the cards. Brown circles: Brown Line stations. '
                'Blue circles: Metra stations.</p></section>')
    body.append('<section id="shortsec" hidden><h2>Your shortlist</h2>'
                '<p class="small">Saved in this browser. Listings stay here after they leave the daily view.</p>'
                '<div class="cards" id="shortlist"></div></section>')

    # every listing from the past 60 days, so shortlisted ones can be shown on later days
    cutoff = (date.today() - timedelta(days=60)).isoformat()
    pool = []
    for k, d in sorted(details.items(), key=lambda kd: kd[1]["date"], reverse=True):
        if d["date"] >= cutoff:
            _fill_in(k, d, state)
            pool.append(card_html(k, d))
    body.append('<div id="pool" hidden>' + "".join(pool) + '</div>')

    body.append('<footer>Shows the listings found on the day of the latest run. '
                'Walk times are estimates along the street grid at 3 mph. '
                f'Commute times to {esc(WORK_NAME)} are rough estimates (walk, typical train ride and '
                'the walk from the downtown stop), not live schedules. '
                'Price changes compare with the last rent seen for the same address. '
                '"Taken down" means the listing page says it was removed; sites that block checks stay unmarked. '
                'Crime compares reported crimes per resident over the past 12 months in the listing\'s '
                'community area with the city as a whole, from Chicago Police Department data on the '
                'City of Chicago data portal. Violent: homicide, sexual assault, robbery, assault, battery. '
                'Property: burglary, theft, motor vehicle theft, arson.</footer></main>')
    stations = [{"name": f"{n} ({line})", "lat": la, "lon": lo, "brown": line == "Brown Line"}
                for n, line, la, lo in STATIONS]
    mapdata = json.dumps({"listings": map_points, "stations": stations}).replace("</", "<\\/")
    page = ('<!doctype html><html lang="en"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            '<meta name="robots" content="noindex">'
            '<title>Apartment finder</title>' + favicon_tags() +
            '<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.css">'
            f'<style>{SITE_CSS}</style></head><body>'
            + f'<div class="bgart">{grid_background_svg()}</div>' + "".join(body)
            + f'<script type="application/json" id="mapdata">{mapdata}</script>'
            '<script src="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.js"></script>'
            + '<script>' + RUN_JS.replace("__REPO__", os.environ.get("GITHUB_REPOSITORY", "frulming/apartment-finder"))
            .replace("__WF__", WORKFLOW_FILE) + '</script>'
            + '<script>' + PAGE_JS + '</script></body></html>')
    (folder / "index.html").write_text(page, encoding="utf-8")


def send_email(creds, subject, text, html_body):
    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"] = creds["address"]
    msg["To"] = creds.get("send_to") or creds["address"]
    msg.set_content(text)
    msg.add_alternative(html_body, subtype="html")
    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as server:
        server.login(creds["address"], creds["app_password"])
        server.send_message(msg)


# ----------------------------------------------------------------------------
# State, setup, scheduling
# ----------------------------------------------------------------------------
def load_state():
    if STATE_FILE.exists():
        state = json.loads(STATE_FILE.read_text())
    else:
        state = {}
    state.setdefault("seen", {})
    state.setdefault("geocode", {})
    return state


def save_state(state):
    HOME.mkdir(parents=True, exist_ok=True)
    STATE_FILE.write_text(json.dumps(state, indent=1))


def setup():
    HOME.mkdir(parents=True, exist_ok=True)
    print("Gmail needs an app password (16 letters), not your normal password.")
    print("Create one at https://myaccount.google.com/apppasswords (2-Step Verification must be on).\n")
    address = input("Gmail address that receives the alert emails: ").strip()
    password = getpass.getpass("App password (hidden as you type): ").replace(" ", "")
    send_to = input(f"Send the digest to [{address}]: ").strip() or address
    CRED_FILE.write_text(json.dumps({"address": address, "app_password": password, "send_to": send_to}))
    os.chmod(CRED_FILE, 0o600)
    print(f"\nSaved to {CRED_FILE} (readable only by you). Try: python3 {Path(__file__).name} --dry-run")


def install_schedule():
    if sys.platform == "darwin":
        return install_schedule_mac()
    if sys.platform.startswith("linux"):
        return install_schedule_linux()
    sys.exit("Scheduling is only built in for macOS and Linux.")


def install_schedule_linux():
    """A systemd timer: runs daily, and catches up after boot if the machine was off."""
    unit_dir = Path.home() / ".config" / "systemd" / "user"
    unit_dir.mkdir(parents=True, exist_ok=True)
    HOME.mkdir(parents=True, exist_ok=True)
    script = Path(__file__).resolve()
    (unit_dir / "apartment-finder.service").write_text(
        "[Unit]\nDescription=Apartment finder\nWants=network-online.target\n"
        "After=network-online.target\n\n"
        "[Service]\nType=oneshot\n"
        f"WorkingDirectory={script.parent}\n"
        f"ExecStart={sys.executable} {script}\n"
        f"StandardOutput=append:{HOME / 'run.log'}\nStandardError=append:{HOME / 'run.log'}\n")
    (unit_dir / "apartment-finder.timer").write_text(
        "[Unit]\nDescription=Run the apartment finder daily\n\n"
        f"[Timer]\nOnCalendar=*-*-* {RUN_HOUR:02d}:{RUN_MINUTE:02d}:00\nPersistent=true\n\n"
        "[Install]\nWantedBy=timers.target\n")
    problems = []
    for cmd in (["systemctl", "--user", "daemon-reload"],
                ["systemctl", "--user", "enable", "--now", "apartment-finder.timer"],
                ["loginctl", "enable-linger", getpass.getuser()]):
        done = subprocess.run(cmd, capture_output=True, text=True)
        if done.returncode:
            problems.append(f"{' '.join(cmd)}: {done.stderr.strip()}")
    if problems:
        print("Schedule files written, but these steps reported a problem:")
        for line in problems:
            print("  " + line)
        return
    print(f"Scheduled daily at {RUN_HOUR}:{RUN_MINUTE:02d}. If the computer is off then, it runs "
          "shortly after the next start-up.")
    print("Check it:   systemctl --user list-timers apartment-finder.timer")
    print(f"Log:        {HOME / 'run.log'}")
    print("Turn off:   systemctl --user disable --now apartment-finder.timer")


def install_schedule_mac():
    label = "local.apartmentfinder"
    plist = Path.home() / "Library" / "LaunchAgents" / f"{label}.plist"
    HOME.mkdir(parents=True, exist_ok=True)
    plist.parent.mkdir(parents=True, exist_ok=True)
    plist.write_bytes(plistlib.dumps({
        "Label": label,
        "ProgramArguments": [sys.executable, str(Path(__file__).resolve())],
        "StartCalendarInterval": {"Hour": RUN_HOUR, "Minute": RUN_MINUTE},
        "StandardOutPath": str(HOME / "run.log"),
        "StandardErrorPath": str(HOME / "run.log"),
    }))
    subprocess.run(["launchctl", "unload", str(plist)], capture_output=True)
    done = subprocess.run(["launchctl", "load", "-w", str(plist)], capture_output=True, text=True)
    if done.returncode:
        print(f"Wrote {plist} but launchctl reported: {done.stderr.strip()}")
    else:
        print(f"Scheduled daily at {RUN_HOUR}:{RUN_MINUTE:02d}. If the Mac is asleep then, it runs on wake.")
        print(f"Log: {HOME / 'run.log'}   To remove: launchctl unload {plist}")


def main():
    parser = argparse.ArgumentParser(description="Email a digest of new apartments near transit.")
    parser.add_argument("--setup", action="store_true", help="save Gmail details")
    parser.add_argument("--dry-run", action="store_true", help="save the digest to a file; send nothing")
    parser.add_argument("--debug", action="store_true", help="save raw pages and emails for troubleshooting")
    parser.add_argument("--install-schedule", action="store_true", help="run daily (macOS or Linux)")
    parser.add_argument("--explain", action="store_true", help="show why each listing was kept or dropped")
    args = parser.parse_args()
    global EXPLAIN
    EXPLAIN = args.explain
    if args.setup:
        return setup()
    if args.install_schedule:
        return install_schedule()

    if os.environ.get("GMAIL_ADDRESS") and os.environ.get("GMAIL_APP_PASSWORD"):
        creds = {"address": os.environ["GMAIL_ADDRESS"],          # e.g. GitHub Actions secrets
                 "app_password": os.environ["GMAIL_APP_PASSWORD"].replace(" ", ""),
                 "send_to": os.environ.get("DIGEST_TO") or os.environ["GMAIL_ADDRESS"]}
    else:
        creds = json.loads(CRED_FILE.read_text()) if CRED_FILE.exists() else None
    state = load_state()
    if not wait_for_network():
        print("No network connection after 5 minutes; trying anyway.")
    listings, status = fetch_domu(args.debug)
    if creds:
        more, more_status = fetch_alert_emails(creds, args.debug)
        listings += more
        status += more_status
    else:
        status.append((False, "Gmail: not set up yet (run with --setup)"))

    # fill in photos for listings saved before photos existed (or whose photo was missing)
    details = state.get("listings", {})
    for item in listings:
        saved = details.get(f"{item.key}|{item.price}")
        if saved is not None and not saved.get("photo") and item.photo:
            saved["photo"] = item.photo
    placed, unplaced = select(listings, state)
    status.append(load_crime())             # crime figures for the listing cards
    subject, text, html_body, problems = build_digest(placed, unplaced, status)
    print(f"[{datetime.now():%Y-%m-%d %H:%M}] {subject}")
    print(text)

    if args.dry_run:
        out = HOME / "digest_preview.html"
        HOME.mkdir(parents=True, exist_ok=True)
        out.write_text(f"<h2>{html.escape(subject)}</h2>{html_body}", encoding="utf-8")
        save_state({**load_state(), "geocode": state["geocode"]})   # keep lookups, not 'seen'
        print(f"\nDry run: nothing sent. Preview saved to {out}")
        return
    if not creds:
        sys.exit("Run --setup first so the digest can be emailed.")
    if SEND_EMAIL and (placed or unplaced or (EMAIL_ON_PROBLEMS and problems) or SEND_WHEN_NOTHING_NEW):
        send_email(creds, subject, text, html_body)
        print("Digest sent.")
    today = date.today().isoformat()
    for item in placed + unplaced:
        state["seen"][f"{item.key}|{item.price}"] = today
    status.append(check_still_listed(state))
    record_run(state, placed, unplaced, status, subject)
    save_state(state)
    if os.environ.get("GITHUB_ACTIONS") == "true":          # dashboard on the project page
        write_dashboard(state, Path(os.environ.get("GITHUB_WORKSPACE", ".")) / "README.md")
        write_site(state, Path(os.environ.get("GITHUB_WORKSPACE", ".")) / "site")
        print("Dashboard and web page updated.")


if __name__ == "__main__":
    main()
