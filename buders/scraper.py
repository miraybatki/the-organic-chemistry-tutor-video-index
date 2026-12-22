#!/usr/bin/env python3
"""Scrape https://www.buders.com into a clean, clickable video index.

Writes, into the output directory (default: the folder this script is in):

    index.json                 full tree: catalog > courses > chapters > sections
                               > videos, plus resources (the other homepage cards
                               and the tools bar)
    README.md                  the homepage: "01 Matematik Videoları" (every course),
                               cards 02-09 and the tools bar, each linking to its file
    courses/<course-id>.md     one file per video course
    resources/<resource-id>.md one file per other homepage card / tool page

Usage:
    pip install -r ../requirements.txt
    python scraper.py                 # live scrape, 1 s between requests
    python scraper.py --cache .cache  # keep raw responses on disk for re-runs
    python scraper.py --render-only   # rebuild the Markdown from index.json only

Rules it follows (same approach as ../scraper.py for video-tutor.net):
  * Keeps the site's order everywhere; never invents links.
  * Homepage card 01 "Matematik Videoları" is the course catalog. Hub entries
    (e.g. "Lise ve TYT-AYT") expand into their sub-courses. Each course page ->
    its lessons in order (grouped as on the page; exam-prep rows typed "exam")
    -> each lesson page -> every section heading and every YouTube video.
    youtu.be links and embeds become https://www.youtube.com/watch?v=VIDEO_ID;
    playlists stay playlist URLs. A lesson page that links to a further
    buders.com page is followed one level deeper; links to pages already in
    the index are kept as cross-references.
  * Homepage cards 02-09 and the tools bar: every link in order with its text;
    a buders.com page is followed one level deeper only if it lists videos.
  * Vague or empty video titles ("Soru 1", "Video 2", "") -> real title from
    YouTube oEmbed; both "title" (real) and "page_label" (original) are kept.
  * Skips About / Services / Staff / Contact, the login-only community pages
    (Sözlük, Duvar, Satranç), the assistant, the theme switch, the privacy
    policy and ads.
  * One request per second (site + YouTube). Errors are logged and recorded in
    index.json["errors"]; the run continues.
  * If buders.com or youtube.com is unreachable, it stops (exit code 2) without
    writing anything.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import logging
import re
import sys
import time
import unicodedata
import urllib.robotparser
from pathlib import Path
from urllib.parse import parse_qs, urlencode, urljoin, urlparse

import requests
from bs4 import BeautifulSoup, Comment, Tag

SITE = "https://www.buders.com"
HOME = SITE + "/index.html"
OEMBED = "https://www.youtube.com/oembed"
USER_AGENT = "Mozilla/5.0 (compatible; buders-video-index-scraper/1.0)"

# Page chrome removed before parsing (menus, breadcrumbs, table of contents,
# the shared tools bar, footers and ad slots).
CHROME = [
    "script", "style", "noscript", "svg", "header", "nav", "footer", ".breadcrumb",
    ".toc-wrap", ".toc", ".tools-bar", ".tools", ".ad_unit", ".adsense_ads",
    ".ad-wrapper", "#reklam-testi", ".site-header",
]
# Navigation-only links inside content (back / previous / next / menu pills).
NAV_CLASSES = {"pill", "chip", "navpill", "nav-btn", "back-link", "logo", "tool-btn",
               "toc-btn", "pill-link"}
# Pages that are never part of the index (homepage "skip" list, login, legal).
SKIP_PATH = re.compile(
    r"(buders_hakkimizda|buders_hizmetlerimiz|buders_kadromuz|buders_iletisim|"
    r"buders_gizlilik_politikasi|index_light|buders_asistan|/buders_sozluk/|/duvar/|"
    r"/satranc/|giris\.php|login|logout|kayit\.php|uye_ol)",
    re.I,
)
SKIP_HOSTS = ("googlesyndication.com", "doubleclick.net", "googleadservices.com")
# Course-page links that are extras rather than lessons (quiz buttons, formula
# sheets, practice-exam cards, interactive labs).
EXTRA_CLASS = re.compile(r"(formula|deneme|quiz|qb-|lab-|banner|cta|res-btn|daily|spotlight)")
HEADING_CLASS = re.compile(
    r"(^|-)(group-label|section-label|section-head|section-title|exam-header)$")
HEADING_TEXT_CLASS = re.compile(r"-(text|title)$")
FILE_EXT = re.compile(r"\.(pdf|png|jpe?g|gif|webp|svg|zip|rar|docx?|xlsx?|pptx?|mp4|mp3)$", re.I)
EXAM_WORDS = re.compile(r"\b(vize|final|sinav|deneme|prova|cikmis|cikabilecek|exam|midterm)")
# Words that, on their own (plus numbers/punctuation), make a title "vague".
VAGUE_WORDS = {
    "video", "videos", "videosu", "part", "bolum", "kisim", "parca", "soru", "sorular",
    "sorulari", "ornek", "ornekler", "cozum", "cozumu", "cozumler", "izle", "ders",
    "devam", "test", "watch", "lesson", "example", "examples", "question", "questions",
    "problem", "problems", "review", "more", "tekrar", "ek", "the", "of", "and", "ve",
    "ile", "here", "link", "click", "basla", "coz", "full", "tam", "pdf", "ac", "indir",
    "oku", "open", "download", "git", "goster",
}
TR = str.maketrans("çğıöşüÇĞİÖŞÜâîûÂÎÛ", "cgiosuCGIOSUaiuAIU")

log = logging.getLogger("buders")


class NetworkBlocked(RuntimeError):
    """buders.com or youtube.com cannot be reached."""


# --------------------------------------------------------------------------- #
# HTTP
# --------------------------------------------------------------------------- #
class Fetcher:
    """requests.Session wrapper: global delay, retries, optional disk cache."""

    def __init__(self, delay: float = 1.0, cache_dir: Path | None = None):
        self.delay = delay
        self.cache_dir = cache_dir
        if cache_dir:
            cache_dir.mkdir(parents=True, exist_ok=True)
        self.session = requests.Session()
        self.session.headers.update({"User-Agent": USER_AGENT, "Accept-Language": "tr,en"})
        self._last = 0.0
        self.requests_made = 0
        self.errors: list[dict] = []
        self._memo: dict[tuple, object] = {}
        self.robots: urllib.robotparser.RobotFileParser | None = None
        self.consecutive_failures = 0

    def _wait(self) -> None:
        gap = time.monotonic() - self._last
        if gap < self.delay:
            time.sleep(self.delay - gap)
        self._last = time.monotonic()

    def _cache_path(self, kind: str, url: str) -> Path | None:
        if not self.cache_dir:
            return None
        return self.cache_dir / f"{kind}-{hashlib.sha1(url.encode()).hexdigest()}.json"

    def error(self, url: str, message: str, context: str = "") -> None:
        log.error("%s: %s%s", url, message, f" ({context})" if context else "")
        self.errors.append({"url": url, "error": message, "context": context})

    def _request(self, url: str, **kw) -> requests.Response:
        last_exc: Exception | None = None
        for attempt in range(3):
            self._wait()
            self.requests_made += 1
            try:
                resp = self.session.get(url, timeout=30, **kw)
            except requests.exceptions.ProxyError as exc:
                raise NetworkBlocked(f"{url}: blocked by proxy ({exc})") from exc
            except requests.RequestException as exc:
                last_exc = exc
                log.warning("%s: %s (attempt %d/3)", url, exc, attempt + 1)
                time.sleep(2 * (attempt + 1))
                continue
            if resp.status_code >= 500 or resp.status_code == 429:
                last_exc = requests.HTTPError(f"HTTP {resp.status_code}")
                log.warning("%s: HTTP %s (attempt %d/3)", url, resp.status_code, attempt + 1)
                time.sleep(2 * (attempt + 1))
                continue
            self.consecutive_failures = 0
            return resp
        self.consecutive_failures += 1
        if self.consecutive_failures >= 5:
            raise NetworkBlocked(f"5 requests in a row failed; last: {url}: {last_exc}")
        raise last_exc or RuntimeError("request failed")

    def load_robots(self) -> None:
        rp = urllib.robotparser.RobotFileParser()
        try:
            resp = self._request(SITE + "/robots.txt")
            rp.parse(resp.text.splitlines() if resp.ok else [])
        except NetworkBlocked:
            raise
        except Exception as exc:  # noqa: BLE001
            log.warning("robots.txt unavailable: %s", exc)
            rp.parse([])
        self.robots = rp

    def allowed(self, url: str) -> bool:
        return self.robots is None or self.robots.can_fetch(USER_AGENT, url)

    def get_html(self, url: str, context: str = "") -> str | None:
        """Return page HTML or None (error recorded)."""
        key = ("html", url)
        if key in self._memo:
            return self._memo[key]  # type: ignore[return-value]
        cpath = self._cache_path("html", url)
        if cpath and cpath.exists():
            html = json.loads(cpath.read_text())["body"]
            self._memo[key] = html
            return html
        html = None
        if not self.allowed(url):
            self.error(url, "disallowed by robots.txt", context)
        else:
            try:
                resp = self._request(url)
                if resp.status_code != 200:
                    self.error(url, f"HTTP {resp.status_code}", context)
                elif "html" not in resp.headers.get("Content-Type", "html"):
                    self.error(url, f"not an HTML page ({resp.headers.get('Content-Type')})",
                               context)
                else:
                    resp.encoding = resp.encoding if resp.encoding and \
                        resp.encoding.lower() != "iso-8859-1" else "utf-8"
                    html = resp.text
            except NetworkBlocked:
                raise
            except Exception as exc:  # noqa: BLE001
                self.error(url, str(exc), context)
        if cpath and html is not None:
            cpath.write_text(json.dumps({"url": url, "body": html}))
        self._memo[key] = html
        return html

    def oembed_title(self, video_url: str, context: str = "") -> str | None:
        key = ("oembed", video_url)
        if key in self._memo:
            return self._memo[key]  # type: ignore[return-value]
        cpath = self._cache_path("oembed", video_url)
        if cpath and cpath.exists():
            title = json.loads(cpath.read_text())["title"]
            self._memo[key] = title
            return title
        title = None
        try:
            resp = self._request(OEMBED, params={"url": video_url, "format": "json"})
            if resp.status_code == 200:
                title = resp.json().get("title")
            else:
                self.error(video_url, f"oEmbed HTTP {resp.status_code}", context)
        except NetworkBlocked:
            raise
        except Exception as exc:  # noqa: BLE001
            self.error(video_url, f"oEmbed failed: {exc}", context)
        if cpath and title is not None:
            cpath.write_text(json.dumps({"url": video_url, "title": title}))
        self._memo[key] = title
        return title


def preflight(fetcher: Fetcher) -> None:
    """Stop early if either required site is unreachable."""
    checks = [
        (HOME, "buders.com"),
        (OEMBED + "?" + urlencode({"url": "https://www.youtube.com/watch?v=jNQXAC9IVRw",
                                   "format": "json"}), "youtube.com"),
    ]
    for url, name in checks:
        try:
            fetcher._wait()
            fetcher.requests_made += 1
            resp = fetcher.session.get(url, timeout=30)
        except requests.RequestException as exc:
            raise NetworkBlocked(f"{name} unreachable: {exc}") from exc
        if resp.status_code != 200:
            raise NetworkBlocked(f"{name} answered HTTP {resp.status_code} ({url})")


# --------------------------------------------------------------------------- #
# Text / URL helpers
# --------------------------------------------------------------------------- #
YT_ID = re.compile(r"^[A-Za-z0-9_-]{11}$")


def clean(text: str | None) -> str:
    return re.sub(r"[\s\u200b\u200c\u200d\ufeff\xa0]+", " ", text or "").strip()


def fold(text: str) -> str:
    """ASCII-fold Turkish letters and lower-case (for keyword matching / slugs)."""
    return (text or "").translate(TR).lower()


def slugify(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", fold(text)).strip("-")


def strip_decor(text: str) -> str:
    """Drop arrows / play markers / button words / leading emoji used as decoration."""
    t = clean(text)
    while t and (unicodedata.category(t[0]) in ("So", "Sk", "Mn", "Cf") or t[0] in "▶►✦→"):
        t = t[1:].lstrip()
    t = re.sub(r"\s+[–-]\s*(izle|başla|basla)$", "", t, flags=re.I)
    t = re.sub(r"\s*(▶|►|→|↗|✦|›|»)\s*(izle|başla|basla|çöz|coz|oku|oyna)?\s*$", "", t, flags=re.I)
    t = re.sub(r"\s*[-=–—]{2,}\s*>*\s*$", "", t)
    return t.strip(" -–—:·")


def host_of(url: str) -> str:
    h = urlparse(url).netloc.lower().split(":")[0]
    return h[4:] if h.startswith("www.") else h


def is_site(url: str) -> bool:
    return host_of(url) == "buders.com"


def canonical(url: str) -> str:
    """https://www.buders.com/<path>[?query] for site URLs (no fragment)."""
    u = urlparse(url)
    if not is_site(url):
        return url.split("#")[0] if u.fragment else url
    path = u.path or "/"
    if path == "/":
        path = "/index.html"
    return SITE + path + (f"?{u.query}" if u.query else "")


def site_key(url: str) -> str:
    u = urlparse(canonical(url))
    return u.path + (f"?{u.query}" if u.query else "")


def youtube_info(url: str) -> dict | None:
    """Classify a YouTube URL -> {'kind','video_id'|'list_id','url'} or None."""
    u = urlparse(url)
    host = host_of(url)
    if host.startswith("m."):
        host = host[2:]
    if host not in ("youtube.com", "youtu.be", "youtube-nocookie.com", "music.youtube.com"):
        return None
    qs = parse_qs(u.query)
    path = u.path
    vid = None
    if host == "youtu.be":
        vid = path.strip("/").split("/")[0]
    elif path == "/watch":
        vid = (qs.get("v") or [None])[0]
    else:
        m = re.match(r"^/(embed|v|shorts|live|e)/([^/?#]+)", path)
        if m and m.group(2) != "videoseries":
            vid = m.group(2)
    if vid and YT_ID.match(vid):
        out = "https://www.youtube.com/watch?v=" + vid
        t = (qs.get("t") or qs.get("start") or [None])[0]
        if t:
            out += "&t=" + t
        info = {"kind": "video", "video_id": vid, "url": out}
        lst = (qs.get("list") or [None])[0]
        if lst:
            info["list_id"] = lst
        return info
    lst = (qs.get("list") or [None])[0]
    if lst and (path in ("/playlist", "/embed/videoseries") or path.startswith("/embed")):
        return {"kind": "playlist", "list_id": lst,
                "url": "https://www.youtube.com/playlist?list=" + lst}
    return {"kind": "youtube-other", "url": url}


def skip_url(url: str) -> bool:
    if any(h in host_of(url) for h in SKIP_HOSTS):
        return True
    return is_site(url) and bool(SKIP_PATH.search(urlparse(url).path))


def is_vague(text: str) -> bool:
    words = re.findall(r"[a-z]+", fold(text))
    return not [w for w in words if w not in VAGUE_WORDS]


def classify(url: str, info: dict | None) -> str:
    if info:
        return {"video": "video", "playlist": "playlist"}.get(info["kind"], "youtube")
    if urlparse(url).path.lower().endswith(".pdf"):
        return "pdf"
    return "page" if is_site(url) else "link"


def numbered(value: str | None) -> int | None:
    return int(value) if value and re.fullmatch(r"\d{1,3}", value) else None


# --------------------------------------------------------------------------- #
# HTML -> ordered blocks
# --------------------------------------------------------------------------- #
def _first_by_class(a: Tag, pattern: re.Pattern) -> str:
    for el in a.find_all(True):
        if any(pattern.search(c) for c in el.get("class") or []):
            text = clean(el.get_text(" "))
            if text:
                return text
    return ""


TITLE_CLASS = re.compile(r"(^|-)(title|name)$|-text$")
SUB_CLASS = re.compile(r"(^|-)(sub|desc)$")
NUM_CLASS = re.compile(r"(^|-)num$")
MARK_CLASS = re.compile(r"(btn|play|arrow|cta|icon|badge|tag|eyebrow|label|foot|sym|meta)")


def context_text(a: Tag) -> str:
    """Text next to a bare link (e.g. "Video 1: Limit Soruları-1 – <a>İzle</a>")."""
    node = a.parent
    for _ in range(3):
        if node is None or node.name in ("body", "html") or len(node.find_all("a")) > 3:
            break
        parts = [str(t) for t in node.find_all(string=True)
                 if not isinstance(t, Comment) and t.find_parent("a") is None
                 and t.parent.name not in ("script", "style")]
        text = strip_decor(clean(" ".join(parts)))
        if len(text) > 160:
            break
        if text:
            return text.rstrip(" –-:")
        node = node.parent
    return ""


def card_info(a: Tag, base: str) -> dict:
    """Title / subtitle / number / label of a link card, plus its URL."""
    href = a.get("href") or ""
    url = canonical(urljoin(base, href.strip())) if href else ""
    full = clean(a.get_text(" "))
    title = _first_by_class(a, TITLE_CLASS)
    sub = _first_by_class(a, SUB_CLASS)
    num = _first_by_class(a, NUM_CLASS)
    # label = the card's text without buttons, icons, badges and arrows
    copy = BeautifulSoup(str(a), "html.parser").a
    marker = ""
    for el in copy.find_all(True):
        if el.attrs is None:  # inside an element removed just before
            continue
        if any(MARK_CLASS.search(c) for c in el.get("class") or []):
            if not marker and "icon" in " ".join(el.get("class") or []):
                marker = clean(el.get_text(" "))
            el.decompose()
    label = strip_decor(clean(copy.get_text(" "))) or strip_decor(full)
    has_title = bool(title)
    if not has_title and is_vague(label):
        ctx = context_text(a)
        if ctx:
            label = f"{ctx} – {label}" if label else ctx
    if not title:
        title = label
        if num and title.startswith(num + " "):
            title = title[len(num) + 1:]
    m = re.search(r"(▶|✦)\s*$", full)
    if m:
        marker = m.group(1)
    return {"url": url, "href": href, "title": strip_decor(title), "sub": sub, "num": num,
            "label": label, "full": full, "marker": marker,
            "classes": a.get("class") or []}


def page_blocks(html: str, url: str) -> tuple[str, list[dict]]:
    """Return (page title, blocks) in document order, page chrome removed.

    Block: {"type": "heading", "text"} | {"type": "link", ...card_info} |
           {"type": "iframe", "src"}
    """
    soup = BeautifulSoup(html, "html.parser")
    for sel in CHROME:
        for el in soup.select(sel):
            el.decompose()
    body = soup.body or soup
    title = ""
    blocks: list[dict] = []

    def walk(node: Tag) -> None:
        nonlocal title
        for el in node.children:
            if not isinstance(el, Tag):
                continue
            classes = el.get("class") or []
            if el.name == "a":
                href = (el.get("href") or "").strip()
                if not href or href.startswith(("#", "mailto:", "tel:", "javascript:")):
                    continue
                if NAV_CLASSES & set(classes):
                    continue
                blocks.append({"type": "link", **card_info(el, url)})
                continue
            if el.name == "iframe":
                src = el.get("src") or el.get("data-src") or ""
                if src:
                    blocks.append({"type": "iframe", "src": urljoin(url, src)})
                continue
            if el.name == "h1":
                if not title:
                    title = clean(el.get_text(" "))
                    continue
            if el.name in ("h1", "h2", "h3") or any(HEADING_CLASS.search(c) for c in classes):
                text_el = next((d for d in el.find_all(True) if any(
                    HEADING_TEXT_CLASS.search(c) for c in d.get("class") or [])), el)
                text = clean(text_el.get_text(" "))
                if text and not el.find("a"):
                    blocks.append({"type": "heading", "text": strip_decor(text) or text})
                    continue
            walk(el)

    walk(body)
    return title, blocks


# --------------------------------------------------------------------------- #
# Scraper
# --------------------------------------------------------------------------- #
class Scraper:
    def __init__(self, fetcher: Fetcher):
        self.f = fetcher
        self.course_urls: dict[str, str] = {}     # site key -> course id
        self.chapter_urls: dict[str, str] = {}    # site key -> chapter id
        self.resource_urls: dict[str, str] = {}   # site key -> resource id
        self.home_urls: set[str] = set()          # homepage, catalog, hub pages
        self.oembed_lookups = 0
        self.used_course_ids: set[str] = set()

    # -- shared ----------------------------------------------------------- #
    def ref_for(self, url: str) -> str | None:
        key = site_key(url)
        if key in self.home_urls:
            return "home"
        return (self.chapter_urls.get(key) or self.course_urls.get(key)
                or self.resource_urls.get(key))

    def video_entry(self, info: dict, card: dict, context: str) -> dict:
        title = card.get("title", "") if card else ""
        entry: dict = {"id": None, "title": title,
                       "page_label": card.get("label", "") if card else "",
                       "url": info["url"]}
        if card and card.get("sub") and card["sub"] != title:
            entry["subtitle"] = card["sub"]
        if card and card.get("num"):
            entry["number"] = card["num"]
        if info["kind"] == "playlist":
            entry["type"] = "playlist"
        if info["kind"] == "video" and (not title or is_vague(title)):
            real = self.f.oembed_title(info["url"].split("&t=")[0], context)
            self.oembed_lookups += 1
            if real:
                entry["title"] = real
                entry["title_source"] = "youtube-oembed"
            else:
                entry["title"] = title or entry["page_label"] or None
        return entry

    def parse_sections(self, url: str, html: str, context: str, *, follow_nested: bool,
                       own_id: str | None = None) -> list[dict]:
        """Sections of a lesson page, in page order.

        [{"title", "videos": [...], "links": [...]?, "source_url"?}]
        """
        _, blocks = page_blocks(html, url)
        sections: list[dict] = [{"title": None, "videos": []}]

        def current() -> dict:
            return sections[-1]

        for b in blocks:
            if b["type"] == "heading":
                cur = current()
                if cur["title"] is None and not cur["videos"] and not cur.get("links"):
                    cur["title"] = b["text"]
                else:
                    sections.append({"title": b["text"], "videos": []})
                continue
            if b["type"] == "iframe":
                info = youtube_info(b["src"])
                if info and info["kind"] in ("video", "playlist"):
                    current()["videos"].append(self.video_entry(info, {}, context))
                continue
            link = b
            target = link["url"]
            if not target or skip_url(target):
                continue
            info = youtube_info(target)
            if info and info["kind"] in ("video", "playlist"):
                current()["videos"].append(self.video_entry(info, link, context))
                continue
            label = link["label"] or link["title"]
            if not label:
                continue  # image-only link
            if is_site(target):
                if site_key(target) == site_key(url):
                    continue
                ref = self.ref_for(target)
                if ref == own_id:
                    continue
                entry = {"title": link["title"] or label, "page_label": label, "url": target}
                if FILE_EXT.search(urlparse(target).path):
                    entry["kind"] = classify(target, None)
                if ref or not follow_nested or entry.get("kind"):
                    if ref:
                        entry["ref"] = ref
                    current().setdefault("links", []).append(entry)
                    continue
                nested_html = self.f.get_html(target, f"{context} > {label}")
                if nested_html is None:
                    entry["error"] = "page could not be loaded"
                    current().setdefault("links", []).append(entry)
                    continue
                nested = self.parse_sections(target, nested_html, f"{context} > {label}",
                                             follow_nested=False, own_id=own_id)
                nested = [s for s in nested if s["videos"] or s.get("links")]
                if not any(s["videos"] for s in nested):
                    current().setdefault("links", []).append(entry)
                    continue
                parent_title = current()["title"]
                name = link["title"] or label
                for i, s in enumerate(nested):
                    sub = s["title"]
                    s["title"] = f"{name} › {sub}" if sub and (i or not _same_topic(sub, name)) \
                        else name
                    s["source_url"] = target
                    s["parent_section"] = parent_title
                    sections.append(s)
                sections.append({"title": parent_title, "videos": [], "continued": True})
                continue
            # external, non-YouTube link inside the lesson content: kept as a link
            current().setdefault("links", []).append(
                {"title": link["title"] or label, "page_label": label, "url": target})
        return [s for s in sections if s["videos"] or s.get("links")]

    # -- homepage --------------------------------------------------------- #
    def parse_home(self) -> dict:
        html = self.f.get_html(HOME, "homepage")
        if html is None:
            raise NetworkBlocked("could not load the buders.com homepage")
        soup = BeautifulSoup(html, "html.parser")
        cards = []
        for a in soup.select("main a, .grid a.card"):
            info = card_info(a, HOME)
            if not info["url"] or skip_url(info["url"]):
                continue
            if any(c["url"] == info["url"] for c in cards):
                continue
            cards.append({"number": info["num"], "title": info["title"],
                          "description": info["sub"], "url": info["url"]})
        tools = []
        for a in soup.select(".tools-bar a, .tools a"):
            info = card_info(a, HOME)
            if not info["url"] or skip_url(info["url"]):
                continue
            tools.append({"title": strip_decor(re.sub(r"^\W+", "", info["label"])),
                          "url": info["url"]})
        hero = soup.select_one("h1")
        self.home_urls.add(site_key(HOME))
        return {"title": clean(hero.get_text(" ")) if hero else "", "cards": cards,
                "tools": tools}

    # -- catalog / courses ------------------------------------------------ #
    def course_id(self, url: str, modular: bool) -> str:
        base = Path(urlparse(url).path).stem
        base = re.sub(r"(_matematik)?_videolari$|_giris$|_fasikul$", "", base)
        cid = slugify(base.replace(".", "-")) or "course"
        if modular:
            cid += "-moduler"
        n, out = 1, cid
        while out in self.used_course_ids:
            n += 1
            out = f"{cid}-{n}"
        self.used_course_ids.add(out)
        return out

    def parse_catalog(self, url: str) -> tuple[dict, list[dict]]:
        """Card 01: the list of video courses. Returns (catalog, courses)."""
        html = self.f.get_html(url, "catalog")
        if html is None:
            return {"title": "Matematik Videoları", "url": url, "entries": [],
                    "error": "page could not be loaded"}, []
        self.home_urls.add(site_key(url))
        title, blocks = page_blocks(html, url)
        catalog = {"title": title, "url": url, "entries": [], "tools": []}
        for a in BeautifulSoup(html, "html.parser").select(".tools-bar a, .tools a"):
            info = card_info(a, url)
            if info["url"] and not skip_url(info["url"]):
                catalog["tools"].append({"title": strip_decor(info["label"]), "url": info["url"]})
        courses: list[dict] = []
        for b in blocks:
            if b["type"] != "link" or not b["url"] or skip_url(b["url"]):
                continue
            entry_title = strip_decor(b["title"])
            modular = b["marker"] == "✦"
            if not is_site(b["url"]):
                catalog["entries"].append({"title": entry_title, "url": b["url"], "kind": "link"})
                continue
            entry, new = self.build_entry(entry_title, b["url"], modular, group=None)
            catalog["entries"].append(entry)
            courses += new
        return catalog, courses

    def build_entry(self, title: str, url: str, modular: bool, group: str | None,
                    depth: int = 0) -> tuple[dict, list[dict]]:
        """A catalog entry: a course, or a hub that lists sub-courses."""
        html = self.f.get_html(url, f"course {title}")
        if html is None:
            cid = self.course_id(url, modular)
            course = {"id": cid, "title": title, "url": url, "modular": modular,
                      "chapters": [], "error": "page could not be loaded"}
            if group:
                course["group"] = group
            self.course_urls[site_key(url)] = cid
            return {"title": title, "url": url, "kind": "course", "course_id": cid,
                    "modular": modular}, [course]
        page_title, blocks = page_blocks(html, url)
        hubs = [b for b in blocks if b["type"] == "link" and "dest-card" in b["classes"]]
        if hubs and depth < 2:
            self.home_urls.add(site_key(url))
            log.info("Hub: %s (%d sub-courses)", title, len(hubs))
            entry = {"title": title, "url": url, "kind": "group", "page_title": page_title,
                     "courses": [], "links": []}
            courses: list[dict] = []
            for b in blocks:
                if b["type"] != "link" or not b["url"] or skip_url(b["url"]):
                    continue
                if "dest-card" in b["classes"] and is_site(b["url"]):
                    sub_title = b["title"]
                    sub_entry, new = self.build_entry(sub_title, b["url"], modular,
                                                      group=title, depth=depth + 1)
                    entry["courses"].append(sub_entry)
                    courses += new
                else:
                    entry["links"].append(self._plain_link(b))
            return entry, courses
        cid = self.course_id(url, modular)
        self.course_urls[site_key(url)] = cid
        log.info("Course: %s -> %s", title, cid)
        course = {"id": cid, "title": title, "page_title": page_title, "url": url,
                  "modular": modular}
        if group:
            course["group"] = group
        course["chapters"], course["links"] = self.parse_course_page(cid, url, blocks)
        if not course["links"]:
            del course["links"]
        return {"title": title, "url": url, "kind": "course", "course_id": cid,
                "modular": modular}, [course]

    def _plain_link(self, b: dict) -> dict:
        info = youtube_info(b["url"])
        item = {"title": b["title"] or b["label"], "page_label": b["label"], "url": b["url"],
                "kind": classify(b["url"], info)}
        if b.get("sub"):
            item["subtitle"] = b["sub"]
        return item

    def parse_course_page(self, cid: str, url: str, blocks: list[dict]) \
            -> tuple[list[dict], list[dict]]:
        chapters: list[dict] = []
        extras: list[dict] = []
        group = None
        exam_n = 0
        used: set[str] = set()
        for b in blocks:
            if b["type"] == "heading":
                group = b["text"]
                continue
            if b["type"] != "link" or not b["url"] or skip_url(b["url"]):
                continue
            classes = " ".join(b["classes"])
            if EXTRA_CLASS.search(classes) or not (b["title"] or b["label"]):
                extras.append({**self._plain_link(b), **({"group": group} if group else {})})
                continue
            title = b["title"] or b["label"]
            is_exam = "exam" in b["classes"] or bool(EXAM_WORDS.search(fold(title)))
            ch: dict = {"id": None, "type": "exam" if is_exam else "chapter"}
            num = numbered(b["num"])
            if num is not None:
                ch["number"] = num
            if is_exam:
                exam_n += 1
                ch["id"] = f"{cid}-exam{exam_n}"
            else:
                n = num if num is not None else sum(1 for c in chapters
                                                    if c["type"] == "chapter") + 1
                cand = f"{cid}-ch{n:02d}"
                k = 2
                while cand in used:
                    cand = f"{cid}-ch{n:02d}-{k}"
                    k += 1
                ch["id"] = cand
            used.add(ch["id"])
            ch["title"] = title
            if b["sub"] and b["sub"] != title:
                ch["subtitle"] = b["sub"]
            if b["num"]:
                ch["page_number"] = b["num"]
            ch["page_label"] = b["label"]
            if group:
                ch["group"] = group
            ch["url"] = b["url"]
            ch["sections"] = []
            chapters.append(ch)
        return chapters, extras

    def fill_chapter(self, course: dict, ch: dict) -> None:
        url = ch["url"]
        ctx = f"{course['id']} / {ch.get('page_number', '')} {ch['title']}"
        info = youtube_info(url)
        if info and info["kind"] in ("video", "playlist"):
            ch["sections"] = [{"title": None, "videos": [self.video_entry(
                info, {"title": ch["title"], "label": ch["page_label"]}, ctx)]}]
        elif not is_site(url):
            self.f.error(url, "lesson link leaves buders.com; not followed", ctx)
            ch["error"] = "external link"
        elif site_key(url) in self.course_urls and self.course_urls[site_key(url)] != course["id"]:
            ch["see_course"] = self.course_urls[site_key(url)]
        else:
            html = self.f.get_html(url, ctx)
            if html is None:
                ch["error"] = "page could not be loaded"
            else:
                ch["sections"] = self.parse_sections(url, html, ctx, follow_nested=True,
                                                     own_id=ch["id"])
        n = 0
        for s in ch["sections"]:
            for v in s["videos"]:
                n += 1
                v["id"] = f"{ch['id']}-v{n:02d}"

    def scrape_courses(self, courses: list[dict], only: set[str] | None) -> None:
        for course in courses:
            for ch in course["chapters"]:
                if is_site(ch["url"]) and site_key(ch["url"]) not in self.course_urls:
                    self.chapter_urls.setdefault(site_key(ch["url"]), ch["id"])
        for course in courses:
            if only and course["id"] not in only:
                course["skipped"] = True
                continue
            log.info("Course %s (%d lessons)", course["title"], len(course["chapters"]))
            for ch in course["chapters"]:
                self.fill_chapter(course, ch)
            course["counts"] = course_counts(course)
            log.info("  %s: %s", course["id"], course["counts"])

    # -- resources -------------------------------------------------------- #
    def scrape_resource(self, rid: str, title: str, url: str, number: str | None,
                        description: str | None, group: str) -> dict:
        log.info("Resource: %s", title)
        res: dict = {"id": rid, "title": title, "url": url, "group": group, "items": []}
        if number:
            res["number"] = number
        if description:
            res["description"] = description
        if not is_site(url):
            res["external"] = True
            return res
        html = self.f.get_html(url, f"resource {rid}")
        if html is None:
            res["error"] = "page could not be loaded"
            return res
        page_title, blocks = page_blocks(html, url)
        if page_title:
            res["page_heading"] = page_title
        heading = None
        n = 0
        for b in blocks:
            if b["type"] == "heading":
                heading = b["text"]
                continue
            if b["type"] == "iframe":
                info = youtube_info(b["src"])
                if not info or info["kind"] not in ("video", "playlist"):
                    continue
                n += 1
                item = {"id": f"{rid}-i{n:02d}", **self.video_entry(info, {}, rid)}
                item["kind"] = info["kind"]
                if heading:
                    item["section"] = heading
                res["items"].append(item)
                continue
            if not b["url"] or skip_url(b["url"]):
                continue
            label = b["label"] or b["title"]
            if not label:
                continue  # image-only link
            n += 1
            info = youtube_info(b["url"])
            item = {"id": f"{rid}-i{n:02d}", "title": b["title"] or label,
                    "page_label": label, "url": b["url"], "kind": classify(b["url"], info)}
            if b["sub"] and b["sub"] != item["title"]:
                item["subtitle"] = b["sub"]
            if info and info["kind"] == "video":
                item["video_id"] = info["video_id"]
                item["watch_url"] = info["url"]
                if is_vague(item["title"]):
                    real = self.f.oembed_title(info["url"].split("&t=")[0], rid)
                    self.oembed_lookups += 1
                    if real:
                        item["title"], item["title_source"] = real, "youtube-oembed"
            elif info and info["kind"] == "playlist":
                item["playlist_id"] = info["list_id"]
            if heading:
                item["section"] = heading
            if is_site(b["url"]):
                ref = self.ref_for(b["url"])
                if ref:
                    item["ref"] = ref
                elif site_key(b["url"]) != site_key(url) and \
                        not FILE_EXT.search(urlparse(b["url"]).path):
                    self._maybe_follow(item, b["url"], label, rid)
            res["items"].append(item)
        return res

    def _maybe_follow(self, item: dict, url: str, label: str, rid: str) -> None:
        """Follow a buders.com page one level only if it lists videos."""
        html = self.f.get_html(url, f"{rid} > {label}")
        if html is None:
            item["error"] = "page could not be loaded"
            return
        sections = [s for s in self.parse_sections(url, html, f"{rid} > {label}",
                                                   follow_nested=False) if s["videos"]]
        if not sections:
            item["lists_videos"] = False
            return
        n = 0
        for s in sections:
            s.pop("links", None)
            for v in s["videos"]:
                n += 1
                v["id"] = f"{item['id']}-v{n:02d}"
        item["lists_videos"] = True
        item["sections"] = sections


def _same_topic(a: str, b: str) -> bool:
    wa = set(re.findall(r"[a-z0-9]+", fold(a)))
    wb = set(re.findall(r"[a-z0-9]+", fold(b)))
    return bool(wa) and wa <= wb | {"videolari", "videolar", "dersler", "konular"}


def course_counts(course: dict) -> dict:
    chapters = [c for c in course["chapters"] if c["type"] == "chapter"]
    exams = [c for c in course["chapters"] if c["type"] == "exam"]
    videos = [v for c in course["chapters"] for s in c["sections"] for v in s["videos"]]
    return {
        "chapters": len(chapters),
        "exams": len(exams),
        "videos": sum(1 for v in videos if v.get("type") != "playlist"),
        "playlists": sum(1 for v in videos if v.get("type") == "playlist"),
        "unique_videos": len({v["url"].split("&")[0] for v in videos
                              if v.get("type") != "playlist"}),
    }


# --------------------------------------------------------------------------- #
# Markdown (Turkish, like the site)
# --------------------------------------------------------------------------- #
def md_escape(text: str) -> str:
    return re.sub(r"([\\`*_\[\]<>|])", r"\\\1", text or "")


def anchor(aid: str) -> str:
    return f'<a id="{aid}"></a>'


def chapter_heading(ch: dict) -> str:
    num = ch.get("page_number")
    return f"{num} · {ch['title']}" if num else ch["title"]


def section_heading(s: dict) -> str | None:
    if not s.get("title"):
        return None
    return f"{s['title']} (devamı)" if s.get("continued") else s["title"]


def video_line(v: dict) -> str:
    title = v.get("title") or f"Başlıksız video ({v['url']})"
    num = f"**{md_escape(v['number'])}** · " if v.get("number") else ""
    line = f"- {num}[{md_escape(title)}]({v['url']})"
    if v.get("subtitle"):
        line += f" — *{md_escape(v['subtitle'])}*"
    if v.get("title_source") == "youtube-oembed":
        label = v.get("page_label") or ""
        line += f" · sayfadaki etiket: “{md_escape(label)}”" if label else \
            " · (sayfada etiket yok)"
    if v.get("type") == "playlist":
        line += " · *oynatma listesi*"
    return line


def count_text(k: dict) -> str:
    parts = [f"{k['chapters']} bölüm", f"{k['exams']} sınav", f"{k['videos']} video"]
    if k.get("playlists"):
        parts.append(f"{k['playlists']} oynatma listesi")
    return " · ".join(parts)


class Paths:
    """Where each id lives, for cross-reference links between files."""

    def __init__(self, data: dict):
        self.where: dict[str, str] = {}
        for c in data["courses"]:
            self.where[c["id"]] = f"courses/{c['id']}.md"
            for ch in c["chapters"]:
                self.where[ch["id"]] = f"courses/{c['id']}.md#{ch['id']}"
        for r in data["resources"]:
            self.where[r["id"]] = f"resources/{r['id']}.md"
        self.where["home"] = "README.md"

    def link(self, ref: str | None, fallback: str, here: str) -> str:
        """Relative link from file `here` (e.g. 'courses/x.md') to ref."""
        target = self.where.get(ref or "")
        if not target:
            return fallback
        path, _, frag = target.partition("#")
        if path == here:
            return f"#{frag}" if frag else "#"
        prefix = "../" if "/" in here else ""
        return f"{prefix}{path}" + (f"#{frag}" if frag else "")


def links_lines(links: list[dict], paths: Paths, here: str) -> list[str]:
    out = []
    for lk in links:
        target = paths.link(lk.get("ref"), lk["url"], here)
        label = lk.get("page_label") or lk["title"]
        text = f"↪ [{md_escape(lk['title'])}]({target})"
        if label and label != lk["title"]:
            text += f" — {md_escape(label)}"
        if lk.get("error"):
            text += f" · ⚠️ {lk['error']}"
        out.append(f"- {text}")
    return out


def course_md(course: dict, paths: Paths) -> str:
    here = f"courses/{course['id']}.md"
    k = course["counts"]
    out = [f"# {course['title']}", ""]
    meta = f"[← Ana sayfa](../README.md) · Kaynak: <{course['url']}>"
    if course.get("group"):
        meta += f" · Grup: {course['group']}"
    out += [meta, ""]
    if course.get("modular"):
        out += ["*Modüler konu anlatımı: ders sayfaları çoğunlukla yazılı içerik ve "
                "modüllerden oluşur.*", ""]
    out += [f"**{count_text(k)}**", "", "## İçindekiler", ""]
    group = object()
    for ch in course["chapters"]:
        if ch.get("group") != group:
            group = ch.get("group")
            if group:
                out += ["", f"**{md_escape(group)}**", ""]
        nv = sum(len(s["videos"]) for s in ch["sections"])
        mark = "📝 " if ch["type"] == "exam" else ""
        extra = f" — {nv} video" if nv else ""
        if ch.get("see_course"):
            extra = f" — bkz. [{ch['see_course']}]({ch['see_course']}.md)"
        if ch.get("error"):
            extra += f" — ⚠️ {ch['error']}"
        out.append(f"- {mark}[{md_escape(chapter_heading(ch))}](#{ch['id']}){extra}")
    if course.get("links"):
        out += ["", "**Diğer bağlantılar**", ""]
        out += links_lines(course["links"], paths, here)
    out.append("")
    for ch in course["chapters"]:
        out += ["---", "", anchor(ch["id"]), "", f"## {md_escape(chapter_heading(ch))}", ""]
        kind = "Sınav hazırlığı" if ch["type"] == "exam" else "Ders"
        line = f"`{ch['id']}` · {kind} sayfası: <{ch['url']}>"
        if ch.get("subtitle"):
            line += f" · *{md_escape(ch['subtitle'])}*"
        out += [line, ""]
        if ch.get("see_course"):
            out += [f"Bu bölüm ayrı bir kurs: [{ch['see_course']}]({ch['see_course']}.md)", ""]
        if ch.get("error"):
            out += [f"⚠️ {ch['error']}", ""]
        if not ch["sections"] and not ch.get("see_course") and not ch.get("error"):
            out += ["*Bu sayfada YouTube videosu yok.*", ""]
        for s in ch["sections"]:
            if section_heading(s):
                out += [f"### {md_escape(section_heading(s))}", ""]
            if s.get("source_url"):
                out += [f"Kaynak: <{s['source_url']}>", ""]
            out += [video_line(v) for v in s["videos"]]
            if s["videos"]:
                out.append("")
            if s.get("links"):
                out += links_lines(s["links"], paths, here) + [""]
    out += ["---", "", "[← Ana sayfa](../README.md)", ""]
    return "\n".join(out)


KIND_TR = {"video": "YouTube videosu", "playlist": "YouTube oynatma listesi",
           "page": "sayfa", "pdf": "PDF", "youtube": "YouTube", "link": "bağlantı"}


def resource_md(res: dict, paths: Paths) -> str:
    here = f"resources/{res['id']}.md"
    out = [f"# {res['title']}", "", f"[← Ana sayfa](../README.md) · Kaynak: <{res['url']}>", ""]
    if res.get("description"):
        out += [f"*{md_escape(res['description'])}*", ""]
    if res.get("page_heading") and fold(res["page_heading"]) != fold(res["title"]):
        out += [f"Sayfa başlığı: **{md_escape(res['page_heading'])}**", ""]
    if res.get("error"):
        out += [f"⚠️ {res['error']}", ""]
    if res.get("external"):
        out += ["Bu bağlantı buders.com dışına gidiyor; içeriği taranmadı.", ""]
    section = object()
    n = 0
    for it in res["items"]:
        if it.get("section") != section:
            section = it.get("section")
            if section:
                out += ["", f"## {md_escape(section)}", ""]
            n = 0
        n += 1
        target = paths.link(it.get("ref"), it["url"], here)
        tag = KIND_TR.get(it.get("kind", "link"), "bağlantı")
        if it.get("kind") == "page" and it.get("lists_videos") is False:
            tag = "sayfa (video yok)"
        if it.get("ref"):
            tag = "dizindeki sayfa"
        if it.get("kind") == "link":
            tag = f"bağlantı ({host_of(it['url'])})"
        line = f"{n}. [{md_escape(it.get('title') or it['url'])}]({target}) — {tag}"
        if it.get("subtitle"):
            line += f" · *{md_escape(it['subtitle'])}*"
        if it.get("title_source") == "youtube-oembed":
            line += f" · sayfadaki etiket: “{md_escape(it.get('page_label', ''))}”"
        if it.get("error"):
            line += f" · ⚠️ {it['error']}"
        out.append(line)
        for s in it.get("sections", []):
            if s.get("title"):
                out.append(f"   - **{md_escape(s['title'])}**")
            out += ["     " + video_line(v) for v in s["videos"]]
    out += ["", "---", "", "[← Ana sayfa](../README.md)", ""]
    return "\n".join(out)


def readme_md(data: dict) -> str:
    by_id = {c["id"]: c for c in data["courses"]}
    home = data["home"]
    out = [
        "# BUders — Video Dizini",
        "",
        "[buders.com](https://www.buders.com/index.html) ana sayfasının temiz, tıklanabilir "
        "bir yansıması: her kurs, ders, sınav hazırlığı ve YouTube videosu, sitedeki sırayla.",
        "",
        f"*Son tarama: {data['scraped_at'][:10]} · makinece okunabilir ağaç: "
        "[`index.json`](index.json) · yeniden çalıştırma: `python buders/scraper.py`*",
        "",
    ]
    cat = data["catalog"]
    card1 = next((c for c in home["cards"] if c["url"] == cat["url"]), None)
    num = f"{card1['number']} · " if card1 and card1.get("number") else ""
    out += [f"## {num}{cat['title'] or 'Matematik Videoları'}", ""]
    if card1 and card1.get("description"):
        out += [f"*{md_escape(card1['description'])}*", ""]

    def course_item(cid: str) -> str:
        c = by_id.get(cid)
        if c is None or not c.get("counts"):
            return f"{cid} (taranmadı)"
        mark = " ✦" if c.get("modular") else ""
        counts = f" — {count_text(c['counts'])}" if c.get("counts") else ""
        return f"[{md_escape(c['title'])}](courses/{cid}.md){mark}{counts}"

    for i, e in enumerate(cat["entries"], 1):
        if e["kind"] == "course":
            out.append(f"{i}. {course_item(e['course_id'])}")
        elif e["kind"] == "group":
            out.append(f"{i}. **{md_escape(e['title'])}** ([sayfa]({e['url']}))")
            for sub in e["courses"]:
                if sub["kind"] == "course":
                    out.append(f"   - {course_item(sub['course_id'])}")
            for lk in e.get("links", []):
                out.append(f"   - ↪ [{md_escape(lk['title'])}]({lk['url']})")
        else:
            out.append(f"{i}. [{md_escape(e['title'])}]({e['url']})")
    out += ["", "✦ = modüler konu anlatımı (yazılı dersler)", ""]
    extra = [r for r in data["resources"] if r["group"] == "catalog-tool"]
    if extra:
        out += ["Bu sayfanın araç çubuğunda ayrıca:", ""]
        for r in extra:
            out.append(f"- [{md_escape(r['title'])}](resources/{r['id']}.md) — "
                       f"{len(r['items'])} bağlantı")
        out.append("")

    cards = [r for r in data["resources"] if r["group"] == "card"]
    tools = [r for r in data["resources"] if r["group"] == "tool"]
    if cards:
        out += ["## Diğer Bölümler", ""]
        for r in cards:
            nv = sum(len(s["videos"]) for it in r["items"] for s in it.get("sections", []))
            extra = f" (+{nv} video bağlı sayfalarda)" if nv else ""
            num = f"{r['number']} · " if r.get("number") else ""
            out.append(f"- {num}[{md_escape(r['title'])}](resources/{r['id']}.md) — "
                       f"{len(r['items'])} bağlantı{extra}")
        out.append("")
    if tools:
        out += ["## Araçlar ve Yazılar", ""]
        for r in tools:
            out.append(f"- [{md_escape(r['title'])}](resources/{r['id']}.md) — "
                       f"{len(r['items'])} bağlantı")
        out.append("")
    t = data["totals"]
    out += [
        "## Toplam",
        "",
        f"- Kurslar: {t['courses']} · dersler: {t['chapters']} · sınav hazırlıkları: {t['exams']}",
        f"- Kurs videoları: {t['videos']} ({t['unique_videos']} benzersiz)",
        f"- Diğer bölümlerdeki bağlantılar: {t['resource_items']}",
        "",
        "## Hakkında",
        "",
        "[`scraper.py`](scraper.py) (requests + BeautifulSoup) ile üretildi. Her kurs sayfasını, "
        "ardından her ders sayfasını ziyaret eder; bölüm başlıklarını ve YouTube videolarını "
        "sayfadaki sırayla kaydeder. youtu.be bağlantıları ve gömülü oynatıcılar "
        "`https://www.youtube.com/watch?v=VIDEO_ID` biçimine çevrilir. Başlığı belirsiz olan "
        "videoların (\"Soru 1\", boş vb.) gerçek başlığı YouTube oEmbed'den alınır; sayfadaki "
        "özgün etiket `page_label` olarak saklanır. Hakkımızda / Hizmetlerimiz / Kadromuz / "
        "İletişim sayfaları, giriş gerektiren Sözlük, Duvar ve Satranç, asistan, gizlilik "
        "politikası ve reklamlar dizine alınmaz.",
        "",
        "```bash",
        "pip install -r requirements.txt",
        "python buders/scraper.py      # saniyede ~1 istek",
        "```",
        "",
        "Tüm videolar ve içerik BUders'e aittir; bu klasör yalnızca bağlantıları listeler.",
        "",
    ]
    return "\n".join(out)


def write_markdown(out: Path, data: dict) -> None:
    (out / "courses").mkdir(parents=True, exist_ok=True)
    (out / "resources").mkdir(parents=True, exist_ok=True)
    paths = Paths(data)

    def write(path: Path, text: str) -> None:
        path.write_text(re.sub(r"\n{3,}", "\n\n", text))

    for c in data["courses"]:
        if c.get("counts"):
            write(out / "courses" / f"{c['id']}.md", course_md(c, paths))
    for r in data["resources"]:
        write(out / "resources" / f"{r['id']}.md", resource_md(r, paths))
    write(out / "README.md", readme_md(data))


# --------------------------------------------------------------------------- #
# Main
# --------------------------------------------------------------------------- #
def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", type=Path, default=Path(__file__).resolve().parent,
                    help="output directory (default: this script's folder)")
    ap.add_argument("--delay", type=float, default=1.0, help="seconds between requests")
    ap.add_argument("--cache", type=Path, default=None,
                    help="optional folder to cache raw responses (for quick re-runs)")
    ap.add_argument("--only", default="",
                    help="comma-separated course/resource ids to scrape (for testing)")
    ap.add_argument("--render-only", action="store_true",
                    help="rebuild the Markdown files from an existing index.json (no requests)")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args(argv)
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO,
                        format="%(asctime)s %(levelname)-7s %(message)s", datefmt="%H:%M:%S")
    if args.render_only:
        data = json.loads((args.out / "index.json").read_text())
        write_markdown(args.out, data)
        log.info("Markdown rebuilt from %s", args.out / "index.json")
        return 0

    fetcher = Fetcher(delay=args.delay, cache_dir=args.cache)
    scraper = Scraper(fetcher)
    only = {x.strip() for x in args.only.split(",") if x.strip()} or None
    try:
        preflight(fetcher)
        fetcher.load_robots()
        home = scraper.parse_home()
        if not home["cards"]:
            raise NetworkBlocked("the homepage has no course cards; layout changed?")
        catalog, courses = scraper.parse_catalog(home["cards"][0]["url"])
        resource_specs = []
        for c in home["cards"][1:]:
            resource_specs.append((slugify(c["title"]), c["title"], c["url"], c.get("number"),
                                   c.get("description"), "card"))
        for t in home["tools"]:
            resource_specs.append((slugify(t["title"]), t["title"], t["url"], None, None,
                                   "tool"))
        # tools-bar links that only the catalog page (card 01) shows
        known = {site_key(spec[2]) for spec in resource_specs}
        for t in catalog.get("tools", []):
            if site_key(t["url"]) not in known:
                resource_specs.append((slugify(t["title"]), t["title"], t["url"], None, None,
                                       "catalog-tool"))
        for rid, _, url, *_ in resource_specs:
            if is_site(url):
                scraper.resource_urls.setdefault(site_key(url), rid)
        scraper.scrape_courses(courses, only)
        resources = [scraper.scrape_resource(*spec) for spec in resource_specs
                     if not only or spec[0] in only]
    except NetworkBlocked as exc:
        log.critical("STOPPED: %s", exc)
        log.critical("buders.com or youtube.com is blocked; no files were written.")
        return 2

    done = [c for c in courses if c.get("counts")]
    totals = {
        "courses": len(done),
        "chapters": sum(c["counts"]["chapters"] for c in done),
        "exams": sum(c["counts"]["exams"] for c in done),
        "videos": sum(c["counts"]["videos"] for c in done),
        "unique_videos": len({v["url"].split("&")[0] for c in done for ch in c["chapters"]
                              for s in ch["sections"] for v in s["videos"]
                              if v.get("type") != "playlist"}),
        "resource_items": sum(len(r["items"]) for r in resources),
    }
    data = {
        "source": HOME,
        "scraped_at": dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat(),
        "totals": totals,
        "home": home,
        "catalog": catalog,
        "courses": [c for c in courses if not c.get("skipped")],
        "resources": resources,
        "errors": fetcher.errors,
        "stats": {"http_requests": fetcher.requests_made,
                  "oembed_lookups": scraper.oembed_lookups},
    }
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    write_markdown(out, data)

    log.info("Done: %s", totals)
    for c in done:
        k = c["counts"]
        log.info("  %-40s lessons=%-3d exams=%-2d videos=%d", c["title"][:40], k["chapters"],
                 k["exams"], k["videos"])
    if fetcher.errors:
        log.warning("%d error(s):", len(fetcher.errors))
        for e in fetcher.errors:
            log.warning("  %s — %s (%s)", e["url"], e["error"], e["context"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
