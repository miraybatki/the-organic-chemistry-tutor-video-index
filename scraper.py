#!/usr/bin/env python3
"""Scrape https://www.video-tutor.net into a clean, clickable index.

Writes, into the output directory (default: the folder this script is in):

    index.json                 full tree: courses > chapters > sections > videos,
                               plus resources (the homepage's "Useful Links")
    README.md                  the homepage: "Select a Course" + "Useful Links"
    courses/<course-id>.md     one file per course
    resources/<resource-id>.md one file per Useful Links page

Usage:
    pip install -r requirements.txt
    python scraper.py                 # live scrape, 1 s between requests
    python scraper.py --cache .cache  # keep raw responses on disk for re-runs
    python scraper.py --render-only   # rebuild the Markdown from index.json only

Rules it follows:
  * Keeps the site's order everywhere; never invents links.
  * Course pages: every chapter / exam in order -> visit each subpage -> every
    section heading and every YouTube video (<a> links and <iframe> embeds).
    Embeds become https://www.youtube.com/watch?v=VIDEO_ID; playlists stay
    playlist URLs. A chapter subpage that links to a further video-tutor.net
    page of lessons (e.g. "Lesson 3.36 - Related Rates") is followed one level
    deeper; links to pages already in the index are kept as cross-references.
  * Useful Links pages: every link in order with its text; a link to another
    video-tutor.net page is followed one level deeper only if it lists videos.
  * Vague or empty video link text ("Part 2", "Video 1", "") -> real title from
    YouTube oEmbed; both "title" (real) and "page_label" (original) are kept.
  * Skips E-book, College Tutoring, Membership, Patreon, Payhip, login, ads.
  * One request per second (site + YouTube + short-link lookups). Errors are
    logged and recorded in index.json["errors"]; the run continues.
  * If video-tutor.net or youtube.com is unreachable, it stops (exit code 2)
    instead of writing a partial index.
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
import urllib.robotparser
from pathlib import Path
from urllib.parse import parse_qs, urlencode, urljoin, urlparse

import requests
from bs4 import BeautifulSoup, Comment, NavigableString, Tag

SITE = "https://www.video-tutor.net"
HOME = SITE + "/"
OEMBED = "https://www.youtube.com/oembed"
USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) "
    "video-tutor-index-scraper/1.0"
)

# Homepage, "Select a Course:" (order matters). id -> used in file names and ids.
COURSES = [
    ("algebra", "Algebra", SITE + "/algebra.html"),
    ("trig", "Trigonometry", SITE + "/trig.html"),
    ("precalc", "Precalculus", SITE + "/precalculus.html"),
    ("calc", "Calculus", SITE + "/calculus.html"),
    ("genchem", "General Chemistry", SITE + "/general-chemistry.html"),
    ("physics", "Physics", SITE + "/physics.html"),
    ("orgo", "Organic Chemistry", SITE + "/organic-chemistry.html"),
    ("stats", "Statistics", SITE + "/statistic.html"),
]

# Homepage, "Useful Links:" (order matters).
RESOURCES = [
    ("final-exam-videos", "Final Exam Videos", SITE + "/final-exam-videos.html"),
    ("course-intro-videos", "Course Intro Videos", SITE + "/course-introduction-videos.html"),
    ("video-playlists", "Video Playlists", SITE + "/video-playlists.html"),
    ("test-prep-videos", "Test Prep Videos", SITE + "/test-prep-videos-and-other-links.html"),
    ("medium-articles", "Medium Articles", SITE + "/articles.html"),
    ("formula-sheets", "Formula Sheets", SITE + "/formula-sheets.html"),
]

# Pages / hosts that are never part of the index (homepage "Skip" list + ads).
SKIP_PAGES = {"/ebook.html", "/college-tutoring.html", "/", "/index.html"}
SKIP_HOST_PARTS = ("patreon.com", "payhip.com", "freecounterstat.com")
SKIP_TEXT = re.compile(
    r"^(e-?book\b|college tutoring\b|membership\b|print the (worksheets|exam)|"
    r"website traffic stats|.*\bhome page\b|.*\bprevious page\b|.*\btable of contents\b|"
    r"log ?in\b|sign ?in\b)",
    re.I,
)
SKIP_URL_TEXT = re.compile(r"(/login|/signin|/sign-in|/join\b|/membership)", re.I)
SHORTENER_HOSTS = {"bit.ly", "tinyurl.com", "goo.gl", "ow.ly", "rb.gy", "t.co"}
# Lines that start the shared footer on every page.
FOOTER_TEXT = re.compile(
    r"^(e-?book\b|college tutoring\b|useful resource links|.*\bprevious page\b|.*\bhome page\b|"
    r".*\btable of contents\b|membership\b)",
    re.I,
)

# Words that, on their own (plus numbers/punctuation), make a link text "vague".
VAGUE_WORDS = {
    "video", "videos", "part", "pt", "lecture", "lesson", "clip", "link", "here",
    "click", "watch", "play", "full", "question", "questions", "test", "practice",
    "problem", "problems", "example", "examples", "review", "more", "the", "of",
    "and", "hour", "hours", "minute", "minutes", "min", "hr", "youtube", "this",
    "on", "to", "in", "a", "an", "now", "go", "next", "continued", "cont", "free",
}

BLOCK_TAGS = {
    "p", "div", "h1", "h2", "h3", "h4", "h5", "h6", "li", "ul", "ol", "table",
    "tr", "td", "th", "tbody", "thead", "section", "blockquote", "center", "hr",
}
HEADING_TAGS = {"h1", "h2", "h3", "h4", "h5", "h6"}

log = logging.getLogger("scraper")


class NetworkBlocked(RuntimeError):
    """video-tutor.net or youtube.com cannot be reached."""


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
        self.session.headers.update({"User-Agent": USER_AGENT, "Accept-Language": "en"})
        self._last = 0.0
        self.requests_made = 0
        self.errors: list[dict] = []
        self._memo: dict[str, object] = {}
        self.robots: urllib.robotparser.RobotFileParser | None = None
        self.consecutive_failures = 0

    # -- helpers --------------------------------------------------------- #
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

    def _request(self, method: str, url: str, **kw) -> requests.Response:
        last_exc: Exception | None = None
        for attempt in range(3):
            self._wait()
            self.requests_made += 1
            try:
                resp = self.session.request(method, url, timeout=30, **kw)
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

    # -- public ---------------------------------------------------------- #
    def load_robots(self) -> None:
        rp = urllib.robotparser.RobotFileParser()
        try:
            resp = self._request("GET", SITE + "/robots.txt")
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
        if not self.allowed(url):
            self.error(url, "disallowed by robots.txt", context)
            self._memo[key] = None
            return None
        try:
            resp = self._request("GET", url)
        except NetworkBlocked:
            raise
        except Exception as exc:  # noqa: BLE001
            self.error(url, str(exc), context)
            self._memo[key] = None
            return None
        if resp.status_code != 200:
            self.error(url, f"HTTP {resp.status_code}", context)
            self._memo[key] = None
            return None
        resp.encoding = resp.encoding or "utf-8"
        html = resp.text
        if cpath:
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
            resp = self._request("GET", OEMBED, params={"url": video_url, "format": "json"})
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

    def resolve_short(self, url: str, context: str = "") -> str | None:
        """Follow one redirect of a short link (bit.ly etc.) without loading the target."""
        key = ("short", url)
        if key in self._memo:
            return self._memo[key]  # type: ignore[return-value]
        cpath = self._cache_path("short", url)
        if cpath and cpath.exists():
            target = json.loads(cpath.read_text())["target"]
            self._memo[key] = target
            return target
        target = None
        try:
            resp = self._request("HEAD", url, allow_redirects=False)
            if resp.is_redirect or resp.status_code in (301, 302, 303, 307, 308):
                target = urljoin(url, resp.headers.get("Location", ""))
            else:
                self.error(url, f"short link did not redirect (HTTP {resp.status_code})", context)
        except NetworkBlocked:
            raise
        except Exception as exc:  # noqa: BLE001
            self.error(url, f"short link lookup failed: {exc}", context)
        if cpath and target:
            cpath.write_text(json.dumps({"url": url, "target": target}))
        self._memo[key] = target
        return target


def preflight(fetcher: Fetcher) -> None:
    """Stop early if either required site is unreachable."""
    checks = [
        (HOME, "video-tutor.net"),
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
# URL helpers
# --------------------------------------------------------------------------- #
YT_ID = re.compile(r"^[A-Za-z0-9_-]{11}$")


def clean(text: str | None) -> str:
    return re.sub(r"[\s​‌‍﻿\xa0]+", " ", text or "").strip()


def strip_decor(text: str) -> str:
    """Drop arrows / dash runs / list numbers used as decoration on the site."""
    t = clean(text)
    t = re.sub(r"\s*[-=–—]{2,}\s*>*\s*$", "", t)       # trailing "------>"
    t = re.sub(r"^\s*<+\s*[-=–—]{2,}\s*", "", t)       # leading "<------"
    t = re.sub(r"\s*-+>\s*$", "", t)
    t = re.sub(r"^\d{1,3}\.\s+", "", t)                # "12. "
    return t.strip(" -–—:")


def absolute(href: str, base: str) -> str:
    href = clean(href)
    if href.startswith("//"):
        href = "https:" + href
    return urljoin(base, href)


def host_of(url: str) -> str:
    h = urlparse(url).netloc.lower()
    return h[4:] if h.startswith("www.") else h


def is_site(url: str) -> bool:
    return host_of(url) == "video-tutor.net"


def site_key(url: str) -> str:
    """Normalised path for comparing video-tutor.net URLs."""
    p = (urlparse(url).path or "/").lower()
    return (p.rstrip("/") or "/") if p != "/" else "/"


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
    host = host_of(url)
    if any(part in host for part in SKIP_HOST_PARTS):
        return True
    if is_site(url) and site_key(url) in SKIP_PAGES:
        return True
    if SKIP_URL_TEXT.search(urlparse(url).path):
        return True
    return False


def is_vague(text: str) -> bool:
    words = re.findall(r"[A-Za-z]+", text.lower())
    return not [w for w in words if w not in VAGUE_WORDS]


# --------------------------------------------------------------------------- #
# HTML -> lines
# --------------------------------------------------------------------------- #
def content_root(soup: BeautifulSoup) -> Tag:
    return soup.find(id="wsite-content") or soup.find("main") or soup.body or soup


def linearize(root: Tag, base_url: str) -> list[dict]:
    """Flatten a Weebly content area into visual lines.

    Each line: {"text", "heading", "items": [ {"type":"link","href","text","pre"} |
    {"type":"iframe","src"} ]}. "pre" is the text between the previous link (or
    the start of the line) and this link, e.g. "Lesson 3.1 - ".
    """
    lines: list[dict] = []
    cur: dict = {"parts": [], "items": [], "heading": False, "pre": []}

    def flush() -> None:
        nonlocal cur
        text = clean("".join(cur["parts"]))
        if text or cur["items"]:
            lines.append({"text": text, "heading": cur["heading"], "items": cur["items"]})
        cur = {"parts": [], "items": [], "heading": False, "pre": []}

    def walk(node: Tag, in_heading: bool) -> None:
        for child in node.children:
            if isinstance(child, Comment):
                continue
            if isinstance(child, NavigableString):
                s = str(child)
                cur["parts"].append(s)
                cur["pre"].append(s)
                if in_heading and clean(s):
                    cur["heading"] = True
                continue
            if not isinstance(child, Tag):
                continue
            name = child.name
            if name in ("script", "style", "noscript", "form", "button", "select"):
                continue
            if name == "br":
                flush()
                continue
            if name == "iframe":
                src = child.get("src") or child.get("data-src") or ""
                if src:
                    cur["items"].append({"type": "iframe", "src": absolute(src, base_url)})
                    cur["pre"] = []
                continue
            if name == "a":
                href = child.get("href")
                text = clean(child.get_text(" "))
                # iframes nested inside links are unusual but keep them
                for fr in child.find_all("iframe"):
                    src = fr.get("src") or fr.get("data-src") or ""
                    if src:
                        cur["items"].append({"type": "iframe", "src": absolute(src, base_url)})
                if href and not href.startswith(("mailto:", "javascript:", "#", "tel:")):
                    url = absolute(href, base_url)
                    prev = cur["items"][-1] if cur["items"] else None
                    between = clean("".join(cur["pre"]))
                    if prev and prev["type"] == "link" and prev["href"] == url and not between:
                        prev["text"] = clean(prev["text"] + " " + text)  # split <a> tags
                    else:
                        cur["items"].append({"type": "link", "href": url, "text": text,
                                             "pre": clean("".join(cur["pre"]))})
                    cur["pre"] = []
                cur["parts"].append(child.get_text(" "))
                continue
            block = name in BLOCK_TAGS
            heading = in_heading or name in HEADING_TAGS or "wsite-content-title" in (
                child.get("class") or [])
            if block:
                flush()
            walk(child, heading)
            if block:
                flush()

    walk(root, False)
    flush()
    return lines


def is_bold_heading(line: dict) -> bool:
    """A line with no links/embeds that reads like a heading."""
    if line["items"]:
        return False
    text = line["text"]
    if not text or len(text) > 140:
        return False
    if line["heading"]:
        return True
    return text.endswith(":") or len(text.split()) <= 12


# --------------------------------------------------------------------------- #
# Page parsers
# --------------------------------------------------------------------------- #
class Scraper:
    def __init__(self, fetcher: Fetcher):
        self.f = fetcher
        self.course_urls = {site_key(u): cid for cid, _, u in COURSES}
        self.resource_urls = {site_key(u): rid for rid, _, u in RESOURCES}
        self.chapter_urls: dict[str, str] = {}   # site path -> chapter id
        self.oembed_lookups = 0
        self.short_lookups = 0

    # -- homepage ------------------------------------------------------- #
    def check_homepage(self) -> None:
        html = self.f.get_html(HOME, "homepage")
        if html is None:
            raise NetworkBlocked("could not load the video-tutor.net homepage")
        lines = linearize(content_root(BeautifulSoup(html, "html.parser")), HOME)
        found = [site_key(it["href"]) for ln in lines for it in ln["items"]
                 if it["type"] == "link" and is_site(it["href"])]
        expected = [site_key(u) for _, _, u in COURSES + RESOURCES]
        missing = [p for p in expected if p not in found]
        if missing:
            self.f.error(HOME, f"homepage no longer links to: {', '.join(missing)}", "homepage")
        order = [p for p in found if p in expected]
        dedup = list(dict.fromkeys(order))
        if dedup != [p for p in expected if p in dedup]:
            log.warning("homepage link order differs from the expected order: %s", dedup)

    # -- video / link extraction from a page ----------------------------- #
    def video_entry(self, url_info: dict, link_text: str, pre: str, context: str) -> dict:
        label = clean(f"{pre} {link_text}") if pre else link_text
        label = clean(label)
        title = strip_decor(link_text)
        entry: dict = {"id": None, "title": title, "page_label": label, "url": url_info["url"]}
        if url_info["kind"] == "playlist":
            entry["type"] = "playlist"
        if url_info["kind"] == "video" and (not title or is_vague(title)):
            real = self.f.oembed_title(url_info["url"].split("&t=")[0], context)
            self.oembed_lookups += 1
            if real:
                entry["title"] = real
                entry["title_source"] = "youtube-oembed"
            else:
                entry["title"] = title or label or None
        if url_info["kind"] == "playlist" and (not title or is_vague(title)):
            entry["title"] = title or label or None
        return entry

    def resolve_link(self, url: str, text: str, context: str) -> tuple[str, str | None]:
        """Resolve short links that carry text. Returns (effective_url, resolved_or_None)."""
        if host_of(url) not in SHORTENER_HOSTS or not text:
            return url, None
        target = url
        for _ in range(3):  # short links can hop (http -> https -> target)
            if host_of(target) not in SHORTENER_HOSTS:
                break
            nxt = self.f.resolve_short(re.sub(r"^http://", "https://", target), context)
            self.short_lookups += 1
            if not nxt or nxt == target:
                break
            target = nxt
        if target != url and host_of(target) not in SHORTENER_HOSTS:
            return target, target
        return url, None

    def parse_sections(self, url: str, html: str, context: str, *, follow_nested: bool,
                       chapter_id: str | None = None) -> list[dict]:
        """Return the sections of a chapter / exam / nested page, in page order.

        sections: [{"title", "videos": [...], "links": [...]?, "source_url"?}]
        """
        soup = BeautifulSoup(html, "html.parser")
        lines = linearize(content_root(soup), url)
        sections: list[dict] = []
        current: dict = {"title": None, "videos": []}
        sections.append(current)
        in_footer = False
        footer_heading: str | None = None
        footer: dict | None = None   # YouTube links in the shared footer / sidebar
        seen_ids: set[str] = set()

        def footer_add(entry: dict) -> None:
            nonlocal footer
            if footer is None or footer["title"] != (footer_heading or "Footer links"):
                footer = {"title": footer_heading or "Footer links", "footer": True,
                          "videos": []}
                sections.append(footer)
            footer["videos"].append(entry)

        def new_section(title: str | None) -> dict:
            nonlocal current
            if current["title"] is None and not current["videos"] and not current.get("links"):
                current["title"] = title
                return current
            current = {"title": title, "videos": []}
            sections.append(current)
            return current

        for line in lines:
            text = line["text"]
            if not in_footer and FOOTER_TEXT.match(text):
                in_footer = True
            if not line["items"]:
                if not in_footer and is_bold_heading(line) and not SKIP_TEXT.match(text):
                    new_section(strip_decor(text) or text)
                elif in_footer and is_bold_heading(line):
                    footer_heading = strip_decor(text) or text
                continue
            for it in line["items"]:
                if it["type"] == "iframe":
                    info = youtube_info(it["src"])
                    if info and info["kind"] in ("video", "playlist"):
                        entry = self.video_entry(info, "", "", context)
                        (footer_add if in_footer else current["videos"].append)(entry)
                    continue
                href, ltext, pre = it["href"], it["text"], it["pre"]
                if skip_url(href) or SKIP_TEXT.match(clean(f"{pre} {ltext}")):
                    continue
                eff, resolved = self.resolve_link(href, ltext, context)
                if skip_url(eff):
                    continue
                info = youtube_info(eff)
                if info and info["kind"] in ("video", "playlist"):
                    if in_footer and not strip_decor(ltext) and info.get("video_id") in seen_ids:
                        # invisible duplicate (zero-width text) of a video already listed
                        log.debug("%s: invisible duplicate link ignored: %s", url, href)
                        continue
                    if info.get("video_id"):
                        seen_ids.add(info["video_id"])
                    if in_footer:
                        # Site-wide navigation (e.g. "YouTube Video Playlist:" sidebar):
                        # kept as-is in a separate footer section, not counted as lessons.
                        entry = {"id": None, "title": strip_decor(ltext) or clean(pre),
                                 "page_label": clean(f"{pre} {ltext}"), "url": href}
                        if info.get("list_id") or info["kind"] == "playlist":
                            entry["type"] = "playlist"
                            entry["playlist_url"] = ("https://www.youtube.com/playlist?list="
                                                     + (info.get("list_id") or info["list_id"]))
                        footer_add(entry)
                        continue
                    v = self.video_entry(info, ltext, pre, context)
                    if resolved:
                        v["short_url"] = href
                    current["videos"].append(v)
                    continue
                if in_footer or not ltext:
                    continue  # footer navigation or image-only banner
                if is_site(eff):
                    key = site_key(eff)
                    label = clean(f"{pre} {ltext}")
                    ref = (self.chapter_urls.get(key) or self.course_urls.get(key)
                           or self.resource_urls.get(key))
                    if ref == chapter_id:
                        continue
                    if ref or not follow_nested:
                        current.setdefault("links", []).append(
                            {"title": strip_decor(ltext) or label, "page_label": label,
                             "url": eff, **({"ref": ref} if ref else {})})
                        continue
                    nested_html = self.f.get_html(eff, f"{context} > {label}")
                    if nested_html is None:
                        current.setdefault("links", []).append(
                            {"title": strip_decor(ltext) or label, "page_label": label,
                             "url": eff, "error": "page could not be loaded"})
                        continue
                    nested = self.parse_sections(eff, nested_html, f"{context} > {label}",
                                                    follow_nested=False, chapter_id=chapter_id)
                    nested = [s for s in nested
                              if (s["videos"] or s.get("links")) and not s.get("footer")]
                    if not any(s["videos"] for s in nested):
                        current.setdefault("links", []).append(
                            {"title": strip_decor(ltext) or label, "page_label": label,
                             "url": eff})
                        continue
                    parent_title = current["title"]
                    for i, s in enumerate(nested):
                        sub = s["title"]
                        s["title"] = label if (i == 0 or not sub) else f"{label} › {sub}"
                        if i == 0 and sub and not _same_topic(sub, label):
                            s["title"] = f"{label} › {sub}"
                        s["source_url"] = eff
                        s["parent_section"] = parent_title
                        sections.append(s)
                    current = {"title": parent_title, "videos": [], "continued": True}
                    sections.append(current)
                    continue
                # Other external links on a chapter page (non-video): not part of the index.
                log.debug("%s: non-video link ignored: %s %s", url, ltext, eff)
        sections = [s for s in sections if s["videos"] or s.get("links")]
        return sections

    # -- courses --------------------------------------------------------- #
    def parse_course_page(self, cid: str, url: str) -> list[dict]:
        html = self.f.get_html(url, f"course {cid}")
        if html is None:
            return []
        lines = linearize(content_root(BeautifulSoup(html, "html.parser")), url)
        chapters: list[dict] = []
        started = False
        exam_n = 0
        used_ids: set[str] = set()
        seq = 0
        for line in lines:
            text = line["text"]
            if not started:
                if re.search(r"select a chapter|^chapter\s+\d", text, re.I) or (
                        text.endswith(":") and not line["items"]):
                    started = True
                    if not line["items"]:
                        continue
                else:
                    continue
            if FOOTER_TEXT.match(text):
                break
            for it in line["items"]:
                if it["type"] != "link":
                    continue
                href, ltext, pre = it["href"], it["text"], it["pre"]
                if skip_url(href) or SKIP_TEXT.match(clean(f"{pre} {ltext}")):
                    continue
                if not ltext or re.fullmatch(r"[-=>\s]+", ltext):
                    continue
                label = clean(f"{pre} {ltext}")
                pre_c = clean(pre).rstrip(" -–—:").strip()
                num_m = re.match(r"chapter\s+(\d+)", pre_c, re.I)
                is_exam = bool(re.search(r"\b(exam|final|midterm|test questions)\b",
                                         f"{pre_c} {ltext}", re.I))
                seq += 1
                ch: dict = {"id": None, "type": "exam" if is_exam else "chapter"}
                if num_m:
                    ch["number"] = int(num_m.group(1))
                if is_exam:
                    exam_n += 1
                    ch["id"] = f"{cid}-exam{exam_n}"
                    title = strip_decor(ltext)
                    if pre_c and not num_m:
                        title = f"{pre_c} — {title}"
                    ch["title"] = title
                else:
                    n = ch.get("number") or (sum(1 for c in chapters if c["type"] == "chapter") + 1)
                    cand = f"{cid}-ch{n:02d}"
                    if cand in used_ids:
                        cand = f"{cid}-ch{n:02d}-{seq}"
                    ch["id"] = cand
                    ch["title"] = strip_decor(ltext)
                used_ids.add(ch["id"])
                ch["page_label"] = label
                ch["url"] = href
                ch["sections"] = []
                chapters.append(ch)
        return chapters

    def fill_chapter(self, cid: str, ch: dict) -> None:
        url = ch["url"]
        ctx = f"{cid} / {ch['page_label']}"
        info = youtube_info(url)
        if info and info["kind"] in ("video", "playlist"):
            # Course page links straight to a YouTube video / playlist.
            ch["sections"] = [{"title": None,
                               "videos": [self.video_entry(info, ch["title"], "", ctx)]}]
        elif is_site(url) and site_key(url) in self.course_urls and \
                self.course_urls[site_key(url)] != cid:
            ch["see_course"] = self.course_urls[site_key(url)]
            log.info("  %s points to the %s course page; cross-referenced", ch["id"],
                     ch["see_course"])
        elif not is_site(url):
            self.f.error(url, "chapter link leaves video-tutor.net; not followed", ctx)
            ch["error"] = "external link"
        else:
            html = self.f.get_html(url, ctx)
            if html is None:
                ch["error"] = "page could not be loaded"
            else:
                ch["sections"] = self.parse_sections(url, html, ctx, follow_nested=True,
                                                        chapter_id=ch["id"])
        n = f = 0
        for s in ch["sections"]:
            for v in s["videos"]:
                if s.get("footer"):
                    f += 1
                    v["id"] = f"{ch['id']}-f{f:02d}"
                else:
                    n += 1
                    v["id"] = f"{ch['id']}-v{n:02d}"
                # key order: id, title, page_label, url, extras
                ordered = {k: v[k] for k in ("id", "title", "page_label", "url")}
                ordered.update({k: v[k] for k in v if k not in ordered})
                v.clear()
                v.update(ordered)

    def scrape_courses(self, only: set[str] | None = None) -> list[dict]:
        courses = []
        for cid, name, url in COURSES:
            if only and cid not in only:
                continue
            log.info("Course: %s", name)
            chapters = self.parse_course_page(cid, url)
            for ch in chapters:
                if is_site(ch["url"]) and site_key(ch["url"]) not in self.course_urls:
                    self.chapter_urls.setdefault(site_key(ch["url"]), ch["id"])
            courses.append({"id": cid, "title": name, "url": url, "chapters": chapters})
        for course in courses:
            for ch in course["chapters"]:
                log.info("  %s  %s", ch["id"], ch["page_label"])
                self.fill_chapter(course["id"], ch)
            course["counts"] = course_counts(course)
            log.info("%s: %s", course["title"], course["counts"])
        return courses

    # -- resources ------------------------------------------------------- #
    def scrape_resource(self, rid: str, name: str, url: str) -> dict:
        log.info("Resource: %s", name)
        res: dict = {"id": rid, "title": name, "url": url, "items": []}
        html = self.f.get_html(url, f"resource {rid}")
        if html is None:
            res["error"] = "page could not be loaded"
            return res
        lines = linearize(content_root(BeautifulSoup(html, "html.parser")), url)
        heading = None
        first_heading = True
        n = 0
        for line in lines:
            text = line["text"]
            if not line["items"] and re.match(r"useful resource links", text, re.I):
                break  # shared footer navigation
            if not line["items"]:
                if is_bold_heading(line) and not SKIP_TEXT.match(text):
                    if first_heading:
                        first_heading = False
                        res["page_heading"] = strip_decor(text)
                        continue
                    heading = strip_decor(text)
                continue
            for it in line["items"]:
                if it["type"] == "iframe":
                    info = youtube_info(it["src"])
                    if not info:
                        continue
                    n += 1
                    item = {"id": f"{rid}-i{n:02d}", "title": "", "page_label": "",
                            "url": info["url"], "kind": info["kind"]}
                    self._finish_resource_item(item, info, "", "", rid)
                    if heading:
                        item["section"] = heading
                    res["items"].append(item)
                    continue
                href, ltext, pre = it["href"], it["text"], it["pre"]
                label = clean(f"{pre} {ltext}")
                if not ltext:
                    continue  # image-only banners at the bottom of every page
                if skip_url(href) or SKIP_TEXT.match(strip_decor(label)):
                    continue
                eff, resolved = self.resolve_link(href, ltext, rid)
                if resolved and skip_url(resolved):
                    log.info("  skipped %s -> %s", href, resolved)
                    continue
                n += 1
                title = strip_decor(ltext) or strip_decor(label)
                if not strip_decor(ltext):
                    title = strip_decor(pre) or title
                item = {"id": f"{rid}-i{n:02d}", "title": title, "page_label": label,
                        "url": href}
                if resolved:
                    item["resolved_url"] = resolved
                info = youtube_info(eff)
                item["kind"] = classify(eff, info)
                if info:
                    self._finish_resource_item(item, info, ltext, pre, rid)
                if heading:
                    item["section"] = heading
                if is_site(eff):
                    key = site_key(eff)
                    ref = (self.resource_urls.get(key) or self.course_urls.get(key)
                           or self.chapter_urls.get(key))
                    if ref:
                        item["ref"] = ref
                    else:
                        self._maybe_follow(item, eff, label, rid)
                res["items"].append(item)
        return res

    def _finish_resource_item(self, item: dict, info: dict, ltext: str, pre: str,
                              ctx: str) -> None:
        if info["kind"] == "video":
            item["video_id"] = info["video_id"]
            if info.get("list_id"):
                item["playlist_id"] = info["list_id"]
            if not item["title"] or is_vague(item["title"]):
                real = self.f.oembed_title(info["url"].split("&t=")[0], ctx)
                self.oembed_lookups += 1
                if real:
                    item["title"] = real
                    item["title_source"] = "youtube-oembed"
        elif info["kind"] == "playlist":
            item["playlist_id"] = info["list_id"]
        if item["url"] != info["url"] and "resolved_url" not in item:
            item["watch_url"] = info["url"]

    def _maybe_follow(self, item: dict, url: str, label: str, rid: str) -> None:
        """Follow a video-tutor.net page one level only if it lists videos."""
        html = self.f.get_html(url, f"{rid} > {label}")
        if html is None:
            item["error"] = "page could not be loaded"
            return
        sections = self.parse_sections(url, html, f"{rid} > {label}", follow_nested=False)
        sections = [s for s in sections if s["videos"] and not s.get("footer")]
        if not sections:
            item["lists_videos"] = False
            return
        n = 0
        for s in sections:
            s.pop("links", None)
            for v in s["videos"]:
                n += 1
                v["id"] = f"{item['id']}-v{n:02d}"
                ordered = {k: v[k] for k in ("id", "title", "page_label", "url")}
                ordered.update({k: v[k] for k in v if k not in ordered})
                v.clear()
                v.update(ordered)
        item["lists_videos"] = True
        item["sections"] = sections


def _same_topic(a: str, b: str) -> bool:
    wa = set(re.findall(r"[a-z0-9]+", a.lower())) - {"lesson", "chapter"}
    wb = set(re.findall(r"[a-z0-9]+", b.lower())) - {"lesson", "chapter"}
    return bool(wa) and wa <= wb | {"select", "a", "lesson", "lessons", "video", "videos"}


def classify(url: str, info: dict | None) -> str:
    if info:
        return {"video": "video", "playlist": "playlist"}.get(info["kind"], "youtube")
    path = urlparse(url).path.lower()
    host = host_of(url)
    if path.endswith(".pdf"):
        return "pdf"
    if is_site(url):
        return "page"
    if host.endswith("medium.com"):
        return "article"
    return "link"


def course_counts(course: dict) -> dict:
    chapters = [c for c in course["chapters"] if c["type"] == "chapter"]
    exams = [c for c in course["chapters"] if c["type"] == "exam"]
    videos = [v for c in course["chapters"] for s in c["sections"] if not s.get("footer")
              for v in s["videos"]]
    return {
        "chapters": len(chapters),
        "exams": len(exams),
        "videos": sum(1 for v in videos if v.get("type") != "playlist"),
        "playlists": sum(1 for v in videos if v.get("type") == "playlist"),
        "unique_videos": len({v["url"].split("&")[0] for v in videos
                              if v.get("type") != "playlist"}),
    }


# --------------------------------------------------------------------------- #
# Markdown
# --------------------------------------------------------------------------- #
def md_escape(text: str) -> str:
    return re.sub(r"([\\`*_\[\]<>|])", r"\\\1", text or "")


class Slugger:
    """GitHub-style heading anchors (with -1, -2 suffixes for duplicates)."""

    def __init__(self) -> None:
        self.seen: dict[str, int] = {}

    def __call__(self, heading: str) -> str:
        s = heading.strip().lower()
        s = re.sub(r"[^\w\- ]", "", s)
        s = s.replace(" ", "-")
        if s in self.seen:
            self.seen[s] += 1
            return f"{s}-{self.seen[s]}"
        self.seen[s] = 0
        return s


def heading_text(ch: dict) -> str:
    if ch["type"] == "chapter":
        num = ch.get("number")
        return f"Chapter {num} — {ch['title']}" if num else ch["title"]
    return ch["title"] if not ch.get("number") else f"{ch['title']} (Chapter {ch['number']})"


def plural(n: int, word: str) -> str:
    return f"{n} {word}" if n == 1 else f"{n} {word}s"


def html_escape(text: str) -> str:
    return (text or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def section_heading(s: dict) -> str | None:
    if s.get("footer") or not s.get("title"):
        return None
    return f"{s['title']} (continued)" if s.get("continued") else s["title"]


def course_anchors(course: dict) -> dict[str, str]:
    """Chapter id -> anchor, computed in the same order the headings are written."""
    slug = Slugger()
    slug(course["title"])
    slug("Contents")
    anchors = {}
    for ch in course["chapters"]:
        anchors[ch["id"]] = slug(heading_text(ch))
        for s in ch["sections"]:
            if section_heading(s):
                slug(section_heading(s))
    return anchors


def video_line(v: dict, n: int) -> str:
    title = v.get("title") or f"Untitled video ({v['url']})"
    label = v.get("page_label") or ""
    link = f"[{md_escape(title)}]({v['url']})"
    prefix = ""
    note = ""
    if v.get("title_source") == "youtube-oembed":
        note = f" · page label: “{md_escape(label)}”" if label else " · (no label on page)"
    elif label and strip_decor(label) != title:
        if label.endswith(title):
            prefix = md_escape(label[: -len(title)].rstrip(" -–—:")) + " — "
        else:
            note = f" · page label: “{md_escape(label)}”"
    if v.get("type") == "playlist":
        note += " · *playlist*"
    return f"{n}. {prefix}{link}{note}"


def course_md(course: dict, courses_by_id: dict) -> str:
    c = course["counts"]
    anchors = course_anchors(course)
    out = [f"# {course['title']}", ""]
    out.append(f"[← Home](../README.md) · Source: <{course['url']}>")
    out.append("")
    out.append(f"**{plural(c['chapters'], 'chapter')} · {plural(c['exams'], 'exam')} · "
               f"{plural(c['videos'], 'video')}**"
               + (f" · {plural(c['playlists'], 'playlist')}" if c["playlists"] else ""))
    out += ["", "## Contents", ""]
    for ch in course["chapters"]:
        nv = sum(len(s["videos"]) for s in ch["sections"] if not s.get("footer"))
        bullet = "- " if ch["type"] == "chapter" else "- 📝 "
        extra = f" — {plural(nv, 'video')}" if nv else ""
        if ch.get("see_course"):
            extra = f" — see the [{courses_by_id[ch['see_course']]['title']} course]" \
                    f"({ch['see_course']}.md)"
        if ch.get("error"):
            extra += f" — ⚠️ {ch['error']}"
        out.append(f"{bullet}[{md_escape(heading_text(ch))}](#{anchors[ch['id']]}){extra}")
    out.append("")
    for ch in course["chapters"]:
        out += ["---", "", f"## {md_escape(heading_text(ch))}", ""]
        kind = "Exam" if ch["type"] == "exam" else "Chapter"
        meta = (f"`{ch['id']}` · {kind} page: <{ch['url']}>" if is_site(ch["url"])
                else f"`{ch['id']}` · The course page links straight to YouTube")
        out += [meta, ""]
        if ch.get("see_course"):
            target = courses_by_id[ch["see_course"]]
            out += [f"This chapter is the full **{target['title']}** course → "
                    f"[{target['title']}]({ch['see_course']}.md)", ""]
        if ch.get("error"):
            out += [f"⚠️ {ch['error']}", ""]
        for s in ch["sections"]:
            if s.get("footer"):
                out += ["<details>",
                        f"<summary>Site navigation on this page: "
                        f"{html_escape(s['title'])} ({len(s['videos'])} links)</summary>", ""]
                for v in s["videos"]:
                    kind = f" · [playlist]({v['playlist_url']})" if v.get("playlist_url") else ""
                    out.append(f"- [{md_escape(v['title'] or v['url'])}]({v['url']}){kind}")
                out += ["", "</details>", ""]
                continue
            if section_heading(s):
                out += [f"### {md_escape(section_heading(s))}", ""]
            if s.get("source_url"):
                out += [f"From <{s['source_url']}>", ""]
            for i, v in enumerate(s["videos"], 1):
                out.append(video_line(v, i))
            if s["videos"]:
                out.append("")
            for lk in s.get("links", []):
                ref = lk.get("ref")
                target = lk["url"]
                if ref and ref in anchors:
                    target = f"#{anchors[ref]}"
                elif ref:
                    target = _ref_path(ref, courses_by_id, lk["url"], prefix="")
                out.append(f"- ↪ {md_escape(lk['page_label'])}: [{md_escape(lk['title'])}]({target})")
            if s.get("links"):
                out.append("")
    out += ["---", "", "[← Home](../README.md)", ""]
    return "\n".join(out)


_CHAPTER_INDEX: dict[str, tuple[str, str]] = {}   # chapter id -> (course id, anchor)


def _ref_path(ref: str, courses_by_id: dict, fallback: str, prefix: str = "../courses/") -> str:
    if ref in courses_by_id:
        return f"{prefix}{ref}.md"
    if ref in {r[0] for r in RESOURCES}:
        return f"../resources/{ref}.md"
    if ref in _CHAPTER_INDEX:
        cid, anchor = _CHAPTER_INDEX[ref]
        return f"{prefix}{cid}.md#{anchor}"
    return fallback


def resource_md(res: dict, courses_by_id: dict) -> str:
    out = [f"# {res['title']}", "", f"[← Home](../README.md) · Source: <{res['url']}>", ""]
    if res.get("page_heading") and res["page_heading"].lower() != res["title"].lower():
        out += [f"*{md_escape(res['page_heading'])}*", ""]
    if res.get("error"):
        out += [f"⚠️ {res['error']}", ""]
    section = object()
    n = 0
    for it in res["items"]:
        if it.get("section") != section:
            section = it.get("section")
            if section:
                out += ["", f"## {md_escape(section)}", ""]
            n = 0
        n += 1
        target = it["url"]
        if it.get("ref"):
            target = _ref_path(it["ref"], courses_by_id, it["url"])
        title = it.get("title") or it["url"]
        kind = it.get("kind", "link")
        tag = {"video": "YouTube video", "playlist": "YouTube playlist", "page": "page",
               "pdf": "PDF", "article": "article", "youtube": "YouTube"}.get(kind, host_of(it["url"]))
        if kind == "video" and it.get("playlist_id"):
            tag = "YouTube video (opens in a playlist)"
        if kind == "page" and it.get("lists_videos") is False:
            tag = "page (no videos)"
        if it.get("ref"):
            tag = "index page"
        line = f"{n}. [{md_escape(title)}]({target}) — {tag}"
        if it.get("title_source") == "youtube-oembed":
            pl = it.get("page_label") or ""
            line += f" · page label: “{md_escape(pl)}”" if pl else " · (no label on page)"
        if it.get("resolved_url"):
            line += f" · goes to <{it['resolved_url']}>"
        if it.get("error"):
            line += f" · ⚠️ {it['error']}"
        out.append(line)
        for s in it.get("sections", []):
            if s.get("title"):
                out.append(f"   - **{md_escape(s['title'])}**")
            for i, v in enumerate(s["videos"], 1):
                out.append("     " + video_line(v, i))
    out += ["", "---", "", "[← Home](../README.md)", ""]
    return "\n".join(out)


def readme_md(data: dict) -> str:
    out = [
        "# The Organic Chemistry Tutor — Video Index",
        "",
        "A clean, clickable mirror of the [video-tutor.net](https://www.video-tutor.net) "
        "homepage: every course, chapter, exam review and YouTube video, in the site's order.",
        "",
        f"*Last scraped: {data['scraped_at'][:10]} · machine-readable tree: "
        "[`index.json`](index.json) · re-run: `python scraper.py`*",
        "",
        "## Select a Course",
        "",
    ]
    for i, c in enumerate(data["courses"], 1):
        k = c["counts"]
        out.append(f"{i}. [{c['title']}](courses/{c['id']}.md) — "
                   f"{plural(k['chapters'], 'chapter')} · {plural(k['exams'], 'exam')} · "
                   f"{plural(k['videos'], 'video')}")
    out += ["", "## Useful Links", ""]
    for i, r in enumerate(data["resources"], len(data["courses"]) + 1):
        nitems = len(r["items"])
        nested = sum(len(s["videos"]) for it in r["items"] for s in it.get("sections", []))
        extra = f" (+{plural(nested, 'video')} on linked pages)" if nested else ""
        out.append(f"{i}. [{r['title']}](resources/{r['id']}.md) — {plural(nitems, 'link')}{extra}")
    t = data["totals"]
    out += [
        "",
        "## Totals",
        "",
        f"- Courses: {t['courses']} · chapters: {t['chapters']} · exams: {t['exams']}",
        f"- Course videos: {t['videos']} ({t['unique_videos']} unique)",
        f"- Useful Links items: {t['resource_items']}",
        "",
        "## About",
        "",
        "Generated by [`scraper.py`](scraper.py) (requests + BeautifulSoup). It visits each "
        "course page, then every chapter and exam page, and records each section heading and "
        "YouTube video in page order. Embedded players are converted to "
        "`https://www.youtube.com/watch?v=VIDEO_ID`. Where a link's text on the page is vague "
        "(\"Part 2\", \"Video 1\", empty), the real title comes from YouTube oEmbed and the "
        "original label is kept as `page_label`. E-book, tutoring, membership, Patreon and "
        "Payhip links and ads are left out.",
        "",
        "```bash",
        "pip install -r requirements.txt",
        "python scraper.py            # ~1 request per second",
        "```",
        "",
        "All videos belong to The Organic Chemistry Tutor; this repository only indexes links.",
        "",
    ]
    return "\n".join(out)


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
    try:
        preflight(fetcher)
        fetcher.load_robots()
        scraper.check_homepage()
        only = {x.strip() for x in args.only.split(",") if x.strip()} or None
        courses = scraper.scrape_courses(only)
        resources = [scraper.scrape_resource(rid, name, url) for rid, name, url in RESOURCES
                     if not only or rid in only]
    except NetworkBlocked as exc:
        log.critical("STOPPED: %s", exc)
        log.critical("video-tutor.net or youtube.com is blocked; no files were written.")
        return 2

    totals = {
        "courses": len(courses),
        "chapters": sum(c["counts"]["chapters"] for c in courses),
        "exams": sum(c["counts"]["exams"] for c in courses),
        "videos": sum(c["counts"]["videos"] for c in courses),
        "unique_videos": len({v["url"].split("&")[0] for c in courses for ch in c["chapters"]
                              for s in ch["sections"] if not s.get("footer")
                              for v in s["videos"] if v.get("type") != "playlist"}),
        "resource_items": sum(len(r["items"]) for r in resources),
    }
    data = {
        "source": HOME,
        "scraped_at": dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat(),
        "totals": totals,
        "courses": courses,
        "resources": resources,
        "errors": fetcher.errors,
        "stats": {"http_requests": fetcher.requests_made,
                  "oembed_lookups": scraper.oembed_lookups,
                  "short_link_lookups": scraper.short_lookups},
    }

    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    write_markdown(out, data)

    log.info("Done: %s", totals)
    for c in courses:
        k = c["counts"]
        log.info("  %-18s chapters=%-3d exams=%-2d videos=%d", c["title"], k["chapters"],
                 k["exams"], k["videos"])
    if fetcher.errors:
        log.warning("%d error(s):", len(fetcher.errors))
        for e in fetcher.errors:
            log.warning("  %s — %s (%s)", e["url"], e["error"], e["context"])
    return 0


def write_markdown(out: Path, data: dict) -> None:
    courses, resources = data["courses"], data["resources"]
    (out / "courses").mkdir(parents=True, exist_ok=True)
    (out / "resources").mkdir(parents=True, exist_ok=True)
    courses_by_id = {c["id"]: c for c in courses}
    for c in courses:
        for chid, anchor in course_anchors(c).items():
            _CHAPTER_INDEX[chid] = (c["id"], anchor)
    for c in courses:
        (out / "courses" / f"{c['id']}.md").write_text(course_md(c, courses_by_id))
    for r in resources:
        (out / "resources" / f"{r['id']}.md").write_text(resource_md(r, courses_by_id))
    (out / "README.md").write_text(readme_md(data))


if __name__ == "__main__":
    sys.exit(main())
