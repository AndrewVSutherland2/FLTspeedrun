#!/usr/bin/env python3
"""Tests for the FLTspeedrun site generator. Standard library only.

    python3 site/test_build.py

The main test builds the site from the deliberately hostile records in
site/tests/hostile/ (five leaderboards) and audits the result: nothing a
record contains may reach the page as markup, as a link, or as script.
"""

import base64
import datetime as dt
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from decimal import ROUND_HALF_UP, Decimal
from html.parser import HTMLParser
from pathlib import Path
from unittest import mock

SITE = Path(__file__).resolve().parent
sys.path.insert(0, str(SITE))
import build  # noqa: E402
JUDGE = SITE.parent / "judge"

HOSTILE = SITE / "tests" / "hostile"
CONTENT = SITE / "content.toml"
REPO = "https://github.com/AndrewVSutherland2/FLTspeedrun"
BOARDS = ("main", "axioms", "tokens", "cost", "lines")       # boards.order in content.toml
PROOF_DIR = {"main": "proof", "axioms": "proof-axioms", "tokens": "proof", "cost": "proof-cost",
             "lines": "proof-lines"}
COUNTED = {"lean": "4.36.0", "counter": "DynamoRIO 11.3.0"}
LINE_COUNTER = "fltlines 1"
# entries 0 to 7 as content.toml has them for lines, {release: {"lines": N, "own": K}}, a formatted.json with
# the same counts, and the lines of the first one, OpenAI's original proof, which is the baseline of lines
PROOFS = {p["release"]: {"lines": p["lines"], "own": p["own"]}
          for p in build.load_content(CONTENT)["boards"]["lines"]["baseline"]["proofs"]}
FORMATTED = {"lean": "4.38.0-rc2", "counter": "fltlines-open 1", "unit": "lines", "records": PROOFS}
BASELINE = PROOFS["tokens-0000"]["lines"]
DASH = chr(0x2013)

ALLOWED_TAGS = set("""
    html head meta title link style body script
    a button caption circle code dd desc div dl dt em figcaption figure footer g h1 h2 h3
    header li line main nav ol p path pre rect section span strong sup svg table tbody td
    text th thead time tr ul var
""".split())
ALLOWED_ATTRS = set("""
    aria-controls aria-hidden aria-label aria-labelledby aria-live aria-selected charset class
    colspan content cx cy d data-board data-chart data-help data-i data-label data-s
    data-snaps data-tabs datetime focusable height hidden href http-equiv id lang name r rel
    role rx scope stroke-width tabindex text-anchor title type viewbox visibility width x x1 x2 y
    y1 y2
""".split())


class Audit(HTMLParser):
    """Collects what a browser would see: tags, attributes, links, text, raw-text elements."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.tags = []
        self.attrs = []          # (tag, name, value)
        self.hrefs = []
        self.board_hrefs = []    # links inside the leaderboards: the ones built from records
        self.in_board = False
        self.text = []
        self.raw = {"script": [], "style": []}
        self.script_types = []
        self._raw = None

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        for name, value in attrs:
            self.attrs.append((tag, name, value))
            if name == "href":
                self.hrefs.append((tag, value))
                if self.in_board:
                    self.board_hrefs.append(value)
        if tag == "table":
            self.in_board = dict(attrs).get("class") == "board"
        if tag in self.raw:
            self._raw = tag
            self.raw[tag].append("")
            if tag == "script":
                self.script_types.append(dict(attrs).get("type"))

    handle_startendtag = handle_starttag

    def handle_endtag(self, tag):
        if tag == "table":
            self.in_board = False
        if tag == self._raw:
            self._raw = None

    def handle_data(self, data):
        if self._raw:
            self.raw[self._raw][-1] += data
        else:
            self.text.append(data)


class Within(HTMLParser):
    """The text inside each element whose class list contains cls (nested tags included)."""

    def __init__(self, cls: str):
        super().__init__(convert_charrefs=True)
        self.cls = cls
        self.depth = 0
        self.found: list[str] = []

    def handle_starttag(self, tag, attrs):
        if tag in build.VOID_TAGS:
            return
        if self.depth:
            self.depth += 1
        elif self.cls in (dict(attrs).get("class") or "").split():
            self.depth = 1
            self.found.append("")

    def handle_endtag(self, tag):
        if self.depth and tag not in build.VOID_TAGS:
            self.depth -= 1

    def handle_data(self, data):
        if self.depth:
            self.found[-1] += data


def texts_in(page: str, cls: str) -> list[str]:
    parser = Within(cls)
    parser.feed(page)
    parser.close()
    return parser.found


def attrs_of(page: str) -> list:
    """(tag, attributes) of every start tag of the page."""
    out = []

    class Tags(HTMLParser):
        def handle_starttag(self, tag, attrs):
            out.append((tag, dict(attrs)))
        handle_startendtag = handle_starttag
    Tags(convert_charrefs=True).feed(page)
    return out


def overview_points(page: str) -> dict:
    """{size: {series: [cy of each marker, in order]}} of the overview chart."""
    found: dict = {}

    class Points(HTMLParser):
        size = None

        def handle_starttag(self, tag, attrs):
            a = dict(attrs)
            if tag == "svg":
                label = a.get("aria-labelledby", "")
                self.size = label.split("-")[2] if label.startswith("chart-overview-") else None
            elif tag == "circle" and self.size and "pt" in a.get("class", "").split():
                found.setdefault(self.size, {}).setdefault(a["data-s"], []).append(
                    float(a["cy"]))
        handle_startendtag = handle_starttag

        def handle_endtag(self, tag):
            if tag == "svg":
                self.size = None
    Points(convert_charrefs=True).feed(page)
    return found


def roles(page: str) -> list:
    """The role attributes of the page, in order (the inlined script is not markup)."""
    return [a["role"] for _, a in attrs_of(page) if "role" in a]


def build_to(records: Path, out: Path, content: Path = CONTENT, **kwargs):
    diag = build.build(records, out, content, **kwargs)
    return (out / "index.html").read_text(encoding="utf-8"), diag


def sample_record(board: str, n: int, score: int, total: int, date: str,
                  tokens: int | None = None, entry: int | None = None,
                  commit: str | None = None, instructions: int | None = None,
                  lines: int | None = None) -> dict:
    """A valid record: score bytes above the base, total bytes from the axioms, and tokens of the
    source, the entry number, the checking cost and the lines counted if given.  Without a commit, the records
    numbered n of all boards share one (as the seeds of main and axioms do); without an
    entry number, the page derives one from the commits (derive_entries)."""
    decl, level = 500, 9
    record = {
        "board": board, "record": n, "label": "sample %d" % n, "date": date,
        "submitter": "A. Tester", "models": ["Model X"], "summary": "Record %d." % n,
        "score": score,
        "fields": {"closure": 10, "expressions": 100, "levels": 2, "declBytes": decl,
                   "exprBytes": score - decl - level, "levelBytes": level},
        "total": {"closure": 900, "expressions": 9000, "levels": 30, "declBytes": 40 * decl,
                  "exprBytes": total - 40 * decl - 7 * level, "levelBytes": 7 * level,
                  "score": total},
        "source": {"commit": commit or hashlib.sha1(b"submission %d" % n).hexdigest(),
                   "dir": PROOF_DIR[board], "modules": 2, "lines": 50, "code_lines": 40,
                   "bytes": 2000},
        "export": {"sha256": hashlib.sha256(b"%s%d" % (board.encode(), n)).hexdigest(),
                   "bytes": 5000, "zst_bytes": 600,
                   "url": "%s/releases/download/%s-%04d/export.ndjson.zst" % (REPO, board, n)},
        "verification": {"build_seconds": 30, "kernels": [
            {"name": "lean4 kernel", "result": "pass", "seconds": 2.5}]},
        "pr": n or None,
    }
    if tokens is not None:
        record["source"]["tokens"] = tokens
    if entry is not None:
        record["entry"] = entry
    if instructions is not None:
        record["cost"] = {"instructions": instructions, **COUNTED}
    if lines is not None:
        record["lines"] = {"lines": lines, "counter": LINE_COUNTER}
    return record


def main_record(n: int, score: int, date: str) -> dict:
    return sample_record("main", n, score, score + 5000000, date)


def axioms_record(n: int, total: int, date: str) -> dict:
    return sample_record("axioms", n, 400000, total, date)


def tokens_record(n: int, tokens: int, date: str, entry: int | None = None) -> dict:
    return sample_record("tokens", n, 600000, 7000000, date, tokens=tokens, entry=entry)


def cost_record(n: int, instructions: int, date: str, entry: int | None = None) -> dict:
    return sample_record("cost", n, 700000, 8000000, date, entry=entry, instructions=instructions)


def lines_record(n: int, lines: int, date: str, entry: int | None = None, tokens: int = 1048631) -> dict:
    return sample_record("lines", n, 800000, 9000000, date, tokens=tokens, entry=entry, lines=lines)


def write_board(root: Path, board: str, records: list) -> None:
    """Write records as board/0000.json, 0001.json, ... (by position), replacing the board."""
    directory = root / board
    directory.mkdir(parents=True, exist_ok=True)
    for old in directory.glob("*.json"):
        old.unlink()
    for i, r in enumerate(records):
        (directory / ("%04d.json" % i)).write_text(json.dumps(r), encoding="utf-8")


def write_records(root: Path, main: list, axioms: list | None = None,
                  tokens: list | None = None, cost: list | None = None, lines: list | None = None) -> None:
    """main/ and axioms/ (one default record unless given); tokens/, cost/ and lines/ only if given."""
    write_board(root, "main", main)
    write_board(root, "axioms",
                [axioms_record(0, 9000000, "2026-12-14")] if axioms is None else axioms)
    if tokens is not None:
        write_board(root, "tokens", tokens)
    if cost is not None:
        write_board(root, "cost", cost)
    if lines is not None:
        write_board(root, "lines", lines)


def three_boards() -> tuple:
    """Entries 0 (record 0 of every board), 1 and 2 (main), 3 (tokens) and 4 (axioms)."""
    main = [main_record(0, 1000000, "2026-12-14"), main_record(1, 900000, "2026-12-15"),
            main_record(2, 800000, "2026-12-16")]
    axioms = [axioms_record(0, 9000000, "2026-12-14"),
              sample_record("axioms", 1, 450000, 7654321, "2026-12-20", entry=4)]
    tokens = [tokens_record(0, 1711387, "2026-12-14"),
              tokens_record(1, 1065643, "2026-12-18", entry=3)]
    return main, axioms, tokens


def four_boards() -> tuple:
    """The same and the board cost, with record 0 of entry 0 and a record of entry 5."""
    return three_boards() + ([cost_record(0, 4533800815706, "2026-12-14"),
                              cost_record(1, 1311256721542, "2026-12-21", entry=5)],)


def five_boards() -> tuple:
    """The same and the board lines, whose first record is of entry 6 and later than the others."""
    return four_boards() + ([lines_record(0, 81800, "2026-12-22", entry=6),
                             lines_record(1, 80000, "2026-12-23", entry=7, tokens=1040000)],)


def percent(part: int, whole: int) -> str:
    """100 * part / whole with two decimals, rounded half up, not by the functions of build.py."""
    return "%s%%" % (Decimal(100 * part) / whole).quantize(Decimal("0.01"), ROUND_HALF_UP)


class Case(unittest.TestCase):
    def absent(self, needle: str, haystack: str):
        """assertNotIn without printing the haystack."""
        self.assertFalse(needle in haystack, "found %r" % needle)

    def present(self, needle: str, haystack: str):
        self.assertTrue(needle in haystack, "missing %r" % needle)


class HostileRecords(Case):
    """The page built from hostile records contains no markup or link of theirs."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.out = Path(cls.tmp.name)
        cls.page, cls.diag = build_to(HOSTILE, cls.out)
        cls.audit = Audit()
        cls.audit.feed(cls.page)
        cls.audit.close()
        cls.raw_records = {
            board: [json.loads(p.read_text(encoding="utf-8"))
                    for p in sorted((HOSTILE / board).glob("*.json"))]
            for board in BOARDS}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_the_fixtures_are_hostile(self):
        self.assertEqual([len(self.raw_records[b]) for b in BOARDS], [3, 2, 2, 2, 2])
        for board in BOARDS:
            blob = json.dumps(self.raw_records[board])
            for needle in ("<script>", "onerror=", "</script>", "}}"):
                self.present(needle, blob)
            self.assertTrue(any(len(r["submitter"]) >= 20000 for r in self.raw_records[board])
                            or board in ("tokens", "cost", "lines"))
        for board in ("main", "axioms"):
            self.present("javascript:", json.dumps(self.raw_records[board]))
            self.present("_chart}}", json.dumps(self.raw_records[board]))
        self.present("<iframe", json.dumps(self.raw_records["main"]))
        self.assertNotIn("label", self.raw_records["axioms"][0])
        # the tokens fixtures aim at the new markup: lists, buttons, tabs, the overview
        blob = json.dumps(self.raw_records["tokens"])
        for needle in ("</li></ul>", "<button", "aria-selected", "</ol>", "{{tiles}}",
                       "{{recent}}", "{{overview}}", "{{boards}}", "data-chart="):
            self.present(needle, blob)
        # and the cost fixtures at that of the exact numbers, the directories and the minimum
        blob = json.dumps(self.raw_records["cost"])
        for needle in ("</dd></dl>", "<span class=", "<sup onclick", "{{board_directories}}",
                       "{{board_submits}}", "{{minimum_boards}}", "{{checking_ranks}}"):
            self.present(needle, blob)
        # and the lines fixtures at that of the fifth tile and its bound on the tokens
        blob = json.dumps(self.raw_records["lines"])
        for needle in ("</strong>, with at most", "<ul class=", "{{tokens}}", "{{lines_score}}", "<pre onclick"):
            self.present(needle, blob)

    def test_builds_with_warnings_and_strict_refuses(self):
        self.assertGreaterEqual(len(self.diag.warnings), 8)
        for board in BOARDS:
            self.assertTrue(any(w.startswith(board + "/") for w in self.diag.warnings), board)
        with self.assertRaises(build.BuildError):
            build.build(HOSTILE, None, CONTENT, strict=True)

    def test_page_is_well_formed(self):
        build.check_page(self.page)

    def test_only_expected_elements_and_attributes(self):
        self.assertEqual(set(self.audit.tags) - ALLOWED_TAGS, set())
        names = {name for _, name, _ in self.audit.attrs}
        self.assertEqual(names - ALLOWED_ATTRS, set())
        self.assertFalse([n for n in names if n.startswith("on")])
        self.assertNotIn("style", names)
        self.assertNotIn("src", names)
        self.assertEqual(self.audit.tags.count("h1"), 1)
        self.assertEqual(self.audit.tags.count("table"), 6)      # five leaderboards, the costs
        self.assertEqual(self.audit.tags.count("button"), 5)     # the five tabs, nothing else

    def test_no_unsafe_links(self):
        FIXED_LINK_PREFIXES = (
            "https://github.com/", "https://doi.org/", "https://math.mit.edu/~drew",
            "https://www.anthropic.com/", "https://claude.dev/")
        self.assertTrue(self.audit.hrefs)
        for tag, href in self.audit.hrefs:
            if tag == "link":
                self.assertTrue(href.startswith("data:image/svg+xml,"), href)
            else:
                # fixed prose in content.toml may link to these sites; links derived
                # from records are checked separately below
                self.assertTrue(href.startswith("#") or href == "records.json"
                                or href.startswith(FIXED_LINK_PREFIXES), href)
        for _, name, value in self.audit.attrs:
            lowered = (value or "").lower()
            self.absent("javascript:", lowered)
            self.absent("evil", lowered)
        # Links derived from records point into this repository, nowhere else, and are
        # built from the release tag and the proof directory. Main: source x3, diff x2,
        # PR x2; axioms, tokens, cost and lines: source x2, diff x1, PR x1 each, and on
        # lines those of the proofs shown for comparison (tokens-0000 and tokens-0001) again.
        # Every export link was refused.
        self.assertEqual(len(self.audit.board_hrefs), 7 + 4 + 4 + 4 + 4 + 4)
        for href in self.audit.board_hrefs:
            self.assertTrue(href.startswith(REPO + "/"), href)
        for href in (REPO + "/pull/123", REPO + "/tree/main-0002/proof",
                     REPO + "/compare/main-0001...main-0002",
                     REPO + "/tree/axioms-0001/proof-axioms",
                     REPO + "/compare/axioms-0000...axioms-0001", REPO + "/pull/55",
                     REPO + "/tree/tokens-0001/proof", REPO + "/compare/tokens-0000...tokens-0001",
                     REPO + "/pull/77", REPO + "/tree/cost-0000/proof-axioms",
                     REPO + "/tree/cost-0001/proof-cost", REPO + "/pull/88"):
            self.assertIn(href, self.audit.board_hrefs)
        # In-page links outside the tables go to a board or to a record row, by id.
        ids = {v for _, n, v in self.audit.attrs if n == "id"}
        for tag, href in self.audit.hrefs:
            if href.startswith("#"):
                self.assertIn(href[1:], ids, href)

    def test_scripts_and_styles_are_exactly_ours(self):
        self.assertEqual(self.audit.script_types, ["application/json", None])
        island, code = self.audit.raw["script"]
        self.assertEqual(code, (SITE / "site.js").read_text(encoding="utf-8"))
        self.assertEqual(self.audit.raw["style"],
                         [(SITE / "style.css").read_text(encoding="utf-8")])
        for ch in "<>&" + chr(0x2028) + chr(0x2029):
            self.absent(ch, island)
        self.assertTrue(island.isascii())
        charts = json.loads(island)["charts"]
        self.assertEqual(sorted(charts), ["board-axioms", "board-cost", "board-lines", "board-main",
                                          "board-tokens", "overview"])
        for board in BOARDS:             # on lines two records of tokens are shown for comparison
            self.assertEqual(len(charts["board-" + board]), len(self.raw_records[board]) + 2 * (board == "lines"))

        def lines(entry):
            return [row.get("b", "") + row.get("t", "") for row in entry]

        main, axioms, tokens, cost, counted = (charts["board-" + b] for b in BOARDS)
        self.present("<script>alert(1)</script>", main[0][1]["t"])
        # records are named by their entry, the same on every board, never by record number
        self.assertEqual(axioms[0][1]["t"], "Entry 0 %s 2026-12-14" % build.MIDDOT)
        self.assertTrue(axioms[1][1]["t"].startswith("Entry 4 %s " % build.MIDDOT), axioms[1][1])
        self.assertTrue(axioms[1][2]["t"].endswith(" vs entry 0"), axioms[1][2])
        self.assertTrue(tokens[1][1]["t"].startswith("Entry 3 %s " % build.MIDDOT), tokens[1][1])
        self.assertEqual(main[0][0]["b"], "900,000 bytes")
        self.assertIn("2,000,000 bytes from the axioms", lines(main[0]))
        self.assertEqual(axioms[1][0]["b"], "1,500,000 bytes")
        self.assertIn("950,000 bytes above Mathlib", lines(axioms[1]))
        self.assertEqual(tokens[1][0]["b"], "1,000 tokens")
        self.assertIn("850,000 bytes above Mathlib", lines(tokens[1]))
        self.assertIn("</svg><svg onload=alert(24)>", " ".join(lines(tokens[1])))
        self.assertEqual(cost[1][0]["b"], "3,456,789,012,345 instructions")
        self.assertIn("850,000 bytes above Mathlib", lines(cost[1]))
        self.assertEqual(counted[3][0]["b"], "70,000 lines")
        self.assertIn("990,000 tokens, as counted on this leaderboard", lines(counted[3]))
        # the two proofs before them have the hostile text of the records of tokens
        self.assertEqual(counted[0][0]["b"], "{:,} lines".format(BASELINE))
        for k in (0, 1):
            self.assertEqual(counted[k][1], tokens[k][1])
            self.assertEqual(counted[k][-1], tokens[k][-1])
        self.present("<script>alert(21)</script>", counted[0][-1]["t"])
        # the overview: one entry per distinct date position (seven here), every board's
        # standing record in it, keyed by the board's colour slot
        overview = charts["overview"]
        self.assertEqual(len(overview), 7)
        self.assertEqual([row.get("s") for row in overview[-1][1:]], [1, 2, 3, 4, 5])
        self.assertEqual(overview[-1][3]["b"], "83.33%")       # 1,000 of 1,200 tokens
        for entry in overview:
            self.assertNotIn("s", entry[0])
        svg = [a for t, a in attrs_of(self.page) if t == "svg" and "data-snaps" in a
               and "chart-overview" in a.get("aria-labelledby", "")]
        self.assertEqual(len(svg), 2)
        for a in svg:
            self.assertEqual(len(a["data-snaps"].split()), len(overview))

    def test_content_security_policy_matches(self):
        csp = [v for t, n, v in self.audit.attrs if t == "meta" and n == "content"
               and "default-src" in v]
        self.assertEqual(len(csp), 1)
        for name in ("style.css", "site.js"):
            digest = hashlib.sha256((SITE / name).read_bytes()).digest()
            self.assertIn("'sha256-%s'" % base64.b64encode(digest).decode(), csp[0])
        self.assertIn("default-src 'none'", csp[0])
        self.assertNotIn("unsafe", csp[0])

    def test_hostile_text_survives_only_as_text(self):
        text = "".join(self.audit.text)
        for needle in ("<script>alert(1)</script>", "<img src=x onerror=alert(document.domain)>",
                       "</script><script>alert(2)</script>", "{{main_chart}}{{axioms_table}}",
                       '<a href="javascript:alert(4)">x</a>', "<h1>pwned</h1>",
                       '" autofocus onfocus="alert(6)', "<b onmouseover=alert(10)>axioms</b>",
                       "<svg><script>alert(11)</script></svg>",
                       "{{axioms_chart}}<img src=x onerror=14>",
                       "<form action=https://evil.example/>",
                       "</li></ul><script>alert(21)</script>",
                       "</button><button onclick=alert(22)>tab</button>",
                       "{{recent}}{{overview}}", "</h3><h3>pwned tile {{tiles}}",
                       '<button role="tab" aria-selected="true">',
                       "</dd></dl><script>alert(31)</script>", "{{board_submits}}{{checking_lean}}",
                       '<span class="exact">0</span>', "</text></svg><svg onload=alert(34)>"):
            self.present(needle, text)
        for needle in ("<script>alert", "<img", "<iframe", "<base", "<h1>pwned", "<svg/onload",
                       "<math", "<style>*", "<meta http-equiv=\"refresh\"", "<b onmouseover",
                       "<details", "<form", "<input", "<svg><script", "<button onclick",
                       "<svg onload", "<rect width=100%", "<h3>pwned", "<g onload",
                       "<strong>pwned", "<sup onclick", "<li onmouseover", '"exact">0<'):
            self.absent(needle, self.page)
        self.assertEqual(roles(self.page).count("tab"), 5)
        self.assertEqual([a.get("aria-selected") for _, a in attrs_of(self.page)
                          if "aria-selected" in a].count("true"), 1)

    def test_hostile_text_in_the_tiles_and_the_recent_records(self):
        """The new places that show contestant text: the tiles (latest record of each
        board) and the list of recent records (submitter, models, summary, label)."""
        tiles = texts_in(self.page, "tile")
        self.assertEqual(len(tiles), 5)
        self.present('Entry 5 (<span class="exact">0</span>), set on', tiles[3])
        self.present('Entry 6 (<ul class="tiles tiles-1">), set on', tiles[4])
        self.present("69,650 lines or less, with at most 990,000 tokens", tiles[4])
        tokens_tile = tiles[2]
        self.present("Zo" + chr(0xEB) + ' <b>bold</b> & "quotes" and a line separator',
                     tokens_tile)
        self.present('Entry 3 (<button role="tab" aria-selected="true">), set on', tokens_tile)
        self.present("</svg><svg onload=alert(24)>, <rect width=100% onclick=alert(27)>",
                     tokens_tile)
        recent = "".join(texts_in(self.page, "recent"))
        for needle in ('</script><script>alert(25)</script> data-chart="overview" {{main_score}}',
                       "<form action=https://evil.example/><input name=q></form>",
                       'Entry 3 (<button role="tab" aria-selected="true">)'):
            self.present(needle, recent)
        # the label inside "Entry 3 (...)" is escaped where it is emitted
        self.present('Entry 3 (<span class="u">&lt;button role=&quot;tab&quot; '
                     'aria-selected=&quot;true&quot;&gt;</span>)', self.page)
        # and never an attribute value
        for tag, a in attrs_of(self.page):
            for name, value in a.items():
                self.absent("alert(", value or "")

    def test_long_and_odd_strings_are_bounded(self):
        for letter in "WXm":
            self.absent(letter * 100, self.page)
        self.assertLess(len(self.page.encode("utf-8")), 160_000)
        for code in (0x00, 0x07, 0x200B, 0x202E, 0x2028):
            self.absent(chr(code), self.page)
        longest_marks = 0
        run = 0
        for ch in self.page:
            run = run + 1 if 0x0300 <= ord(ch) < 0x0370 else 0
            longest_marks = max(longest_marks, run)
        self.assertLessEqual(longest_marks, build.MAX_COMBINING_RUN)

    def test_records_json_is_clean(self):
        data = json.loads((self.out / "records.json").read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], 2)
        self.assertEqual(sorted(data["boards"]), sorted(BOARDS))
        for board in BOARDS:
            records = data["boards"][board]
            self.assertEqual([r["record"] for r in records], list(range(len(records))))
            self.assertTrue(all(r["board"] == board for r in records))
            self.assertTrue(all(r["export"]["url"] is None for r in records))
            self.assertTrue(all(len(r["submitter"]) <= 80 for r in records))
        self.assertNotIn("label", data["boards"]["axioms"][0])
        self.assertIn("label", data["boards"]["axioms"][1])
        self.assertEqual([r["source"]["tokens"] for r in data["boards"]["tokens"]], [1200, 1000])
        # every record has its entry: given in the file, or else its record number
        self.assertEqual({b: [r["entry"] for r in data["boards"][b]] for b in BOARDS},
                         {"main": [0, 1, 2], "axioms": [0, 4], "tokens": [0, 3], "cost": [0, 5],
                          "lines": [1, 6]})
        self.assertEqual((list(data["baselines"]), list(data["comparisons"])), (["lines"], ["lines"]))
        shown = [data["baselines"]["lines"]] + data["comparisons"]["lines"]
        for r, of_tokens in zip(shown, data["boards"]["tokens"], strict=True):
            for key in ("entry", "date", "label", "submitter", "models", "summary"):
                self.assertEqual(r[key], of_tokens[key])
        self.assertNotIn("tokens", data["boards"]["main"][0]["source"])
        self.assertEqual([r["cost"] for r in data["boards"]["cost"]],
                         [r["cost"] for r in self.raw_records["cost"]])
        self.assertNotIn("cost", data["boards"]["main"][0])
        self.assertEqual([r["lines"] for r in data["boards"]["lines"]],
                         [r["lines"] for r in self.raw_records["lines"]])
        self.assertNotIn("lines", data["boards"]["main"][0])

    def test_date_axis_variant_passes_the_same_audit(self):
        with tempfile.TemporaryDirectory() as tmp:
            page, _ = build_to(HOSTILE, Path(tmp), chart_mode="date", notice="<b>note</b>")
        audit = Audit()
        audit.feed(page)
        self.assertEqual(set(audit.tags) - ALLOWED_TAGS, set())
        self.present("<b>note</b>", "".join(audit.text))
        self.absent("<b>note", page)


class Determinism(unittest.TestCase):
    def test_same_input_same_bytes(self):
        outputs = []
        for seed in ("0", "1", "random"):
            with tempfile.TemporaryDirectory() as tmp:
                env = dict(os.environ, PYTHONHASHSEED=seed, TZ="Pacific/Kiritimati", LC_ALL="C")
                subprocess.run([sys.executable, str(SITE / "build.py"), "--records", str(HOSTILE),
                                "--out", tmp], check=True, env=env, capture_output=True)
                outputs.append(tuple((Path(tmp) / name).read_bytes()
                                     for name in ("index.html", "records.json")))
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])
        self.assertEqual(sorted(os.listdir(HOSTILE)), ["axioms", "cost", "formatted.json", "lines", "main", "tokens"])


class SelfContained(Case):
    def test_no_external_resources(self):
        with tempfile.TemporaryDirectory() as tmp:
            page, _ = build_to(HOSTILE, Path(tmp))
            self.assertEqual(sorted(os.listdir(tmp)), ["index.html", "records.json"])
        audit = Audit()
        audit.feed(page)
        css = audit.raw["style"][0]
        for needle in ("url(", "@import", "http"):
            self.absent(needle, css)
        js = audit.raw["script"][1]
        for needle in ("fetch(", "XMLHttpRequest", "import(", "http", "innerHTML", "outerHTML",
                       "insertAdjacentHTML", "document.write", "eval(", "Function(",
                       "setAttribute('on", "setAttribute(\"on"):
            self.absent(needle, js)
        self.assertFalse([a for a in audit.attrs if a[1] in ("src", "srcset", "action", "poster")])
        # the only http: URL is the SVG namespace name inside the inline favicon
        self.assertEqual(page.count("http://"), page.count("http://www.w3.org/2000/svg"))
        self.assertEqual(page.count("http://"), 1)


class MalformedRecords(unittest.TestCase):
    """Structural problems are fatal, whatever the mode."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        self.good = [main_record(0, 1000000, "2026-12-14"),
                     main_record(1, 900000, "2026-12-15")]
        self.good_axioms = [axioms_record(0, 9000000, "2026-12-14"),
                            axioms_record(1, 8000000, "2026-12-15")]
        self.good_tokens = [tokens_record(0, 20000, "2026-12-14"),
                            tokens_record(1, 15000, "2026-12-15")]
        self.good_cost = [cost_record(0, 3 * 10 ** 12, "2026-12-14"),
                          cost_record(1, 2 * 10 ** 12, "2026-12-15")]
        self.good_lines = [lines_record(0, 3000, "2026-12-14"), lines_record(1, 2000, "2026-12-15")]

    def tearDown(self):
        self.tmp.cleanup()

    def assertFails(self, fragment: str):
        with self.assertRaises(build.BuildError) as caught:
            build.build(self.dir, None, CONTENT)
        self.assertIn(fragment, str(caught.exception))

    def test_good_records_build_strictly(self):
        write_records(self.dir, self.good, self.good_axioms, self.good_tokens)
        diag = build.build(self.dir, None, CONTENT, strict=True)
        self.assertEqual(diag.warnings, [])

    def test_mutations(self):
        def mutate(path, value):
            def apply(record):
                target = record
                for key in path[:-1]:
                    target = target[key]
                if value is KeyError:
                    del target[path[-1]]
                else:
                    target[path[-1]] = value
            return apply

        def shrink_total(record):       # still adds up, but is one less than the score
            cut = record["total"]["score"] - (record["score"] - 1)
            record["total"]["exprBytes"] -= cut
            record["total"]["score"] -= cut

        def other_board(record):        # a main record filed under axioms/, or the reverse
            record["board"] = "axioms" if record["board"] == "main" else "main"

        cases = [
            (mutate(["score"], "900000"), "expected an integer"),
            (mutate(["score"], True), "expected an integer"),
            (mutate(["score"], 900000.0), "expected an integer"),
            (mutate(["score"], 900001), "declBytes + exprBytes + levelBytes"),
            (mutate(["score"], -5), "outside the range"),
            (mutate(["summary"], KeyError), "missing key"),
            (mutate(["extra"], 1), "unknown key"),
            (mutate(["fields", "closure"], None), "expected an integer"),
            (mutate(["fields", "bogus"], 1), "unknown key"),
            (mutate(["total"], KeyError), "missing key"),
            (mutate(["total"], 5900000), "expected an object"),
            (mutate(["total", "score"], KeyError), "missing key"),
            (mutate(["total", "bogus"], 1), "unknown key"),
            (mutate(["total", "score"], "5900000"), "expected an integer"),
            (mutate(["total", "score"], 5900001), "declBytes + exprBytes + levelBytes"),
            (mutate(["total", "levels"], -1), "outside the range"),
            (shrink_total, "smaller than score"),
            (mutate(["board"], KeyError), "missing key"),
            (other_board, "but the file is in main/"),
            (mutate(["board"], "<script>"), "but the file is in main/"),
            (mutate(["board"], 1), "but the file is in main/"),
            (mutate(["date"], "2026-02-30"), "not a calendar date"),
            (mutate(["date"], "20261215"), "a date YYYY-MM-DD"),
            (mutate(["date"], "2026-12-13"), "earlier than"),
            (mutate(["label"], ""), "is empty"),
            (mutate(["label"], chr(0x202E) + chr(7)), "is empty"),
            (mutate(["label"], 17), "expected a string"),
            (mutate(["models"], "Model X"), "expected a list"),
            (mutate(["models"], None), "expected a list"),
            (mutate(["models"], [3]), "expected a string"),
            (mutate(["source", "commit"], "abc123"), "commit id"),
            (mutate(["source", "commit"], "G" * 40), "commit id"),
            (mutate(["source", "dir"], KeyError), "missing key"),
            (mutate(["source", "dir"], "../../etc"), "expected one of proof, proof-axioms"),
            (mutate(["source", "dir"], "<script>"), "expected one of proof, proof-axioms"),
            (mutate(["source", "dir"], ["proof"]), "expected one of proof, proof-axioms"),
            (mutate(["source", "code_lines"], 51), "exceeds source.lines"),
            (mutate(["export", "sha256"], "0" * 63), "64 lowercase"),
            (mutate(["export", "url"], 5), "not an https link"),
            (mutate(["verification", "kernels"], []), "1 to"),
            (mutate(["verification", "kernels", 0, "result"], "fail"), "must pass every kernel"),
            (mutate(["verification", "kernels", 0, "name"], "<b>"), "short name"),
            (mutate(["verification", "build_seconds"], -1), "outside the range"),
            (mutate(["verification", "build_seconds"], "fast"), "number of seconds"),
            (mutate(["pr"], 0), "outside the range"),
            (mutate(["pr"], "12"), "expected an integer"),
            (mutate(["record"], 2), "file is named"),
            (mutate(["record"], "1"), "expected an integer"),
        ]
        cases += [
            (mutate(["source", "tokens"], 0), "outside the range"),
            (mutate(["source", "tokens"], "15000"), "expected an integer"),
            (mutate(["source", "tokens"], 1.5), "expected an integer"),
            (mutate(["source", "lines_of_tokens"], 1), "unknown key"),
        ]
        boards = (("main", self.good), ("axioms", self.good_axioms), ("tokens", self.good_tokens),
                  ("cost", self.good_cost), ("lines", self.good_lines))
        cost_cases = [
            (mutate(["cost"], KeyError), "cost.instructions: missing, and the cost leaderboard is ranked by it"),
            (mutate(["cost"], None), "expected an object"),
            (mutate(["cost"], 5), "expected an object"),
            (mutate(["cost", "instructions"], KeyError), "missing key"),
            (mutate(["cost", "lean"], KeyError), "missing key"),
            (mutate(["cost", "seconds"], 1), "unknown key"),
            (mutate(["cost", "instructions"], 0), "outside the range"),
            (mutate(["cost", "instructions"], 2 ** 53), "outside the range"),
            (mutate(["cost", "instructions"], "2000000000000"), "expected an integer"),
            (mutate(["cost", "instructions"], 2e12), "expected an integer"),
            (mutate(["cost", "instructions"], 3 * 10 ** 12), "3000000000000 does not improve"),
            (mutate(["cost", "lean"], "v4.36.0"), "a version of Lean"),
            (mutate(["cost", "counter"], "<script>"), "the plain name of a program"),
            # numbers that were not counted in the same way cannot be compared
            (mutate(["cost", "lean"], "4.37.0"), "cost.lean is '4.37.0', but '4.36.0' in record 0"),
            (mutate(["cost", "counter"], "DynamoRIO 12"), "but 'DynamoRIO 11.3.0' in record 0"),
        ]
        lines_cases = [
            (mutate(["lines"], KeyError), "lines.lines: missing, and the lines leaderboard is ranked by it"),
            (mutate(["lines"], 2000), "expected an object"),
            (mutate(["lines", "lines"], KeyError), "missing key"),
            (mutate(["lines", "counter"], KeyError), "missing key"),
            (mutate(["lines", "tokens"], 1), "unknown key"),
            (mutate(["lines", "lines"], 0), "outside the range"),
            (mutate(["lines", "lines"], "2000"), "expected an integer"),
            (mutate(["lines", "lines"], 3000), "3000 does not improve"),
            (mutate(["lines", "counter"], "<script>"), "the plain name of a program"),
            (mutate(["cost"], self.good_cost[1]["cost"]), "cost: only for a leaderboard"),
        ]
        # only a leaderboard that is ranked by the checking cost, or by the lines, has it in its records
        more = {"cost": cost_cases + [(mutate(["lines"], self.good_lines[1]["lines"]), "lines: only for a leaderboard")],
                "lines": lines_cases,
                "main": [(mutate(["cost"], self.good_cost[1]["cost"]), "cost: only for a leaderboard"),
                         (mutate(["lines"], self.good_lines[1]["lines"]), "lines: only for a leaderboard")]}
        for board, good in boards:
            for apply, fragment in cases + more.get(board, []):
                with self.subTest(board=board, fragment=fragment):
                    records = json.loads(json.dumps(good))
                    apply(records[1])
                    write_records(self.dir, self.good, self.good_axioms, self.good_tokens, self.good_cost,
                                  self.good_lines)
                    write_board(self.dir, board, records)
                    fragment = fragment.replace("main/", board + "/")
                    if fragment == "not an https link":      # a warning unless strict
                        with self.assertRaises(build.BuildError):
                            build.build(self.dir, None, CONTENT, strict=True)
                        continue
                    self.assertFails(fragment)

    def test_label_is_optional(self):
        for value in (KeyError, None):
            records = json.loads(json.dumps(self.good))
            if value is KeyError:
                del records[1]["label"]
            else:
                records[1]["label"] = None
            write_records(self.dir, records, self.good_axioms)
            diag = build.build(self.dir, None, CONTENT, strict=True)
            self.assertEqual(diag.warnings, [])

    def test_entry_number_is_optional(self):
        # Records published before entry numbers existed have none: the file gives none, and
        # the page derives one from the commits once every board is read (EntryNumbers).
        records = json.loads(json.dumps(self.good))
        records[0].pop("entry", None)
        records[1]["entry"] = 7
        write_records(self.dir, records, self.good_axioms, self.good_tokens)
        build.build(self.dir, None, CONTENT, strict=True)
        site = build.load_content(CONTENT)["site"]
        parsed = [build.parse_record(self.dir / "main" / ("%04d.json" % i), "main", site, build.Diagnostics(strict=True))
                  for i in (0, 1)]
        self.assertEqual([r.entry for r in parsed], [None, 7])
        self.assertEqual(parsed[1].as_json()["entry"], 7)
        for bad in (-1, "7", 1.5, True, 10 ** 6):
            records[1]["entry"] = bad
            write_records(self.dir, records, self.good_axioms, self.good_tokens)
            self.assertFails("main/0001.json: entry")

    def test_token_count_is_optional_except_where_it_ranks(self):
        # absent or null on the boards that rank by bytes ...
        for value in (KeyError, None, 1234):
            records = json.loads(json.dumps(self.good))
            if value is KeyError:
                records[1]["source"].pop("tokens", None)
            else:
                records[1]["source"]["tokens"] = value
            write_records(self.dir, records, self.good_axioms, self.good_tokens)
            build.build(self.dir, None, CONTENT, strict=True)
        # ... but required on the board ranked by it
        for value in (KeyError, None):
            records = json.loads(json.dumps(self.good_tokens))
            if value is KeyError:
                del records[1]["source"]["tokens"]
            else:
                records[1]["source"]["tokens"] = value
            write_records(self.dir, self.good, self.good_axioms, records)
            self.assertFails("tokens/0001.json: source.tokens: missing, and the tokens "
                             "leaderboard is ranked by it")

    def test_each_board_ranks_by_its_own_number(self):
        # Main ranks by score: an equal or larger score is not a record ...
        for score in (1000000, 1000001):
            write_records(self.dir, [self.good[0], main_record(1, score, "2026-12-15")],
                          self.good_axioms)
            self.assertFails("main/0001.json: %d does not improve" % score)
        # ... whatever the total does: a larger total is fine on the main board.
        larger_total = sample_record("main", 1, 900000, 7000000, "2026-12-15")
        write_records(self.dir, [self.good[0], larger_total], self.good_axioms)
        build.build(self.dir, None, CONTENT, strict=True)
        # Axioms ranks by total.score: the above-base score may go up ...
        larger_score = sample_record("axioms", 1, 700000, 8000000, "2026-12-15")
        write_records(self.dir, self.good, [self.good_axioms[0], larger_score])
        build.build(self.dir, None, CONTENT, strict=True)
        # ... but the total must come down, even if the above-base score does.
        for total in (9000000, 9000001):
            same_total = sample_record("axioms", 1, 300000, total, "2026-12-15")
            write_records(self.dir, self.good, [self.good_axioms[0], same_total])
            self.assertFails("axioms/0001.json: %d does not improve" % total)
        # Tokens ranks by source.tokens: both byte counts may go up ...
        more_bytes = sample_record("tokens", 1, 900000, 9500000, "2026-12-15", tokens=15000)
        write_records(self.dir, self.good, self.good_axioms, [self.good_tokens[0], more_bytes])
        build.build(self.dir, None, CONTENT, strict=True)
        # ... but the token count must come down.
        for tokens in (20000, 20001):
            write_records(self.dir, self.good, self.good_axioms,
                          [self.good_tokens[0], tokens_record(1, tokens, "2026-12-15")])
            self.assertFails("tokens/0001.json: %d does not improve" % tokens)

    def test_layout_numbering_and_file_names(self):
        write_records(self.dir, self.good, self.good_axioms)
        os.rename(self.dir / "main" / "0001.json", self.dir / "main" / "0002.json")
        self.assertFails("without gaps")
        os.rename(self.dir / "main" / "0002.json", self.dir / "main" / "1.json")
        self.assertFails("NNNN.json")
        write_records(self.dir, [], self.good_axioms)
        self.assertFails("no records found")
        write_records(self.dir, self.good, [])
        self.assertFails("no records found")
        write_records(self.dir, self.good, self.good_axioms, [])
        self.assertFails("no records found")
        shutil.rmtree(self.dir / "tokens")
        write_records(self.dir, self.good, self.good_axioms)
        (self.dir / "0000.json").write_text(json.dumps(self.good[0]))    # the old flat layout
        self.assertFails("records belong in the subdirectories of the leaderboards "
                         "(main/, axioms/, tokens/, cost/, lines/)")
        os.remove(self.dir / "0000.json")
        os.rename(self.dir / "axioms", self.dir / "second")
        self.assertFails("'second' is not a leaderboard of content.toml")
        shutil.rmtree(self.dir / "second")
        shutil.rmtree(self.dir / "main")
        self.assertFails("no leaderboard has records")
        (self.dir / "main").write_text("not a directory")
        self.assertFails("not a directory")
        with self.assertRaises(build.BuildError):
            build.build(self.dir / "missing", None, CONTENT)

    def test_bad_json(self):
        write_records(self.dir, self.good, self.good_axioms)
        path = self.dir / "main" / "0001.json"
        good = path.read_text()
        for text, fragment in [
            (good[:-1], "not valid JSON"),
            (good.replace('"score": 900000', '"score": NaN'), "not valid JSON"),
            (good.replace('"record": 1', '"record": 1, "record": 1'), "duplicate key"),
            ("[]", "expected an object"),
            (good + " " * build.MAX_RECORD_FILE_BYTES, "limit"),
        ]:
            with self.subTest(fragment=fragment):
                self.assertNotEqual(text, good)
                path.write_text(text)
                self.assertFails(fragment)
        path.write_bytes(b'{"record": "\xff"}')
        self.assertFails("not valid JSON")

    def test_command_line_exit_status(self):
        write_records(self.dir, [self.good[0], main_record(1, 2000000, "2026-12-15")])
        out = self.dir / "out"
        done = subprocess.run([sys.executable, str(SITE / "build.py"), "--records", str(self.dir),
                               "--out", str(out)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 1)
        self.assertIn("error: main/0001.json", done.stderr)
        self.assertFalse(out.exists())


class Boards(Case):
    """What the page shows of each leaderboard, with two to five of them."""

    def build(self, main, axioms=None, tokens=None, cost=None, lines=None, **kwargs):
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens, cost, lines)
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True, **kwargs)
            data = json.loads((Path(tmp) / "out" / "records.json").read_text())
        self.assertEqual(diag.warnings, [])
        return page, data

    def test_two_boards_tiles_tables_and_links(self):
        main, axioms, _ = three_boards()
        del axioms[1]["label"]
        page, data = self.build(main, axioms)
        # one tile per board, ranked by its own number, with the unit of the board
        tiles = texts_in(page, "tile")
        self.assertEqual(len(tiles), 2)
        self.present("Bytes above Mathlib", tiles[0])
        self.present("800,000 canonical bytes", tiles[0])
        self.present("Bytes from the axioms", tiles[1])
        self.present("7,654,321 canonical bytes", tiles[1])
        self.present('Entry 2 (<span class="u">sample 2</span>), set on', page)
        self.present("Entry 4, set on", page)                    # no label: nothing in brackets
        self.absent("No. ", page)
        self.present("<strong>20.00%</strong> below the baseline of 1,000,000 bytes", page)
        self.present("<strong>14.95%</strong> below the baseline of 9,000,000 bytes", page)
        # each table ranks by its own number and shows the others for information
        self.present('data-label="Canonical bytes" role="cell"><strong>800,000</strong>', page)
        self.present('data-label="From the axioms" role="cell">5,800,000<', page)
        self.present('data-label="Canonical bytes" role="cell"><strong>7,654,321</strong>', page)
        self.present('data-label="Above Mathlib" role="cell">450,000<', page)
        self.absent('data-label="Source tokens"', page)          # no record has a token count
        self.assertEqual(page.count('<tbody class="rec"'), 5)
        self.assertEqual(page.count('id="main-'), 3 + 1)          # three records, the heading
        self.assertEqual(page.count('id="axioms-'), 2 + 1)
        self.assertEqual(page.count('class="reclabel u"'), 4)     # one record has no label
        # links come from the release tag and the proof directory
        for href in ("/tree/main-0002/proof", "/compare/main-0001...main-0002",
                     "/tree/axioms-0001/proof-axioms", "/compare/axioms-0000...axioms-0001",
                     "/releases/download/axioms-0001/export.ndjson.zst", "/pull/2"):
            self.present('href="%s%s"' % (REPO, href), page)
        self.absent("/tree/main-0000/proof-axioms", page)
        self.assertEqual(sorted(data["boards"]), ["axioms", "main"])
        self.assertEqual([len(data["boards"][b]) for b in ("main", "axioms")], [3, 2])
        self.assertEqual(data["boards"]["axioms"][1]["total"]["score"], 7654321)
        # two boards: two tabs, two panels, two lines in the overview
        self.assertEqual(roles(page).count("tab"), 2)
        self.assertEqual(page.count('<section class="panel'), 2)
        self.assertEqual(page.count('<g class="series slot-'), 2 * 2 + 2 * 2)
        # nothing on the page names a board that has no records, or its directory
        self.present("<li><code>proof-axioms/</code> for Bytes from the axioms</li>", page)
        for word in ("Source tokens", "proof-tokens", "Checking cost", "checking cost", "proof-cost",
                     "billion", "instructions of the check", "Lines of code", "proof-lines", "4.38.0"):
            self.absent(word, page.split("</style>")[1])
        for word in ("Main leaderboard", "main leaderboard", "Main proof"):
            self.absent(word, page)

    def test_three_boards(self):
        main, axioms, tokens = three_boards()
        page, data = self.build(main, axioms, tokens)
        self.assertEqual(sorted(data["boards"]), ["axioms", "main", "tokens"])
        tiles = texts_in(page, "tile")
        self.assertEqual(len(tiles), 3)
        # the unit and the numbers of the tokens board
        self.present("Source tokens", tiles[2])
        self.present("1,065,643 tokens", tiles[2])
        self.present("37.73% below the baseline of 1,711,387 tokens", tiles[2])
        self.absent("bytes", tiles[2])
        self.present('data-label="Tokens" role="cell"><strong>1,065,643</strong>', page)
        self.present('data-label="Above Mathlib" role="cell">600,000<', page)
        self.present('data-label="From the axioms" role="cell">7,000,000<', page)
        self.present(">Tokens</text>", page)                      # the y-axis title
        self.present(">1.5M</text>", page)                        # its compact ticks
        self.present("Baseline 1,711,387", page)
        self.present("for the 2 records of this leaderboard, from 1,711,387 tokens at entry 0, "
                     "the baseline, down to 1,065,643 tokens at entry 3", page)
        self.present("for the 3 records of this leaderboard, from 1,000,000 bytes at entry 0, "
                     "the baseline, down to 800,000 bytes at entry 2", page)
        # a board, its tab, its panel, its tile and its lines share one colour slot
        for board, slot in (("main", 1), ("axioms", 2), ("tokens", 3)):
            self.present('<section class="panel slot-%d" id="%s"' % (slot, board), page)
            self.present('id="tab-%s" class="tab slot-%d"' % (board, slot), page)
        self.assertEqual(page.count('<li class="tile slot-'), 3)
        self.assertEqual(roles(page).count("tab"), 3)
        # the tables carry every value: the overview is a picture of them
        self.assertEqual(page.count('<tbody class="rec"'), 3 + 2 + 2)

    def test_the_score_that_would_be_the_next_record(self):
        """The minimum improvement (RULES.md, section 7): the tiles give the largest score that
        would be a record, the text under them the percentage and the time from which on it holds."""
        judge = build.load_judge()
        rule = judge["minimum_improvement"]
        for thousandths, start, percent, since, scores in (
                (rule["thousandths"], rule["from"], "0.5%", None,
                 ("796,000", "7,616,049", "1,060,314", "1,304,700,437,934", "79,600")),
                (10, "2027-01-02T18:30:00Z", "1.0%", "2 January 2027, 18:30 UTC",
                 ("792,000", "7,577,777", "1,054,986", "1,298,144,154,326", "79,200"))):
            judge["minimum_improvement"] = {"thousandths": thousandths, "from": start}
            with mock.patch.object(build, "load_judge", lambda: judge):
                page, _ = self.build(*five_boards())
            tiles = texts_in(page, "tile-facts")
            self.assertEqual(len(tiles), 5)
            for facts, score, unit in zip(tiles, scores, ("bytes", "bytes", "tokens", "instructions", "lines")):
                self.present("To beat it%s %s or less" % (score, unit), facts.replace("\n", ""))
                # the bound on the tokens, on the board that has it and on no other
                self.assertEqual("with at most" in facts, unit == "lines")
            self.present("%s lines or less, with at most 1,040,000 tokens" % scores[4], tiles[4])
            text = " ".join(texts_in(page, "cta")[0].split())
            self.present("if it is at least %s smaller than the current one" % percent, text)
            if since is None:
                moment = dt.datetime.strptime(start, "%Y-%m-%dT%H:%M:%SZ")
                since = "%d %s" % (moment.day, moment.strftime("%B %Y, %H:%M UTC"))
            self.present("pull requests opened from %s on" % since, text)
            self.assertEqual(text.count("it is the rule for every pull request."), 1)
            self.present("On Checking cost and Lines of code it is the rule for every pull request.", text)
            self.present("only if its score is at least %s smaller" % percent, " ".join(page.split()))
            self.absent("{{", page.split("<script>")[0])
        # without a rule of its own, a board is not named there
        del judge["boards"]["cost"]["minimum_improvement"]
        with mock.patch.object(build, "load_judge", lambda: judge):
            page, _ = self.build(*four_boards())
        self.assertNotIn("Checking cost", texts_in(page, "cta")[0])
        self.assertNotIn("Lines of code", texts_in(page, "cta")[0])      # there is no such board here
        # a rule for which the page has no words, and a board that the judge does not know
        for own, fragment in (({"thousandths": 20}, "no words for the minimum improvement of cost"),
                              ({"from": "2027-03-01T00:00:00Z"}, "no words for the minimum improvement of cost"),
                              (None, "has no leaderboard cost")):
            if own is None:
                del judge["boards"]["cost"]
            else:
                judge["boards"]["cost"]["minimum_improvement"] = own
            with mock.patch.object(build, "load_judge", lambda: judge):
                with self.assertRaises(build.BuildError) as caught:
                    self.build(*four_boards())
            self.assertIn(fragment, str(caught.exception))

    def test_four_boards(self):
        """The board cost: its numbers are in billions, and the exact ones are never far."""
        page, data = self.build(*four_boards())
        self.assertEqual(sorted(data["boards"]), ["axioms", "cost", "main", "tokens"])
        self.assertEqual(data["boards"]["cost"][1]["cost"], {"instructions": 1311256721542, **COUNTED})
        self.present('<ul class="tiles tiles-4" role="list">', page)
        tile = " ".join(texts_in(page, "tile")[3].split())
        self.present("1,311 billion instructions", tile)
        self.present("71.08% below the baseline of 4,534 billion instructions", tile)
        self.present("1,304,700,437,934 instructions or less (1,304 bn)", tile)
        self.present('data-label="Instructions" role="cell"><strong>1,311 bn</strong> '
                     '<span class="exact">1,311,256,721,542</span></td>', page)
        self.present('<span class="d-abs">%s3,223 bn</span> <span class="d-rel">%s71.08%%</span>'
                     % (build.MINUS, build.MINUS), page)
        for column in ("Above Mathlib", "From the axioms"):
            self.present('data-label="%s" role="cell">' % column, page[page.index('id="cost"'):])
        # the chart: ticks, labels, description; the tooltip and the native titles are exact
        for text in (">2,000 bn</text>", ">1,311 bn</text>", ">Baseline 4,534 bn</text>", ">Instructions</text>",
                     "from 4,534 billion instructions at entry 0, the baseline, down to 1,311 billion "
                     "instructions at entry 5", "1,311,256,721,542 instructions, 2026-12-21"):
            self.present(text, page)
        audit = Audit()
        audit.feed(page)
        rows = json.loads(audit.raw["script"][0])["charts"]["board-cost"][1]
        self.assertEqual(rows[0]["b"], "1,311,256,721,542 instructions")
        self.assertEqual(rows[2]["t"], "%s3,222,544,094,164 (%s71.08%%) vs entry 0" % (build.MINUS, build.MINUS))
        # what the page says about the board only when it is there
        for word in ("<li><code>proof-cost/</code> for Checking cost</li>", "<h3>Checking cost</h3>",
                     "lake comparator</code> of\n  Lean&#160;v4.36.0", "DynamoRIO 11.3.0 with the small client",
                     "/README.md#checking-a-proof-for-checking-cost", 'class="panel slot-4" id="cost"'):
            self.present(word, page)

    def test_five_boards(self):
        """The board lines: the lines that the judge counted."""
        page, data = self.build(*five_boards())
        self.assertEqual(sorted(data["boards"]), sorted(BOARDS))
        self.assertEqual(data["boards"]["lines"][1]["lines"], {"lines": 80000, "counter": LINE_COUNTER})
        self.present('<ul class="tiles tiles-5" role="list">', page)
        tile = " ".join(texts_in(page, "tile")[4].split())
        self.present("80,000 lines", tile)
        self.present("%s below the baseline of %s lines" % (percent(BASELINE - 80000, BASELINE), "{:,}".format(BASELINE)), tile)
        table = page[page.index('id="lines"'):]
        for label, value in (("Lines counted", "<strong>80,000</strong>"), ("Tokens", "1,040,000"), ("Modules", "2")):
            self.present('data-label="%s" role="cell">%s<' % (label, value), table)
        # the lines of the files as submitted measure something else, and no board shows them
        for label in ("Lines", "Code lines", "Formatted lines"):
            self.absent('data-label="%s"' % label, page)
        self.assertEqual([data["boards"]["lines"][1]["source"][k] for k in ("lines", "code_lines")], [50, 40])
        # no number of the other leaderboards, whose base is another one
        for label in ("Above Mathlib", "From the axioms", "Checking cost", "Source tokens"):
            self.absent('data-label="%s"' % label, table)
        self.present("80,000 lines, 2026-12-23", page)
        # what the page says about the board only when it is there
        for word in ("<li><code>proof-lines/</code> for Lines of code</li>", "<h3>Lines of code</h3>",
                     "Lean&#160;4.38.0-rc2</a>", "/README.md#checking-a-proof-for-lines-of-code",
                     'class="panel slot-5" id="lines"'):
            self.present(word, page)
            self.absent(word, self.build(*four_boards())[0])

    def test_numbers_in_billions(self):
        for n, digits, text in (
                (1311256721542, 4, "1,311"), (4533800815706, 4, "4,534"), (297471572750, 4, "297.5"),
                (999949999999, 4, "999.9"), (999950000000, 4, "1,000"), (99994999999, 4, "99.99"),
                (99995000000, 4, "100.0"), (13749890201476, 4, "13,750"), (1, 4, "0.0000"),
                (1234567890123456, 4, "1,234,568"), (-83082219980, 4, "%s83.08" % build.MINUS)):
            self.assertEqual(build.in_billions(n, build.billion_places(n, digits)), text)
        self.assertEqual(build.in_billions(1304700437934, 0), "1,305")
        self.assertEqual(build.in_billions(1304700437934, 0, down=True), "1,304")
        self.assertEqual(build.in_billions(295984214886, 1), "296.0")
        self.assertEqual(build.in_billions(295984214886, 1, down=True), "295.9")
        # a change has as many decimals as the new number, and never more than four digits
        board = build.Board("cost", build.load_content(CONTENT)["boards"]["cost"], (), ())
        for delta, new, text in ((-1014037378835, 297471572750, "1,014 bn"), (-291212284963, 1311508951585, "291 bn"),
                                 (-1487357864, 295984214886, "1.5 bn")):
            self.assertEqual(board.fmt_change(delta, new), build.MINUS + text)

    def test_overview_puts_boards_of_different_units_on_one_axis(self):
        main, axioms, tokens = three_boards()
        page, _ = self.build(main, axioms, tokens)
        svgs = [a for t, a in attrs_of(page) if t == "svg"
                and "chart-overview" in a.get("aria-labelledby", "")]
        self.assertEqual(len(svgs), 2)                           # wide and compact
        self.present("% of baseline", page)
        for tick in ("0%", "20%", "100%"):
            self.present(">%s</text>" % tick, page)
        # each board is a percentage of its own baseline, labelled at its end
        for pct in ("80.00%", "85.05%", "62.27%"):
            self.present('class="end-label" x="', page)
            self.present(">%s</text>" % pct, page)
        self.present("Bytes above Mathlib at 80.00% of its baseline at entry 2, Bytes from the "
                     "axioms at 85.05% of its baseline at entry 4, Source tokens at 62.27% of "
                     "its baseline at entry 3", page)
        # the legend names every board, in boards.order
        legend = texts_in(page, "legend")
        self.assertEqual(legend, ["Bytes above Mathlib 80.00%Bytes from the axioms 85.05%Source tokens 62.27%"])
        # every line starts at 100% (the top of the plot) and only goes down
        points = overview_points(page)
        self.assertEqual(sorted(points), ["compact", "wide"])
        for size in (build.OVERVIEW_WIDE, build.OVERVIEW_COMPACT):
            series = points[size.name]
            self.assertEqual(sorted(series), ["0", "1", "2"])
            for ys in series.values():
                self.assertEqual(ys[0], size.top)
                self.assertEqual(ys, sorted(ys))

    def test_recent_records_group_by_entry_newest_first(self):
        main, axioms, tokens = three_boards()
        # one submission sets records on two boards: one entry, listed once
        axioms[1]["entry"] = 2
        axioms[1]["date"] = "2026-12-16"
        page, _ = self.build(main, axioms, tokens)
        events = texts_in(page, "event")
        self.assertEqual(len(events), 4)
        self.present("Entry 3 (sample 1) %s 18 Dec 2026" % build.MIDDOT, events[0])
        self.present("Source tokens", events[0])
        self.present(build.MINUS + "37.73%", events[0])
        self.absent("Bytes", events[0])
        self.present("Entry 2 (sample 2) %s 16 Dec 2026" % build.MIDDOT, events[1])
        self.present("Bytes above Mathlib", events[1])
        self.present("Bytes from the axioms", events[1])
        self.present("Entry 1 (sample 1) %s 15 Dec 2026" % build.MIDDOT, events[2])
        self.present("Entry 0 (sample 0) %s 14 Dec 2026" % build.MIDDOT, events[3])
        for e in events:
            self.absent("No. ", e)
        hrefs = [a.get("href") for t, a in attrs_of(page) if t == "a"]
        for target in ("#tokens-3", "#main-2", "#axioms-2", "#main-1"):
            self.assertIn(target, hrefs)

    def test_a_board_without_a_directory_is_left_out(self):
        with tempfile.TemporaryDirectory() as tmp:
            write_board(Path(tmp), "tokens", three_boards()[2])
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(len(texts_in(page, "tile")), 1)
        self.assertEqual(roles(page).count("tablist"), 0)           # one board: no toggle
        self.absent("data-tabs", page.split("<script>")[0])
        self.present('<section class="panel slot-3" id="tokens"', page)
        for board in ("main", "axioms"):
            self.absent('id="%s"' % board, page)
            self.absent('href="#%s"' % board, page)

    def test_number_formatting_comes_from_the_content_file(self):
        main, axioms, tokens = three_boards()
        text = CONTENT.read_text(encoding="utf-8").replace(
            'slot = 3\nformat = { group = ",", percent_places = 2 }',
            'slot = 3\nformat = { group = " ", percent_places = 1 }')
        self.assertNotEqual(text, CONTENT.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            content = Path(tmp) / "content.toml"
            content.write_text(text, encoding="utf-8")
            for name in ("style.css", "site.js"):
                shutil.copy(SITE / name, Path(tmp) / name)
            write_records(Path(tmp) / "r", main, axioms, tokens)
            page, _ = build_to(Path(tmp) / "r", Path(tmp) / "out", content=content, strict=True)
        self.present("1 065 643", page)
        self.present("37.7% below the baseline of 1 711 387 tokens", texts_in(page, "tile")[2])
        self.present("<strong>20.00%</strong> below the baseline of 1,000,000 bytes", page)


class Comparisons(Case):
    """[boards.lines.baseline]: before the records of lines the page shows entries 0 to 7, which are not
    records of it. Entry 0, OpenAI's proof, is the baseline. Their lines are in that table."""

    DAYS = (14, 17, 17, 17, 17, 17, 18, 18)

    def boards(self, *lines) -> dict:
        """five_boards() with entries 0 to 7 as records of tokens, and the given records of lines."""
        out = dict(zip(BOARDS, five_boards()))
        out["tokens"] = [tokens_record(n, 2121001 - 100000 * n, "2026-12-%d" % day, entry=n)
                         for n, day in enumerate(self.DAYS)]
        out["tokens"][0].update(label="OpenAI original", submitter="OpenAI", models=["unnamed <b>model</b>"])
        out["lines"] = list(lines) or [lines_record(0, 81800, "2026-12-29", entry=88),
                                       lines_record(1, 80000, "2026-12-30", entry=91, tokens=1040000)]
        return out

    @staticmethod
    def lines_of(n: int) -> int:
        return PROOFS["tokens-%04d" % n]["lines"]

    def build(self, boards: dict, content: Path = CONTENT, pending: list | None = None,
              formatted=FORMATTED, warnings: int = 0, **kwargs):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "records"
            for board, records in boards.items():
                write_board(root, board, records)
            if pending:
                (root / "pending.json").write_text(json.dumps({"pending": pending}), encoding="utf-8")
            if formatted is not None:
                (root / "formatted.json").write_text(json.dumps(formatted), encoding="utf-8")
            page, diag = build_to(root, Path(tmp) / "out", content, strict=True, **kwargs)
            data = json.loads((Path(tmp) / "out" / "records.json").read_text())
        self.assertEqual(len(diag.warnings), warnings, diag.warnings)
        self.warnings = diag.warnings
        audit = Audit()
        audit.feed(page)
        self.assertEqual((set(audit.tags) - ALLOWED_TAGS, {n for _, n, _ in audit.attrs} - ALLOWED_ATTRS), (set(), set()))
        return page, data, json.loads(audit.raw["script"][0])["charts"]

    def row(self, page: str, row_id: str) -> str:
        start = page.index('<tbody class="rec" id="%s"' % row_id)
        return page[start:page.index("</tbody>", start)]

    @staticmethod
    def panel(page: str, board: str) -> str:
        start = page.index('id="%s" aria-labelledby' % board)
        return page[start:page.index("</section>", start)]

    def test_the_tile_and_the_table(self):
        n = BASELINE
        page, _, _ = self.build(self.boards())
        tile = " ".join(texts_in(page, "tile")[4].split())
        self.present("80,000 lines", tile)
        self.present("%s below the baseline of {:,} lines".format(n) % percent(n - 80000, n), tile)
        self.present('<rect class="meter-fill" width="%s"' % percent(n - 80000, n), page)
        self.present("Entry 91 (sample 1), set on 30 December 2026", tile)     # the record, and what beats it
        self.present("79,600 lines or less, with at most 1,040,000 tokens", tile)
        # the records keep their ranks; the proofs under them have none
        self.assertEqual(table_rows(page)["lines"], [("lines-91", "1", "91"), ("lines-88", "2", "88")] + [
            ("lines-%d" % k, DASH, str(k)) for k in range(7, -1, -1)])
        for k in range(8):
            row, own = self.row(page, "lines-%d" % k), PROOFS["tokens-%04d" % k]["own"]
            self.present('data-label="Lines counted" role="cell"><span class="starred" title="Commands that define or change '
                         'notation or tactics, or run code: %d"><strong>%s</strong><span class="star" '
                         'aria-hidden="true">*</span><span class="sr"> with metaprograms of its own</span></span></td>'
                         % (own, "{:,}".format(self.lines_of(k))), row)
            self.present('data-label="Tokens" role="cell"><span class="muted">%s<' % DASH, row)
            self.present(">%s<" % percent(self.lines_of(k), n), row)
            self.present("2026-12-%d" % self.DAYS[k], row)
            self.absent("Checked by", row)                  # on the base of another board
            if k:
                step = self.lines_of(k - 1) - self.lines_of(k)
                self.present('<span class="d-abs">%s%s</span> <span class="d-rel">%s%s</span>' % (
                    build.MINUS, "{:,}".format(step), build.MINUS, percent(step, self.lines_of(k - 1))), row)
        last, first = self.row(page, "lines-0"), self.row(page, "lines-88")
        for text in ('<span class="muted">baseline</span>', ">100.00%<", ">OpenAI</span>", "&lt;b&gt;model&lt;/b&gt;",
                     '<span class="reclabel u">OpenAI original</span>', 'data-label="Modules" role="cell">2<'):
            self.present(text, last)
        # the change of record 0 is that from the row under it
        step = self.lines_of(7) - 81800
        self.present('<span class="d-abs">%s%s</span> <span class="d-rel">%s%s</span>' % (
            build.MINUS, "{:,}".format(step), build.MINUS, percent(step, self.lines_of(7))), first)
        self.present(">%s<" % percent(81800, n), first)
        self.present("<strong>81,800</strong></td>", first)
        self.present("Checked by", first)
        self.present('<span class="d-rel">%s2.20%%</span>' % build.MINUS, self.row(page, "lines-91"))
        # one asterisk each, and one note that explains them
        panel = " ".join(self.panel(page, "lines").split())
        self.assertEqual(panel.count('class="star"'), 8)
        for text in ("An asterisk (*) marks a proof that is shown for comparison.", "So entry&#160;8 itself is not listed."):
            self.assertEqual(panel.count(text), 1)
        for label in ("Formatted lines", "Lines", "Code lines"):
            self.absent('data-label="%s"' % label, panel)

    def test_the_links(self):
        """Those of a proof shown for comparison go to its own release, and record 0 has no diff."""
        page, _, _ = self.build(self.boards())
        links = {k: [a["href"] for t, a in attrs_of(self.row(page, "lines-%d" % k)) if t == "a"] for k in (0, 7, 88, 91)}
        self.assertEqual(links[0], [REPO + "/tree/tokens-0000/proof",
                                    REPO + "/releases/download/tokens-0000/export.ndjson.zst"])
        self.assertEqual(links[7], [REPO + "/tree/tokens-0007/proof", REPO + "/compare/tokens-0006...tokens-0007",
                                    REPO + "/releases/download/tokens-0007/export.ndjson.zst", REPO + "/pull/7"])
        self.assertEqual(links[88], [REPO + "/tree/lines-0000/proof-lines",
                                     REPO + "/releases/download/lines-0000/export.ndjson.zst"])
        self.assertIn(REPO + "/compare/lines-0000...lines-0001", links[91])
        self.absent("...lines-0000", page)

    def test_the_charts_and_the_recent_records(self):
        n = BASELINE
        now = percent(80000, n)
        values = [self.lines_of(k) for k in range(8)] + [81800, 80000]
        page, _, charts = self.build(self.boards())
        text = " ".join(self.panel(page, "lines").split())
        self.assertEqual(text.count(
            "from {:,} lines at entry 0, the baseline, down to 80,000 lines at entry 91, the current record, a "
            "reduction of ".format(n) + percent(n - 80000, n) + ". Number of records: 2. The proofs before the "
            "first record are shown for comparison and are not records."), 2)
        self.present("the baseline, entry 0. A hollow point is a proof that is shown for comparison and is not a "
                     "record.</figcaption>", text)
        self.assertEqual(text.count(">Baseline {:,}</text>".format(n)), 2)
        self.assertEqual([text.count('class="%s"' % c) for c in ("pt pt-compared", "pt", "pt pt-last")], [16, 2, 2])
        self.present("<title>Entry 0: {:,} lines, 2026-12-14</title>".format(n), text)
        main = self.panel(page, "main")
        self.present("the baseline, the first record.</figcaption>", main)
        self.absent("hollow", main)
        self.assertEqual(page.count("pt pt-compared"), 16)
        self.present("Lines of code at %s of its baseline at entry 91" % now, page)
        self.present("Lines of code " + now, texts_in(page, "legend")[0])
        self.absent("Each step down is a new record", " ".join(page.split()))
        # the line of the overview starts with the others, at 100% on 14 December
        for size in (build.OVERVIEW_WIDE, build.OVERVIEW_COMPACT):
            height = size.height - size.bottom - size.top
            ys = overview_points(page)[size.name]["4"]
            self.assertEqual(ys[0], size.top)
            for y, lines in zip(ys, values, strict=True):
                self.assertAlmostEqual(y, size.height - size.bottom - height * lines / n, delta=0.06)
        # the tooltips
        board = charts["board-lines"]
        self.assertEqual([r[0]["b"] for r in board], ["{:,} lines".format(v) for v in values])
        self.assertEqual(board[0][1]["t"], "Entry 0 %s OpenAI original %s 2026-12-14" % ((build.MIDDOT,) * 2))
        self.assertEqual(board[0][2]["t"], "Baseline")
        self.assertEqual(["For comparison, not a record" in [row.get("t") for row in entry] for entry in board],
                         [True] * 8 + [False] * 2)
        self.assertEqual(board[8][2]["t"], "%s{:,} (%s%s) vs entry 7".format(values[7] - 81800)
                         % (build.MINUS, build.MINUS, percent(values[7] - 81800, values[7])))
        self.assertEqual(board[8][3]["t"], percent(81800, n) + " of baseline")
        self.assertEqual(charts["board-main"][0][2]["t"], "Baseline")
        self.assertIn({"s": 5, "b": "100.00%", "t": "Lines of code, entry 0"}, charts["overview"][0])
        self.assertIn({"s": 5, "b": now, "t": "Lines of code, entry 91"}, charts["overview"][-1])
        # a record with its step, the same as in the table; entries 0 to 7 are not listed with this leaderboard
        content = CONTENT.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            for name in ("style.css", "site.js"):
                shutil.copy(SITE / name, Path(tmp) / name)
            path = Path(tmp) / "content.toml"
            path.write_text(content.replace("recent = 4", "recent = 20"), encoding="utf-8")
            events = texts_in(self.build(self.boards(), path)[0], "event")
        self.assertEqual(len(events), 10)
        self.present("Lines of code %s2.20%%" % build.MINUS, events[0])
        self.present("Lines of code %s%s" % (build.MINUS, percent(values[7] - 81800, values[7])), events[1])
        self.present("Entry 0 (", events[-1])
        self.present("Checking cost baseline", events[-1])
        for event in events[2:]:
            self.absent("Lines of code", event)

    def test_records_json(self):
        """The list of records has the records only; the other proofs are beside it."""
        _, data, _ = self.build(self.boards())
        self.assertEqual([(r["record"], r["entry"]) for r in data["boards"]["lines"]], [(0, 88), (1, 91)])
        shown = []
        for k, r in enumerate(data["boards"]["tokens"]):
            keys = [x for x in ("entry", "label", "date", "submitter", "models", "summary") if x in r]
            shown.append({"release": "tokens-%04d" % k, "lines": PROOFS["tokens-%04d" % k],
                          "source": {x: v for x, v in r["source"].items() if x != "tokens"}, **{x: r[x] for x in keys}})
            self.assertIn("tokens", r["source"])            # the record of tokens is as it was
        self.assertEqual(data["baselines"], {"lines": shown[0]})
        self.assertEqual(data["comparisons"], {"lines": shown[1:]})

    def test_only_record_0(self):
        """As on the day on which the leaderboard opened, in both kinds of chart."""
        n, before = BASELINE, self.lines_of(7)
        boards = self.boards(lines_record(0, 81800, "2026-12-29", entry=88))
        for mode in build.CHART_MODES:
            page, data, charts = self.build(boards, chart_mode=mode)
            self.assertEqual(len(data["boards"]["lines"]), 1)
            self.assertEqual([r[1:] for r in table_rows(page)["lines"]][:2], [("1", "88"), (DASH, "7")])
            self.present("%s below the baseline of" % percent(n - 81800, n), texts_in(page, "tile")[4])
            panel = self.panel(page, "lines")
            self.assertEqual(panel.count('class="pt'), 2 * 9)
            self.present("Number of records: 1.", panel)
            self.present('class="end-label"', panel)
            self.assertEqual(len(charts["board-lines"]), 9)
            self.present("Lines of code %s%s" % (build.MINUS, percent(before - 81800, before)), texts_in(page, "event")[0])

    def test_without_the_first_proof_record_0_is_the_baseline(self):
        """No record of entry 0 in the store, or entry 0 on the board itself."""
        some = {k: v for k, v in self.boards().items() if k != "tokens"}
        own = self.boards(lines_record(0, 81800, "2026-12-22", entry=0), lines_record(1, 80000, "2026-12-23", entry=91))
        for boards, tile in ((some, 3), ({"lines": some["lines"]}, 0), (own, 4)):
            page, data, charts = self.build(boards)
            self.present("2.20% below the baseline of 81,800 lines", texts_in(page, "tile")[tile])
            self.assertEqual([r[1] for r in table_rows(page)["lines"]], ["1", "2"])
            self.assertEqual(charts["board-lines"][0][2]["t"], "Baseline")
            self.assertEqual((data["baselines"], data["comparisons"]), ({}, {}))
            panel = self.panel(page, "lines")
            self.present("the baseline, the first record.</figcaption>", panel)
            for text in ("{:,}".format(BASELINE), "for comparison", "not a record", "asterisk", "pt-compared", 'class="star"'):
                self.absent(text, panel)
        # the board has no records: it is not there, and neither are these proofs
        boards = self.boards()
        del boards["lines"]
        page, data, _ = self.build(boards)
        self.assertEqual((data["baselines"], data["comparisons"]), ({}, {}))
        self.absent('id="lines"', page)

    def test_a_proof_that_is_missing_is_left_out(self):
        """There is no such release, or a submission of the same entry is being verified."""
        fewer = self.boards()
        del fewer["tokens"][6:]
        waiting = [{**pending("lines", entry=3, score=70000), "dir": "proof-lines"}]
        for boards, waits, left in ((fewer, None, (5, 4, 3, 2, 1, 0)), (self.boards(), waiting, (7, 6, 5, 4, 2, 1, 0))):
            page, data, _ = self.build(boards, pending=waits)
            self.assertEqual([r[0] for r in table_rows(page)["lines"]], ["lines-91", "lines-88"] + ["lines-%d" % k for k in left])
            self.assertEqual([r["entry"] for r in data["comparisons"]["lines"]], sorted(left)[1:])
            step = self.lines_of(left[0]) - 81800
            self.present("%s%s" % (build.MINUS, "{:,}".format(step)), self.row(page, "lines-88"))

    def test_the_file_of_counts_changes_nothing_here(self):
        """The baseline, the tile, the chart and the table of lines are the same without formatted.json
        and with any mistake in it. Only the column of the other boards is missing then."""
        page, data, charts = self.build(self.boards())
        self.assertEqual(page.count('class="c-formatted num">Formatted lines</th>'), 1)
        tile = " ".join(texts_in(page, "tile")[4].split())
        self.present("%s below the baseline of %s lines" % (percent(BASELINE - 80000, BASELINE), "{:,}".format(BASELINE)), tile)
        one_bad = {**PROOFS, "tokens-0003": {"lines": "5", "own": 1}}
        for formatted, fragment in (
                (None, None), ([], "expected an object"), ({**FORMATTED, "records": one_bad}, "records.tokens-0003.lines"),
                ({**FORMATTED, "counter": "fltlines-open 2"}, "counter: expected one of fltlines-open 1, got 'fltlines-open 2'"),
                ({**FORMATTED, "lean": "4.39.0"}, "lean: expected one of 4.38.0-rc2, got '4.39.0'")):
            with self.subTest(fragment=fragment):
                other, other_data, other_charts = self.build(self.boards(), formatted=formatted, warnings=int(fragment is not None))
                if fragment:
                    self.present(fragment, self.warnings[0])
                    self.present("; the page is built without the lines after formatting", self.warnings[0])
                self.absent("Formatted lines", other)
                self.assertEqual(self.panel(other, "lines"), self.panel(page, "lines"))
                for part in ("tile", "event", "legend", "overview-figure"):
                    self.assertEqual(texts_in(other, part), texts_in(page, part))
                self.assertEqual(overview_points(other), overview_points(page))
                self.assertEqual(other_charts, charts)
                for key in ("baselines", "comparisons"):
                    self.assertEqual(other_data[key], data[key])

    def test_another_count_in_the_file(self):
        """A warning, and one number for one proof on the whole page: that of content.toml."""
        page, data, _ = self.build(self.boards())
        for tag, count in (("tokens-0000", {"lines": 81800, "own": 91}), ("tokens-0000", {"lines": 1, "own": 0}),
                           ("tokens-0003", {**PROOFS["tokens-0003"], "own": 5}), ("tokens-0007", {"lines": 200000, "own": 74})):
            with self.subTest(tag=tag, count=count):
                other, other_data, _ = self.build(
                    self.boards(), formatted={**FORMATTED, "records": {**PROOFS, tag: count}}, warnings=1)
                self.assertEqual(self.warnings[0], "formatted.json: %s has %d lines and %d own commands, but content.toml says "
                                 "%d and %d; the page shows the latter" % (tag, *count.values(), *PROOFS[tag].values()))
                self.assertTrue(other == page, "the page is not the same")
                self.assertEqual(other_data, data)

    def test_proofs_that_do_not_fit_are_refused(self):
        """They would lie below record 0, or after it. That is a mistake in content.toml."""
        for record in (lines_record(0, self.lines_of(7), "2026-12-22", entry=88), lines_record(0, BASELINE, "2026-12-22", entry=88),
                       lines_record(0, 81800, "2026-12-17", entry=88), lines_record(0, 81800, "2026-12-13", entry=88)):
            with self.assertRaises(build.BuildError) as caught:
                self.build(self.boards(record))
            self.assertRegex(str(caught.exception), r"^boards.lines.baseline: tokens-000\d \(\d+ lines, 2026-12-1\d\) "
                                                    r"does not fit before record 0 ")
        back = self.boards()
        back["tokens"][1]["date"] = "2026-12-14"
        for r in back["tokens"][2:]:
            r["date"] = "2026-12-18"
        self.build(back)
        self.build(self.boards(lines_record(0, self.lines_of(7) - 1, "2026-12-18", entry=88)))

    def test_a_submission_that_is_being_verified(self):
        """Its change refers to the current record, its percentage to the baseline."""
        page, _, _ = self.build(self.boards(), pending=[
            {**pending("lines", entry=92, score=70000), "dir": "proof-lines"}])
        start = page.index('<tbody class="rec pending" id="lines-92"')
        row = page[start:page.index("</tbody>", start)]
        self.present('<span class="d-rel">%s%s</span>' % (build.MINUS, percent(10000, 80000)), row)
        self.present(">%s<" % percent(70000, BASELINE), row)

    def test_the_other_leaderboards_do_not_change(self):
        """Without the table in content.toml the rest of the page is the same."""
        text = CONTENT.read_text(encoding="utf-8")
        start = text.index("[boards.lines.baseline]\nproofs")
        with tempfile.TemporaryDirectory() as tmp:
            for name in ("style.css", "site.js"):
                shutil.copy(SITE / name, Path(tmp) / name)
            path = Path(tmp) / "content.toml"
            path.write_text(text[:start] + text[text.index("[boards.lines.html]"):], encoding="utf-8")
            before, old, old_charts = self.build(self.boards(), path)
        page, new, charts = self.build(self.boards())
        self.assertNotEqual(before, page)
        self.assertEqual(old["boards"], new["boards"])
        self.assertEqual(texts_in(before, "tile")[:4], texts_in(page, "tile")[:4])
        for board in BOARDS[:4]:
            self.assertEqual(self.panel(before, board), self.panel(page, board))
            self.assertEqual(old_charts["board-" + board], charts["board-" + board])


def entry_boards() -> tuple:
    """As on the site after the seeding of Source tokens, and two submissions later.

    main and axioms: records 0 to 18 without an entry field (as published; record N of the
    two boards is one commit, so the page derives entry N for it); tokens: records 0 to 8
    with entries 0 to 8. Then entry 19 sets main record 19 and tokens record 9 (two boards,
    two record numbers), and entry 20 sets axioms record 19 only (one board)."""
    start = dt.date(2026, 12, 1)
    day = [(start + dt.timedelta(days=k)).isoformat() for k in range(21)]
    main = [main_record(n, 50000000 - 1000000 * n, day[n]) for n in range(19)]
    axioms = [axioms_record(n, 175000000 - 1000000 * n, day[n]) for n in range(19)]
    tokens = [tokens_record(n, 2121001 - 100000 * n, day[n], entry=n) for n in range(9)]
    c19, c20 = hashlib.sha1(b"submission 19").hexdigest(), hashlib.sha1(b"submission 20").hexdigest()
    main.append(sample_record("main", 19, 30000000, 150000000, day[19], tokens=1040000,
                              entry=19, commit=c19))
    tokens.append(sample_record("tokens", 9, 600000, 7000000, day[19], tokens=1040000,
                                entry=19, commit=c19))
    late = sample_record("axioms", 19, 30000000, 150000000, day[20], entry=20, commit=c20)
    late["label"] = "<i>late</i> & \"axioms\""
    late["pr"] = 31
    axioms.append(late)
    for r in main + axioms + tokens:
        r["summary"] = "Shortened a lemma, entry %d." % r.get("entry", r["record"])
        if r is not late:
            r.pop("label")
    for r in main[:19] + axioms[:19]:
        r.pop("entry", None)
    return main, axioms, tokens


class Rows(HTMLParser):
    """(tbody id, rank, entry) of every row of the leaderboards, in page order."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []
        self.cell = None
        self.inside = False

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "tbody" and a.get("class") == "rec":
            self.rows.append([a.get("id"), "", ""])
            self.inside = True
        elif tag in ("td", "th") and self.inside:
            classes = (a.get("class") or "").split()
            self.cell = 1 if "c-rank" in classes else 2 if "c-entry" in classes else None

    def handle_endtag(self, tag):
        if tag in ("td", "th"):
            self.cell = None
        elif tag == "tbody":
            self.inside = False

    def handle_data(self, data):
        if self.cell:
            self.rows[-1][self.cell] += data


def table_rows(page: str) -> dict:
    parser = Rows()
    parser.feed(page)
    out: dict = {}
    for rid, rank, entry in parser.rows:
        out.setdefault(rid.rsplit("-", 1)[0], []).append((rid, rank, entry))
    return out


def svg_of(page: str, key: str) -> str:
    """The markup of the svg element whose title id starts with key (chart-tokens-wide ...)."""
    start = page.index('aria-labelledby="%s-title' % key)
    return page[start:page.index("</svg>", start)]


class Entries(Case):
    """Records are named by entry, the same on every board; tags keep record numbers."""

    @classmethod
    def setUpClass(cls):
        main, axioms, tokens = entry_boards()
        cls.boards = BOARDS[:3]
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens)
            cls.page, cls.diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
            cls.data = json.loads((Path(tmp) / "out" / "records.json").read_text())
        audit = Audit()
        audit.feed(cls.page)
        cls.text = "".join(audit.text)
        cls.island = json.loads(audit.raw["script"][0])["charts"]
        cls.attrs = audit.attrs

    def test_rank_and_entry_are_the_first_two_columns(self):
        heads = [t for t in texts_in(self.page, "board")]
        self.assertEqual(len(heads), 3)
        for board in self.boards:
            table = self.page[self.page.index('aria-labelledby="%s-h">' % board):]
            head = table[:table.index("</thead>")]
            self.assertLess(head.index(">Rank<"), head.index(">Entry<"))
            self.assertLess(head.index(">Entry<"), head.index(">Date<"))
        rows = table_rows(self.page)
        # rank 1 at the top for the current record, then 2, 3, ... down the history
        self.assertEqual([r[1] for r in rows["tokens"]], [str(k) for k in range(1, 11)])
        self.assertEqual([r[2] for r in rows["tokens"]], ["19"] + [str(n) for n in range(8, -1, -1)])
        self.assertEqual([r[0] for r in rows["tokens"]][:2], ["tokens-19", "tokens-8"])
        self.assertEqual([r[2] for r in rows["main"]][:2], ["19", "18"])
        self.assertEqual([r[2] for r in rows["axioms"]][:2], ["20", "18"])
        self.assertEqual([r[1] for r in rows["axioms"]][-1], "20")
        self.present('<th class="c-entry num" data-label="Entry" scope="row" role="rowheader">'
                     '<span class="entryno">19</span></th>', self.page)

    def test_release_tags_keep_the_record_numbers(self):
        hrefs = [v for _, n, v in self.attrs if n == "href"]
        for tail in ("/tree/tokens-0009/proof", "/compare/tokens-0008...tokens-0009",
                     "/tree/main-0019/proof", "/compare/main-0018...main-0019",
                     "/tree/axioms-0019/proof-axioms", "/compare/axioms-0018...axioms-0019",
                     "/pull/31", "/releases/download/tokens-0009/export.ndjson.zst"):
            self.assertIn(REPO + tail, hrefs)
        self.absent("tokens-0019", self.page)
        self.absent("axioms-0020", self.page)
        # the pull request stays in the links column, named by its number
        self.present('aria-label="PR #31, entry 20">PR #31</a>', self.page)
        self.present('aria-label="source, entry 19">source</a>', self.page)

    def test_the_same_entry_on_two_boards(self):
        tiles = texts_in(self.page, "tile")
        self.present("Entry 19, set on 20 December 2026", tiles[0])
        self.present("Entry 20 (<i>late</i> & \"axioms\"), set on 21 December 2026", tiles[1])
        self.present("Entry 19, set on 20 December 2026", tiles[2])
        events = texts_in(self.page, "event")
        self.assertEqual(len(events), 4)
        self.assertTrue(events[0].startswith("Entry 20 (<i>late</i> & \"axioms\") %s 21 Dec 2026"
                                             % build.MIDDOT), events[0])
        self.present("Bytes from the axioms", events[0])
        self.absent("Source tokens", events[0])
        self.assertTrue(events[1].startswith("Entry 19 %s 20 Dec 2026" % build.MIDDOT), events[1])
        self.present("Bytes above Mathlib", events[1])
        self.present("Source tokens", events[1])
        self.absent("axioms", events[1])
        self.assertTrue(events[2].startswith("Entry 18 %s " % build.MIDDOT), events[2])
        self.present("Bytes from the axioms", events[2])     # entry 18 on main and axioms only
        recent = self.page[self.page.index('<ol class="recent"'):]
        recent = recent[:recent.index("</ol>")]
        for target in ("#axioms-20", "#main-19", "#tokens-19", "#main-18", "#axioms-18"):
            self.present('href="%s"' % target, recent)
        ids = {v for _, n, v in self.attrs if n == "id"}
        for _, n, v in self.attrs:
            if n == "href" and v.startswith("#"):
                self.assertIn(v[1:], ids, v)

    def test_charts_label_and_tooltip_by_entry(self):
        tokens, axioms = self.island["board-tokens"], self.island["board-axioms"]
        self.assertTrue(tokens[-1][1]["t"].startswith("Entry 19 %s " % build.MIDDOT), tokens[-1])
        self.assertTrue(tokens[-1][2]["t"].endswith(" vs entry 8"), tokens[-1])
        self.assertTrue(axioms[-1][1]["t"].startswith("Entry 20 %s <i>late</i>" % build.MIDDOT))
        self.assertTrue(axioms[-1][2]["t"].endswith(" vs entry 18"), axioms[-1])
        last = self.island["overview"][-1]
        self.assertEqual([row["t"] for row in last[1:]],
                         ["Bytes above Mathlib, entry 19", "Bytes from the axioms, entry 20",
                          "Source tokens, entry 19"])
        # one tick per record in order on a board's own axis, labelled by entry
        for size in ("wide", "compact"):
            svg = svg_of(self.page, "chart-tokens-" + size)
            ticks = [t.split(">")[-1] for t in svg.split("</text>")
                     if 'class="tick"' in t and 'text-anchor="middle"' in t]
            self.assertEqual(ticks[:-1], ["0", "1", "2", "3", "4", "5", "6", "7", "8", "19"]
                             if size == "wide" else ["0", "2", "4", "6", "8"])
            self.present(">entry</text>", svg)
            self.present("<title>Entry 19: 1,040,000 tokens, 2026-12-20</title>", svg)
            self.present("for the 10 records of this leaderboard, from 2,121,001 tokens at "
                         "entry 0, the baseline, down to 1,040,000 tokens at entry 19", svg)
        svg = svg_of(self.page, "chart-overview-wide")
        self.present("Source tokens at 49.03% of its baseline at entry 19", svg)
        self.present("Bytes from the axioms at 85.71% of its baseline at entry 20", svg)
        self.present("<title>Source tokens, entry 19: 49.03%, 2026-12-20</title>", svg)

    def test_no_record_number_is_shown(self):
        import re
        shown = [self.text] + [v for _, n, v in self.attrs if n in ("aria-label", "data-help")]
        shown.append(json.dumps(self.island, ensure_ascii=False))
        for s in shown:
            self.assertIsNone(re.search(r"\b(?:[Rr]ecords? \d|No\. \d)", s), s[:200])
        self.present("Entry 20", self.text)

    def test_records_json_has_both_numbers(self):
        boards = self.data["boards"]
        self.assertEqual([r["record"] for r in boards["tokens"]], list(range(10)))
        self.assertEqual([r["entry"] for r in boards["tokens"]], list(range(9)) + [19])
        self.assertEqual([r["entry"] for r in boards["main"]], list(range(20)))
        self.assertEqual([r["entry"] for r in boards["axioms"]], list(range(19)) + [20])
        self.assertEqual(self.diag.warnings, [])

    def test_an_entry_sets_at_most_one_record_on_a_board(self):
        main, axioms, tokens = entry_boards()
        tokens[9]["entry"] = 8
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens)
            with self.assertRaises(build.BuildError) as caught:
                build.build(Path(tmp), None, CONTENT)
        self.assertIn("tokens/0009.json: entry: 8 is already the entry of record 8", str(caught.exception))
        # and a record without the field may not take the entry of another either
        main, axioms, tokens = entry_boards()
        main[19]["entry"] = 3
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens)
            with self.assertRaises(build.BuildError) as caught:
                build.build(Path(tmp), None, CONTENT)
        self.assertIn("main/0019.json: entry: 3 is already the entry of record 3", str(caught.exception))


class Toggle(Case):
    """The segmented control, and the page without JavaScript."""

    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), *five_boards())
            cls.page, _ = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        cls.tags = attrs_of(cls.page)

    def test_tabs_have_the_aria_roles_and_point_at_their_panels(self):
        lists = [a for t, a in self.tags if a.get("role") == "tablist"]
        self.assertEqual(len(lists), 1)
        self.assertEqual(lists[0]["aria-label"], "Leaderboards")
        tabs = [(t, a) for t, a in self.tags if a.get("role") == "tab"]
        self.assertEqual([t for t, _ in tabs], ["button"] * 5)
        ids = {a.get("id"): (t, a) for t, a in self.tags if "id" in a}
        for board, (tag, a) in zip(BOARDS, tabs):
            self.assertEqual(a["type"], "button")
            self.assertEqual(a["id"], "tab-" + board)
            self.assertEqual(a["aria-controls"], board)
            self.assertEqual(ids[board][0], "section")          # a deep link: #main, #tokens
            self.assertEqual(ids[board][1]["aria-labelledby"], board + "-h")
        # exactly one is selected, and only it is in the tab order
        selected = [a["aria-controls"] for _, a in tabs if a["aria-selected"] == "true"]
        self.assertEqual(len(selected), 1)
        self.assertEqual([a["tabindex"] for _, a in tabs],
                         ["0" if a["aria-controls"] in selected else "-1" for _, a in tabs])

    def test_first_visit_selects_the_board_changed_most_recently(self):
        # five_boards(): lines has the latest record (23 December)
        tab = [a for t, a in self.tags if a.get("role") == "tab" and a["aria-selected"] == "true"]
        self.assertEqual(tab[0]["aria-controls"], "lines")

    def test_without_javascript_every_board_is_shown(self):
        lists = [a for t, a in self.tags if a.get("role") == "tablist"]
        self.assertIn("hidden", lists[0])                        # site.js shows it
        panels = [a for t, a in self.tags if t == "section" and "panel" in a.get("class", "")]
        self.assertEqual([a["id"] for a in panels], list(BOARDS))
        for a in panels:
            self.assertNotIn("hidden", a)
            self.assertNotIn("role", a)                         # site.js makes them tabpanels
        roots = [a for t, a in self.tags if "data-tabs" in a]
        self.assertEqual(len(roots), 1)
        # every board has its own heading, chart and table, in the order of boards.order
        order = [self.page.index('id="%s-h"' % b) for b in BOARDS]
        self.assertEqual(order, sorted(order))
        for board in BOARDS:
            self.present('data-chart="board-%s"' % board, self.page)
            self.present('<table class="board" role="table" aria-labelledby="%s-h">' % board,
                         self.page)

    def test_the_script_drives_the_toggle(self):
        js = (SITE / "site.js").read_text(encoding="utf-8")
        for needle in ("[data-tabs]", "'tabpanel'", "aria-selected", "localStorage",
                       "hashchange", "ArrowRight", "ArrowLeft", "'Home'", "'End'",
                       "replaceState", "list.hidden = false"):
            self.present(needle, js)


class LatestBoard(unittest.TestCase):
    def board(self, name, date, pr):
        record = sample_record(name, 0, 100000, 1000000, date, tokens=10)
        record["pr"] = pr
        site = {"proof_dirs": ["proof", "proof-axioms"], "repo_url": REPO}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "0000.json"
            path.write_text(json.dumps(record), encoding="utf-8")
            parsed = build.parse_record(path, name, site, build.Diagnostics(strict=True))
        conf = {"ranked": "score", "slot": 1, "format": {"group": ",", "percent_places": 2},
                "also": []}
        return build.Board(name, conf, (parsed,))

    def test_latest_date_then_pull_request_then_order(self):
        a = self.board("main", "2026-12-20", 5)
        b = self.board("axioms", "2026-12-21", None)
        c = self.board("tokens", "2026-12-21", 9)
        self.assertIs(build.latest_board([a, b, c]), c)
        self.assertIs(build.latest_board([a, b]), b)
        d = self.board("tokens", "2026-12-21", None)
        self.assertIs(build.latest_board([a, b, d]), b)         # a tie: the first in order


class ContentFile(unittest.TestCase):
    """The [boards] table of content.toml is checked."""

    def assertRejects(self, old: str, new: str, fragment: str):
        text = CONTENT.read_text(encoding="utf-8")
        self.assertIn(old, text)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "content.toml"
            path.write_text(text.replace(old, new, 1), encoding="utf-8")
            with self.assertRaises(build.BuildError) as caught:
                build.load_content(path)
        self.assertIn(fragment, str(caught.exception))

    def test_board_definitions(self):
        self.assertRejects('ranked = "source.tokens"', 'ranked = "source.bytes"', "ranked must be")
        self.assertRejects('ranked = "source.tokens"', 'ranked = "kernel_instructions"',
                           "ranked must be one of score, total.score, source.tokens, cost.instructions, lines.lines")
        self.assertRejects('billions = { short = "bn", long = "billion" }', 'billions = true',
                           "format.billions")
        self.assertRejects('billions = { short = "bn", long = "billion" }',
                           'billions = { short = "bn", long = "" }', "format.billions")
        # the board that is ranked by the checking cost does not show it a second time
        self.assertRejects('{ measure = "source.tokens", col = "Source tokens", tip = "source tokens" },\n]\n\n'
                           '[boards.cost.html]',
                           '{ measure = "kernel_instructions", col = "x", tip = "y" },\n]\n\n[boards.cost.html]',
                           "also[2].measure")
        self.assertRejects("slot = 3", "slot = 1", "slot must be")
        self.assertRejects("slot = 3", "slot = 9", "slot must be")
        self.assertRejects("slot = 3", 'slot = "3"', "slot must be")
        order = 'order = ["main", "axioms", "tokens", "cost", "lines"]'
        self.assertRejects(order, 'order = ["main", "axioms", "cost", "lines"]', "[boards.tokens] is not listed")
        self.assertRejects(order, 'order = ["main", "axioms", "tokens", "cost", "lines", "other"]', "boards.other")
        self.assertRejects(order, 'order = ["main", "axioms", "tokens", "Cost", "lines"]', "boards.order must")
        self.assertRejects(order, 'order = ["main", "axioms", "tokens", "cost", "lines", "main"]', "boards.order must")
        self.assertRejects('name = "Source tokens"', 'name = ""', "name must be")
        self.assertRejects('name = "Source tokens"', 'title = "Source tokens"', "missing name")
        self.assertRejects('unit = "tokens"', 'unit = "tokens"\ncolor = "red"', "unknown key")
        self.assertRejects('{ measure = "score", col = "Above Mathlib", tip = "bytes above '
                           'Mathlib" },\n  { measure = "total.score"',
                           '{ measure = "source.tokens", col = "x", tip = "y" },\n  '
                           '{ measure = "total.score"', "also[0].measure")
        self.assertRejects('format = { group = ",", percent_places = 2 }\nchart_title = "Source',
                           'format = { group = "1", percent_places = 2 }\nchart_title = "Source',
                           "format.group")
        self.assertRejects('format = { group = ",", percent_places = 2 }\nchart_title = "Source',
                           'format = { group = ",", percent_places = 7 }\nchart_title = "Source',
                           "percent_places")
        self.assertRejects("method = ''", "methods = ''", "html")
        self.assertRejects("recent = 4", "recent = 0", "leaderboard.recent")

    def test_proofs_shown_for_comparison(self):
        text = CONTENT.read_text(encoding="utf-8")
        start = text.index("proofs = [\n")
        listed = text[start:text.index("\n]", start) + 2]
        row = '{ release = "tokens-0000", lines = 9, own = 1 }'
        many = ", ".join('{ release = "tokens-%04d", lines = %d, own = 1 }' % (k, 99 - k) for k in range(build.MAX_COMPARED + 1))
        for value in (row, "[]", "0", '"tokens-0000"', "[%s]" % many):
            self.assertRejects(listed, "proofs = " + value, "boards.lines.baseline.proofs must list 1 to")
        for value in ('"tokens-0000"', "0", "[%s]" % row):
            self.assertRejects(listed, "proofs = [%s]" % value, "boards.lines.baseline.proofs[0] must be a table")
        for tag in ('"lines-0000"', '"other-0000"', '"tokens"', '"tokens-0"', "0", '["tokens-0000"]'):
            self.assertRejects(listed, "proofs = [%s]" % row.replace('"tokens-0000"', tag), "proofs[0].release must be the release tag")
        self.assertRejects(listed, "proofs = [%s, %s]" % (row, row.replace("9", "8")), "proofs[1].release must be the release tag")
        for key, old in (("lines", "lines = 9"), ("own", "own = 1")):
            for value in ("0", "-5", "true", '"9"', "1.5", str(2 ** 53)):
                self.assertRejects(listed, "proofs = [%s]" % row.replace(old, "%s = %s" % (key, value)),
                                   "proofs[0].%s must be a positive integer" % key)
            self.assertRejects(listed, "proofs = [%s]" % row.replace(old, "other = 1"), "proofs[0]: missing " + key)
        self.assertRejects(listed, "proofs = [%s]" % row.replace(" }", ", tokens = 5 }"), "proofs[0]: unknown key")
        for lines in (9, 10):                                   # each has fewer lines than the one before it
            self.assertRejects(listed, "proofs = [%s, %s]" % (row, row.replace("0000", "0001").replace("9", str(lines))),
                               "proofs[1].lines must be smaller")
        self.assertRejects(listed, 'release = "tokens-0000"', "boards.lines.baseline: missing proofs")
        self.assertRejects(listed, listed + "\nlines = 5", "boards.lines.baseline: unknown key")
        about = text[text.index("about = '''"):text.index("[boards.lines.html]")]
        self.assertRejects(about, 'about = ""\n', "baseline.about must be")
        self.assertRejects(about, "", "boards.lines.baseline: missing about")
        self.assertRejects("[boards.lines.baseline]\nproofs", "[boards.tokens.baseline]\nproofs",
                           "boards.tokens.baseline: only for a board that is ranked by lines.lines")
        self.assertRejects("\nformatted = '''\n", "\nformatted = 5\nother = '''\n", "html.formatted must be a string")


class Corrections(Case):
    """[corrections] of content.toml: the page shows a corrected name or phrase."""

    FIX = ('[corrections.submitters]\n"team-bot" = "Ada <L>"\n\n[corrections.summaries]\n'
           'main-0001 = ["team-bot\'s", "Ada\'s"]\naxioms-0099 = ["x", "y"]\n\n'
           '[corrections.models]\nmain-0001 = ["Model <M>", "Model N"]\naxioms-0099 = ["x"]\n\n')

    def content(self, tmp: str, fix: str) -> Path:
        text = CONTENT.read_text(encoding="utf-8")
        head, rest = text.split("[corrections.submitters]", 1)
        for name in ("style.css", "site.js"):
            shutil.copy(SITE / name, Path(tmp) / name)
        path = Path(tmp) / "content.toml"
        path.write_text(head + fix + rest[rest.index("[chart]"):], encoding="utf-8")
        return path

    def test_names_and_phrases_are_replaced_everywhere(self):
        main = [main_record(0, 1000, "2026-12-14"), main_record(1, 900, "2026-12-15"),
                main_record(2, 800, "2026-12-16")]
        main[0]["submitter"] = "team-bot 2"                      # another name: left alone
        main[1]["summary"] = "Uses team-bot's lemma."            # the phrase is corrected first
        main[2]["summary"] = "Team-bot, team-bot's #3, team-bots, @team-bot, x.org/team-bot/a, team-bot."
        main[2]["submitter"] = "team-bot"
        with tempfile.TemporaryDirectory() as tmp:
            records, out = Path(tmp) / "records", Path(tmp) / "out"
            write_records(records, main)
            page, diag = build_to(records, out, self.content(tmp, self.FIX), strict=True)
            shown = json.loads((out / "records.json").read_text(encoding="utf-8"))["boards"]["main"]
        self.assertEqual(diag.warnings, [])
        self.assertEqual([r["submitter"] for r in shown], ["team-bot 2", "A. Tester", "Ada <L>"])
        self.assertEqual([r["summary"] for r in shown],
                         ["Record 0.", "Uses Ada's lemma.",
                          "Team-bot, Ada <L>'s #3, team-bots, @team-bot, x.org/team-bot/a, Ada <L>."])
        self.assertEqual([r["models"] for r in shown],
                         [main[0]["models"], ["Model <M>", "Model N"], main[2]["models"]])
        self.assertIn("&lt;L&gt;", page)                       # escaped like any other name
        self.assertIn("&lt;M&gt;", page)
        self.assertNotIn("<L>", page)
        self.assertNotIn("<M>", page)

    def test_the_table_is_optional_and_checked(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertNotIn("corrections", build.load_content(self.content(tmp, "")))
            for fix in ('[corrections.names]\na = "b"\n', '[corrections.submitters]\na = ""\n',
                        '[corrections.submitters]\na = 1\n', '[corrections.submitters]\na = " b"\n',
                        '[corrections.summaries]\nmain-1 = ["a", "b"]\n',
                        '[corrections.summaries]\nmain-0001 = "a"\n',
                        '[corrections.summaries]\nmain-0001 = ["", "b"]\n',
                        '[corrections.models]\nmain-1 = ["a"]\n', '[corrections.models]\nmain-0001 = "a"\n',
                        '[corrections.models]\nmain-0001 = []\n', '[corrections.models]\nmain-0001 = [1]\n',
                        '[corrections.models]\nmain-0001 = [" a"]\n', '[corrections]\nsubmitters = 3\n'):
                with self.assertRaises(build.BuildError, msg=fix) as caught:
                    build.load_content(self.content(tmp, fix))
                self.assertIn("corrections", str(caught.exception))

    def test_the_account_of_the_owner_is_shown_by_name(self):
        content = build.load_content(CONTENT)
        self.assertEqual(content["corrections"]["submitters"],
                         {"AVSagents": "Andrew Sutherland", "AVScodex": "Andrew Sutherland"})


class Shapes(unittest.TestCase):
    """Record sets of other sizes render, in both chart modes."""

    def render(self, main, axioms=None, tokens=None):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "records"
            write_records(directory, main, axioms, tokens)
            count = (len(main) + (1 if axioms is None else len(axioms))
                     + (len(tokens) if tokens else 0))
            for mode in build.CHART_MODES:
                page, diag = build_to(directory, Path(tmp) / mode, chart_mode=mode, strict=True)
                self.assertEqual(diag.warnings, [])
                # a marker per record in each size of its board's chart and of the overview
                self.assertEqual(page.count('class="pt'), 4 * count)
                # the positions a reader steps through are the same in both sizes and in
                # the tooltip data, however closely records crowd together
                island = page.split('id="chart-data">', 1)[1].split("</script>", 1)[0]
                charts = json.loads(island)["charts"]
                for tag, a in attrs_of(page):
                    if tag == "svg" and "data-snaps" in a:
                        key = a["aria-labelledby"].split()[0].split("-")
                        name = "overview" if key[1] == "overview" else "board-" + key[1]
                        self.assertEqual(len(a["data-snaps"].split()), len(charts[name]), name)

    def test_single_record(self):
        self.render([main_record(0, 1000000, "2026-12-14")])

    def test_no_models(self):
        record = main_record(0, 1000000, "2026-12-14")
        record["models"] = []
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), [record])
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(page.count('<span class="u"><span class="w">none</span></span>'), 1)  # the table
        self.assertIn("A. Tester", texts_in(page, "tile")[0])

    def test_names_wrap_between_words(self):
        """Each word of a name is a span of its own (it wraps between words, not inside one or
        at its hyphens), in the table, the tile and the recent records; a word longer than
        NAME_WORD_MAX characters is not, and wraps anywhere like the rest of the text."""
        long_word = "x" * (build.NAME_WORD_MAX + 1)
        record = main_record(0, 1000000, "2026-12-14")
        record["submitter"] = "weiwensangsang"
        record["models"] = ["Gemini Neon", "GPT-6.3-Astra", long_word]
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), [record])
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(page.count('<span class="u"><span class="w">weiwensangsang</span></span>'),
                         1)                                                   # the table
        self.assertEqual(page.count('<span class="w">GPT-6.3-Astra,</span>'), 3)
        self.assertEqual(page.count('<span class="w">Neon,</span> '), 3)
        self.assertEqual(page.count(' %s</span>' % long_word), 3)
        self.assertNotIn('<span class="w">' + long_word, page)

    def test_two_records_same_day(self):
        self.render([main_record(0, 1000000, "2026-12-14"),
                     main_record(1, 999999, "2026-12-14")])

    def test_boards_of_different_lengths(self):
        start = dt.date(2026, 12, 14)
        main = [main_record(i, 1000000 - 2000 * i, (start + dt.timedelta(days=i)).isoformat())
                for i in range(30)]
        axioms = [axioms_record(i, 9000000 - 70000 * i,
                                (start + dt.timedelta(days=40 * i)).isoformat())
                  for i in range(4)]
        tokens = [tokens_record(i, 50000 - 300 * i,
                                (start + dt.timedelta(days=3 + 2 * i)).isoformat())
                  for i in range(9)]
        self.render(main, axioms)
        self.render(main[:1], axioms)
        self.render(main, axioms, tokens)
        self.render(main[:1], axioms[:1], tokens[:1])

    def test_many_records_over_years(self):
        start = dt.date(2026, 12, 14)
        for count, gap in ((40, 3), (150, 11), (400, 9)):
            records = [main_record(i, 1000000 - 2000 * i,
                                   (start + dt.timedelta(days=gap * i)).isoformat())
                       for i in range(count)]
            self.render(records)


class Helpers(unittest.TestCase):
    def test_repo_link(self):
        good = [REPO + "/releases/download/main-0017/main-0017.ndjson.zst",
                REPO + "/blob/main/README.md"]
        bad = ["javascript:alert(1)", "JAVASCRIPT:alert(1)", "data:text/html,x", "//evil.example/x",
               "http://github.com/AndrewVSutherland2/FLTspeedrun/x",
               "https://github.com.evil.example/AndrewVSutherland2/FLTspeedrun/x",
               "https://evil.example/https://github.com/AndrewVSutherland2/FLTspeedrun/x",
               "https://github.com@evil.example/AndrewVSutherland2/FLTspeedrun/x",
               "https://github.com/AndrewVSutherland2/FLTspeedrunX/x",
               "https://github.com/AndrewVSutherland2/FLTspeedrun.evil/x",
               "https://github.com/AndrewVSutherland2/FLTspeedrun",
               "https://github.com/AndrewVSutherland2/FLTspeedrun/",
               REPO + "/../../evil/repo", REPO + "/a/../../../evil", REPO + "/%2e%2e/%2e%2e/evil",
               REPO + "/x?y=1", REPO + "/x#frag", REPO + "/x y", REPO + "/x\ny",
               REPO + '/x"onclick="alert(1)', REPO + "/x<script>", REPO + "//evil",
               REPO + chr(92) + "evil", " " + REPO + "/x", REPO + "/" + "a" * 400, None, 5, ["x"]]
        for url in good:
            self.assertEqual(build.repo_link(url, REPO), url)
        for url in bad:
            self.assertIsNone(build.repo_link(url, REPO), url)

    def test_clean_text(self):
        self.assertEqual(build.clean_text("  a \t\n b  ", 10), "a b")
        self.assertEqual(build.clean_text("x" * 50, 10), "x" * 9 + build.ELLIPSIS)
        self.assertEqual(build.clean_text(chr(0x202E) + "abc" + chr(0), 10), "abc")
        self.assertEqual(build.clean_text(chr(0xD800) + "a" + chr(0xE000), 10), "a")
        self.assertEqual(len(build.clean_text("e" + chr(0x301) * 50, 80)),
                         1 + build.MAX_COMBINING_RUN)
        self.assertEqual(build.clean_text("Fej" + chr(0xE9) + "r", 10), "Fej" + chr(0xE9) + "r")

    def test_escaping(self):
        self.assertEqual(build.el("a", {"href": 'x"y'}, "<b>&"),
                         '<a href="x&quot;y">&lt;b&gt;&amp;</a>')
        self.assertEqual(build.fill("{{a}} {{ b }}", {"a": "<", "b": build.Markup("<i>")}, "t"),
                         "&lt; <i>")
        with self.assertRaises(build.BuildError):
            build.fill("{{nope}}", {}, "t")
        self.assertEqual(build.safe_json({"k": "</script><!--&" + chr(0x2028)}).count("<"), 0)
        self.assertEqual(json.loads(build.safe_json(["</script>"])), ["</script>"])

    def test_number_formatting(self):
        self.assertEqual(build.fmt_int(-1234567), build.MINUS + "1,234,567")
        self.assertEqual(build.fmt_int(1234567, " "), "1 234 567")
        self.assertEqual(build.fmt_int(1234567, ""), "1234567")
        self.assertEqual(build.fmt_pct(36141614, 70061681), "51.59")
        self.assertEqual(build.fmt_pct(1, 3), "33.33")
        self.assertEqual(build.fmt_pct(2, 3), "66.67")
        self.assertEqual(build.fmt_pct(1, 8, 2), "12.50")
        self.assertEqual(build.fmt_pct(1, 8, 1), "12.5")
        self.assertEqual(build.fmt_pct(5, 1000, 0), "1")          # half rounds up
        self.assertEqual(build.fmt_change_pct(-15318, 39938329), build.MINUS + "0.04%")
        self.assertEqual(build.fmt_change_pct(-100, 39938329), build.MINUS + "<0.01%")
        self.assertEqual(build.fmt_change_pct(-100, 39938329, 1), build.MINUS + "<0.1%")
        self.assertEqual(build.fmt_change_pct(-100, 39938329, 0), build.MINUS + "<1%")
        self.assertEqual(build.fmt_duration(78), "78 s")
        self.assertEqual(build.fmt_duration(152.4), "2.5 min")
        self.assertEqual(build.fmt_duration(1402), "23 min")
        self.assertEqual(build.fmt_duration(9000), "2.5 h")
        self.assertEqual(build.nice_axis(70061681), (80000000, 20000000))
        self.assertEqual(build.nice_axis(204674856), (250000000, 50000000))
        self.assertEqual(build.nice_axis(999), (1000, 200))
        self.assertEqual(build.nice_axis(4530685414044), (5 * 10 ** 12, 10 ** 12))
        self.assertEqual(build.fmt_axis(5 * 10 ** 12, 10 ** 12), "5,000 bn")
        self.assertEqual(build.fmt_axis(500000000, 500000000), "0.5 bn")
        self.assertEqual(build.fmt_axis(20000000, 20000000), "20M")
        self.assertEqual(build.fmt_axis(2500000, 500000), "2.5M")
        self.assertEqual(build.fmt_axis(1000000, 500000), "1M")
        self.assertEqual(build.fmt_axis(40000, 20000), "40K")
        self.assertEqual(build.fmt_axis(800, 200), "800")
        self.assertEqual(build.fmt_axis(0, 500000), "0")

    def test_content_fragments_must_be_well_formed(self):
        with self.assertRaises(build.BuildError):
            build.check_page("<!doctype html><html><body><p>unclosed</body></html>")
        with self.assertRaises(build.BuildError):
            build.check_page('<html><body><p id="a"></p><p id="a"></p></body></html>')


# The records as published on GitHub up to record 19 of main and axioms (record.json: date and
# commit; release: created_at), with no entry field.  Record N of the two boards is one commit.
PUBLISHED_DATES = (["2026-12-14"] + ["2026-12-17"] * 5 + ["2026-12-18"] * 3 + ["2026-12-19"] * 8
                   + ["2026-12-20", "2026-12-21", "2026-12-21"])
PUBLISHED_CREATED = {
    "main": ["2026-12-20T20:14:55Z", "2026-12-20T20:14:56Z", "2026-12-20T20:14:56Z", "2026-12-20T20:14:57Z",
             "2026-12-20T20:14:57Z", "2026-12-20T20:14:58Z", "2026-12-20T20:14:58Z", "2026-12-20T20:14:59Z",
             "2026-12-20T20:14:59Z", "2026-12-20T20:15:00Z", "2026-12-20T20:15:01Z", "2026-12-20T20:15:01Z",
             "2026-12-20T20:15:02Z", "2026-12-20T20:15:03Z", "2026-12-20T20:15:04Z", "2026-12-20T20:15:05Z",
             "2026-12-20T20:15:05Z", "2026-12-20T20:15:06Z", "2026-12-21T09:58:07Z", "2026-12-21T15:49:23Z"],
}
PUBLISHED_CREATED["axioms"] = list(PUBLISHED_CREATED["main"])


def submission(k: int) -> str:
    return hashlib.sha1(b"published %d" % k).hexdigest()


def published_boards() -> dict:
    """The store after pull request #16: main 0 to 20 and axioms 0 to 19, without entry
    fields; main 20 (its own commit, the same day as record 19) alone."""
    main = [sample_record("main", n, 50000000 - 100000 * n, 50000000 + 5000000, PUBLISHED_DATES[n],
                          commit=submission(n)) for n in range(20)]
    axioms = [sample_record("axioms", n, 400000, 175000000 - 100000 * n, PUBLISHED_DATES[n],
                            commit=submission(n)) for n in range(20)]
    main.append(sample_record("main", 20, 50000000 - 100000 * 20, 55000000, "2026-12-21",
                              commit=submission(20)))
    for r in main + axioms:
        r.pop("entry", None)
    return {"main": main, "axioms": axioms}


class EntryNumbers(Case):
    """Records published before the entry field existed get their entry from the commits, as
    .github/scripts/fltci.py gives it (test_fltci.py has the same cases)."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self._tmp.name) / "records"

    def tearDown(self):
        self._tmp.cleanup()

    def entries(self, boards: dict, created: dict | None = None) -> dict:
        if self.dir.exists():
            shutil.rmtree(self.dir)
        for board, records in boards.items():
            write_board(self.dir, board, records)
        if created is not None:
            (self.dir / "published.txt").write_text("".join(
                "%s-%04d %s\n" % (b, n, t) for b, ts in created.items() for n, t in enumerate(ts)),
                encoding="utf-8")
        content = build.load_content(CONTENT)
        loaded = build.load_records(self.dir, content, build.Diagnostics(strict=True))
        return {b.id: [r.entry for r in b.records] for b in loaded}

    def test_the_order_of_the_boards_is_that_of_the_judge(self):
        config = json.loads((build.REPO_DIR / "judge" / "config.json").read_text(encoding="utf-8"))
        self.assertEqual(list(config["boards"]), build.load_content(CONTENT)["boards"]["order"])

    def test_the_published_records(self):
        boards = published_boards()
        want = {"main": list(range(21)), "axioms": list(range(20))}
        self.assertEqual(self.entries(boards), want)
        created = {b: list(PUBLISHED_CREATED[b]) for b in ("main", "axioms")}
        created["main"].append("2026-12-21T17:30:00Z")
        self.assertEqual(self.entries(boards, created), want)

    def test_a_record_of_another_commit_on_the_same_day(self):
        boards = published_boards()
        boards["axioms"].append(sample_record("axioms", 20, 400000, 170000000, "2026-12-21",
                                              commit=submission(99)))
        boards["axioms"][20].pop("entry", None)
        want = {"main": list(range(21)), "axioms": list(range(20)) + [21]}
        self.assertEqual(self.entries(boards), want)
        created = {b: list(PUBLISHED_CREATED[b]) for b in ("main", "axioms")}
        created["main"].append("2026-12-21T17:30:00Z")
        created["axioms"].append("2026-12-21T18:00:00Z")
        self.assertEqual(self.entries(boards, created), want)
        # had its release been created first, it would have been entry 20 (and fltci.py agrees)
        created["axioms"][20] = "2026-12-21T17:00:00Z"
        self.assertEqual(self.entries(boards, created),
                         {"main": list(range(20)) + [21], "axioms": list(range(21))})

    def test_token_seeds_and_a_later_record_keep_their_entries(self):
        boards = published_boards()
        boards["axioms"].append(sample_record("axioms", 20, 400000, 170000000, "2026-12-21",
                                              commit=submission(99)))
        boards["axioms"][20].pop("entry", None)
        boards["tokens"] = [sample_record("tokens", n, 600000, 7000000, PUBLISHED_DATES[n],
                                          tokens=2121001 - 1000 * n, entry=n, commit=submission(n))
                            for n in range(9)]
        boards["tokens"].append(sample_record("tokens", 9, 600000, 7000000, "2026-12-22",
                                              tokens=1000000, entry=22, commit=submission(22)))
        got = self.entries(boards)
        self.assertEqual(got, {"main": list(range(21)), "axioms": list(range(20)) + [21],
                               "tokens": list(range(9)) + [22]})


def pending(board: str, entry: int | None = 5, score: int | None = 700000, state: str = "verifying",
            **more) -> dict:
    """A submission without a record, as .github/scripts/fltci.py (pending_entries) lists it."""
    out = {"board": board, "commit": "c" * 40, "dir": {"main": "proof", "axioms": "proof-axioms",
                                                       "tokens": "proof-tokens", "cost": "proof-cost",
                                                       "lines": "proof-lines"}[board],
           "date": "2026-12-21", "state": state, "entry": entry, "submitter": "B. Waiting", "models": ["Model Y"],
           "summary": "Not a record yet.", "pr": 77, "score": score}
    out.update(more)
    return out


HOSTILE_TEXT = "</td></table><script>alert(1)</script><a href='https://evil.example'>x</a>"


class PendingEntries(Case):
    """records/pending.json: a merged submission is listed apart from the records until it is one."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name) / "records"
        write_records(self.root, *three_boards())
        self.before = self.build()

    def tearDown(self):
        self._tmp.cleanup()

    def put(self, *entries):
        (self.root / "pending.json").write_text(json.dumps({"pending": list(entries)}), encoding="utf-8")

    def build(self, *entries, **kwargs):
        if entries:
            self.put(*entries)
        return build_to(self.root, Path(self._tmp.name) / "out", **kwargs)[0]

    def rejects(self, fragment, *entries):
        with self.assertRaises(build.BuildError) as cm:
            self.build(*entries)
        self.assertIn(fragment, str(cm.exception))

    def row(self, page, row_id):
        i = page.index('id="%s"' % row_id)
        return page[page.rindex("<tbody", 0, i):page.index("</tbody>", i)]

    def test_no_file_and_an_empty_list_change_nothing(self):
        self.put()
        self.assertEqual(self.build(), self.before)
        for name in ('class="mark"', 'class="tile-pending"'):
            self.absent(name, self.before)

    def test_one_board_in_the_tile_and_the_table(self):
        page = self.build(pending("main"), strict=True)
        tiles = texts_in(page, "tile")
        self.assertEqual([t for t in tiles if "being verified" in t], [tiles[0]])
        self.assertIn("being verified 700,000 Entry 5 %s B. Waiting %s Model Y" % (build.MIDDOT, build.MIDDOT), tiles[0])
        # the current record of the tile, its number and its reduction are still those of the record
        self.assertEqual(texts_in(page, "tile-number"), texts_in(self.before, "tile-number"))
        self.assertEqual(texts_in(page, "tile-facts"), texts_in(self.before, "tile-facts"))
        row = self.row(page, "main-5")
        self.assertIn('class="rec pending"', row)
        for text in ("700,000", "being verified", build.MINUS + "100,000", "Not a record yet."):
            self.assertIn(text, row)
        self.assertIn("B. Waiting", "".join(texts_in(row, "c-who")))
        # first in its table, without a rank; the current record keeps rank 1
        table = page[page.index('<section class="panel slot-1" id="main"'):]
        self.assertLess(table.index('id="main-5"'), table.index('id="main-2"'))
        self.absent("rankno", row)
        self.assertIn('<span class="rankno">1</span>', self.row(page, "main-2"))

    def test_no_release_link(self):
        row = self.row(self.build(pending("main")), "main-5")
        links = [a["href"] for tag, a in attrs_of(row) if tag == "a"]
        self.assertEqual(links, ["%s/tree/%s/proof" % (REPO, "c" * 40), "%s/compare/main-0002...%s" % (REPO, "c" * 40),
                                 "%s/pull/77" % REPO])
        self.absent("releases/", row)
        self.absent("main-0003", row)

    def test_it_is_nowhere_among_the_records(self):
        page = self.build(pending("main"), pending("tokens", score=1000000))

        def data(p):
            return p[p.index('id="chart-data"'):p.index("</script>", p.index('id="chart-data"'))]

        def chosen(p):
            return [a["id"] for _, a in attrs_of(p) if a.get("aria-selected") == "true"]

        # charts, their tooltips, the recent records and records.json do not know it
        for key in ("overview", "main", "axioms", "tokens"):
            for size in ("wide", "compact"):
                name = "chart-%s-%s" % (key, size)
                self.assertEqual(svg_of(page, name), svg_of(self.before, name), name)
        self.assertEqual(data(page), data(self.before))
        self.assertEqual(texts_in(page, "recent"), texts_in(self.before, "recent"))
        records = json.loads((Path(self._tmp.name) / "out" / "records.json").read_text())
        self.assertEqual({b: len(r) for b, r in records["boards"].items()}, {"main": 3, "axioms": 2, "tokens": 2})
        self.assertNotIn("B. Waiting", json.dumps(records))
        self.assertEqual(chosen(page), chosen(self.before))      # nor does it decide which board is shown first

    def test_every_board_shows_it_in_the_same_way(self):
        write_board(self.root, "cost", four_boards()[3][:1])
        write_board(self.root, "lines", five_boards()[4][:1])
        page = self.build(pending("main"), pending("axioms", score=7000000), pending("tokens", score=1000000),
                          pending("cost", score=1204700437934), pending("lines", entry=7, score=79000))
        self.present("<strong>1,205 bn</strong>", page)
        self.present('<span class="d-abs">%s3,329 bn</span>' % build.MINUS, self.row(page, "cost-5"))
        shapes = []
        for tile in page[page.index('<ul class="tiles tiles-5 tiles-waiting"'):page.index('<p class="cta"')].split('<li class="tile ')[1:]:
            block = tile[tile.index('<p class="tile-pending">'):]
            shapes.append([(tag, a.get("class")) for tag, a in attrs_of(block)])
        self.assertEqual(len(shapes), 5)
        self.assertEqual(shapes, [shapes[0]] * 5)
        for b in BOARDS:
            self.assertIn("being verified", self.row(page, b + ("-7" if b == "lines" else "-5")))

    def test_the_mark_says_how_the_verification_stands(self):
        labels = build.load_content(CONTENT)["labels"]
        for state in build.PENDING_STATES:
            page = self.build(pending("main", state=state))
            self.assertEqual(texts_in(page, "mark"), [labels["pending_" + state]] * 2)
            self.assertIn(labels["pending_%s_note" % state], self.row(page, "main-5"))
        self.assertNotIn("being verified", " ".join(texts_in(self.build(pending("main", state="failed")), "tile")))

    def test_what_is_not_known_is_left_out(self):
        page = self.build(pending("main", score=None))
        self.assertIn("could not be read", self.row(page, "main-5"))
        self.assertIn("being verified Entry 5", " ".join(texts_in(page, "tile")[0].split()))
        page = self.build(pending("main", None, None, submitter=None, models=None, summary=None, pr=None), strict=True)
        row = self.row(page, "main-pending")
        self.absent("/pull/", row)
        self.assertIn("New entry", texts_in(page, "tile")[0])

    def test_a_corrected_name_is_shown(self):
        # [corrections.submitters] of the real content.toml, as on a record; its phrases go by release tag
        page = self.build(pending("main", submitter="AVSagents", summary="After AVSagents's record."),
                          pending("tokens", score=1000000, submitter="AVSagents 2"), strict=True)
        tiles = texts_in(page, "tile")
        self.assertIn("Andrew Sutherland", tiles[0])
        self.assertNotIn("AVSagents", tiles[0])
        row = self.row(page, "main-5")
        self.assertEqual(texts_in(row, "c-who"), ["Andrew Sutherland"])
        self.assertIn("After Andrew Sutherland", row)
        self.assertNotIn("AVSagents", row)
        self.assertIn("AVSagents 2", tiles[2])                            # another name is left alone
        # a submitter that is not known stays unknown
        self.assertNotIn("Andrew Sutherland", self.build(pending("main", submitter=None)).split('id="glance"')[1]
                         .split("</section>")[0])

    def test_its_text_is_untrusted(self):
        page = self.build(pending("main", submitter="</li>" + HOSTILE_TEXT[:60], summary=HOSTILE_TEXT,
                                  models=["<img src=x onerror=alert(1)>", chr(0x202E) + "evil" + chr(0x200B)]))
        audit, plain = Audit(), Audit()
        audit.feed(page)
        plain.feed(self.before)
        self.assertEqual(sorted(set(audit.tags) - ALLOWED_TAGS), [])
        self.assertEqual(sorted({name for _, name, _ in audit.attrs} - ALLOWED_ATTRS), [])
        self.assertEqual(audit.tags.count("script"), plain.tags.count("script"))
        for text in ("<script>alert", "<img", chr(0x202E), chr(0x200B)):
            self.absent(text, page)
        new = {h for _, h in audit.hrefs} - {h for _, h in plain.hrefs}
        self.assertEqual({h for h in new if not h.startswith((REPO + "/", "#main-"))}, set())
        self.assertIn(HOSTILE_TEXT, "".join(audit.text))                 # there, as text
        with self.assertRaises(build.BuildError):                         # strict: it was sanitized
            self.build(pending("main", submitter=chr(0x202E) + "x"), strict=True)

    def test_malformed_files_are_refused(self):
        good = pending("main")
        self.rejects("missing key(s) score", {k: v for k, v in good.items() if k != "score"})
        self.rejects("unknown key(s)", dict(good, url="https://evil.example"))
        self.rejects("expected one of", dict(good, state="published"))
        self.rejects("a full commit id", dict(good, commit="main"))
        self.rejects("expected one of", dict(good, dir="../x"))
        self.rejects("not a calendar date", dict(good, date="2026-02-30"))
        self.rejects("already has a record", dict(good, entry=2))
        self.rejects("listed twice", good, dict(good, commit="d" * 40))
        self.rejects("without an entry number", dict(good, entry=None), dict(good, entry=None, commit="d" * 40))
        self.rejects("is not below the current record", dict(good, score=800000))
        self.rejects("expected an integer", dict(good, score="1"))
        self.rejects("has no records", dict(good, board="other"))
        self.rejects("at most", dict(good, models=["m"] * 9))
        (self.root / "pending.json").write_text("{")
        self.rejects("not valid JSON")
        shutil.rmtree(self.root / "tokens")
        self.rejects("tokens has no records", pending("tokens", score=10))

    def test_two_submissions_to_one_board(self):
        page = self.build(pending("main", 5, 700000, "failed"), pending("main", 6, 600000, commit="d" * 40))
        order = [page.index('id="main-%d"' % n) for n in (6, 5, 2)]
        self.assertEqual(order, sorted(order))
        self.assertEqual(len(texts_in(page, "tile-pending")), 2)


class CheckingCost(Case):
    """instructions.json: the column "Checking cost" of the other leaderboards, for information."""

    COUNTS = {("main", 0): 1809156712345, ("main", 2): 13749890201476, ("tokens", 1): 950999999}

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.boards = dict(zip(BOARDS, three_boards()))
        # one submission, one export, records on two boards
        self.boards["axioms"][1]["export"] = dict(self.boards["main"][2]["export"])
        write_records(self.tmp / "records", *self.boards.values())
        self.good = {"lean": "4.36.0", "counter": "Some Program 9",
                     "unit": "user-space instructions",
                     "exports": {self.boards[b][n]["export"]["sha256"]: count
                                 for (b, n), count in self.COUNTS.items()}}
        self.good["exports"]["f" * 64] = 5                       # an export of no record here

    def tearDown(self):
        self._tmp.cleanup()

    def build(self, data=None, text=None, **kwargs):
        """The page with this file of counts next to the records, where fltci.py puts it."""
        path = self.tmp / "records" / "instructions.json"
        path.write_text(json.dumps(data) if text is None else text, encoding="utf-8")
        return build_to(self.tmp / "records", self.tmp / "out", **kwargs)

    def cells(self, page, board):
        """The checking cost column of a board, newest record first: (text, title)."""
        table = page[page.index('aria-labelledby="%s-h"><thead' % board):]
        table = table[:table.index("</table>")]
        out = []
        for part in table.split('data-label="Checking cost" role="cell">')[1:]:
            cell = part[:part.index("</td>")]
            title = [a.get("title") for _, a in attrs_of(cell)]
            out.append((cell.split(">")[1].split("<")[0], title[0]))
        return out

    def test_the_column_and_the_exact_numbers(self):
        page, diag = self.build(self.good, strict=True)
        self.assertEqual(diag.warnings, [])
        exact = ("13,750 bn", "13,749,890,201,476 instructions to check")
        self.assertEqual(self.cells(page, "main"),
                         [exact, ("not yet measured", None),
                          ("1,809 bn", "1,809,156,712,345 instructions to check")])
        # the same export on another board has the same count
        self.assertEqual(self.cells(page, "axioms"), [exact, ("not yet measured", None)])
        self.assertEqual(self.cells(page, "tokens"),
                         [("0.951 bn", "950,999,999 instructions to check"),
                          ("not yet measured", None)])
        # explained once under each table, with Lean and the counter; the ranking is as before
        self.assertEqual(page.count("<strong>Checking cost</strong>"), 3)
        text = " ".join(page.split())
        self.assertEqual(text.count("</code> of Lean&#160;v4.36.0 with all the processes"), 3)
        self.assertEqual(text.count("by a program (Some Program 9 with the small client in"), 3)
        self.present('<span class="rankno">1</span>', page)
        # exact in the chart's tooltip and in records.json, and left out where not measured
        audit = Audit()
        audit.feed(page)
        charts = json.loads(audit.raw["script"][0])["charts"]["board-main"]
        shown = [[row["t"] for row in entry if "to check" in row.get("t", "")] for entry in charts]
        self.assertEqual(shown, [["1,809,156,712,345 instructions to check"], [],
                                 ["13,749,890,201,476 instructions to check"]])
        data = json.loads((self.tmp / "out" / "records.json").read_text())["boards"]
        self.assertEqual([r.get("kernel_instructions") for r in data["main"]],
                         [1809156712345, None, 13749890201476])
        self.assertNotIn("kernel_instructions", data["main"][1])
        self.assertEqual(set(audit.tags) - ALLOWED_TAGS, set())
        self.assertEqual({name for _, name, _ in audit.attrs} - ALLOWED_ATTRS, set())

    def test_a_board_without_a_count_has_no_column(self):
        del self.good["exports"][self.boards["tokens"][1]["export"]["sha256"]]
        page, _ = self.build(self.good, strict=True)
        self.assertEqual(self.cells(page, "tokens"), [])
        self.assertEqual(page.count("<strong>Checking cost</strong>"), 2)
        self.good["exports"] = {}
        page, _ = self.build(self.good, strict=True)
        self.absent("Checking cost", page)

    def test_a_submission_that_is_being_verified_has_no_cost(self):
        (self.tmp / "records" / "pending.json").write_text(
            json.dumps({"pending": [pending("main")]}))
        page, _ = self.build(self.good, strict=True)
        self.assertEqual([text for text, _ in self.cells(page, "main")],
                         [build.load_content(CONTENT)["labels"]["missing"], "13,750 bn",
                          "not yet measured", "1,809 bn"])

    def test_a_bad_file_leaves_the_column_out(self):
        self.good["exports"], exports = {}, self.good["exports"]
        without, _ = self.build(self.good, strict=True)
        self.good["exports"] = exports
        text = json.dumps(self.good)
        sha = self.boards["main"][0]["export"]["sha256"]
        evil = "<script>alert(1)</script>"
        cases = [(dict(self.good, exports={**exports, sha: value}), "exports.%s" % sha)
                 for value in (0, -1, 2 ** 53, 1.5, 1e12, True, None, "1809156712345", evil, [1],
                               {"instr": 1})]
        cases += [(dict(self.good, exports={**exports, key: 1}), "the SHA-256 of an export")
                  for key in (evil, "", sha.upper(), sha[:-1], sha + "\n", "../" + sha)]
        cases += [(dict(self.good, **{key: value}), key) for key, value in (
            ("counter", evil), ("counter", ""), ("counter", "x" * 81), ("counter", "Program\n"),
            ("counter", 9), ("counter", "{{boards}}"), ("lean", evil), ("lean", "v4.36.0"),
            ("lean", 4.36), ("unit", "cycles"), ("unit", ["user-space instructions"]),
            ("exports", []), ("exports", None))]
        cases += [(dict(self.good, date="2026-12-25"), "unknown key"),
                  ({k: v for k, v in self.good.items() if k != "lean"}, "missing key"),
                  ([self.good], "expected an object")]
        cases = [(json.dumps(data), fragment) for data, fragment in cases]
        cases += [(text[:-1], "not valid JSON"), ("", "not valid JSON"),
                  (text.replace("1809156712345", "NaN"), "not valid JSON"),
                  (text.replace('"lean"', '"lean": "4.36.0", "lean"'), "duplicate key"),
                  ("[" * 100000, "not valid JSON"),
                  (text + " " * build.MAX_INSTRUCTIONS_BYTES, "not a regular file of at most")]
        for bad, fragment in cases:
            with self.subTest(fragment=fragment, bad=bad[-120:]):
                page, diag = self.build(text=bad)
                self.assertEqual(len(diag.warnings), 1)
                self.assertIn("instructions.json: ", diag.warnings[0])
                self.assertIn(fragment, diag.warnings[0])
                self.assertTrue(diag.warnings[0].isascii() and len(diag.warnings[0]) < 400)
                self.assertTrue(page == without, "the page is not the one without counts")
                # not fatal under --strict, or the file could stop the publication of a record
                page, diag = self.build(text=bad, strict=True)
                self.assertEqual((page == without, len(diag.warnings)), (True, 1))

    def test_command_line(self):
        def run(*args):
            return subprocess.run(
                [sys.executable, "-I", str(SITE / "build.py"), "--records",
                 str(self.tmp / "records"), "--out", str(self.tmp / "out"), *args],
                capture_output=True, text=True)
        page = self.tmp / "out" / "index.html"
        # without the file: record-board.yml checks a new record like this, and the page if
        # fltci.py could not read the counts (it says so)
        for args in (("--check", "--strict"), ()):
            done = run(*args)
            self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.absent("Checking cost", page.read_text(encoding="utf-8"))
        # page.yml: the file is next to the records, and no option names it
        self.build(self.good)
        done = run()
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.present("Checking cost", page.read_text(encoding="utf-8"))
        # another file
        done = run("--strict", "--instructions", str(self.tmp / "none.json"))
        self.assertEqual(done.returncode, 0)
        self.assertIn("warning: none.json: no such file; the page is built without", done.stderr)

    def test_short_numbers(self):
        for n, text in ((1, "0.000 bn"), (499999, "0.000 bn"), (500000, "0.001 bn"),
                        (950999999, "0.951 bn"), (999499999, "0.999 bn"),
                        (999500000, "1.00 bn"), (9994999999, "9.99 bn"), (9995000000, "10.0 bn"),
                        (99950000000, "100 bn"), (297471572750, "297 bn"),
                        (999499999999, "999 bn"), (999500000000, "1,000 bn"),
                        (3511182520650, "3,511 bn"), (13749890201476, "13,750 bn")):
            self.assertEqual(build.in_billions(n, build.billion_places(n, 3)) + " bn", text)

    def test_the_count_in_a_record_is_the_one_that_all_boards_show(self):
        """A record of the board cost carries its own count. Every record with that export shows
        it, whatever instructions.json says, and without that file too."""
        cost = four_boards()[3]
        cost[1]["export"] = dict(self.boards["main"][2]["export"])       # one export on three boards
        write_board(self.tmp / "records", "cost", cost)
        self.good["counter"] = COUNTED["counter"]
        shown = ("1,311 bn", "1,311,256,721,542 instructions to check")
        page, diag = self.build(self.good, strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(self.cells(page, "main"), [shown, ("not yet measured", None),
                                                    ("1,809 bn", "1,809,156,712,345 instructions to check")])
        self.assertEqual(self.cells(page, "axioms")[0], shown)
        self.assertEqual(self.cells(page, "cost"), [])                  # it is the ranked column there
        self.assertEqual(" ".join(page.split()).count('The leaderboard <a href="#cost">Checking cost</a> ranks by it.'), 3)
        data = json.loads((self.tmp / "out" / "records.json").read_text())["boards"]
        self.assertEqual([data[b][-1]["kernel_instructions"] for b in ("main", "axioms", "cost")], [1311256721542] * 3)
        self.assertEqual(data["cost"][0]["kernel_instructions"], 4533800815706)
        # counted with another Lean or another counter: such numbers cannot be compared
        for key, value in (("lean", "4.37.0"), ("counter", "DynamoRIO 12.0")):
            page, diag = self.build(dict(self.good, **{key: value}), strict=True)
            self.assertEqual(len(diag.warnings), 1)
            self.assertIn("instructions.json: not counted with the Lean and the counter of the records "
                          "(4.36.0, DynamoRIO 11.3.0)", diag.warnings[0])
            self.assertEqual(self.cells(page, "main")[2], ("not yet measured", None))
            self.assertEqual(self.cells(page, "main")[0], shown)
        (self.tmp / "records" / "instructions.json").unlink()
        page, diag = build_to(self.tmp / "records", self.tmp / "out", strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(self.cells(page, "main")[0], shown)
        self.assertEqual(self.cells(page, "tokens"), [])                # no record of it has a count
        self.present("by a program (DynamoRIO 11.3.0 with the small client in", " ".join(page.split()))


class FormattedLines(Case):
    """formatted.json: the column "Formatted lines" of the boards that are not ranked by them."""

    COUNTS = {"main-0000": (156149, 91), "main-0002": (84384, 1), "axioms-0000": (156149, 91), "axioms-0001": (60000, 0),
              "tokens-0001": (121879, 79), "cost-0000": (156149, 91), "cost-0001": (93781, 1)}
    TITLE = "Commands that define or change notation or tactics, or run code: %d"

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        write_records(self.tmp / "records", *five_boards())
        self.good = {**FORMATTED, "records": {tag: {"lines": n, "own": own} for tag, (n, own) in self.COUNTS.items()}}
        # the score of a record of lines is the judge's count, and there is no such release of main
        self.good["records"].update({"lines-0001": {"lines": 123, "own": 4}, "main-0077": {"lines": 456, "own": 4}})

    def tearDown(self):
        self._tmp.cleanup()

    def build(self, data=None, text=None, **kwargs):
        """The page with this file next to the records, where fltci.py puts it."""
        path = self.tmp / "records" / "formatted.json"
        path.write_text(json.dumps(data) if text is None else text, encoding="utf-8")
        return build_to(self.tmp / "records", self.tmp / "out", **kwargs)

    def cells(self, page, board):
        """The column of a board, newest record first: (what one sees, what a screen reader says, title)."""
        table = page[page.index('aria-labelledby="%s-h"><thead' % board):]
        table = table[:table.index("</table>")]
        out = []
        for part in table.split('data-label="Formatted lines" role="cell">')[1:]:
            cell = part[:part.index("</td>")]
            words = "".join(texts_in(cell, "sr"))
            seen = Audit()
            seen.feed(cell)
            text = "".join(seen.text)
            out.append((text.removesuffix(words), text.replace("*", ""), next((a["title"] for _, a in attrs_of(cell) if "title" in a), None)))
        return out

    def starred(self, n, own):
        return "{:,}*".format(n), "{:,} with metaprograms of its own".format(n), self.TITLE % own

    def test_the_column(self):
        page, diag = self.build(self.good, strict=True)
        self.assertEqual(diag.warnings, [])
        waits = ("not yet counted", "not yet counted", None)
        first = self.starred(156149, 91)
        self.assertEqual(self.cells(page, "main"), [self.starred(84384, 1), waits, first])
        self.assertEqual(self.cells(page, "axioms"), [("60,000", "60,000", None), first])      # nothing of its own
        self.assertEqual(self.cells(page, "tokens"), [self.starred(121879, 79), waits])
        self.assertEqual(self.cells(page, "cost"), [self.starred(93781, 1), first])
        self.assertEqual(self.cells(page, "lines"), [])                 # it is the score there
        for n in ("123", "456"):
            self.absent(">%s<" % n, page)
        # it replaces the lines of the files, and the modules stay
        self.assertEqual(page.count('class="c-formatted num">Formatted lines</th>'), 4)
        self.assertEqual(page.count('class="c-modules num">Modules</th>'), 5)
        for text in ('data-label="Lines"', 'data-label="Code lines"', "code lines", "Code lines"):
            self.absent(text, page)
        # one note under each table with the column says what the asterisk means
        text = " ".join(page.split())
        self.assertEqual(text.count("<strong>Formatted lines</strong> counts the lines"), 4)
        self.assertEqual(text.count("An asterisk (*) means that the proof defines notation, tactics or other"), 4)
        self.present('href="%s/blob/main/RULES.md#56-lines-of-code">rules of Lines of code</a>' % REPO, text)
        audit = Audit()
        audit.feed(page)
        self.assertEqual(set(audit.tags) - ALLOWED_TAGS, set())
        self.assertEqual({name for _, name, _ in audit.attrs} - ALLOWED_ATTRS, set())

    def test_records_json(self):
        """The new numbers beside those of the files, which stay."""
        self.build(self.good, strict=True)
        data = json.loads((self.tmp / "out" / "records.json").read_text())["boards"]
        shown = {"%s-%04d" % (b, r["record"]): r.get("formatted") for b in BOARDS for r in data[b]}
        self.assertEqual({tag: tuple(count.values()) for tag, count in shown.items() if count}, self.COUNTS)
        self.assertEqual(data["main"][0]["formatted"], {"lines": 156149, "own": 91})
        self.assertNotIn("formatted", data["main"][1])
        for board in BOARDS:
            for r in data[board]:
                self.assertEqual((r["source"]["lines"], r["source"]["code_lines"]), (50, 40))

    def test_nothing_else_changes(self):
        """Scores, ranks, charts and tiles do not depend on the file."""
        page, _ = self.build(self.good, strict=True)
        (self.tmp / "records" / "formatted.json").unlink()
        without, _ = build_to(self.tmp / "records", self.tmp / "out", strict=True)
        self.assertNotEqual(page, without)
        self.assertEqual(table_rows(page), table_rows(without))
        self.assertEqual(texts_in(page, "tile"), texts_in(without, "tile"))
        self.assertEqual(texts_in(page, "event"), texts_in(without, "event"))
        self.assertEqual(texts_in(page, "chart"), texts_in(without, "chart"))

    def test_a_board_without_a_count_has_no_column(self):
        del self.good["records"]["tokens-0001"]
        page, _ = self.build(self.good, strict=True)
        self.assertEqual(self.cells(page, "tokens"), [])
        self.assertEqual(page.count("<strong>Formatted lines</strong>"), 3)
        self.good["records"] = {}
        page, _ = self.build(self.good, strict=True)
        self.absent("Formatted lines", page)

    def test_a_submission_that_is_being_verified(self):
        (self.tmp / "records" / "pending.json").write_text(json.dumps({"pending": [pending("main")]}))
        page, _ = self.build(self.good, strict=True)
        self.assertEqual([cell[0] for cell in self.cells(page, "main")], [DASH, "84,384*", "not yet counted", "156,149*"])

    def test_a_bad_file_leaves_the_column_out(self):
        (self.tmp / "records" / "formatted.json").unlink(missing_ok=True)
        without, _ = build_to(self.tmp / "records", self.tmp / "out", strict=True)
        records, text = self.good["records"], json.dumps(self.good)
        evil = "<script>alert(1)</script>"
        cases = [(dict(self.good, records={**records, "main-0000": {"lines": 5, "own": 5, key: value}}), "records.main-0000.%s" % key)
                 for key, values in (("lines", (0, -1)), ("own", (-1,)))
                 for value in values + (2 ** 53, 1.5, 1e12, True, None, "156149", evil, [1], {"lines": 1})]
        cases += [(dict(self.good, records={**records, "main-0000": value}), "records.main-0000: ")
                  for value in (5, None, evil, [5, 5], {}, {"lines": 5}, {"own": 5}, {"lines": 5, "own": 5, evil: 1})]
        cases += [(dict(self.good, records={**records, key: {"lines": 5, "own": 5}}), "a release tag BOARD-NNNN")
                  for key in (evil, "", "main", "main-0", "main-00000", "Main-0000", "main-0000\n", "../main-0000", "{{boards}}")]
        cases += [(dict(self.good, **{key: value}), key) for key, value in (
            ("counter", evil), ("counter", ""), ("counter", "x" * 81), ("counter", 9), ("counter", "fltlines 1"),
            ("counter", "fltlines-open 2"), ("lean", evil), ("lean", "v4.38.0-rc2"), ("lean", "4.38.0"),
            ("lean", 4.38), ("unit", "tokens"), ("unit", ["lines"]), ("records", []), ("records", None))]
        cases += [(dict(self.good, date="2026-12-29"), "unknown key"),
                  ({k: v for k, v in self.good.items() if k != "lean"}, "missing key"), ([self.good], "expected an object")]
        cases = [(json.dumps(data), fragment) for data, fragment in cases]
        cases += [(text[:-1], "not valid JSON"), ("", "not valid JSON"), ("[" * 100000, "not valid JSON"),
                  (text.replace("84384", "NaN"), "not valid JSON"), (text.replace("84384", "9" * 5000), "not valid JSON"),
                  (text.replace('"lean"', '"lean": "4.38.0", "lean"'), "duplicate key"),
                  (text.replace('"main-0002"', '"main-0000"'), "duplicate key"),
                  (text + " " * build.MAX_FORMATTED_BYTES, "not a regular file of at most")]
        for bad, fragment in cases:
            with self.subTest(fragment=fragment, bad=bad[-120:]):
                # not fatal under --strict, or the file could stop the publication of a record
                for strict in (False, True):
                    page, diag = self.build(text=bad, strict=strict)
                    self.assertEqual(len(diag.warnings), 1)
                    self.assertTrue(diag.warnings[0].startswith("formatted.json: "))
                    self.assertTrue(diag.warnings[0].endswith("; the page is built without the lines after formatting"))
                    self.assertIn(fragment, diag.warnings[0])
                    self.assertTrue(diag.warnings[0].isascii() and len(diag.warnings[0]) < 400)
                    self.assertTrue(page == without, "the page is not the one without counts")

    def test_the_two_files_of_counts_do_not_depend_on_each_other(self):
        costs = {"lean": "4.36.0", "counter": COUNTED["counter"], "unit": "user-space instructions",
                 "exports": {main_record(0, 1000000, "2026-12-14")["export"]["sha256"]: 1809156712345}}
        path = self.tmp / "records" / "instructions.json"
        path.write_text(json.dumps(costs), encoding="utf-8")
        page, diag = self.build(text="{")
        self.assertEqual(len(diag.warnings), 1)
        self.present("1,809 bn", page)
        self.absent("Formatted lines", page)
        path.write_text("{", encoding="utf-8")
        page, diag = self.build(self.good)
        self.assertEqual(len(diag.warnings), 1)
        self.absent("1,809 bn", page)
        self.present("Formatted lines", page)

    def test_command_line(self):
        def run(*args):
            return subprocess.run(
                [sys.executable, "-I", str(SITE / "build.py"), "--records",
                 str(self.tmp / "records"), "--out", str(self.tmp / "out"), *args],
                capture_output=True, text=True)
        page = self.tmp / "out" / "index.html"
        other = self.tmp / "other.json"
        other.write_text(json.dumps(self.good), encoding="utf-8")
        for args, error, column in (
                ((), "", False), (("--formatted", str(other)), "", True),
                (("--strict", "--formatted", str(self.tmp / "none.json")),
                 "warning: none.json: no such file; the page is built without the lines after formatting\n", False)):
            done = run(*args)
            self.assertEqual((done.returncode, done.stderr), (0, error))
            self.assertEqual("Formatted lines" in page.read_text(encoding="utf-8"), column)
        # page.yml: the file is next to the records, and no option names it
        self.build(self.good)
        done = run()
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.present("Formatted lines", page.read_text(encoding="utf-8"))


class DocumentTests(unittest.TestCase):
    """What the documents say about the leaderboards is what judge/config.json says."""

    ROOT = SITE.parent
    DOCUMENTS = ("RULES.md", "README.md", "judge/README.md", "site/README.md", ".github/SETUP.md")
    CONFIG = json.loads((JUDGE / "config.json").read_text(encoding="utf-8"))

    def setUp(self):
        self.text = {d: (self.ROOT / d).read_text(encoding="utf-8") for d in self.DOCUMENTS}
        self.flat = {d: " ".join(t.split()) for d, t in self.text.items()}
        self.config = self.CONFIG["boards"]
        self.site = build.load_content(CONTENT)["boards"]

    def section(self, document, heading):
        """The text from a heading to the next one of the same or a higher level."""
        lines, headings = self.text[document].split("\n"), self.headings(document)
        self.assertEqual(list(headings.values()).count(heading), 1, "%s: %s" % (document, heading))
        start = next(i for i, h in headings.items() if h == heading)
        level = len(heading.split(" ")[0])
        end = next((i for i, h in headings.items() if i > start and len(h.split(" ")[0]) <= level), len(lines))
        return "\n".join(lines[start + 1:end])

    def headings(self, document):
        """{number of the line: heading}. A line in a block of code is no heading."""
        out, code = {}, False
        for i, line in enumerate(self.text[document].split("\n")):
            code ^= line.lstrip().startswith("```")
            if line.startswith("#") and not code:
                out[i] = line
        return out

    @staticmethod
    def rows(text):
        """The cells of the rows of the tables in the text, without the rules under the headings."""
        rows = [[c.strip() for c in line.strip("|").split("|")]
                for line in text.split("\n") if line.startswith("|")]
        return [r for r in rows if set("".join(r)) - set(":- ")]

    def test_the_boards(self):
        self.assertEqual(tuple(self.config), BOARDS)
        self.assertEqual(tuple(self.site["order"]), BOARDS)
        names = [b["name"] for b in self.config.values()]
        for board, conf in self.config.items():
            self.assertEqual(self.site[board]["name"], conf["name"])
            self.assertTrue((self.ROOT / conf["proof_dir"] / "FLT.lean").is_file(), board)
        tables = {
            "RULES.md": ("## 1. The task", ["**%s**", "[`%s/`](%s)", "`%sNNNN`"]),
            "judge/README.md": ("## The five boards", ["%s", "`%s/`", None]),
            ".github/SETUP.md": ("# Repository setup (for the owner)", ["%s", "`%s/`", None])}
        for document, (heading, (name, directory, tag)) in tables.items():
            cells = [c for r in self.rows(self.section(document, heading)) for c in r]
            found = [n for n in names if name % n in cells]
            self.assertEqual(sorted(found, key=lambda n: cells.index(name % n)), names, document)
            for board, conf in self.config.items():
                d = conf["proof_dir"]
                self.assertIn(directory % ((d,) * directory.count("%s")), cells, document)
                if tag:
                    self.assertIn(tag % conf["release_tag_prefix"], cells, document)
        for document in ("RULES.md", "README.md", "judge/README.md", ".github/SETUP.md"):
            self.assertIn("There are five leaderboards", self.text[document])
        for document, text in self.flat.items():
            for conf in self.config.values():
                self.assertIn("`%s/`" % conf["proof_dir"] if document != "site/README.md" else
                              '`"%s"`' % conf["proof_dir"], text, document)
            for old in ("There are four", "all four leaderboards", "all four boards", "the four boards",
                        "four directories", "site/cost"):
                self.assertNotIn(old, text, document)

    def test_the_tag_patterns(self):
        setup = self.section(".github/SETUP.md", "### 5.2 Tag ruleset `records`")
        for conf in self.config.values():
            self.assertEqual(setup.count("`%s*`" % conf["release_tag_prefix"]), 2)
            self.assertIn("`%sNNNN`" % conf["release_tag_prefix"], setup)

    def test_the_limits(self):
        """The table in section 6 of RULES.md, and the memory."""
        limits, judging = self.CONFIG["limits"], self.CONFIG["judging"]

        def kernels(b):
            return [k["name"] for k in (self.CONFIG["bases"][b["base"]] if "base" in b else self.CONFIG)["judging"]["kernels"]]

        head, *rows = self.rows(self.section("RULES.md", "## 6. Limits on checking"))
        self.assertEqual([n.strip() for c in head[1:] for n in c.split(",")],
                         [c["name"] for c in self.config.values()])
        column = {b: next(i for i, c in enumerate(head) if conf["name"] in c)
                  for b, conf in self.config.items()}
        steps = {"Count of the lines": lambda b: b.get("line_counter", {}).get("seconds"),
                 "Build from source": lambda b: b.get("build_export_seconds", limits["build_export_seconds"]),
                 "Checks of sections": lambda b: limits["score_seconds"],
                 "Count of the instructions": lambda b: (
                     judging["count_seconds"] if b["ranked"] == "instructions" else None),
                 **{name: lambda b, name=name: (b.get("kernel_seconds", limits["kernel_seconds"])
                                                if name in kernels(b) else None)
                    for name in ("Lean kernel", "con-ron", "con-leche")}}
        self.assertEqual(len(rows), len(steps))
        for row, (start, seconds) in zip(rows, steps.items()):
            self.assertTrue(row[0].startswith(start), row[0])
            for board, conf in self.config.items():
                s = seconds(conf)
                self.assertEqual(row[column[board]], "%d minutes" % (s // 60) if s else "none", row[0])
        self.assertIn("The build, the export, the count of the instructions and each kernel may use at most "
                      "{:,} MiB".format(limits["memory_mb"]), self.flat["RULES.md"])
        self.assertIn("a limit of %d minutes (`judging.count_seconds`) and {:,} MB".format(limits["memory_mb"])
                      % (judging["count_seconds"] // 60), self.flat["judge/README.md"])
        # the longer limits after the merge
        tokens, minutes = self.config["tokens"], judging["record_count_seconds"] // 60
        self.assertIn("That build may take %d minutes, or %d minutes on Source tokens, and that count %d minutes"
                      % (limits["record_build_export_seconds"] // 60, tokens["record_build_export_seconds"] // 60, minutes),
                      self.flat["RULES.md"])
        self.assertIn("the limit is %d minutes (`judging.record_count_seconds`)" % minutes, self.flat["judge/README.md"])
        # those of Lines of code after the merge, of one file, and of the size of its proof
        lines = self.config["lines"]
        counter = lines["line_counter"]
        self.assertEqual(lines["record_build_export_seconds"], lines["record_kernel_seconds"])
        self.assertIn("the build and each kernel may take %d minutes on Lines of code after the merge, and the count of "
                      "the lines %d minutes" % (lines["record_kernel_seconds"] // 60, counter["record_seconds"] // 60),
                      self.flat["RULES.md"])
        self.assertIn("the count of a single file may take at most %d minutes, or %d minutes after the merge"
                      % (counter["file_seconds"] // 60, counter["record_file_seconds"] // 60), self.flat["RULES.md"])
        self.assertIn("at most {:,} canonical bytes above Mathlib".format(lines["max_bytes_above_base"]),
                      self.flat["RULES.md"])

    def test_lines_of_code(self):
        """Its base, its condition on the tokens, and its minimum improvement."""
        board, rules, readme = self.config["lines"], self.flat["RULES.md"], self.flat["README.md"]
        base = self.CONFIG["bases"][board["base"]]
        for conf, name in ((self.CONFIG, "Checking cost"), (base, "Lines of code")):
            row = next(r for r in self.rows(self.section("RULES.md", "## 2. The frozen base")) if r[0].endswith(name))
            self.assertEqual(row[1], "`v%s`" % conf["build"]["lean_version"])
            self.assertTrue(row[2].startswith("`%s`" % conf["build"]["packages"][0]["rev"]), row[2])
            self.assertTrue(row[3].endswith("](judge/%s)" % conf["modules"]), row[3])
            self.assertIn("mathlib4/tree/%s)" % conf["build"]["packages"][0]["rev"], readme)
        self.assertIn("mathlib4/tree/%s" % base["build"]["packages"][0]["rev"], CONTENT.read_text(encoding="utf-8"))
        self.assertIn("on Lines of code those that come with Lean `v%s`" % base["judging"]["lean_version"], rules)
        self.assertEqual(LINE_COUNTER, board["line_counter"]["name"])
        self.assertTrue(board["tokens_must_not_rise"])
        self.assertIn("a record may not have more source tokens than the current record", rules)
        for option in board["refused_warnings"]:
            self.assertIn("Lean's warning `%s`" % option, rules)
            self.assertIn("the warning `%s`" % option, readme)
        for path in build.re.findall(r"\]\((judge/lines[A-Za-z0-9_./-]*)\)", self.text["RULES.md"]):
            self.assertTrue((self.ROOT / path).exists(), path)
        # the README has the lines of the baseline once, as content.toml does, and no other document has them
        number = "{:,}".format(BASELINE)
        self.assertIn("in the same layout and by the same counting rules, and has %s lines and " % number, readme)
        self.assertIn("makes up 20,262 of its lines (%d%%)" % round(100 * 20262 / BASELINE), readme)
        self.assertEqual(self.text["README.md"].count(number), 1)
        for text in [t for d, t in self.text.items() if d != "README.md"]:
            self.assertNotRegex(text, "%d|%s" % (BASELINE, number))
        content = CONTENT.read_text(encoding="utf-8")
        self.assertEqual((content.count(str(BASELINE)), content.count(number)), (1, 0))
        self.assertEqual([(tag, n["lines"], n["own"]) for tag, n in PROOFS.items()], [
            ("tokens-%04d" % k, *n) for k, n in enumerate((
                (156149, 91), (121879, 79), (105064, 77), (101020, 76),
                (99845, 77), (99258, 77), (92773, 74), (85939, 74)))])
        # the judge counts the other boards with the program and the Lean that the page expects
        measure = (JUDGE / "lines" / "open" / "measure.py").read_text(encoding="utf-8")
        self.assertIn('\nNAME = "%s" ' % build.FORMATTED_COUNTER, measure)
        self.assertEqual(FORMATTED["counter"], build.FORMATTED_COUNTER)
        self.assertEqual(FORMATTED["lean"], base["build"]["lean_version"])
        # the formatter by its name, and what the page and the README say about the notation
        for text in (readme, rules):
            self.assertIn("(https://github.com/leanprover/lean4/pull/15218)", text)
        for text in (readme, " ".join(content.split())):
            self.assertIn("their own notation accounts for about 1 to 3% of the lines.", text)
        # the minimum holds for every pull request, as its time is before the day on which the board was made
        rule = build.improvement.rule_for(self.CONFIG, "lines")
        self.assertEqual(rule["thousandths"], self.CONFIG["minimum_improvement"]["thousandths"])
        self.assertLess(build.improvement.read_time(rule["from"]), dt.datetime(2026, 12, 28))

    def test_the_commands_for_lines_of_code(self):
        """The program and the options that the main README tells a contestant to use exist."""
        commands = self.section("README.md", "### Checking a proof for Lines of code")
        self.assertIn("python3 judge/lines/local.py proof-lines", commands)
        known = subprocess.run([sys.executable, "-I", str(JUDGE / "lines" / "local.py"), "--help"],
                               capture_output=True, text=True, check=True).stdout
        for option in ("--text", "--build-log"):
            self.assertIn(option + " ", commands)
            self.assertIn(option + " ", known)

    def test_the_checking_cost(self):
        """The version of Lean, the counter and the minimum improvement."""
        judging, setup = self.CONFIG["judging"], (JUDGE / "cost" / "setup.sh").read_text(encoding="utf-8")
        metric = " ".join(self.section("RULES.md", "### 5.5 Checking cost").split())
        self.assertIn("Lean `v%s`" % judging["lean_version"], metric)
        for text in (metric, self.flat["judge/README.md"]):
            self.assertIn(judging["counter"], text)
        self.assertIn(judging["counter"].split()[1], setup)
        self.assertEqual(COUNTED, {"lean": judging["lean_version"], "counter": judging["counter"]})
        rule = build.improvement.rule_for(self.CONFIG, "cost")
        minimum = build.improvement.minimum(rule)
        self.assertIn("there the minimum of %s applies to every pull request" % minimum, self.flat["RULES.md"])
        # so its time is before the day on which the leaderboard was made
        self.assertLess(build.improvement.read_time(rule["from"]), dt.datetime(2026, 12, 26))
        for board in ("main", "axioms", "tokens"):
            self.assertEqual(build.improvement.rule_for(self.CONFIG, board), self.CONFIG["minimum_improvement"])

    def test_the_first_records_of_checking_cost(self):
        """The table in section 7 of RULES.md follows the rule that it states, and it is the only place with
        these numbers. The README has two of them, rounded."""
        rows = [r for r in self.rows(self.section("RULES.md", "## 7. Records")) if len(r) == 5][1:]
        self.assertEqual([r[0] for r in rows], [str(n) for n in range(14)])
        counts, entries = [int(r[1].replace(",", "")) for r in rows], [int(r[3]) for r in rows]
        self.assertEqual([r[1] for r in rows], ["{:,}".format(n) for n in counts])
        self.assertEqual(entries, sorted(set(entries)))
        self.assertEqual(len({r[2] for r in rows}), 14)
        rule = build.improvement.rule_for(self.CONFIG, "cost")
        for old, new in zip(counts, counts[1:]):
            self.assertLessEqual(new, build.improvement.largest_record(rule, old, "2026-12-26T00:00:00Z"))
        for document in set(self.DOCUMENTS) - {"RULES.md"}:
            for n in counts:
                self.assertNotRegex(self.text[document], "%d|%s" % (n, "{:,}".format(n)), document)
        first, last = (build.in_billions(n, 0) for n in (counts[0], counts[-1]))
        for text in ("checking it takes %s billion instructions" % first,
                     "Record 13 of Checking cost takes %s billion instructions" % last,
                     "For record 13 the number is about %s billion" % last):
            self.assertIn(text, self.flat["README.md"])

    def test_the_links_between_the_documents(self):
        """Every link to a heading of one of the documents, also from the page, finds it."""
        def anchor(heading):
            return "".join(c for c in heading.lower() if c.isalnum() or c in " -_").replace(" ", "-")
        anchors = {d: {anchor(h.lstrip("#").strip()) for h in self.headings(d).values()} for d in self.text}
        seen = 0
        for document, text in self.text.items():
            for path, name in build.re.findall(r"\]\(([A-Za-z./]*)#([^)]+)\)", text):
                target = os.path.normpath(os.path.join(os.path.dirname(document), path)) if path else document
                self.assertIn(name, anchors[target], "%s: %s#%s" % (document, path, name))
                seen += 1
        content = CONTENT.read_text(encoding="utf-8").replace("{{readme_url}}", "{{repo_url}}/blob/main/README.md")
        content = content.replace("{{rules_url}}", "{{repo_url}}/blob/main/RULES.md")
        for path, name in build.re.findall(r"\{\{repo_url\}\}/blob/main/([A-Za-z./]+)#([a-z0-9-]+)", content):
            self.assertIn(name, anchors[path], "content.toml: %s#%s" % (path, name))
            seen += 1
        self.assertGreater(seen, 20)               # they were read at all

    def test_the_commands_for_checking_cost(self):
        """The programs and options that the main README tells a contestant to use exist."""
        commands = self.section("README.md", "### Checking a proof for Checking cost")
        for path in ("judge/cost/setup.sh", "judge/build_lean4export.sh", "judge/export_local.sh",
                     "judge/cost/count.py"):
            self.assertIn(path + " ", commands.replace("\n", " "))
            self.assertTrue((self.ROOT / path).is_file(), path)
        self.assertIn("elan run --install %s lean --print-prefix" % self.CONFIG["judging"]["toolchain"], commands)
        known = subprocess.run([sys.executable, "-I", str(JUDGE / "cost" / "count.py"), "--help"],
                               capture_output=True, text=True, check=True).stdout
        for option in ("--tools", "--lean", "--challenge", "--export", "--out"):
            self.assertIn(option + " ", commands)
            self.assertIn(option + " ", known)
        for name in ("the main README", "judge/README.md"):
            text = commands if name == "the main README" else self.text[name]
            self.assertIn('judge/cost/setup.sh "$lean/counter"', text, name)


if __name__ == "__main__":
    unittest.main(verbosity=1)
