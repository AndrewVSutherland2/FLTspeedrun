#!/usr/bin/env python3
"""Tests for the FLTspeedrun site generator. Standard library only.

    python3 site/test_build.py

The main test builds the site from the deliberately hostile records in
site/tests/hostile/ (three leaderboards) and audits the result: nothing a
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
from html.parser import HTMLParser
from pathlib import Path

SITE = Path(__file__).resolve().parent
sys.path.insert(0, str(SITE))
import build  # noqa: E402

HOSTILE = SITE / "tests" / "hostile"
CONTENT = SITE / "content.toml"
REPO = "https://github.com/AndrewVSutherland2/FLTspeedrun"
BOARDS = ("main", "axioms", "tokens")       # boards.order in content.toml
PROOF_DIR = {"main": "proof", "axioms": "proof-axioms", "tokens": "proof"}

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
    role rx scope stroke-width tabindex text-anchor type viewbox visibility width x x1 x2 y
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
                  tokens: int | None = None) -> dict:
    """A valid record: score bytes above the base, total bytes from the axioms, and
    tokens of the source if given."""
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
        "source": {"commit": hashlib.sha1(b"%s%d" % (board.encode(), n)).hexdigest(),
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
    return record


def main_record(n: int, score: int, date: str) -> dict:
    return sample_record("main", n, score, score + 5000000, date)


def axioms_record(n: int, total: int, date: str) -> dict:
    return sample_record("axioms", n, 400000, total, date)


def tokens_record(n: int, tokens: int, date: str) -> dict:
    return sample_record("tokens", n, 600000, 7000000, date, tokens=tokens)


def write_board(root: Path, board: str, records: list) -> None:
    """Write records as board/0000.json, 0001.json, ... (by position), replacing the board."""
    directory = root / board
    directory.mkdir(parents=True, exist_ok=True)
    for old in directory.glob("*.json"):
        old.unlink()
    for i, r in enumerate(records):
        (directory / ("%04d.json" % i)).write_text(json.dumps(r), encoding="utf-8")


def write_records(root: Path, main: list, axioms: list | None = None,
                  tokens: list | None = None) -> None:
    """main/ and axioms/ (one default record unless given); tokens/ only if given."""
    write_board(root, "main", main)
    write_board(root, "axioms",
                [axioms_record(0, 9000000, "2026-12-14")] if axioms is None else axioms)
    if tokens is not None:
        write_board(root, "tokens", tokens)


def three_boards() -> tuple:
    main = [main_record(0, 1000000, "2026-12-14"), main_record(1, 900000, "2026-12-15"),
            main_record(2, 800000, "2026-12-16")]
    axioms = [axioms_record(0, 9000000, "2026-12-14"),
              sample_record("axioms", 1, 450000, 7654321, "2026-12-20")]
    tokens = [tokens_record(0, 1711387, "2026-12-14"), tokens_record(1, 1065643, "2026-12-18")]
    return main, axioms, tokens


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
        self.assertEqual([len(self.raw_records[b]) for b in BOARDS], [3, 2, 2])
        for board in BOARDS:
            blob = json.dumps(self.raw_records[board])
            for needle in ("<script>", "onerror=", "</script>", "}}"):
                self.present(needle, blob)
            self.assertTrue(any(len(r["submitter"]) >= 20000 for r in self.raw_records[board])
                            or board == "tokens")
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
        self.assertEqual(self.audit.tags.count("table"), 4)      # three leaderboards, the costs
        self.assertEqual(self.audit.tags.count("button"), 3)     # the three tabs, nothing else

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
        # PR x2; axioms: source x2, diff x1, PR x1; tokens: source x2, diff x1, PR x1.
        # Every export link was refused.
        self.assertEqual(len(self.audit.board_hrefs), 7 + 4 + 4)
        for href in self.audit.board_hrefs:
            self.assertTrue(href.startswith(REPO + "/"), href)
        for href in (REPO + "/pull/123", REPO + "/tree/main-0002/proof",
                     REPO + "/compare/main-0001...main-0002",
                     REPO + "/tree/axioms-0001/proof-axioms",
                     REPO + "/compare/axioms-0000...axioms-0001", REPO + "/pull/55",
                     REPO + "/tree/tokens-0001/proof", REPO + "/compare/tokens-0000...tokens-0001",
                     REPO + "/pull/77"):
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
        self.assertEqual(sorted(charts), ["board-axioms", "board-main", "board-tokens",
                                          "overview"])
        for board in BOARDS:
            self.assertEqual(len(charts["board-" + board]), len(self.raw_records[board]))

        def lines(entry):
            return [row.get("b", "") + row.get("t", "") for row in entry]

        main, axioms, tokens = (charts["board-" + b] for b in BOARDS)
        self.present("<script>alert(1)</script>", main[0][1]["t"])
        self.assertEqual(axioms[0][1]["t"], "Record 0 %s 2026-12-14" % build.MIDDOT)
        self.assertEqual(main[0][0]["b"], "900,000 bytes")
        self.assertIn("2,000,000 bytes from the axioms", lines(main[0]))
        self.assertEqual(axioms[1][0]["b"], "1,500,000 bytes")
        self.assertIn("950,000 bytes above Mathlib", lines(axioms[1]))
        self.assertEqual(tokens[1][0]["b"], "1,000 tokens")
        self.assertIn("850,000 bytes above Mathlib", lines(tokens[1]))
        self.assertIn("</svg><svg onload=alert(24)>", " ".join(lines(tokens[1])))
        # the overview: one entry per distinct date position (five here), every board's
        # standing record in it, keyed by the board's colour slot
        overview = charts["overview"]
        self.assertEqual(len(overview), 5)
        self.assertEqual([row.get("s") for row in overview[-1][1:]], [1, 2, 3])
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
                       '<button role="tab" aria-selected="true">'):
            self.present(needle, text)
        for needle in ("<script>alert", "<img", "<iframe", "<base", "<h1>pwned", "<svg/onload",
                       "<math", "<style>*", "<meta http-equiv=\"refresh\"", "<b onmouseover",
                       "<details", "<form", "<input", "<svg><script", "<button onclick",
                       "<svg onload", "<rect width=100%", "<h3>pwned", "<g onload"):
            self.absent(needle, self.page)
        self.assertEqual(roles(self.page).count("tab"), 3)
        self.assertEqual([a.get("aria-selected") for _, a in attrs_of(self.page)
                          if "aria-selected" in a].count("true"), 1)

    def test_hostile_text_in_the_tiles_and_the_recent_records(self):
        """The new places that show contestant text: the tiles (latest record of each
        board) and the list of recent records (submitter, models, summary, label)."""
        tiles = texts_in(self.page, "tile")
        self.assertEqual(len(tiles), 3)
        tokens_tile = tiles[2]
        self.present("Zo" + chr(0xEB) + ' <b>bold</b> & "quotes" and a line separator',
                     tokens_tile)
        self.present('No. 1 (<button role="tab" aria-selected="true">), set on', tokens_tile)
        self.present("</svg><svg onload=alert(24)>, <rect width=100% onclick=alert(27)>",
                     tokens_tile)
        recent = "".join(texts_in(self.page, "recent"))
        for needle in ('</script><script>alert(25)</script> data-chart="overview" {{main_score}}',
                       "<form action=https://evil.example/><input name=q></form>",
                       "Source tokens No. 1 (<button role=\"tab\" aria-selected=\"true\">)"):
            self.present(needle, recent)
        # and never an attribute value
        for tag, a in attrs_of(self.page):
            for name, value in a.items():
                self.absent("alert(", value or "")

    def test_long_and_odd_strings_are_bounded(self):
        for letter in "WXm":
            self.absent(letter * 100, self.page)
        self.assertLess(len(self.page.encode("utf-8")), 150_000)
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
        self.assertNotIn("tokens", data["boards"]["main"][0]["source"])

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
        self.assertEqual(sorted(os.listdir(HOSTILE)), ["axioms", "main", "tokens"])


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
        boards = (("main", self.good), ("axioms", self.good_axioms), ("tokens", self.good_tokens))
        for board, good in boards:
            for apply, fragment in cases:
                with self.subTest(board=board, fragment=fragment):
                    records = json.loads(json.dumps(good))
                    apply(records[1])
                    write_records(self.dir, self.good, self.good_axioms, self.good_tokens)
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

    def test_entry_number_is_optional_and_defaults_to_the_record_number(self):
        # Records published before entry numbers existed have none: their entry is their number.
        records = json.loads(json.dumps(self.good))
        records[0].pop("entry", None)
        records[1]["entry"] = 7
        write_records(self.dir, records, self.good_axioms, self.good_tokens)
        build.build(self.dir, None, CONTENT, strict=True)
        site = build.load_content(CONTENT)["site"]
        parsed = [build.parse_record(self.dir / "main" / ("%04d.json" % i), "main", site, build.Diagnostics(strict=True))
                  for i in (0, 1)]
        self.assertEqual([r.entry for r in parsed], [0, 7])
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
                         "(main/, axioms/, tokens/)")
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
    """What the page shows of each leaderboard: two today, three once tokens/ exists."""

    def build(self, main, axioms=None, tokens=None, **kwargs):
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens)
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
        self.present('No. 2 (<span class="u">sample 2</span>), set on', page)
        self.present("No. 1, set on", page)                      # no label: nothing in brackets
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
        # "How to take part" names every leaderboard of the contest, as the README does.
        # Nothing else on the page may name a board that has no records.
        start = page.index('<section id="submit"')
        outside = page[:start] + page[page.index("</section>", start):]
        self.present("Source tokens", page[start:])
        self.absent("Source tokens", outside)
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
        self.present("from 1,711,387 tokens at record 0 down to 1,065,643 tokens at record 1",
                     page)
        self.present("from 1,000,000 bytes at record 0 down to 800,000 bytes at record 2", page)
        # a board, its tab, its panel, its tile and its lines share one colour slot
        for board, slot in (("main", 1), ("axioms", 2), ("tokens", 3)):
            self.present('<section class="panel slot-%d" id="%s"' % (slot, board), page)
            self.present('id="tab-%s" class="tab slot-%d"' % (board, slot), page)
        self.assertEqual(page.count('<li class="tile slot-'), 3)
        self.assertEqual(roles(page).count("tab"), 3)
        # the tables carry every value: the overview is a picture of them
        self.assertEqual(page.count('<tbody class="rec"'), 3 + 2 + 2)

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
        self.present("Bytes above Mathlib at 80.00% of its baseline at record 2, Bytes from the "
                     "axioms at 85.05% of its baseline at record 1, Source tokens at 62.27% of "
                     "its baseline at record 1", page)
        # the legend names every board, in boards.order
        legend = texts_in(page, "legend")
        self.assertEqual(legend, ["Bytes above MathlibBytes from the axiomsSource tokens"])
        # every line starts at 100% (the top of the plot) and only goes down
        points = overview_points(page)
        self.assertEqual(sorted(points), ["compact", "wide"])
        for size in (build.OVERVIEW_WIDE, build.OVERVIEW_COMPACT):
            series = points[size.name]
            self.assertEqual(sorted(series), ["0", "1", "2"])
            for ys in series.values():
                self.assertEqual(ys[0], size.top)
                self.assertEqual(ys, sorted(ys))

    def test_recent_records_group_by_commit_newest_first(self):
        main, axioms, tokens = three_boards()
        # the same commit sets records on two boards: one entry
        axioms[1]["source"]["commit"] = main[2]["source"]["commit"]
        axioms[1]["date"] = "2026-12-16"
        page, _ = self.build(main, axioms, tokens)
        events = texts_in(page, "event")
        self.assertEqual(len(events), 4)
        self.present("18 Dec 2026", events[0])
        self.present("Source tokens No. 1 (sample 1)", events[0])
        self.present(build.MINUS + "37.73%", events[0])
        self.present("16 Dec 2026", events[1])
        self.present("Bytes above Mathlib No. 2 (sample 2)", events[1])
        self.present("Bytes from the axioms No. 1 (sample 1)", events[1])
        self.present("15 Dec 2026", events[2])
        hrefs = [a.get("href") for t, a in attrs_of(page) if t == "a"]
        for target in ("#tokens-1", "#main-2", "#axioms-1", "#main-1"):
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


class Toggle(Case):
    """The segmented control, and the page without JavaScript."""

    @classmethod
    def setUpClass(cls):
        main, axioms, tokens = three_boards()
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms, tokens)
            cls.page, _ = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        cls.tags = attrs_of(cls.page)

    def test_tabs_have_the_aria_roles_and_point_at_their_panels(self):
        lists = [a for t, a in self.tags if a.get("role") == "tablist"]
        self.assertEqual(len(lists), 1)
        self.assertEqual(lists[0]["aria-label"], "Leaderboards")
        tabs = [(t, a) for t, a in self.tags if a.get("role") == "tab"]
        self.assertEqual([t for t, _ in tabs], ["button"] * 3)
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
        # three_boards(): axioms has the latest record (20 December)
        tab = [a for t, a in self.tags if a.get("role") == "tab" and a["aria-selected"] == "true"]
        self.assertEqual(tab[0]["aria-controls"], "axioms")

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
        self.assertRejects("slot = 3", "slot = 1", "slot must be")
        self.assertRejects("slot = 3", "slot = 9", "slot must be")
        self.assertRejects("slot = 3", 'slot = "3"', "slot must be")
        self.assertRejects('order = ["main", "axioms", "tokens"]', 'order = ["main", "axioms"]',
                           "[boards.tokens] is not listed")
        self.assertRejects('order = ["main", "axioms", "tokens"]',
                           'order = ["main", "axioms", "tokens", "lines"]', "boards.lines")
        self.assertRejects('order = ["main", "axioms", "tokens"]',
                           'order = ["main", "axioms", "Tokens"]', "boards.order must")
        self.assertRejects('order = ["main", "axioms", "tokens"]',
                           'order = ["main", "axioms", "tokens", "main"]', "boards.order must")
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
        self.assertEqual(page.count('<span class="u">none</span>'), 1)    # the table
        self.assertIn("A. Tester", texts_in(page, "tile")[0])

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


if __name__ == "__main__":
    unittest.main(verbosity=1)
