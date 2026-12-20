#!/usr/bin/env python3
"""Tests for the FLTspeedrun site generator. Standard library only.

    python3 site/test_build.py

The main test builds the site from the deliberately hostile records in
site/tests/hostile/ (both leaderboards) and audits the result: nothing a
record contains may reach the page as markup, as a link, or as script.
"""

import base64
import datetime as dt
import hashlib
import json
import os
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
PROOF_DIR = {"main": "proof", "axioms": "proof-axioms"}

ALLOWED_TAGS = set("""
    html head meta title link style body script
    a caption circle code dd desc div dl dt em figcaption figure footer h1 h2 h3 header li line
    main nav p path pre section span strong sup svg table tbody td text th thead time tr ul var
""".split())
ALLOWED_ATTRS = set("""
    aria-label aria-labelledby aria-live charset class colspan content cx cy d data-board
    data-help data-i data-label datetime height hidden href http-equiv id lang name r rel role
    scope stroke-width tabindex text-anchor type viewbox visibility width x x1 x2 y y1 y2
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


def build_to(records: Path, out: Path, **kwargs):
    diag = build.build(records, out, CONTENT, **kwargs)
    return (out / "index.html").read_text(encoding="utf-8"), diag


def sample_record(board: str, n: int, score: int, total: int, date: str) -> dict:
    """A valid record: score bytes above the base, total bytes from the axioms."""
    decl, level = 500, 9
    return {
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


def main_record(n: int, score: int, date: str) -> dict:
    return sample_record("main", n, score, score + 5000000, date)


def axioms_record(n: int, total: int, date: str) -> dict:
    return sample_record("axioms", n, 400000, total, date)


def write_board(root: Path, board: str, records: list) -> None:
    """Write records as board/0000.json, 0001.json, ... (by position), replacing the board."""
    directory = root / board
    directory.mkdir(parents=True, exist_ok=True)
    for old in directory.glob("*.json"):
        old.unlink()
    for i, r in enumerate(records):
        (directory / ("%04d.json" % i)).write_text(json.dumps(r), encoding="utf-8")


def write_records(root: Path, main: list, axioms: list | None = None) -> None:
    write_board(root, "main", main)
    write_board(root, "axioms",
                [axioms_record(0, 9000000, "2026-12-14")] if axioms is None else axioms)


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
            for board in build.BOARDS}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_the_fixtures_are_hostile(self):
        self.assertEqual([len(self.raw_records[b]) for b in build.BOARDS], [3, 2])
        for board in build.BOARDS:
            blob = json.dumps(self.raw_records[board])
            for needle in ("<script>", "onerror=", "javascript:", "</script>", "_chart}}"):
                self.present(needle, blob)
            self.assertTrue(any(len(r["submitter"]) >= 20000 for r in self.raw_records[board]))
        self.present("<iframe", json.dumps(self.raw_records["main"]))
        self.assertNotIn("label", self.raw_records["axioms"][0])

    def test_builds_with_warnings_and_strict_refuses(self):
        self.assertGreaterEqual(len(self.diag.warnings), 8)
        self.assertTrue(any(w.startswith("axioms/") for w in self.diag.warnings))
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
        self.assertEqual(self.audit.tags.count("table"), 3)      # two leaderboards, the costs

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
        # PR x2; axioms: source x2, diff x1, PR x1. Every export link was refused.
        self.assertEqual(len(self.audit.board_hrefs), 7 + 4)
        for href in self.audit.board_hrefs:
            self.assertTrue(href.startswith(REPO + "/"), href)
        for href in (REPO + "/pull/123", REPO + "/tree/main-0002/proof",
                     REPO + "/compare/main-0001...main-0002",
                     REPO + "/tree/axioms-0001/proof-axioms",
                     REPO + "/compare/axioms-0000...axioms-0001", REPO + "/pull/55"):
            self.assertIn(href, self.audit.board_hrefs)

    def test_scripts_and_styles_are_exactly_ours(self):
        self.assertEqual(self.audit.script_types, ["application/json", None])
        island, code = self.audit.raw["script"]
        self.assertEqual(code, (SITE / "site.js").read_text(encoding="utf-8"))
        self.assertEqual(self.audit.raw["style"],
                         [(SITE / "style.css").read_text(encoding="utf-8")])
        for ch in "<>&" + chr(0x2028) + chr(0x2029):
            self.absent(ch, island)
        self.assertTrue(island.isascii())
        data = json.loads(island)
        self.assertEqual(sorted(data), sorted(build.BOARDS))
        for board in build.BOARDS:
            self.assertEqual(len(data[board]), len(self.raw_records[board]))
        self.present("<script>alert(1)</script>", data["main"][0]["title"])
        self.assertEqual(data["axioms"][0]["title"], "Record 0 %s 2026-12-14" % build.MIDDOT)
        self.assertEqual(data["main"][0]["value"], "900,000 bytes")
        self.assertEqual(data["main"][0]["other"], "2,000,000 from the axioms")
        self.assertEqual(data["axioms"][1]["value"], "1,500,000 bytes")
        self.assertEqual(data["axioms"][1]["other"], "950,000 above Mathlib")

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
                       "<form action=https://evil.example/>"):
            self.present(needle, text)
        for needle in ("<script>alert", "<img", "<iframe", "<base", "<h1>pwned", "<svg/onload",
                       "<math", "<style>*", "<meta http-equiv=\"refresh\"", "<b onmouseover",
                       "<details", "<form", "<input", "<svg><script"):
            self.absent(needle, self.page)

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
        self.assertEqual(sorted(data["boards"]), sorted(build.BOARDS))
        for board in build.BOARDS:
            records = data["boards"][board]
            self.assertEqual([r["record"] for r in records], list(range(len(records))))
            self.assertTrue(all(r["board"] == board for r in records))
            self.assertTrue(all(r["export"]["url"] is None for r in records))
            self.assertTrue(all(len(r["submitter"]) <= 80 for r in records))
        self.assertNotIn("label", data["boards"]["axioms"][0])
        self.assertIn("label", data["boards"]["axioms"][1])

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
        self.assertEqual(sorted(os.listdir(HOSTILE)), ["axioms", "main"])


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
        for needle in ("fetch(", "XMLHttpRequest", "import(", "http", "innerHTML", "eval("):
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

    def tearDown(self):
        self.tmp.cleanup()

    def assertFails(self, fragment: str):
        with self.assertRaises(build.BuildError) as caught:
            build.build(self.dir, None, CONTENT)
        self.assertIn(fragment, str(caught.exception))

    def test_good_records_build_strictly(self):
        write_records(self.dir, self.good, self.good_axioms)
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
        for board, good in (("main", self.good), ("axioms", self.good_axioms)):
            for apply, fragment in cases:
                with self.subTest(board=board, fragment=fragment):
                    records = json.loads(json.dumps(good))
                    apply(records[1])
                    write_records(self.dir, self.good, self.good_axioms)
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
        write_records(self.dir, self.good, self.good_axioms)
        (self.dir / "0000.json").write_text(json.dumps(self.good[0]))    # the old flat layout
        self.assertFails("records belong in the subdirectories main/ and axioms/")
        os.remove(self.dir / "0000.json")
        os.rename(self.dir / "axioms", self.dir / "second")
        self.assertFails("no such directory")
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


class TwoBoards(Case):
    """What each leaderboard shows of a record."""

    def test_current_records_tables_and_links(self):
        main = [main_record(0, 1000000, "2026-12-14"), main_record(1, 900000, "2026-12-15"),
                main_record(2, 800000, "2026-12-16")]
        axioms = [axioms_record(0, 9000000, "2026-12-14"),
                  sample_record("axioms", 1, 450000, 7654321, "2026-12-20")]
        del axioms[1]["label"]
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), main, axioms)
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
            data = json.loads((Path(tmp) / "out" / "records.json").read_text())
        self.assertEqual(diag.warnings, [])
        # the current-record panel: main by score, axioms by total
        self.present('<span class="hero-number">800,000</span>', page)
        self.present('<span class="second-number">7,654,321</span>', page)
        self.present('No. 2 (<span class="u">sample 2</span>), set on', page)
        self.present("No. 1, set on", page)                      # no label: nothing in brackets
        self.present("<strong>20.00%</strong> below the baseline of\n              1,000,000", page)
        self.present("<strong>14.95%</strong> below the baseline of\n              9,000,000", page)
        # each table ranks by its own number and shows the other for information
        self.present('data-label="Canonical bytes" role="cell"><strong>800,000</strong>', page)
        self.present('data-label="From the axioms" role="cell">5,800,000<', page)
        self.present('data-label="Canonical bytes" role="cell"><strong>7,654,321</strong>', page)
        self.present('data-label="Above Mathlib" role="cell">450,000<', page)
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
        self.assertEqual([len(data["boards"][b]) for b in build.BOARDS], [3, 2])
        self.assertEqual(data["boards"]["axioms"][1]["total"]["score"], 7654321)


class Shapes(unittest.TestCase):
    """Record sets of other sizes render, in both chart modes."""

    def render(self, main, axioms=None):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "records"
            write_records(directory, main, axioms)
            count = len(main) + (1 if axioms is None else len(axioms))
            for mode in build.CHART_MODES:
                page, diag = build_to(directory, Path(tmp) / mode, chart_mode=mode, strict=True)
                self.assertEqual(diag.warnings, [])
                self.assertEqual(page.count('class="pt'), 2 * count)

    def test_single_record(self):
        self.render([main_record(0, 1000000, "2026-12-14")])

    def test_no_models(self):
        record = main_record(0, 1000000, "2026-12-14")
        record["models"] = []
        with tempfile.TemporaryDirectory() as tmp:
            write_records(Path(tmp), [record])
            page, diag = build_to(Path(tmp), Path(tmp) / "out", strict=True)
        self.assertEqual(diag.warnings, [])
        self.assertEqual(page.count('<span class="u">none</span>'), 2)    # current record, table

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
        self.render(main, axioms)
        self.render(main[:1], axioms)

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
        self.assertEqual(build.fmt_pct(36141614, 70061681), "51.59")
        self.assertEqual(build.fmt_pct(1, 3), "33.33")
        self.assertEqual(build.fmt_pct(2, 3), "66.67")
        self.assertEqual(build.fmt_pct(1, 8, 2), "12.50")
        self.assertEqual(build.fmt_pct(5, 1000, 0), "1")          # half rounds up
        self.assertEqual(build.fmt_change_pct(-15318, 39938329), build.MINUS + "0.04%")
        self.assertEqual(build.fmt_change_pct(-100, 39938329), build.MINUS + "<0.01%")
        self.assertEqual(build.fmt_duration(78), "78 s")
        self.assertEqual(build.fmt_duration(152.4), "2.5 min")
        self.assertEqual(build.fmt_duration(1402), "23 min")
        self.assertEqual(build.fmt_duration(9000), "2.5 h")
        self.assertEqual(build.nice_axis(70061681), (80000000, 20000000))
        self.assertEqual(build.nice_axis(204674856), (250000000, 50000000))
        self.assertEqual(build.nice_axis(999), (1000, 200))
        self.assertEqual(build.fmt_axis(20000000, 20000000), "20M")
        self.assertEqual(build.fmt_axis(2500000, 500000), "2500K")
        self.assertEqual(build.fmt_axis(0, 500000), "0")

    def test_content_fragments_must_be_well_formed(self):
        with self.assertRaises(build.BuildError):
            build.check_page("<!doctype html><html><body><p>unclosed</body></html>")
        with self.assertRaises(build.BuildError):
            build.check_page('<html><body><p id="a"></p><p id="a"></p></body></html>')


if __name__ == "__main__":
    unittest.main(verbosity=1)
