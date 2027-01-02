#!/usr/bin/env python3
"""Static site generator for FLTspeedrun.

Reads the records in records/BOARD/NNNN.json (one directory per leaderboard;
which leaderboards exist, their order and all their wording are defined in
site/content.toml) and, if there are such files, records/pending.json with the
merged submissions that have no record yet, records/instructions.json with the
checking costs and records/formatted.json with the lines after formatting.
Validates them, and writes a single self-contained index.html (plus
records.json) to the output directory.

    python3 site/build.py                    # records/ -> _site/
    python3 site/build.py --records DIR --out DIR
    python3 site/build.py --check --strict   # validate only, warnings are errors

Standard library only; needs Python 3.11 or later (for tomllib). The output is
a pure function of the records directory, site/content.toml, site/style.css,
site/site.js and, from judge/config.json, the directory of each leaderboard and
the minimum improvement of a record: no clock, no environment, no network. See
site/README.md.
"""

from __future__ import annotations

import argparse
import base64
import dataclasses
import datetime as dt
import hashlib
import html
import json
import math
import re
import sys
import tomllib
import unicodedata
from fractions import Fraction
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit

SITE_DIR = Path(__file__).resolve().parent
REPO_DIR = SITE_DIR.parent
JUDGE_DIR = REPO_DIR / "judge"

sys.path.insert(0, str(JUDGE_DIR))
try:
    import improvement                 # judge/improvement.py: the minimum improvement of a record
finally:
    sys.path.remove(str(JUDGE_DIR))

SCHEMA_VERSION = 2

# ---------------------------------------------------------------------------
# Limits. Everything a record can make the page grow by is bounded here.
# ---------------------------------------------------------------------------

MAX_RECORD_FILE_BYTES = 64 * 1024
MAX_RECORDS = 10_000
MAX_INT = 2**53 - 1          # every integer survives a round trip through JSON
MAX_SECONDS = 10**7
TEXT_LIMITS = {"label": 40, "submitter": 80, "model": 60, "summary": 300}
MAX_MODELS = 8
MAX_KERNELS = 8
MAX_COMBINING_RUN = 3        # consecutive combining marks kept after a base
MAX_URL_LENGTH = 300
MAX_BOARDS = 8               # one colour slot of the chart palette each
MAX_RECENT = 20

MINUS = chr(0x2212)
ELLIPSIS = chr(0x2026)
MIDDOT = chr(0x00B7)
JOINERS = chr(0x200C) + chr(0x200D)    # zero-width (non-)joiner: kept, some scripts need them

RE_FILE = re.compile(r"\d{4}\.json")
RE_DATE = re.compile(r"\d{4}-\d{2}-\d{2}")
RE_COMMIT = re.compile(r"[0-9a-f]{40}")
RE_SHA256 = re.compile(r"[0-9a-f]{64}")
RE_KERNEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9 ._+-]{0,39}")
RE_REPO_URL = re.compile(
    r"https://github\.com/[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})/[A-Za-z0-9._-]{1,100}")
RE_GITHUB_URL = re.compile(r"https://github\.com/[A-Za-z0-9._~/#-]{1,250}")
RE_URL_TAIL = re.compile(r"(?:/[A-Za-z0-9._~+-]+)+")
RE_PLACEHOLDER = re.compile(r"\{\{\s*([a-z0-9_]+)\s*\}\}")
RE_PLAIN_NAME = re.compile(r"[A-Za-z0-9._-]{1,60}")
RE_BOARD_ID = re.compile(r"[a-z][a-z0-9]{0,19}")    # reaches ids, URLs and file names
RE_TAG = re.compile(r"[a-z][a-z0-9]{0,19}-\d{4}")   # the release of a record
RE_VERSION = re.compile(r"\d{1,3}\.\d{1,3}\.\d{1,3}(?:-rc\d{1,2})?")
RE_COUNTER = re.compile(r"[A-Za-z0-9][A-Za-z0-9 ()/+@.,_-]{0,79}")


class BuildError(Exception):
    """A fatal problem with the records, the content file or the output."""


class Diagnostics:
    """Collects warnings; with strict=True every warning is fatal, but not a remark."""

    def __init__(self, strict: bool = False):
        self.strict = strict
        self.warnings: list[str] = []

    def warn(self, message: str) -> None:
        if self.strict:
            raise BuildError(message + " (a warning, fatal under --strict)")
        self.warnings.append(message)

    def remark(self, message: str) -> None:
        """A warning that concerns no record, so that it must not stop the check of one."""
        self.warnings.append(message)


# ---------------------------------------------------------------------------
# Escaping. A plain str is always escaped on its way into the page; only
# Markup, which this module alone constructs, is emitted as it is.
# ---------------------------------------------------------------------------

class Markup(str):
    """Text that is already safe to emit as HTML."""

    __slots__ = ()


def esc(value) -> Markup:
    if isinstance(value, Markup):
        return value
    return Markup(html.escape(str(value), quote=True))


def cat(*parts) -> Markup:
    return Markup("".join(esc(p) for p in parts))


VOID_TAGS = frozenset(
    "area base br col embed hr img input link meta source track wbr".split())
SVG_EMPTY_TAGS = frozenset(["circle", "line", "path", "rect"])
RE_NAME = re.compile(r"[a-z][A-Za-z0-9:-]*")


def el(tag: str, attrs: dict | None = None, *children) -> Markup:
    """An element. Attribute values and str children are escaped."""
    assert RE_NAME.fullmatch(tag), tag
    out = ["<", tag]
    for name, value in (attrs or {}).items():
        assert RE_NAME.fullmatch(name), name
        if value is None or value is False:
            continue
        if value is True:
            out.append(" " + name)
        else:
            out.append(' %s="%s"' % (name, html.escape(str(value), quote=True)))
    if tag in VOID_TAGS:
        assert not children, tag
        out.append(">")
    elif tag in SVG_EMPTY_TAGS and not children:
        out.append("/>")
    else:
        out.append(">")
        out.extend(esc(c) for c in children)
        out.append("</%s>" % tag)
    return Markup("".join(out))


def safe_json(obj) -> Markup:
    """JSON that can sit inside a <script type="application/json"> block.

    ensure_ascii escapes every non-ASCII character (including U+2028 and
    U+2029); the three replacements remove every character that could end the
    script element or start a comment in it.
    """
    text = json.dumps(obj, ensure_ascii=True, sort_keys=True, separators=(",", ":"))
    for ch in "<>&":
        text = text.replace(ch, "\\" + "u%04x" % ord(ch))
    return Markup(text)


def fill(template: str, values: dict, where: str) -> Markup:
    """Substitute {{name}} placeholders; the values are escaped unless Markup."""
    def sub(match):
        name = match.group(1)
        if name not in values:
            raise BuildError("%s: unknown placeholder {{%s}}" % (where, name))
        return esc(values[name])
    return Markup(RE_PLACEHOLDER.sub(sub, template))


# ---------------------------------------------------------------------------
# Untrusted text and URLs
# ---------------------------------------------------------------------------

def clean_text(raw: str, limit: int) -> str:
    """Make contestant-supplied text safe to lay out (escaping happens later).

    Removes control, format (bidi overrides, zero-width characters), surrogate
    and private-use characters, collapses whitespace, bounds runs of combining
    marks, and clamps the result to limit code points.
    """
    out = []
    marks = 0
    for ch in raw:
        category = unicodedata.category(ch)
        if ch in JOINERS:
            out.append(ch)
        elif ch in "\t\n\r\x0b\x0c" or category in ("Zs", "Zl", "Zp"):
            out.append(" ")
            marks = 0
        elif category in ("Cc", "Cf", "Cs", "Co"):
            continue
        elif category in ("Mn", "Me"):
            marks += 1
            if marks <= MAX_COMBINING_RUN:
                out.append(ch)
        else:
            marks = 0
            out.append(ch)
    text = " ".join("".join(out).split())
    if len(text) > limit:
        text = text[: limit - 1].rstrip() + ELLIPSIS
    return text


def repo_link(url, repo_url: str) -> str | None:
    """Return url if it is an https link into this GitHub repository, else None."""
    if not isinstance(url, str) or len(url) > MAX_URL_LENGTH:
        return None
    if not url.startswith(repo_url + "/"):
        return None
    tail = url[len(repo_url):]
    if not RE_URL_TAIL.fullmatch(tail):
        return None
    if any(part in (".", "..") for part in tail.split("/")):
        return None
    try:
        parts = urlsplit(url)
        wanted = urlsplit(repo_url).path + tail
    except ValueError:
        return None
    if (parts.scheme != "https" or parts.netloc != "github.com"
            or parts.query or parts.fragment or parts.path != wanted):
        return None
    return url


def fixed_link(url, where: str) -> str:
    """Validate a link from the content file (https, github.com)."""
    if not isinstance(url, str) or not RE_GITHUB_URL.fullmatch(url):
        raise BuildError("%s: must be an https://github.com/ link, got %s" % (where, short(url)))
    return url


def short(value) -> str:
    text = ascii(value)
    return text if len(text) <= 80 else text[:77] + "..."


# ---------------------------------------------------------------------------
# Records
# ---------------------------------------------------------------------------

TOP_KEYS = ("board", "record", "date", "submitter", "models", "summary", "score", "fields",
            "total", "source", "export", "verification", "pr")
OPTIONAL_TOP_KEYS = ("label", "entry", "cost", "lines")
FIELD_KEYS = ("closure", "expressions", "levels", "declBytes", "exprBytes", "levelBytes")
TOTAL_KEYS = FIELD_KEYS + ("score",)
SOURCE_KEYS = ("commit", "dir", "modules", "lines", "code_lines", "bytes")
OPTIONAL_SOURCE_KEYS = ("tokens",)
EXPORT_KEYS = ("sha256", "bytes", "zst_bytes", "url")
VERIFICATION_KEYS = ("build_seconds", "kernels")
KERNEL_KEYS = ("name", "result", "seconds")
COST_KEYS = ("instructions", "lean", "counter")
LINES_KEYS = ("lines", "counter")


@dataclasses.dataclass(frozen=True)
class Record:
    board: str
    n: int
    entry: int | None   # the submission's number, the same on every board it set a record on
    label: str | None
    date: dt.date
    submitter: str
    models: tuple
    summary: str
    score: int          # canonical bytes above the frozen base
    fields: dict        # the parts of that measurement
    total: dict         # the same measurement from the axioms, with its own "score"
    source: dict        # with "tokens" only if the record has that count
    export: dict
    verification: dict
    pr: int | None
    cost: dict | None = None            # COST_KEYS, only on a board that is ranked by it
    lines: dict | None = None           # LINES_KEYS, only on a board that is ranked by it
    instructions: int | None = None     # the checking cost: from cost, or see read_instructions
    formatted: dict | None = None       # FORMATTED_COUNT_KEYS, on the other boards: see read_formatted

    def measure(self, path: str) -> int | None:
        """One of the MEASURES of this record, or None if the record lacks it."""
        return MEASURES[path](self)

    @property
    def tag(self) -> str:
        """The release tag of the record, e.g. main-0017."""
        return "%s-%04d" % (self.board, self.n)

    def as_json(self) -> dict:
        out = {
            "board": self.board, "record": self.n, "entry": self.entry, "date": self.date.isoformat(),
            "submitter": self.submitter, "models": list(self.models),
            "summary": self.summary, "score": self.score, "fields": dict(self.fields),
            "total": dict(self.total), "source": dict(self.source),
            "export": dict(self.export),
            "verification": {
                "build_seconds": self.verification["build_seconds"],
                "kernels": [dict(k) for k in self.verification["kernels"]],
            },
            "pr": self.pr,
        }
        if self.label is not None:
            out["label"] = self.label
        if self.cost is not None:
            out["cost"] = dict(self.cost)
        if self.lines is not None:
            out["lines"] = dict(self.lines)
        if self.instructions is not None:
            out[CHECKING] = self.instructions
        if self.formatted is not None:
            out["formatted"] = dict(self.formatted)
        return out


# The numbers a leaderboard can be ranked by, or show for information, by their
# path in the record. content.toml chooses among them ("ranked", "also"); this
# table, like the rest of the record schema, lives here. The checking cost is there
# twice. COST is in the record: the judge counted it before publication, and a board
# can be ranked by it. CHECKING is the count of any record that has one, for
# information: it is counted after publication, unless the export has a COST.
# LINES is in the record too: the judge's count of the lines in its own layout, and not
# source.lines, the number of lines of the files as they were submitted.
COST = "cost.instructions"
LINES = "lines.lines"
CHECKING = "kernel_instructions"
MEASURES = {
    "score": lambda r: r.score,                      # canonical bytes above the frozen base
    "total.score": lambda r: r.total["score"],       # canonical bytes from the axioms
    "source.tokens": lambda r: r.source.get("tokens"),   # tokens of the source
    COST: lambda r: r.cost and r.cost["instructions"],   # what is executed to check the proof
    LINES: lambda r: r.lines and r.lines["lines"],       # lines of code in the judge's layout
    CHECKING: lambda r: r.instructions,              # the checking cost, on the other boards
}


@dataclasses.dataclass(frozen=True)
class Pending:
    """A merged submission that has no record yet on one leaderboard. What is not known is None."""
    board: str
    commit: str
    dir: str            # the proof directory of the board
    date: dt.date       # of the merge
    state: str          # one of PENDING_STATES
    entry: int | None
    submitter: str | None
    models: tuple | None
    summary: str | None
    pr: int | None
    score: int | None   # the number the board is ranked by, as the judge reported it


@dataclasses.dataclass(frozen=True)
class Board:
    """One leaderboard: its definition from content.toml, its records, in order, and the merged
    submissions that are not records yet (oldest first). Only the list of records counts:
    the current record, the charts and the numbers of the board never take a pending one."""
    id: str
    conf: dict
    records: tuple
    pending: tuple = ()
    compared: tuple = ()                # proofs shown before the records, and not records: see compared_with

    def value(self, r: Record) -> int:
        return r.measure(self.conf["ranked"])

    @property
    def rows(self) -> tuple:
        """What the charts and the table show, oldest first: the records, and before them the
        proofs shown for comparison. The first row is the baseline. Whatever counts records or
        looks for the current one takes the records."""
        return self.compared + self.records

    @property
    def baseline(self) -> int:
        return self.value(self.rows[0])

    @property
    def last(self) -> Record:
        return self.records[-1]

    @property
    def slot(self) -> str:
        """The class that gives the board its colour, the same everywhere on the page."""
        return "slot-%d" % self.conf["slot"]

    @property
    def billions(self) -> dict | None:
        """The words for a billion, {"short", "long"}, if the page shows the ranked numbers of
        this board in billions. Where there is room it then gives the exact number too."""
        return self.conf["format"].get("billions")

    def exact(self, n: int) -> str:
        """A ranked number, all its digits: 1,311,508,951,585."""
        return fmt_int(n, self.conf["format"]["group"])

    def number(self, n: int) -> str:
        """A ranked number as the page shows it, without its unit: 33,920,067 or 297.5."""
        return in_billions(n, billion_places(n)) if self.billions else self.exact(n)

    def fmt(self, n: int) -> str:
        """The same where the unit does not follow: 33,920,067 or 297.5 bn."""
        return "%s %s" % (self.number(n), self.billions["short"]) if self.billions else self.exact(n)

    def fmt_change(self, delta: int, new: int) -> str:
        """The change that led to the number new, with as many decimals as the larger of the two."""
        if not self.billions:
            return self.exact(delta)
        return "%s %s" % (in_billions(delta, billion_places(max(abs(delta), new))), self.billions["short"])

    def unit(self, key: str = "unit_short") -> str:
        """The unit of number(): "bytes", or "billion instructions"."""
        return "%s %s" % (self.billions["long"], self.conf[key]) if self.billions else self.conf[key]

    def pct(self, num: int, den: int) -> str:
        return fmt_pct(num, den, self.conf["format"]["percent_places"])

    def change_pct(self, delta: int, den: int) -> str:
        return fmt_change_pct(delta, den, self.conf["format"]["percent_places"])

    def also(self) -> list:
        """The informational measures to show: those that some record of the board has."""
        return [a for a in self.conf["also"]
                if any(r.measure(a["measure"]) is not None for r in self.records)]

    @property
    def has_formatted(self) -> bool:
        """Whether some record of the board has the count of its lines after formatting."""
        return any(r.formatted is not None for r in self.records)


def _no_duplicate_keys(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError("duplicate key %s" % short(key))
        obj[key] = value
    return obj


def _no_constants(name):
    raise ValueError("%s is not a JSON number" % name)


class _Checker:
    """Typed access to one record file, with errors that say where."""

    def __init__(self, name: str, diag: Diagnostics):
        self.name = name
        self.diag = diag

    def fail(self, where: str, message: str):
        raise BuildError("%s: %s: %s" % (self.name, where, message))

    def warn(self, where: str, message: str):
        self.diag.warn("%s: %s: %s" % (self.name, where, message))

    def obj(self, value, keys, where: str, optional=()) -> dict:
        if not isinstance(value, dict):
            self.fail(where, "expected an object, got %s" % short(value))
        missing = [k for k in keys if k not in value]
        extra = sorted(k for k in value if k not in keys and k not in optional)
        if missing:
            self.fail(where, "missing key(s) %s" % ", ".join(missing))
        if extra:
            self.fail(where, "unknown key(s) %s" % ", ".join(short(k) for k in extra))
        return value

    def integer(self, value, where: str, lo: int = 0, hi: int = MAX_INT) -> int:
        if type(value) is not int:
            self.fail(where, "expected an integer, got %s" % short(value))
        if not lo <= value <= hi:
            self.fail(where, "%s is outside the range %d..%d" % (short(value), lo, hi))
        return value

    def seconds(self, value, where: str):
        if type(value) not in (int, float) or not math.isfinite(value):
            self.fail(where, "expected a number of seconds, got %s" % short(value))
        if not 0 <= value <= MAX_SECONDS:
            self.fail(where, "%s is outside the range 0..%d" % (short(value), MAX_SECONDS))
        return value

    def pattern(self, value, regex, where: str, what: str) -> str:
        if not isinstance(value, str) or not regex.fullmatch(value):
            self.fail(where, "expected %s, got %s" % (what, short(value)))
        return value

    def choice(self, value, allowed, where: str) -> str:
        if not isinstance(value, str) or value not in allowed:
            self.fail(where, "expected one of %s, got %s" % (", ".join(allowed), short(value)))
        return value

    def text(self, value, where: str, kind: str) -> str:
        if not isinstance(value, str):
            self.fail(where, "expected a string, got %s" % short(value))
        cleaned = clean_text(value, TEXT_LIMITS[kind])
        if not cleaned:
            self.fail(where, "is empty")
        if cleaned != value:
            self.warn(where, "text was sanitized or shortened (limit %d characters) for display"
                      % TEXT_LIMITS[kind])
        return cleaned

    def measurement(self, value, where: str, score) -> dict:
        """The six parts of a measurement; they must add up to its score."""
        value = self.obj(value, FIELD_KEYS, where)
        parts = {k: self.integer(value[k], "%s.%s" % (where, k)) for k in FIELD_KEYS}
        total = parts["declBytes"] + parts["exprBytes"] + parts["levelBytes"]
        if total != score:
            self.fail(where, "declBytes + exprBytes + levelBytes is %d but the score is %s"
                      % (total, short(score)))
        return parts


def parse_record(path: Path, board: str, site: dict, diag: Diagnostics) -> Record:
    name = "%s/%s" % (board, path.name)
    raw = path.read_bytes()
    if len(raw) > MAX_RECORD_FILE_BYTES:
        raise BuildError("%s: file is %d bytes, the limit is %d"
                         % (name, len(raw), MAX_RECORD_FILE_BYTES))
    try:
        data = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_duplicate_keys,
                          parse_constant=_no_constants)
    except (UnicodeDecodeError, ValueError, RecursionError) as err:
        raise BuildError("%s: not valid JSON: %s" % (name, err)) from None

    c = _Checker(name, diag)
    top = c.obj(data, TOP_KEYS, "record file", OPTIONAL_TOP_KEYS)

    if top["board"] != board:
        c.fail("board", "is %s but the file is in %s/" % (short(top["board"]), board))
    n = c.integer(top["record"], "record", 0, MAX_RECORDS - 1)
    if "%04d.json" % n != path.name:
        c.fail("record", "is %d but the file is named %s" % (n, path.name))
    # The entry number of the submission.  The records published before entry numbers existed
    # have none: derive_entries gives them theirs, once every board is read.
    entry = None if top.get("entry") is None else c.integer(top["entry"], "entry", 0, 10 ** 6 - 1)

    date_text = c.pattern(top["date"], RE_DATE, "date", "a date YYYY-MM-DD")
    try:
        date = dt.date.fromisoformat(date_text)
    except ValueError:
        c.fail("date", "%s is not a calendar date" % short(date_text))

    label = top.get("label")
    if label is not None:
        label = c.text(label, "label", "label")
    submitter = c.text(top["submitter"], "submitter", "submitter")
    summary = c.text(top["summary"], "summary", "summary")

    if not isinstance(top["models"], list):
        c.fail("models", "expected a list of strings (empty if no AI model was used)")
    if len(top["models"]) > MAX_MODELS:
        c.warn("models", "%d models listed, showing the first %d"
               % (len(top["models"]), MAX_MODELS - 1))
        listed = top["models"][:MAX_MODELS - 1]
    else:
        listed = top["models"]
    models = [c.text(m, "models[%d]" % i, "model") for i, m in enumerate(listed)]
    if len(listed) < len(top["models"]):
        models.append(ELLIPSIS)

    # Two measurements of the same proof: above the frozen base, and from the axioms.
    score = c.integer(top["score"], "score", 1)
    fields = c.measurement(top["fields"], "fields", score)
    t = c.obj(top["total"], TOTAL_KEYS, "total")
    total_score = c.integer(t["score"], "total.score", 1)
    total = c.measurement({k: t[k] for k in FIELD_KEYS}, "total", total_score)
    total["score"] = total_score
    if total_score < score:
        c.fail("total.score", "is %d, smaller than score (%d): the whole proof cannot be "
               "smaller than the part of it above the base" % (total_score, score))

    s = c.obj(top["source"], SOURCE_KEYS, "source", OPTIONAL_SOURCE_KEYS)
    source = {
        "commit": c.pattern(s["commit"], RE_COMMIT, "source.commit",
                            "a full commit id (40 lowercase hexadecimal digits)"),
        "dir": c.choice(s["dir"], site["proof_dirs"], "source.dir"),
        "modules": c.integer(s["modules"], "source.modules", 1),
        "lines": c.integer(s["lines"], "source.lines", 1),
        "code_lines": c.integer(s["code_lines"], "source.code_lines", 1),
        "bytes": c.integer(s["bytes"], "source.bytes", 1),
    }
    if source["code_lines"] > source["lines"]:
        c.fail("source.code_lines", "exceeds source.lines")
    if s.get("tokens") is not None:          # absent or null: the record has no token count
        source["tokens"] = c.integer(s["tokens"], "source.tokens", 1)

    cost = None
    if "cost" in top:
        cost = c.obj(top["cost"], COST_KEYS, "cost")
        cost = {
            "instructions": c.integer(cost["instructions"], "cost.instructions", 1),
            "lean": c.pattern(cost["lean"], RE_VERSION, "cost.lean", "a version of Lean"),
            "counter": c.pattern(cost["counter"], RE_COUNTER, "cost.counter",
                                 "the plain name of a program"),
        }

    lines = None                             # not source.lines, which are those of the files
    if "lines" in top:
        lines = c.obj(top["lines"], LINES_KEYS, "lines")
        lines = {
            "lines": c.integer(lines["lines"], "lines.lines", 1),
            "counter": c.pattern(lines["counter"], RE_COUNTER, "lines.counter",
                                 "the plain name of a program"),
        }

    e = c.obj(top["export"], EXPORT_KEYS, "export")
    export = {
        "sha256": c.pattern(e["sha256"], RE_SHA256, "export.sha256",
                            "64 lowercase hexadecimal digits"),
        "bytes": c.integer(e["bytes"], "export.bytes", 1),
        "zst_bytes": c.integer(e["zst_bytes"], "export.zst_bytes", 1),
        "url": None,
    }
    if e["url"] is not None:
        export["url"] = repo_link(e["url"], site["repo_url"])
        if export["url"] is None:
            c.warn("export.url", "not an https link into %s, so no link is shown (got %s)"
                   % (site["repo_url"], short(e["url"])))

    v = c.obj(top["verification"], VERIFICATION_KEYS, "verification")
    if not isinstance(v["kernels"], list) or not 1 <= len(v["kernels"]) <= MAX_KERNELS:
        c.fail("verification.kernels", "expected a list of 1 to %d kernels" % MAX_KERNELS)
    kernels = []
    for i, k in enumerate(v["kernels"]):
        where = "verification.kernels[%d]" % i
        k = c.obj(k, KERNEL_KEYS, where)
        if k["result"] != "pass":
            c.fail(where + ".result",
                   "a record must pass every kernel, got %s" % short(k["result"]))
        kernels.append({
            "name": c.pattern(k["name"], RE_KERNEL, where + ".name",
                              "a short name made of letters, digits, spaces and . _ + -"),
            "result": "pass",
            "seconds": c.seconds(k["seconds"], where + ".seconds"),
        })
    if len({k["name"] for k in kernels}) != len(kernels):
        c.fail("verification.kernels", "kernel names must be distinct")
    verification = {
        "build_seconds": c.seconds(v["build_seconds"], "verification.build_seconds"),
        "kernels": kernels,
    }

    pr = top["pr"]
    if pr is not None:
        pr = c.integer(pr, "pr", 1, 10**9)

    return Record(board=board, n=n, entry=entry, label=label, date=date, submitter=submitter,
                  models=tuple(models), summary=summary, score=score, fields=fields,
                  total=total, source=source, export=export, verification=verification, pr=pr,
                  cost=cost, lines=lines)


def load_board(directory: Path, board: str, ranked: str, site: dict,
               diag: Diagnostics) -> list[Record]:
    """The records of one leaderboard, in order, each improving on the one before."""
    if not directory.is_dir():
        raise BuildError("%s: not a directory (the records of the %s leaderboard)"
                         % (directory, board))
    names = sorted(p.name for p in directory.iterdir() if p.name.endswith(".json"))
    bad = [name for name in names if not RE_FILE.fullmatch(name)]
    if bad:
        raise BuildError("%s: record files must be named NNNN.json, found %s"
                         % (directory, ", ".join(short(b) for b in bad[:5])))
    if not names:
        raise BuildError("%s: no records found (expected 0000.json, ...)" % directory)
    if len(names) > MAX_RECORDS:
        raise BuildError("%s: more than %d records" % (directory, MAX_RECORDS))
    expected = ["%04d.json" % i for i in range(len(names))]
    if names != expected:
        missing = sorted(set(expected) - set(names))
        raise BuildError("%s: records must be numbered 0000 to %04d without gaps; missing %s"
                         % (directory, len(names) - 1, ", ".join(missing[:5])))
    records = []
    for name in names:
        path = directory / name
        if path.is_symlink() or not path.is_file():
            raise BuildError("%s/%s: not a regular file" % (board, name))
        records.append(parse_record(path, board, site, diag))
    for r in records:
        if r.measure(ranked) is None:
            raise BuildError("%s/%04d.json: %s: missing, and the %s leaderboard is ranked by it"
                             % (board, r.n, ranked, board))
        for key, value, measure in (("cost", r.cost, COST), ("lines", r.lines, LINES)):
            if value is not None and ranked != measure:
                raise BuildError("%s/%04d.json: %s: only for a leaderboard that is ranked by it"
                                 % (board, r.n, key))
    for prev, cur in zip(records, records[1:]):
        name = "%s/%04d.json" % (board, cur.n)
        for key in ("lean", "counter") if ranked == COST else ():
            if cur.cost[key] != prev.cost[key]:     # such numbers cannot be compared
                raise BuildError("%s: cost.%s is %s, but %s in record %d"
                                 % (name, key, short(cur.cost[key]), short(prev.cost[key]), prev.n))
        if cur.measure(ranked) >= prev.measure(ranked):
            raise BuildError("%s: %d does not improve on record %d (%d)"
                             % (name, cur.measure(ranked), prev.n, prev.measure(ranked)))
        if cur.date < prev.date:
            raise BuildError("%s: date %s is earlier than that of record %d (%s)"
                             % (name, cur.date, prev.n, prev.date))
    return records


PUBLISHED_FILE = "published.txt"
RE_PUBLISHED = re.compile(r"([a-z][a-z0-9_-]{0,30}-\d{4}) (\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)")
MAX_PUBLISHED_BYTES = 64 * MAX_RECORDS


def read_published(root: Path) -> dict:
    """{release tag: time} from root/published.txt, which .github/scripts/fltci.py writes next to
    the records: the time at which the release of each record was created, one line
    "BOARD-NNNN 2026-12-21T16:11:58Z" per record.  Empty if there is no such file."""
    path = root / PUBLISHED_FILE
    if not path.exists():
        return {}
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_PUBLISHED_BYTES:
        raise BuildError("%s: not a regular file of at most %d bytes" % (path, MAX_PUBLISHED_BYTES))
    out = {}
    for k, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        m = RE_PUBLISHED.fullmatch(line)
        if m is None or m.group(1) in out:
            raise BuildError("%s:%d: expected one line \"BOARD-NNNN TIME\" per record" % (path, k))
        out[m.group(1)] = m.group(2)
    return out


def derive_entries(records: list, order: list, times: dict) -> dict:
    """{(board, record number): entry} for the records without an entry number (published
    before the field existed), as .github/scripts/fltci.py numbers them (derive_entries there,
    the rule is the same): their groups by commit are ordered by their earliest date, then by
    the time at which the earliest of their releases was created (only if published.txt has it
    for every one of them), then by their first record (the smallest record number, and of those
    the first board of boards.order), and numbered from 0.  For the records published so far
    this gives entry N to the commit of main-N and axioms-N (N = 0 to 19), and 20 to that of
    main-0020."""
    without = [r for r in records if r.entry is None]
    timed = all(r.tag in times for r in without)
    groups: dict = {}
    for r in without:
        groups.setdefault(r.source["commit"], []).append(r)

    def key(group):
        return (min(r.date for r in group), min(times[r.tag] for r in group) if timed else "",
                min((r.n, order.index(r.board)) for r in group))
    out = {}
    for number, group in enumerate(sorted(groups.values(), key=key)):
        for r in group:
            out[(r.board, r.n)] = number
    return out


PENDING_FILE = "pending.json"
MAX_PENDING_BYTES = 256 * 1024
MAX_PENDING = 10             # for each leaderboard
PENDING_KEYS = ("board", "commit", "dir", "date", "state", "entry", "submitter", "models", "summary",
                "pr", "score")
PENDING_STATES = ("verifying", "failed", "merged")


def load_pending(root: Path, site: dict, diag: Diagnostics) -> dict:
    """{board: [Pending, ...]} from root/pending.json, which .github/scripts/fltci.py writes next to
    the records (pending_entries): the submissions that the default branch holds on top of the
    latest record of their board, oldest first. Empty if there is no such file. The text comes
    from contestants and goes through the same checks as that of a record."""
    path = root / PENDING_FILE
    if not path.exists():
        return {}
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_PENDING_BYTES:
        raise BuildError("%s: not a regular file of at most %d bytes" % (path, MAX_PENDING_BYTES))
    try:
        data = json.loads(path.read_bytes().decode("utf-8"), object_pairs_hook=_no_duplicate_keys,
                          parse_constant=_no_constants)
    except (UnicodeDecodeError, ValueError, RecursionError) as err:
        raise BuildError("%s: not valid JSON: %s" % (PENDING_FILE, err)) from None
    c = _Checker(PENDING_FILE, diag)
    listed = c.obj(data, ("pending",), "file")["pending"]
    if not isinstance(listed, list):
        c.fail("pending", "expected a list")
    out: dict = {}
    for i, item in enumerate(listed):
        where = "pending[%d]" % i
        p = c.obj(item, PENDING_KEYS, where)
        board = c.pattern(p["board"], RE_BOARD_ID, where + ".board", "the id of a leaderboard")
        try:
            date = dt.date.fromisoformat(c.pattern(p["date"], RE_DATE, where + ".date", "a date YYYY-MM-DD"))
        except ValueError:
            c.fail(where + ".date", "%s is not a calendar date" % short(p["date"]))

        def known(key, check):
            return None if p[key] is None else check(p[key], "%s.%s" % (where, key))

        models = p["models"]
        if models is not None:
            if not isinstance(models, list) or len(models) > MAX_MODELS:
                c.fail(where + ".models", "expected a list of at most %d strings" % MAX_MODELS)
            models = tuple(c.text(m, "%s.models[%d]" % (where, k), "model") for k, m in enumerate(models))
        out.setdefault(board, []).append(Pending(
            board=board, date=date, models=models,
            commit=c.pattern(p["commit"], RE_COMMIT, where + ".commit", "a full commit id"),
            dir=c.choice(p["dir"], site["proof_dirs"], where + ".dir"),
            state=c.choice(p["state"], PENDING_STATES, where + ".state"),
            entry=known("entry", lambda v, w: c.integer(v, w, 0, 10 ** 6 - 1)),
            submitter=known("submitter", lambda v, w: c.text(v, w, "submitter")),
            summary=known("summary", lambda v, w: c.text(v, w, "summary")),
            pr=known("pr", lambda v, w: c.integer(v, w, 1, 10 ** 9)),
            score=known("score", lambda v, w: c.integer(v, w, 1))))
        if len(out[board]) > MAX_PENDING:
            c.fail("pending", "more than %d for one leaderboard" % MAX_PENDING)
    return out


INSTRUCTIONS_FILE = "instructions.json"
INSTRUCTIONS_KEYS = ("lean", "counter", "unit", "exports")
INSTRUCTIONS_UNIT = "user-space instructions"
MAX_INSTRUCTIONS_BYTES = 128 * MAX_RECORDS


@dataclasses.dataclass(frozen=True)
class Instructions:
    """What Lean's kernel executed to check each export that has been measured."""
    lean: str           # the version of Lean whose kernel it was
    counter: str        # the program that counted (judge/cost/)
    exports: dict       # {SHA-256 of an export: number of instructions}


def read_counts_json(path: Path, max_bytes: int):
    """The contents of a file of counts from the branch checking-cost, not yet checked."""
    name = path.name
    if not path.exists():
        raise BuildError("%s: no such file" % name)
    if path.is_symlink() or not path.is_file() or path.stat().st_size > max_bytes:
        raise BuildError("%s: not a regular file of at most %d bytes" % (name, max_bytes))
    try:
        return json.loads(path.read_bytes().decode("utf-8"), object_pairs_hook=_no_duplicate_keys,
                          parse_constant=_no_constants)
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as err:
        raise BuildError("%s: not valid JSON: %s" % (name, err)) from None


def read_instructions(path: Path) -> Instructions:
    """The checking costs. The file is kept on the branch checking-cost, where cost.yml adds to it.
    .github/scripts/fltci.py puts a copy next to the records, and uses this function too."""
    c = _Checker(path.name, Diagnostics())
    top = c.obj(read_counts_json(path, MAX_INSTRUCTIONS_BYTES), INSTRUCTIONS_KEYS, "file")
    c.choice(top["unit"], (INSTRUCTIONS_UNIT,), "unit")
    if not isinstance(top["exports"], dict):
        c.fail("exports", "expected an object, got %s" % short(top["exports"]))
    for sha, count in top["exports"].items():
        c.pattern(sha, RE_SHA256, "exports", "the SHA-256 of an export")
        c.integer(count, "exports.%s" % sha, 1)
    return Instructions(lean=c.pattern(top["lean"], RE_VERSION, "lean", "a version of Lean"),
                        counter=c.pattern(top["counter"], RE_COUNTER, "counter",
                                          "the plain name of a program"),
                        exports=dict(top["exports"]))


FORMATTED_FILE = "formatted.json"
FORMATTED_KEYS = ("lean", "counter", "unit", "records")
FORMATTED_COUNT_KEYS = ("lines", "own")
FORMATTED_UNIT = "lines"
FORMATTED_COUNTER = "fltlines-open 1"      # NAME in judge/lines/open/measure.py
MAX_FORMATTED_BYTES = 128 * MAX_RECORDS


def read_formatted(path: Path) -> dict:
    """The lines of published proofs in the judge's own layout, as on a board ranked by LINES:
    {release tag: {"lines": number of lines, "own": how many commands of the proof define or change
    syntax or tactics, or run code}}. The file is kept on the branch checking-cost, beside that of
    read_instructions, and reaches the page in the same way. Counts of another program, or with
    another version of Lean than that of the board, measure something else and are refused."""
    c = _Checker(path.name, Diagnostics())
    top = c.obj(read_counts_json(path, MAX_FORMATTED_BYTES), FORMATTED_KEYS, "file")
    judge = load_judge()
    board = next(b for b in judge["boards"].values() if b["ranked"] == "lines")
    c.choice(top["lean"], (judge["bases"][board["base"]]["build"]["lean_version"],), "lean")
    c.choice(top["counter"], (FORMATTED_COUNTER,), "counter")
    c.choice(top["unit"], (FORMATTED_UNIT,), "unit")
    if not isinstance(top["records"], dict):
        c.fail("records", "expected an object, got %s" % short(top["records"]))
    records = {}
    for tag, count in top["records"].items():
        where = "records.%s" % c.pattern(tag, RE_TAG, "records", "a release tag BOARD-NNNN")
        count = c.obj(count, FORMATTED_COUNT_KEYS, where)
        records[tag] = {"lines": c.integer(count["lines"], where + ".lines", 1),
                        "own": c.integer(count["own"], where + ".own")}
    return records


def load_counts(read, path: Path, what: str, diag: Diagnostics):
    """read(path), or None with a warning: the counts are for information, so the page is built
    without them if the file is missing or malformed. That is not fatal under --strict either: a
    new record is checked that way before it is published, and must not wait for this."""
    try:
        return read(path)
    except BuildError as err:
        diag.remark("%s; the page is built without %s" % (err, what))
        return None


def counted_with(records: list, measured: Instructions | None) -> tuple | None:
    """(version of Lean, counter) of the checking costs on the page, None if it has none. Those of
    the records that carry their own count (record.json) come before those of instructions.json."""
    for r in records:
        if r.cost is not None:
            return r.cost["lean"], r.cost["counter"]
    return (measured.lean, measured.counter) if measured else None


def corrected(r: Record | Pending, content: dict) -> Record | Pending:
    """The record with the corrections of content.toml: a submitter is shown under another name,
    also where a summary mentions that submitter, a phrase of the summary is replaced, or the AI
    models are. The release of a record cannot be edited, so what it says stays as it was. A
    correction that finds nothing to correct does nothing. A submission without a record has no
    release tag, so only the names apply to it."""
    fix = content.get("corrections", {})
    names = fix.get("submitters", {})
    submitter = names.get(r.submitter, r.submitter)
    summary, models = r.summary, r.models
    if isinstance(r, Record):
        models = tuple(fix.get("models", {}).get(r.tag, models))
    if isinstance(r, Record) and r.tag in fix.get("summaries", {}):
        summary = clean_text(summary.replace(*fix["summaries"][r.tag]), TEXT_LIMITS["summary"])
    for old, new in names.items():
        # a whole word, and not a part of a link, a handle or a longer name
        summary = summary and re.sub(r"(?<![\w@/.-])%s(?![\w/-])" % re.escape(old), lambda _: new, summary)
    return dataclasses.replace(r, submitter=submitter, summary=summary, models=models)


def compared_with(board: Board, boards: list[Board]) -> tuple:
    """The proofs that the page shows before the records of a board that has [boards.ID.baseline]
    in content.toml: they were counted for comparison and are not records of the board. The first
    one is the baseline. Each is a record of another board, and everything about it comes from
    there, except the lines, which come from content.toml. The result keeps the board and the
    number of that record, so its links go to that release.

    A proof is left out if there is no such record, or if the same entry has a row on this board.
    Without the first proof there is nothing to compare with, and record 0 is the baseline, as on a
    board without this table. A proof that does not lie between the one before it and record 0 is a
    mistake in content.toml."""
    released = {r.tag: r for b in boards for r in b.records}
    taken = {x.entry for x in board.records + board.pending}
    first = board.records[0]
    out: list = []
    for proof in board.conf.get("baseline", {}).get("proofs", ()):
        r = released.get(proof["release"])
        if r is None or r.entry in taken:
            if out:
                continue
            break
        # not the tokens: those of the other board were counted by another program
        r = dataclasses.replace(r, lines={key: proof[key] for key in FORMATTED_COUNT_KEYS}, formatted=None,
                                cost=None, instructions=None,
                                source={k: v for k, v in r.source.items() if k != "tokens"})
        if board.value(r) <= board.value(first) or not (out or [r])[-1].date <= r.date <= first.date:
            raise BuildError("boards.%s.baseline: %s (%d lines, %s) does not fit before record 0 (%d lines, %s): it "
                             "must have more lines and not be later, nor earlier than the proof before it"
                             % (board.id, r.tag, board.value(r), r.date, board.value(first), first.date))
        out.append(r)
        taken.add(r.entry)
    return tuple(out)


def compared_json(r: Record) -> dict:
    """What records.json says about a proof shown for comparison: not the scores of the record from
    which it comes, which were measured on the base of another leaderboard."""
    out = {key: value for key, value in r.as_json().items()
           if key in ("entry", "label", "date", "submitter", "models", "summary", "source", "lines")}
    return {"release": r.tag, **out}


def load_records(root: Path, content: dict, diag: Diagnostics, measured: Instructions | None = None,
                 formatted: dict | None = None) -> list[Board]:
    """The leaderboards that have a directory under root, in the order of boards.order, each
    record with the instruction count of its export if that has been measured. The count in a
    record of a leaderboard ranked by it is the one that all records with that export show.
    Each record of a board that is not ranked by LINES also has its lines after formatting, if
    they have been counted (formatted: see read_formatted)."""
    order = content["boards"]["order"]
    counts_files = (INSTRUCTIONS_FILE, FORMATTED_FILE)
    listed = ", ".join(b + "/" for b in order)
    if not root.is_dir():
        raise BuildError("%s: no such directory" % root)
    stray = sorted(p.name for p in root.iterdir()
                   if p.name.endswith(".json") and p.name not in (PENDING_FILE,) + counts_files)
    if stray:
        raise BuildError("%s: records belong in the subdirectories of the leaderboards (%s), "
                         "but %s is here" % (root, listed, short(stray[0])))
    unknown = sorted(p.name for p in root.iterdir()
                     if p.name not in order and not p.name.startswith(".")
                     and p.name not in (PUBLISHED_FILE, PENDING_FILE) + counts_files)
    if unknown:
        raise BuildError("%s: %s is not a leaderboard of content.toml (boards.order lists %s)"
                         % (root, short(unknown[0]), listed))
    loaded = [(b, load_board(root / b, b, content["boards"][b]["ranked"], content["site"], diag))
              for b in order if (root / b).exists()]
    if not loaded:
        raise BuildError("%s: no leaderboard has records (expected one or more of %s)"
                         % (root, listed))
    every = [r for _, records in loaded for r in records]
    derived = derive_entries(every, order, read_published(root))
    counts = dict(measured.exports) if measured else {}
    if measured and counted_with(every, None) not in (None, (measured.lean, measured.counter)):
        diag.remark("%s: not counted with the Lean and the counter of the records (%s, %s); the "
                    "page is built without its counts" % ((INSTRUCTIONS_FILE,) + counted_with(every, None)))
        counts = {}
    counts.update((r.export["sha256"], r.cost["instructions"]) for r in every if r.cost is not None)
    formatted = dict(formatted or {})
    for proof in [p for b in order for p in content["boards"][b].get("baseline", {}).get("proofs", ())]:
        tag, count = proof["release"], {key: proof[key] for key in FORMATTED_COUNT_KEYS}
        if formatted.get(tag, count) != count:      # one proof has one number everywhere on the page
            diag.remark("%s: %s has %d lines and %d own commands, but content.toml says %d and %d; the page "
                        "shows the latter" % (FORMATTED_FILE, tag, *formatted[tag].values(), *count.values()))
            formatted[tag] = count
    pending = load_pending(root, content["site"], diag)
    for b in pending:
        if b not in [name for name, _ in loaded]:
            raise BuildError("%s: %s has no records" % (PENDING_FILE, b))
    boards = []
    for b, records in loaded:
        records = [r if r.entry is not None else dataclasses.replace(r, entry=derived[(b, r.n)])
                   for r in records]
        records = [corrected(r, content) for r in records]
        lines = formatted if content["boards"][b]["ranked"] != LINES else {}
        records = [dataclasses.replace(r, instructions=counts.get(r.export["sha256"]),
                                       formatted=lines.get(r.tag)) for r in records]
        # An entry is one submission, and a submission sets at most one record on a board. The
        # entry also names the record's row on the page (#main-17), so it must be unique there.
        holder: dict = {}
        for r in records:
            if r.entry in holder:
                raise BuildError("%s/%04d.json: entry: %d is already the entry of record %d of the "
                                 "board" % (b, r.n, r.entry, holder[r.entry]))
            holder[r.entry] = r.n
        waiting = [corrected(p, content) for p in pending.get(b, [])]
        for p in waiting:
            if p.entry is not None and p.entry in holder:
                raise BuildError("%s: entry %d already has a record on %s, or is listed twice"
                                 % (PENDING_FILE, p.entry, b))
            holder[p.entry] = None
            if p.score is not None and p.score >= records[-1].measure(content["boards"][b]["ranked"]):
                raise BuildError("%s: %d is not below the current record of %s" % (PENDING_FILE, p.score, b))
        if len([p for p in waiting if p.entry is None]) > 1:
            raise BuildError("%s: two submissions to %s without an entry number" % (PENDING_FILE, b))
        boards.append(Board(b, content["boards"][b], tuple(records), tuple(waiting)))
    return [dataclasses.replace(b, compared=compared_with(b, boards)) for b in boards]


# ---------------------------------------------------------------------------
# Formatting (integer arithmetic, so the output is the same everywhere)
# ---------------------------------------------------------------------------

def fmt_int(n: int, group: str = ",") -> str:
    text = format(abs(n), ",")
    if group != ",":
        text = text.replace(",", group)
    return (MINUS if n < 0 else "") + text


def fmt_pct(num: int, den: int, places: int = 2) -> str:
    """100 * |num| / den, rounded half up to the given number of places."""
    scale = 10 ** places
    q = (abs(num) * 100 * scale * 2 + den) // (2 * den)
    if places == 0:
        return "%d" % q
    return "%d.%0*d" % (q // scale, places, q % scale)


def fmt_change_pct(delta: int, base: int, places: int = 2) -> str:
    sign = MINUS if delta < 0 else ""
    text = fmt_pct(delta, base, places)
    if delta and not text.strip("0."):
        smallest = "1" if places == 0 else "0." + "0" * (places - 1) + "1"
        return sign + "<" + smallest + "%"
    return sign + text + "%"


def billion_places(n: int, digits: int = 4) -> int:
    """How many decimals n / 10^9 gets so that it is shown with so many digits, or more if it has
    more before the decimal point. With four, a change of 0.5%, the minimum improvement of a
    record, is a change of 5 or more in the last."""
    for places in range(digits, 0, -1):
        if (2 * abs(n) * 10 ** places + 10 ** 9) // (2 * 10 ** 9) < 10 ** digits:
            return places
    return 0


def in_billions(n: int, places: int, down: bool = False) -> str:
    """n / 10^9 with so many decimals, rounded half up, or down where a larger number would be
    wrong (the score that would be a record)."""
    scaled = abs(n) * 10 ** places
    q = scaled // 10 ** 9 if down else (2 * scaled + 10 ** 9) // (2 * 10 ** 9)
    whole, part = divmod(q, 10 ** places)
    return (MINUS if n < 0 else "") + fmt_int(whole) + (".%0*d" % (places, part) if places else "")

def fmt_duration(seconds) -> str:
    tenths = int(round(seconds * 10))
    if tenths < 1000:
        return "%d s" % ((tenths + 5) // 10)
    if tenths < 6000:
        m10 = (tenths + 30) // 60
        return "%d.%d min" % (m10 // 10, m10 % 10)
    if tenths < 60000:
        return "%d min" % ((tenths + 300) // 600)
    h10 = (tenths + 1800) // 3600
    return "%d.%d h" % (h10 // 10, h10 % 10)


def fmt_date_long(date: dt.date, months: list) -> str:
    return "%d %s %d" % (date.day, months[date.month - 1], date.year)


def fmt_axis(value: int, step: int, group: str = ",", thousand: str = "K",
             million: str = "M", billion: str = "bn") -> str:
    """A tick label, compact in one style per axis: 1,000 bn 2,000 bn, or 0.5M 1M 1.5M, or 20K 40K,
    or 200 400."""
    if value == 0:
        return "0"
    for unit, smallest, suffix in ((10**9, 10**8, " " + billion), (10**6, 10**5, million),
                                   (10**3, 10**3, thousand)):
        if step >= smallest:
            whole, frac = divmod(value * 10 // unit, 10)
            return fmt_int(whole, group) + (".%d" % frac if frac else "") + suffix
    return fmt_int(value, group)


# ---------------------------------------------------------------------------
# Charts
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class ChartSize:
    name: str
    width: int
    height: int
    left: int
    right: int
    top: int
    bottom: int
    pad: int          # inset of the first and last point from the plot edges
    max_ticks: int
    max_groups: int
    font: float       # px, for estimating label widths


# A leaderboard's own chart, and the overview of every leaderboard, each in two
# sizes: the compact one is shown below 640 px so that text stays legible on a phone.
WIDE = ChartSize("wide", 760, 400, 64, 14, 30, 56, 12, 10, 8, 12.0)
COMPACT = ChartSize("compact", 380, 340, 60, 8, 28, 54, 8, 6, 5, 11.5)
OVERVIEW_WIDE = ChartSize("wide", 760, 360, 46, 66, 30, 34, 8, 10, 8, 12.0)
OVERVIEW_COMPACT = ChartSize("compact", 340, 290, 38, 56, 28, 34, 6, 5, 4, 11.5)
CHAR_WIDTH = 0.6    # of the font size; a deliberately generous estimate
LABEL_GAP = 14      # px between the centres of two end labels of the overview


def nice_axis(vmax: int, intervals: int = 5) -> tuple[int, int]:
    """Top of the axis and tick step: the smallest 1-2-5 step with <= intervals."""
    power = 1
    while True:
        for mult in (1, 2, 5):
            step = mult * power
            count = -(-vmax // step)
            if count <= intervals:
                return step * count, step
        power *= 10


def nice_stride(count: int, max_labels: int) -> int:
    power = 1
    while True:
        for mult in (1, 2, 5):
            stride = mult * power
            if -(-count // stride) <= max_labels:
                return stride
        power *= 10


def num(value: float) -> str:
    text = "%.1f" % value
    return text[:-2] if text.endswith(".0") else text


def text_width(text: str, size: ChartSize) -> float:
    return len(text) * size.font * CHAR_WIDTH


def place_labels(candidates, lo: float, hi: float, size: ChartSize, gap: float = 8.0):
    """Greedy left-to-right placement; a label that would collide is dropped.

    candidates is a list of (centre, text); returns a list of (centre, text)
    with centres moved inside [lo, hi] where needed.
    """
    placed = []
    edge = -1e9
    for centre, text in candidates:
        half = text_width(text, size) / 2
        centre = min(max(centre, lo + half), hi - half)
        if centre - half < edge + gap:
            continue
        placed.append((centre, text))
        edge = centre + half
    return placed


def day_label(date: dt.date, months: list, with_year: bool) -> str:
    text = "%d %s" % (date.day, months[date.month - 1])
    return "%s %d" % (text, date.year) if with_year else text


def date_groups(recs: list[Record], months: list, one_year: bool) -> dict:
    """Runs of consecutive records by day, month and year: (first, last, text).

    Day labels carry the year only where it is needed: never when all records
    fall in one year (the axis then says so once), otherwise on the first run
    and wherever the year changes.
    """
    def runs(key):
        out = []
        for i, r in enumerate(recs):
            k = key(r.date)
            if out and out[-1][2] == k:
                out[-1][1] = i
            else:
                out.append([i, i, k])
        return out
    days = []
    year = None
    for a, b, k in runs(lambda d: d):
        days.append((a, b, day_label(k, months, not one_year and k.year != year)))
        year = k.year
    return {
        "day": days,
        "month": [(a, b, "%s %d" % (months[k[1] - 1], k[0]))
                  for a, b, k in runs(lambda d: (d.year, d.month))],
        "year": [(a, b, "%d" % k[0]) for a, b, k in runs(lambda d: (d.year,))],
    }


def date_tick_options(first: dt.date, days: int, months: list, one_year: bool):
    """Candidate ticks for a time axis over [first, first + days), finest first.

    Yields (ticks, day_step): ticks is a list of (offset_days, text); day_step
    is the number of days between ticks, or 0 for month and year ticks.
    """
    for step in (1, 2, 7, 14):
        ticks = []
        year = None
        for offset in range(0, days, step):
            d = first + dt.timedelta(days=offset)
            ticks.append((offset, day_label(d, months, not one_year and d.year != year)))
            year = d.year
        yield ticks, step
    end = first + dt.timedelta(days=days)
    starts = []
    year, month = first.year, first.month
    while True:
        month += 1
        if month > 12:
            year, month = year + 1, 1
        d = dt.date(year, month, 1)
        if d >= end:
            break
        starts.append(d)
    for step in (1, 2, 3, 6):
        yield [((d - first).days, "%s %d" % (months[d.month - 1], d.year))
               for d in starts if (d.month - 1) % step == 0], 0
    for stride in (1, 2, 5, 10, 20, 50, 100):
        yield [((d - first).days, "%d" % d.year)
               for d in starts if d.month == 1 and d.year % stride == 0], 0


def marker_size(spacing: float) -> tuple[float, float]:
    """Radius and surface ring of the markers, smaller where records crowd together."""
    return (4.0, 2.0) if spacing >= 10 else (3.0, 1.0) if spacing >= 6 else (2.0, 0.0)


def date_axis(first: dt.date, days: int, xa: float, xb: float, y1: float,
              size: ChartSize, content: dict, one_year: bool) -> list:
    """Ticks and labels of a time axis over [first, first + days): the finest ticks
    that are few enough and whose labels all fit."""
    L = content["labels"]
    months = L["months_short"]
    x0, x1 = size.left, size.width - size.right
    row1 = y1 + 18
    slot = (xb - xa) / days
    chosen = None
    for ticks, day_step in date_tick_options(first, days, months, one_year):
        if not ticks:
            continue
        # a day's label sits in the middle of that day, a month's or year's at its start
        centres = [(xa + slot * (offset + (0.5 if day_step else 0)), text)
                   for offset, text in ticks]
        placed = place_labels(centres, x0, x1, size)
        chosen = (ticks, day_step, placed)
        if len(ticks) <= size.max_ticks and len(placed) == len(ticks):
            break
    ticks, day_step, placed = chosen
    out = []
    for offset, _ in ticks:
        if offset or day_step != 1:
            x = num(xa + slot * offset)
            out.append(el("line", {"class": "axis", "x1": x, "x2": x, "y1": y1, "y2": y1 + 5}))
    for x, text in placed:
        out.append(el("text", {"class": "tick", "x": num(x), "y": row1,
                               "text-anchor": "middle"}, text))
    row_label = ("%d" % first.year) if day_step and one_year else L["chart_row_date"]
    out.append(el("text", {"class": "row-label", "x": x0 - 8, "y": row1,
                           "text-anchor": "end"}, row_label))
    return out


def day_offsets(dates: list, first: dt.date) -> list:
    """Where each date falls on a time axis, in days from first, exactly: the records
    of one day share that day evenly (one record of a day sits at its middle)."""
    per_day: dict = {}
    for d in dates:
        per_day[d] = per_day.get(d, 0) + 1
    seen: dict = {}
    offsets = []
    for d in dates:
        k = seen.get(d, 0)
        seen[d] = k + 1
        offsets.append((d - first).days + Fraction(2 * k + 1, 2 * per_day[d]))
    return offsets


def day_positions(dates: list, first: dt.date, xa: float, xb: float, days: int) -> list:
    """x of each date on a time axis over [xa, xb]."""
    return [xa + (xb - xa) * float(o) / days for o in day_offsets(dates, first)]


def render_board_svg(board: Board, mode: str, size: ChartSize, content: dict) -> Markup:
    """The progress chart of one leaderboard, its ranked number against record or date."""
    L = content["labels"]
    C = board.conf
    recs = board.rows
    months = L["months_short"]
    n = len(recs)
    last = recs[-1]
    values = [board.value(r) for r in recs]
    baseline = values[0]
    x0, x1 = size.left, size.width - size.right
    y0, y1 = size.top, size.height - size.bottom
    xa, xb = x0 + size.pad, x1 - size.pad
    top, step = nice_axis(baseline)
    one_year = recs[0].date.year == last.date.year

    def Y(value: int) -> float:
        return y1 - (y1 - y0) * value / top

    # --- x positions
    first = recs[0].date
    days = (last.date - first).days + 1
    if mode == "date":
        xs = day_positions([r.date for r in recs], first, xa, xb, days)
    elif n == 1:
        xs = [(xa + xb) / 2]
    else:
        xs = [xa + (xb - xa) * i / (n - 1) for i in range(n)]
    ys = [Y(v) for v in values]

    spacing = (xb - xa) / max(n - 1, 1)
    radius, ring = marker_size(spacing)

    svg_id = "chart-%s-%s" % (board.id, size.name)
    desc = "chart_desc_compared" if board.compared else "chart_desc"
    out = [
        el("title", {"id": svg_id + "-title"}, C["chart_title"]),
        el("desc", {"id": svg_id + "-desc"}, fill(esc(L[desc]), {
            "unit": C["unit"], "count": len(board.records), "first": recs[0].entry, "last": last.entry,
            "baseline": "%s %s" % (board.number(baseline), board.unit()),
            "current": "%s %s" % (board.number(values[-1]), board.unit()),
            "reduction": board.pct(baseline - values[-1], baseline),
        }, "labels." + desc)),
    ]

    # --- y axis: hairline grid, tick labels, title
    for value in range(0, top + 1, step):
        if value:
            y = num(Y(value))
            out.append(el("line", {"class": "grid", "x1": x0, "x2": x1, "y1": y, "y2": y}))
        out.append(el("text", {"class": "tick", "x": x0 - 8, "y": num(Y(value) + 4),
                               "text-anchor": "end"},
                      fmt_axis(value, step, C["format"]["group"], L["axis_thousand"],
                               L["axis_million"], L["billion"])))
    out.append(el("text", {"class": "axis-title", "x": 0, "y": 13}, C["chart_y_title"]))
    out.append(el("line", {"class": "axis", "x1": x0, "x2": x1, "y1": y1, "y2": y1}))

    # --- x axis
    row1, row2 = y1 + 18, y1 + 42
    if mode == "date":
        out.extend(date_axis(first, days, xa, xb, y1, size, content, one_year))
    else:
        # One position per record, in the order they were set, each labelled by its entry.
        stride = nice_stride(n, size.max_ticks)
        ticks = [(xs[i], "%d" % recs[i].entry) for i in range(0, n, stride)]
        for x, text in place_labels(ticks, x0, x1, size, gap=4.0):
            out.append(el("text", {"class": "tick", "x": num(x), "y": row1,
                                   "text-anchor": "middle"}, text))
        out.append(el("text", {"class": "row-label", "x": x0 - 8, "y": row1,
                               "text-anchor": "end"}, L["chart_row_entry"]))
        grouped = date_groups(list(recs), months, one_year)
        kind = next((k for k in ("day", "month", "year")
                     if len(grouped[k]) <= size.max_groups), "year")
        groups = grouped[kind]
        reach = max(0.0, min(5.0, spacing / 2 - 1.5)) if len(groups) > 1 else 5.0
        for a, b, _ in groups:      # a bracket over each run of records
            out.append(el("line", {"class": "axis", "y1": row2 - 13, "y2": row2 - 13,
                                   "x1": num(xs[a] - reach), "x2": num(xs[b] + reach)}))
        candidates = [((xs[a] + xs[b]) / 2, text) for a, b, text in groups]
        for x, text in place_labels(candidates, x0, x1, size):
            out.append(el("text", {"class": "tick", "x": num(x), "y": row2,
                                   "text-anchor": "middle"}, text))
        row_label = ("%d" % first.year) if kind == "day" and one_year else L["chart_row_date"]
        out.append(el("text", {"class": "row-label", "x": x0 - 8, "y": row2,
                               "text-anchor": "end"}, row_label))

    # --- baseline reference line
    yb = Y(baseline)
    out.append(el("line", {"class": "ref", "x1": x0, "x2": x1, "y1": num(yb), "y2": num(yb)}))
    out.append(el("text", {"class": "ref-label", "x": x1, "y": num(yb - 7), "text-anchor": "end"},
                  "%s %s" % (L["chart_baseline"], board.fmt(baseline))))

    # --- the series: a light wash, a 2px line, one marker per record, a hollow one per proof that
    # is shown for comparison
    out.append(el("line", {"class": "crosshair", "x1": 0, "x2": 0, "y1": y0, "y2": y1,
                           "visibility": "hidden"}))
    series = []
    if n > 1:
        path = ["M%s,%s" % (num(xs[0]), num(ys[0]))]
        for i in range(1, n):
            if mode == "date":
                path.append("H%sV%s" % (num(xs[i]), num(ys[i])))
            else:
                path.append("L%s,%s" % (num(xs[i]), num(ys[i])))
        d = "".join(path)
        series.append(el("path", {"class": "area", "d": "%sV%sH%sZ" % (d, num(y1), num(xs[0]))}))
        series.append(el("path", {"class": "line", "d": d}))
    for i, r in enumerate(recs):
        is_last = i == n - 1
        series.append(el("circle", {
            "class": "pt pt-last" if is_last else "pt pt-compared" if i < len(board.compared) else "pt",
            "data-i": i, "data-s": 0, "cx": num(xs[i]), "cy": num(ys[i]), "r": num(radius + 1 if is_last else radius),
            "stroke-width": num(ring),
        }, el("title", None, "%s %d: %s %s, %s" % (
            L["entry_word"], r.entry, board.exact(values[i]), C["unit_short"], r.date.isoformat()))))
    series.append(el("circle", {"class": "halo", "data-s": 0, "cx": 0, "cy": 0,
                                "r": num(radius + 4), "visibility": "hidden"}))
    out.append(el("g", {"class": "series " + board.slot}, *series))

    # --- one direct label: the current record
    if n > 1:
        below = ys[-1] + radius + 17
        y_label = below if below <= y1 - 5 else ys[-1] - radius - 9
        out.append(el("text", {"class": "end-label", "x": num(min(xs[-1] + radius + 1, x1)),
                               "y": num(y_label), "text-anchor": "end"}, board.fmt(values[-1])))

    return el("svg", {
        "class": "c-" + size.name, "viewBox": "0 0 %d %d" % (size.width, size.height),
        "width": size.width, "height": size.height, "role": "img",
        "aria-labelledby": "%s-title %s-desc" % (svg_id, svg_id),
        "data-snaps": " ".join(num(x) for x in xs),
    }, *out)


def chart_box(key: str, help_text: str, wide: Markup, compact: Markup) -> Markup:
    """A chart in its two sizes, with the (empty) tooltip that site.js fills."""
    return el("div", {"class": "chart", "data-chart": key, "data-help": help_text},
              wide, compact,
              el("div", {"class": "tip", "role": "status", "aria-live": "polite",
                         "hidden": True}))


def render_board_chart(board: Board, mode: str, content: dict) -> Markup:
    return chart_box("board-" + board.id, content["labels"]["chart_help"],
                     render_board_svg(board, mode, WIDE, content),
                     render_board_svg(board, mode, COMPACT, content))


def overview_layout(boards: list[Board], size: ChartSize) -> dict:
    """Where the overview puts each record: x by date, y as a percentage of the
    board's own baseline (so that boards with different units share one axis)."""
    first = min(b.rows[0].date for b in boards)
    end = max(b.last.date for b in boards)
    days = (end - first).days + 1
    x0, x1 = size.left, size.width - size.right
    y0, y1 = size.top, size.height - size.bottom
    xa, xb = x0 + size.pad, x1 - size.pad

    def X(offset) -> float:
        return xa + (xb - xa) * float(offset) / days

    lines = []
    found = set()
    for b in boards:
        offsets = day_offsets([r.date for r in b.rows], first)
        ys = [y1 - (y1 - y0) * b.value(r) / b.baseline for r in b.rows]
        lines.append((offsets, [X(o) for o in offsets], ys))
        found.update(offsets)
    # The positions a reader can step through: every distinct date position of a
    # record, exact, so that they are the same in every size of the chart.
    snaps = sorted(found)
    return {"first": first, "days": days, "x0": x0, "x1": x1, "y0": y0, "y1": y1,
            "xa": xa, "xb": xb, "lines": lines, "snaps": snaps,
            "snap_x": [X(s) for s in snaps], "index": {s: i for i, s in enumerate(snaps)}}


def render_overview_svg(boards: list[Board], size: ChartSize, content: dict) -> Markup:
    L = content["labels"]
    lay = overview_layout(boards, size)
    x0, x1, y0, y1, xa, xb = (lay[k] for k in ("x0", "x1", "y0", "y1", "xa", "xb"))
    first, days = lay["first"], lay["days"]
    one_year = first.year == max(b.last.date for b in boards).year

    def Y(pct: float) -> float:
        return y1 - (y1 - y0) * pct / 100

    svg_id = "chart-overview-%s" % size.name
    parts = [fill(esc(L["overview_desc_board"]), {
        "name": b.conf["name"], "pct": b.pct(b.value(b.last), b.baseline),
        "count": len(b.records), "last": b.last.entry}, "labels.overview_desc_board") for b in boards]
    out = [
        el("title", {"id": svg_id + "-title"}, L["overview_title"]),
        el("desc", {"id": svg_id + "-desc"}, fill(esc(L["overview_desc"]), {
            "boards": Markup(", ".join(parts))}, "labels.overview_desc")),
    ]
    for value in range(0, 101, 20):
        if value:
            y = num(Y(value))
            out.append(el("line", {"class": "grid", "x1": x0, "x2": x1, "y1": y, "y2": y}))
        out.append(el("text", {"class": "tick", "x": x0 - 8, "y": num(Y(value) + 4),
                               "text-anchor": "end"}, "%d%%" % value))
    out.append(el("text", {"class": "axis-title", "x": 0, "y": 13}, L["overview_y_title"]))
    out.append(el("line", {"class": "axis", "x1": x0, "x2": x1, "y1": y1, "y2": y1}))
    out.extend(date_axis(first, days, xa, xb, y1, size, content, one_year))
    out.append(el("line", {"class": "crosshair", "x1": 0, "x2": 0, "y1": y0, "y2": y1,
                           "visibility": "hidden"}))

    # One step line per board (a record stands until the next one), carried on to
    # the last day shown, with a marker on each record.
    ends = []
    for s, (b, (offsets, xs, ys)) in enumerate(zip(boards, lay["lines"])):
        n = len(xs)
        spacing = min((xs[i + 1] - xs[i] for i in range(n - 1)), default=xb - xa)
        radius, ring = marker_size(spacing)
        d = "M%s,%s" % (num(xs[0]), num(ys[0]))
        for i in range(1, n):
            d += "H%sV%s" % (num(xs[i]), num(ys[i]))
        d += "H%s" % num(xb)
        series = [el("path", {"class": "line", "d": d})]
        for i, r in enumerate(b.rows):
            is_last = i == n - 1
            series.append(el("circle", {
                "class": "pt pt-last" if is_last else "pt", "data-s": s,
                "data-i": lay["index"][offsets[i]],
                "cx": num(xs[i]), "cy": num(ys[i]), "r": num(radius + 1 if is_last else radius),
                "stroke-width": num(ring),
            }, el("title", None, "%s, %s %d: %s%%, %s" % (
                b.conf["name"], L["entry_word"].lower(), r.entry,
                b.pct(b.value(r), b.baseline), r.date.isoformat()))))
        series.append(el("circle", {"class": "halo", "data-s": s, "cx": 0, "cy": 0,
                                    "r": num(radius + 4), "visibility": "hidden"}))
        out.append(el("g", {"class": "series " + b.slot}, *series))
        ends.append((ys[-1], b))

    # Direct labels at the right-hand end: the current percentage of each board.
    # Where two would collide they are spread apart and joined to their line.
    ends.sort(key=lambda e: e[0])
    placed = []
    for y, b in ends:
        placed.append(max(y, placed[-1] + LABEL_GAP) if placed else y)
    overflow = placed[-1] - (y1 - 2) if placed else 0
    if overflow > 0:
        placed = [p - overflow for p in placed]
        for i in range(len(placed) - 2, -1, -1):
            placed[i] = min(placed[i], placed[i + 1] - LABEL_GAP)
    for (y, b), ly in zip(ends, placed):
        if abs(ly - y) > 1:
            out.append(el("path", {"class": "leader " + b.slot,
                                   "d": "M%s,%sL%s,%s" % (num(xb), num(y), num(x1 + 4), num(ly))}))
        out.append(el("text", {"class": "end-label", "x": num(x1 + 7), "y": num(ly + 4)},
                      "%s%%" % b.pct(b.value(b.last), b.baseline)))

    return el("svg", {
        "class": "c-" + size.name, "viewBox": "0 0 %d %d" % (size.width, size.height),
        "width": size.width, "height": size.height, "role": "img",
        "aria-labelledby": "%s-title %s-desc" % (svg_id, svg_id),
        "data-snaps": " ".join(num(x) for x in lay["snap_x"]),
    }, *out)


def render_overview(boards: list[Board], content: dict) -> Markup:
    """The legend and the overview chart of every leaderboard."""
    # With the percentage at the end of its line, a board can be found without its colour.
    legend = el("ul", {"class": "legend", "role": "list"}, *[
        el("li", {"class": b.slot}, el("span", {"class": "key", "aria-hidden": "true"}),
           b.conf["name"], " ", el("span", {"class": "legend-pct"},
                                   "%s%%" % b.pct(b.value(b.last), b.baseline))) for b in boards])
    return cat(legend, chart_box("overview", content["labels"]["overview_help"],
                                 render_overview_svg(boards, OVERVIEW_WIDE, content),
                                 render_overview_svg(boards, OVERVIEW_COMPACT, content)))


# ---------------------------------------------------------------------------
# Leaderboards
# ---------------------------------------------------------------------------

def change_text(board: Board, i: int, exact: bool = False) -> tuple[str, str]:
    """(absolute, relative) change of a row of the board from the row before it, formatted."""
    prev, value = (board.value(r) for r in board.rows[i - 1:i + 1])
    delta = value - prev
    return (board.exact(delta) if exact else board.fmt_change(delta, value),
            board.change_pct(delta, prev))


def render_score(board: Board, value: int) -> Markup:
    """The ranked number in a table; under a number in billions the exact one, which counts."""
    score = el("strong", None, board.fmt(value))
    if not board.billions:
        return score
    return cat(score, " ", el("span", {"class": "exact"}, board.exact(value)))


def models_text(r: Record, content: dict) -> str:
    L = content["labels"]
    return L["models_separator"].join(r.models) if r.models else L["no_models"]


def who_text(r: Record, content: dict) -> str:
    """Submitter and models on one line."""
    parts = [r.submitter] + ([models_text(r, content)] if r.models else [])
    return (" %s " % MIDDOT).join(parts)


def starred(number: Markup, own: int, content: dict) -> Markup:
    """A number with an asterisk: its proof has metaprograms of its own. The note under the table
    says what that means. A screen reader hears words instead of the asterisk."""
    L = content["labels"]
    return el("span", {"class": "starred", "title": "%s: %s" % (L["own_title"], fmt_int(own))},
              number, el("span", {"class": "star", "aria-hidden": "true"}, "*"),
              el("span", {"class": "sr"}, " " + L["own_words"]))


def render_formatted(board: Board, r: Record, content: dict) -> Markup:
    """The lines of a record after formatting, for information."""
    if r.formatted is None:
        return el("span", {"class": "unmeasured"}, content["labels"]["not_counted"])
    number = esc(fmt_int(r.formatted["lines"], board.conf["format"]["group"]))
    return starred(number, r.formatted["own"], content) if r.formatted["own"] else number


def untrusted(text: str) -> Markup:
    """Contestant text, as text content of its own span (it wraps anywhere)."""
    return el("span", {"class": "u"}, text)


# A word of a name longer than this wraps anywhere, like the rest of the contestant's text.
NAME_WORD_MAX = 40


def untrusted_name(text: str) -> Markup:
    """A name (submitter, models): untrusted(), with each word in a span of its own (class
    w), so that the line breaks between words, not inside one or at its hyphens."""
    return el("span", {"class": "u"}, *[
        el("span", {"class": "w"}, part) if not part.isspace() and len(part) <= NAME_WORD_MAX
        else part
        for part in re.split(r"(\s+)", text) if part])


def entry_name(r: Record, content: dict) -> Markup:
    """Entry 17, or Entry 17 (label): how the page names a record, by the number of its
    submission, which is the same on every board (the record number is only in the tags)."""
    L = content["labels"]
    if r.label is None:
        return fill(esc(L["entry_name"]), {"n": r.entry}, "labels.entry_name")
    return fill(esc(L["entry_name_labelled"]), {"n": r.entry, "label": untrusted(r.label)},
                "labels.entry_name_labelled")


def row_id(board: Board, r: Record | Pending) -> str:
    """The id of a record's row in its board's table, by entry: main-17, tokens-17. A submission
    that is being verified has the id that its record will have."""
    return "%s-%s" % (board.id, "pending" if r.entry is None else r.entry)


def key_mark() -> Markup:
    """The short line in the board's colour that stands for the board."""
    return el("span", {"class": "key", "aria-hidden": "true"})


def render_links(board: Board, r: Record, content: dict) -> Markup:
    """Links of one record. All but the export link are built here, from the
    release tag (main-0017) and the proof directory, never taken from the record. Those of a
    proof shown for comparison go to its release on another board, and its diff to the release
    before that one. Record 0 of a board has no diff."""
    L = content["labels"]
    repo = content["site"]["repo_url"]
    links = [(L["link_source"], "%s/tree/%s/%s" % (repo, r.tag, r.source["dir"]))]
    if r.n > 0:
        links.append((L["link_diff"], "%s/compare/%s-%04d...%s" % (repo, r.board, r.n - 1, r.tag)))
    if r.export["url"] is not None:
        links.append((L["link_export"], r.export["url"]))
    if r.pr is not None:
        links.append(("%s #%d" % (L["link_pr"], r.pr), "%s/pull/%d" % (repo, r.pr)))
    items = []
    for text, url in links:
        assert url.startswith(repo + "/"), url
        items.append(el("li", None, el("a", {
            "href": url, "aria-label": "%s, %s %d" % (text, L["entry_word"].lower(), r.entry),
        }, text)))
    return el("ul", {"class": "links"}, *items)


def pending_mark(p: Pending, content: dict) -> Markup:
    """The mark that keeps a submission without a record apart from the records: "being verified"."""
    return el("span", {"class": "mark"}, content["labels"]["pending_" + p.state])


def pending_who(p: Pending, content: dict) -> Markup:
    L = content["labels"]
    if p.submitter is None:
        return el("span", {"class": "muted"}, L["missing"])
    models = L["models_separator"].join(p.models or ())
    return untrusted_name((" %s " % MIDDOT).join([p.submitter] + ([models] if models else [])))


def render_pending_links(board: Board, p: Pending, content: dict) -> Markup:
    """The links of a submission without a record, all to its commit: it has no release and no tag."""
    L = content["labels"]
    repo = content["site"]["repo_url"]
    links = [(L["link_source"], "%s/tree/%s/%s" % (repo, p.commit, p.dir)),
             (L["link_diff"], "%s/compare/%s...%s" % (repo, board.last.tag, p.commit))]
    if p.pr is not None:
        links.append(("%s #%d" % (L["link_pr"], p.pr), "%s/pull/%d" % (repo, p.pr)))
    name = L["pending_" + p.state] if p.entry is None else "%s %d" % (L["entry_word"].lower(), p.entry)
    return el("ul", {"class": "links"}, *[
        el("li", None, el("a", {"href": url, "aria-label": "%s, %s" % (text, name)}, text))
        for text, url in links])


def render_checks(r: Record, content: dict) -> Markup:
    L = content["labels"]
    kernels = ", ".join("%s (%s)" % (k["name"], fmt_duration(k["seconds"]))
                        for k in r.verification["kernels"])
    return el("span", {"class": "checks"}, "%s %s. %s %s." % (
        L["checked_by"], kernels, L["build_time"],
        fmt_duration(r.verification["build_seconds"])))


def render_also(board: Board, r: Record, a: dict, content: dict) -> Markup:
    """One informational measure of a record. The checking cost is short, with the exact number
    in its title, and says so if it is still to be measured."""
    L = content["labels"]
    v = r.measure(a["measure"])
    if v is None and a["measure"] == CHECKING:
        return el("span", {"class": "unmeasured"}, L["not_measured"])
    if v is None:
        return el("span", {"class": "muted"}, L["missing"])
    exact = fmt_int(v, board.conf["format"]["group"])
    if a["measure"] != CHECKING:
        return esc(exact)
    short_form = "%s %s" % (in_billions(v, billion_places(v, 3)), L["billion"])
    return el("span", {"title": "%s %s" % (exact, a["tip"])}, short_form)


def render_table(board: Board, content: dict) -> Markup:
    """The table of one leaderboard, newest record first.

    Each row starts with its rank (1 for the current record) and its entry; then
    the ranked number, then the informational measures of the same proof ("also"
    in content.toml, those that some record has). A merged submission that has no record
    yet comes before all of them, with a mark instead of a rank. The last row is the baseline.
    The proofs shown for comparison have no rank, and an asterisk at the ranked number. On a
    board that is not ranked by LINES the lines after formatting are a column, once some record
    has them."""
    L = content["labels"]
    C = board.conf
    recs = board.rows
    baseline = board.baseline
    also = board.also()
    columns = [
        ("rank", L["col_rank"], True), ("entry", L["col_entry"], True),
        ("date", L["col_date"], False),
        ("score", C["col_score"], True), ("change", L["col_change"], True),
        ("pct", L["col_pct"], True),
    ] + [("also", a["col"], True) for a in also] + [
        ("who", L["col_submitter"], False), ("models", L["col_models"], False),
    ] + [("formatted", L["col_formatted"], True)] * board.has_formatted + [
        ("modules", L["col_modules"], True), ("links", L["col_links"], False),
    ]

    def cell(key: str, header: str, numeric: bool, *children, tag: str = "td") -> Markup:
        attrs = {"class": "c-" + key + (" num" if numeric else ""), "data-label": header}
        if tag == "th":
            attrs.update({"scope": "row", "role": "rowheader"})
        else:
            attrs["role"] = "cell"
        return el(tag, attrs, *children)

    head = el("thead", {"role": "rowgroup"}, el("tr", {"role": "row"}, *[
        el("th", {"scope": "col", "role": "columnheader",
                  "class": "c-" + key + (" num" if is_num else "")}, text)
        for key, text, is_num in columns]))

    bodies = []
    none = el("span", {"class": "muted"}, L["missing"])
    for p in reversed(board.pending):
        iso = p.date.isoformat()
        content_of = dict.fromkeys(("formatted", "modules", "also", "change", "pct", "models"), none)
        content_of.update({
            "rank": none,
            "entry": none if p.entry is None else el("span", {"class": "entryno"}, p.entry),
            "date": el("time", {"datetime": iso}, iso),
            "score": cat(none if p.score is None else render_score(board, p.score), " ",
                         pending_mark(p, content)),
            "who": none if p.submitter is None else untrusted_name(p.submitter),
            "links": render_pending_links(board, p, content),
        })
        if p.score is not None:
            now = board.value(board.last)
            step = board.fmt_change(p.score - now, p.score)
            content_of["change"] = cat(el("span", {"class": "d-abs"}, step), " ",
                                       el("span", {"class": "d-rel"}, board.change_pct(p.score - now, now)))
            content_of["pct"] = board.pct(p.score, baseline) + "%"
        if p.models is not None:
            content_of["models"] = untrusted_name(L["models_separator"].join(p.models) or L["no_models"])
        notes = [L["pending_%s_note" % p.state]] + ([L["pending_no_score"]] if p.score is None else [])
        note_parts = [] if p.summary is None else [el("span", {"class": "summary u"}, p.summary), " "]
        note_parts.append(el("span", {"class": "checks"}, " ".join(notes)))
        bodies.append(el(
            "tbody", {"class": "rec pending", "id": row_id(board, p), "role": "rowgroup"},
            el("tr", {"class": "main", "role": "row"}, *[
                cell(key, header, is_num, content_of[key], tag="th" if key == "entry" else "td")
                for key, header, is_num in columns]),
            el("tr", {"class": "note", "role": "row"},
               el("td", {"colspan": len(columns), "role": "cell"},
                  el("div", {"class": "note-inner"}, *note_parts)))))
    for i in range(len(recs) - 1, -1, -1):
        r = recs[i]
        is_compared = i < len(board.compared)
        iso = r.date.isoformat()
        if i:
            absolute, relative = change_text(board, i)
            change = cat(el("span", {"class": "d-abs"}, absolute), " ",
                         el("span", {"class": "d-rel"}, relative))
        else:
            change = el("span", {"class": "muted"}, L["baseline_word"])
        content_of = {
            "rank": none if is_compared else el("span", {"class": "rankno"}, len(recs) - i),
            "entry": el("span", {"class": "entryno"}, r.entry),
            "date": el("time", {"datetime": iso}, iso),
            "score": starred(render_score(board, board.value(r)), r.lines["own"], content)
            if is_compared else render_score(board, board.value(r)),
            "change": change,
            "pct": board.pct(board.value(r), baseline) + "%",
            "who": untrusted_name(r.submitter),
            "models": untrusted_name(models_text(r, content)),
            "formatted": render_formatted(board, r, content),
            "modules": fmt_int(r.source["modules"], C["format"]["group"]),
            "links": render_links(board, r, content),
        }
        cells = []
        a = 0
        for key, header, is_num in columns:
            if key == "also":
                body = render_also(board, r, also[a], content)
                a += 1
            else:
                body = content_of[key]
            cells.append(cell(key, header, is_num, body, tag="th" if key == "entry" else "td"))
        main = el("tr", {"class": "main", "role": "row"}, *cells)
        note_parts = []
        if r.label is not None:
            note_parts += [el("span", {"class": "reclabel u"}, r.label), " "]
        note_parts.append(el("span", {"class": "summary u"}, r.summary))
        # the checks of a proof shown for comparison were made on the base of another board
        if content["leaderboard"]["show_verification"] and not is_compared:
            note_parts += [" ", render_checks(r, content)]
        note = el("tr", {"class": "note", "role": "row"},
                  el("td", {"colspan": len(columns), "role": "cell"},
                     el("div", {"class": "note-inner"}, *note_parts)))
        bodies.append(el("tbody", {"class": "rec", "id": row_id(board, r),
                                   "role": "rowgroup"}, main, note))

    heading = "%s-h" % board.id
    table = el("table", {"class": "board", "role": "table", "aria-labelledby": heading},
               head, *bodies)
    return el("div", {"class": "table-wrap", "role": "region", "tabindex": 0,
                      "aria-labelledby": heading}, table)


def render_tiles(boards: list[Board], content: dict, rules: dict, bounded=()) -> Markup:
    """One tile per leaderboard, all of equal weight: the current record at a glance with the
    largest score that would be the next one, and under it, apart from the record, a merged
    submission that is not a record yet. rules has the minimum improvement of each board, and
    bounded the ids of the boards on which a record may not have more tokens than the last one."""
    L = content["labels"]
    tiles = []
    for b in boards:
        C = b.conf
        last = b.last
        value = b.value(last)
        beat = improvement.largest_record(rules[b.id], value, rules[b.id]["from"])
        to_beat = {"score": el("strong", None, b.exact(beat)), "unit": C["unit_short"]}
        if b.billions:
            to_beat["short"] = "%s %s" % (in_billions(beat, billion_places(beat), down=True),
                                          b.billions["short"])
        reduction = b.pct(b.baseline - value, b.baseline)
        iso = last.date.isoformat()
        # A bar for the reduction, the track being the whole baseline.
        meter = el("svg", {"class": "meter", "width": "100%", "height": 6,
                           "aria-hidden": "true", "focusable": "false"},
                   el("rect", {"class": "meter-track", "width": "100%", "height": 6, "rx": 3}),
                   el("rect", {"class": "meter-fill", "width": reduction + "%", "height": 6,
                               "rx": 3}))
        facts = [
            (L["fact_reduction"], fill(esc(L["tile_reduction"]), {
                "pct": el("strong", None, reduction + "%"),
                "baseline": b.number(b.baseline), "unit": b.unit()},
                "labels.tile_reduction")),
            (L["fact_record"], fill(esc(L["tile_record"]), {
                "name": entry_name(last, content),
                "date": el("time", {"datetime": iso},
                           fmt_date_long(last.date, L["months_long"]))},
                "labels.tile_record")),
            (L["fact_by"], untrusted_name(who_text(last, content))),
            (L["fact_next"], cat(
                fill(esc(L["tile_next_billions" if b.billions else "tile_next"]),
                     to_beat, "labels.tile_next"),
                fill(esc(L["tile_next_tokens"]), {"tokens": fmt_int(
                    last.source["tokens"], C["format"]["group"])}, "labels.tile_next_tokens")
                if b.id in bounded and "tokens" in last.source else "")),
        ]
        waiting = [el("p", {"class": "tile-pending"},
                      pending_mark(p, content), " ",
                      cat(el("strong", None, b.fmt(p.score)), " ") if p.score is not None else "",
                      el("span", {"class": "tile-pending-by"},
                         el("a", {"href": "#" + row_id(b, p)},
                            L["entry_pending"] if p.entry is None else
                            fill(esc(L["entry_name"]), {"n": p.entry}, "labels.entry_name")),
                         " %s " % MIDDOT, pending_who(p, content)))
                   for p in reversed(b.pending)]
        tiles.append(el(
            "li", {"class": "tile " + b.slot},
            el("h3", {"class": "tile-name"},
               el("a", {"href": "#" + b.id}, key_mark(), C["name"])),
            el("p", {"class": "tile-desc"}, C["description"]),
            el("p", {"class": "tile-value"}, el("span", {"class": "tile-number"}, b.number(value)),
               " ", el("span", {"class": "tile-unit"}, b.unit("unit"))),
            meter,
            el("dl", {"class": "tile-facts"}, *[
                el("div", None, el("dt", None, dt_), el("dd", None, dd_)) for dt_, dd_ in facts]),
            el("div", {"class": "tile-waiting"}, *waiting) if waiting else ""))
    kinds = " tiles-%d%s" % (len(tiles), " tiles-waiting" if any(b.pending for b in boards) else "")
    return el("ul", {"class": "tiles" + kinds, "role": "list"}, *tiles)


def recent_events(boards: list[Board], count: int) -> list:
    """The latest entries across all boards: one per entry, with each record it set.

    Returns [(date, [(board, index of its row), ...])], newest first (by date, then by entry);
    the records of an entry are in the order of the boards."""
    groups: dict = {}
    for b in boards:
        for i, r in enumerate(b.rows):
            if i >= len(b.compared):
                groups.setdefault(r.entry, []).append((b, i))

    def key(item):
        entry, members = item
        return (max(b.rows[i].date for b, i in members), entry)

    ordered = sorted(groups.items(), key=key, reverse=True)[:count]
    return [(max(b.rows[i].date for b, i in members), members) for _, members in ordered]


def render_recent(boards: list[Board], content: dict) -> Markup:
    L = content["labels"]
    items = []
    for date, members in recent_events(boards, content["leaderboard"]["recent"]):
        lead = members[0][0].rows[members[0][1]]
        rows = []
        for b, i in members:
            r = b.rows[i]
            step = change_text(b, i)[1] if i else L["baseline_word"]
            rows.append(el("li", {"class": b.slot},
                           el("a", {"href": "#" + row_id(b, r)}, key_mark(), b.conf["name"]),
                           " ", el("span", {"class": "ev-step"}, step)))
        items.append(el("li", {"class": "event"},
                        el("p", {"class": "ev-meta"},
                           el("span", {"class": "ev-entry"}, entry_name(lead, content)),
                           " %s " % MIDDOT,
                           el("time", {"datetime": date.isoformat()},
                              day_label(date, L["months_short"], True)),
                           " %s " % MIDDOT, untrusted_name(who_text(lead, content))),
                        el("ul", {"class": "ev-boards", "role": "list"}, *rows),
                        el("p", {"class": "ev-summary u"}, lead.summary)))
    return el("ol", {"class": "recent", "role": "list"}, *items)


def latest_board(boards: list[Board]) -> Board:
    """The board whose record changed most recently: by date, then by pull request
    number; a tie goes to the board listed first in boards.order."""
    return max(boards, key=lambda b: (b.last.date, b.last.pr or 0))


def checking_note(board: Board, content: dict, values: dict) -> Markup:
    """What the checking cost is, under the table of a board that shows it for information."""
    if not any(a["measure"] == CHECKING for a in board.also()):
        return Markup("")
    return fill(content["html"]["checking"], values, "html.checking")


def asterisk_note(board: Board, content: dict, values: dict) -> Markup:
    """What the asterisks in the table of a board mean, in one paragraph under it: at the lines
    after formatting, which are for information, or at the proofs shown for comparison."""
    if board.compared:
        return fill(board.conf["baseline"]["about"], values, "boards.%s.baseline.about" % board.id)
    if board.has_formatted:
        return fill(content["html"]["formatted"], values, "html.formatted")
    return Markup("")


def render_boards(boards: list[Board], content: dict, chart_mode: str, values: dict) -> Markup:
    """The toggle and one panel per leaderboard.

    Without JavaScript the toggle stays hidden and every panel is shown, one after
    the other. site.js shows the toggle and only the selected panel."""
    L = content["labels"]
    selected = latest_board(boards)
    panels = []
    for b in boards:
        C = b.conf
        key = "chart_caption_date" if chart_mode == "date" else "chart_caption"
        what = "baseline_compared" if b.compared else "baseline_first"
        caption = fill(esc(L[key]), {"baseline": fill(
            esc(L[what]), {"entry": b.rows[0].entry}, "labels." + what)}, "labels." + key)
        if b.compared:
            caption = cat(caption, " ", L["chart_caption_compared"])
        panels.append(el(
            "section", {"class": "panel " + b.slot, "id": b.id,
                        "aria-labelledby": "%s-h" % b.id},
            el("h3", {"id": "%s-h" % b.id, "class": "panel-title"}, key_mark(), C["name"]),
            el("p", {"class": "panel-desc"}, C["description"]),
            fill(C["html"]["intro"], values, "boards.%s.html.intro" % b.id),
            el("figure", {"class": "figure"}, render_board_chart(b, chart_mode, content),
               el("figcaption", None, caption)),
            render_table(b, content),
            asterisk_note(b, content, values),
            fill(C["html"]["notes"], values, "boards.%s.html.notes" % b.id),
            checking_note(b, content, values)))
    if len(boards) < 2:
        return el("div", {"class": "boards"}, *panels)
    tabs = []
    for b in boards:
        on = b is selected
        tabs.append(el("button", {
            "type": "button", "role": "tab", "id": "tab-" + b.id, "class": "tab " + b.slot,
            "aria-controls": b.id, "aria-selected": "true" if on else "false",
            "tabindex": 0 if on else -1}, key_mark(), el("span", None, b.conf["name"])))
    toggle = el("div", {"class": "tablist", "role": "tablist", "aria-label": L["toggle_label"],
                        "hidden": True}, *tabs)
    return el("div", {"class": "boards", "data-tabs": True}, toggle, *panels)


# ---------------------------------------------------------------------------
# Content file and page
# ---------------------------------------------------------------------------

CONTENT_SHAPE = {
    "site": ("title", "subtitle", "description", "lang", "repo_url", "default_branch",
             "proof_dirs"),
    "base": ("lean_version", "lean_url", "mathlib_rev", "mathlib_url"),
    "page": ("sections",),
    "chart": ("x",),
    "leaderboard": ("show_verification", "recent"),
    "boards": ("order",),
    "labels": (
        "skip_link", "entry_word", "baseline_word", "of_baseline", "versus_entry",
        "models_separator", "no_models", "entry_name", "entry_name_labelled", "missing",
        "col_rank", "col_entry", "col_date", "col_submitter", "col_models", "col_change", "col_pct",
        "col_formatted", "col_modules", "col_links",
        "link_source", "link_diff", "link_export", "link_pr", "checked_by", "build_time",
        "baseline_first", "baseline_compared", "compared_tip",
        "chart_desc", "chart_desc_compared", "chart_help", "chart_baseline", "chart_row_entry", "chart_row_date",
        "chart_caption", "chart_caption_date", "chart_caption_compared", "axis_thousand", "axis_million",
        "overview_title", "overview_desc", "overview_desc_board", "overview_y_title",
        "overview_help", "toggle_label", "fact_reduction", "fact_record", "fact_by",
        "fact_next", "tile_reduction", "tile_record", "tile_next", "tile_next_billions",
        "tile_next_tokens",
        "minimum_from", "minimum_always", "board_directory", "checking_ranks",
        "entry_pending", "pending_verifying", "pending_failed", "pending_merged",
        "pending_verifying_note", "pending_failed_note", "pending_merged_note",
        "pending_no_score", "not_measured", "not_counted", "own_title", "own_words", "billion",
        "months_short", "months_long"),
    "html": ("checking", "formatted"),
}
BOARD_TEXT_KEYS = ("name", "description", "unit", "unit_short", "chart_title",
                   "chart_y_title", "col_score")
BOARD_KEYS = BOARD_TEXT_KEYS + ("ranked", "slot", "format", "also", "html")
BOARD_FORMAT_KEYS = ("group", "percent_places")
BILLIONS_KEYS = ("short", "long")       # of format.billions, which a board may leave out
BOARD_ALSO_KEYS = ("measure", "col", "tip")
BOARD_HTML_KEYS = ("intro", "notes", "method", "submit")
BOARD_BASELINE_KEYS = ("proofs", "about")       # of a board with a baseline that is not a record
MAX_COMPARED = 20
CHART_MODES = ("record", "date")
MONTH_KEYS = ("months_short", "months_long")


def _exact_keys(value, keys, where: str) -> dict:
    if not isinstance(value, dict):
        raise BuildError("%s must be a table" % where)
    missing = [k for k in keys if k not in value]
    extra = sorted(k for k in value if k not in keys)
    if missing:
        raise BuildError("%s: missing %s" % (where, ", ".join(missing)))
    if extra:
        raise BuildError("%s: unknown key(s) %s" % (where, ", ".join(short(k) for k in extra)))
    return value


def check_boards(boards: dict, name: str) -> None:
    """The [boards] table: which leaderboards exist, in which order, and their wording."""
    order = boards["order"]
    if (not isinstance(order, list) or not 1 <= len(order) <= MAX_BOARDS
            or not all(isinstance(b, str) and RE_BOARD_ID.fullmatch(b) for b in order)
            or len(set(order)) != len(order)):
        raise BuildError("%s: boards.order must list 1 to %d distinct ids of lowercase letters "
                         "and digits" % (name, MAX_BOARDS))
    stray = sorted(k for k in boards if k != "order" and k not in order)
    if stray:
        raise BuildError("%s: [boards.%s] is not listed in boards.order" % (name, stray[0]))
    slots = set()
    for b in order:
        where = "%s: boards.%s" % (name, b)
        t = boards.get(b)
        own = ("baseline",) if isinstance(t, dict) and "baseline" in t else ()
        t = _exact_keys(t, BOARD_KEYS + own, where)
        for key in BOARD_TEXT_KEYS:
            if not isinstance(t[key], str) or not t[key]:
                raise BuildError("%s.%s must be a non-empty string" % (where, key))
        rankable = [m for m in MEASURES if m != CHECKING]
        if t["ranked"] not in rankable:
            raise BuildError("%s.ranked must be one of %s" % (where, ", ".join(rankable)))
        if type(t["slot"]) is not int or not 1 <= t["slot"] <= MAX_BOARDS or t["slot"] in slots:
            raise BuildError("%s.slot must be a colour slot from 1 to %d that no other board "
                             "uses" % (where, MAX_BOARDS))
        slots.add(t["slot"])
        f = t["format"]
        extra = ("billions",) if isinstance(f, dict) and "billions" in f else ()
        _exact_keys(f, BOARD_FORMAT_KEYS + extra, where + ".format")
        if extra:
            words = _exact_keys(f["billions"], BILLIONS_KEYS, where + ".format.billions")
            if not all(isinstance(w, str) and w for w in words.values()):
                raise BuildError("%s.format.billions must give two non-empty strings" % where)
        if not isinstance(f["group"], str) or len(f["group"]) > 2 or any(
                ch.isdigit() or ch in "-." + MINUS for ch in f["group"]):
            raise BuildError("%s.format.group must be a digit-group separator of at most two "
                             "characters (or empty)" % where)
        if type(f["percent_places"]) is not int or not 0 <= f["percent_places"] <= 4:
            raise BuildError("%s.format.percent_places must be an integer from 0 to 4" % where)
        if not isinstance(t["also"], list):
            raise BuildError("%s.also must be a list" % where)
        seen = {t["ranked"]} | ({CHECKING} if t["ranked"] == COST else set())    # one number
        for i, a in enumerate(t["also"]):
            a = _exact_keys(a, BOARD_ALSO_KEYS, "%s.also[%d]" % (where, i))
            if a["measure"] not in MEASURES or a["measure"] in seen:
                raise BuildError("%s.also[%d].measure must be one of %s, other than the ranked "
                                 "one and not repeated" % (where, i, ", ".join(MEASURES)))
            seen.add(a["measure"])
            for key in ("col", "tip"):
                if not isinstance(a[key], str) or not a[key]:
                    raise BuildError("%s.also[%d].%s must be a non-empty string" % (where, i, key))
        h = _exact_keys(t["html"], BOARD_HTML_KEYS, where + ".html")
        for key in BOARD_HTML_KEYS:
            if not isinstance(h[key], str):
                raise BuildError("%s.html.%s must be a string (an HTML fragment, may be empty)"
                                 % (where, key))
        if own:
            ref = _exact_keys(t["baseline"], BOARD_BASELINE_KEYS, where + ".baseline")
            if t["ranked"] != LINES:
                raise BuildError("%s.baseline: only for a board that is ranked by %s" % (where, LINES))
            proofs = ref["proofs"]
            if not isinstance(proofs, list) or not 1 <= len(proofs) <= MAX_COMPARED:
                raise BuildError("%s.baseline.proofs must list 1 to %d proofs" % (where, MAX_COMPARED))
            for i, p in enumerate(proofs):
                at = "%s.baseline.proofs[%d]" % (where, i)
                tag = _exact_keys(p, ("release",) + FORMATTED_COUNT_KEYS, at)["release"]
                if (not isinstance(tag, str) or not RE_TAG.fullmatch(tag) or tag in [q["release"] for q in proofs[:i]]
                        or tag.split("-")[0] not in order or tag.split("-")[0] == b):
                    raise BuildError("%s.release must be the release tag of a record of another board, and not "
                                     "repeated" % at)
                for key in FORMATTED_COUNT_KEYS:
                    if type(p[key]) is not int or not 1 <= p[key] <= MAX_INT:
                        raise BuildError("%s.%s must be a positive integer" % (at, key))
                if i and p["lines"] >= proofs[i - 1]["lines"]:
                    raise BuildError("%s.lines must be smaller than that of the proof before it" % at)
            if not isinstance(ref["about"], str) or not ref["about"]:
                raise BuildError("%s.baseline.about must be a non-empty string" % where)


def check_corrections(fix, name: str) -> None:
    """[corrections] of the content file, which may be absent: see corrected()."""
    def plain(text, limit):
        return isinstance(text, str) and text != "" and clean_text(text, limit) == text

    if not isinstance(fix, dict) or not set(fix) <= {"submitters", "summaries", "models"} or not all(
            isinstance(table, dict) for table in fix.values()):
        raise BuildError("%s: [corrections] may hold the tables submitters, summaries and models" % name)
    limit = TEXT_LIMITS["submitter"]
    for old, new in fix.get("submitters", {}).items():
        if not plain(old, limit) or not plain(new, limit):
            raise BuildError("%s: corrections.submitters: %s must be a plain name and give a plain name"
                             % (name, short(old)))
    for tag, pair in fix.get("summaries", {}).items():
        if not RE_TAG.fullmatch(tag) or not isinstance(pair, list) or len(pair) != 2 or not all(
                plain(text, TEXT_LIMITS["summary"]) for text in pair):
            raise BuildError("%s: corrections.summaries: %s must be a release tag BOARD-NNNN and give the "
                             "published and the corrected phrase" % (name, short(tag)))
    for tag, models in fix.get("models", {}).items():
        if not RE_TAG.fullmatch(tag) or not isinstance(models, list) or not 1 <= len(models) <= MAX_MODELS \
                or not all(plain(model, TEXT_LIMITS["model"]) for model in models):
            raise BuildError("%s: corrections.models: %s must be a release tag BOARD-NNNN and give the list "
                             "of the models" % (name, short(tag)))


def load_content(path: Path) -> dict:
    name = path.name
    try:
        with open(path, "rb") as handle:
            content = tomllib.load(handle)
    except (OSError, tomllib.TOMLDecodeError) as err:
        raise BuildError("%s: %s" % (path, err)) from None
    for table, keys in CONTENT_SHAPE.items():
        if not isinstance(content.get(table), dict):
            raise BuildError("%s: missing table [%s]" % (name, table))
        for key in keys:
            if key not in content[table]:
                raise BuildError("%s: missing %s.%s" % (name, table, key))
    site, labels = content["site"], content["labels"]
    for key, value in list(site.items()) + list(content["base"].items()):
        if key != "proof_dirs" and (not isinstance(value, str) or not value):
            raise BuildError("%s: %s must be a non-empty string" % (name, key))
    if not RE_REPO_URL.fullmatch(site["repo_url"]):
        raise BuildError("%s: site.repo_url must be https://github.com/OWNER/REPO" % name)
    dirs = site["proof_dirs"]
    if not isinstance(dirs, list) or not dirs or not all(
            isinstance(d, str) and RE_PLAIN_NAME.fullmatch(d) for d in dirs):
        raise BuildError("%s: site.proof_dirs must be a list of plain directory names" % name)
    if not RE_PLAIN_NAME.fullmatch(site["default_branch"]):
        raise BuildError("%s: site.default_branch must be a plain name" % name)
    for key in ("lean_url", "mathlib_url"):
        fixed_link(content["base"][key], "%s: base.%s" % (name, key))
    if content["chart"]["x"] not in CHART_MODES:
        raise BuildError("%s: chart.x must be one of %s" % (name, ", ".join(CHART_MODES)))
    board_conf = content["leaderboard"]
    if type(board_conf["show_verification"]) is not bool:
        raise BuildError("%s: leaderboard.show_verification must be true or false" % name)
    if type(board_conf["recent"]) is not int or not 1 <= board_conf["recent"] <= MAX_RECENT:
        raise BuildError("%s: leaderboard.recent must be an integer from 1 to %d"
                         % (name, MAX_RECENT))
    check_boards(content["boards"], name)
    check_corrections(content.get("corrections", {}), name)
    for key, value in labels.items():
        if key in MONTH_KEYS:
            if not isinstance(value, list) or len(value) != 12 or not all(
                    isinstance(m, str) and m for m in value):
                raise BuildError("%s: labels.%s must list twelve names" % (name, key))
        elif not isinstance(value, str) or not value:
            raise BuildError("%s: labels.%s must be a non-empty string" % (name, key))
    for key in CONTENT_SHAPE["html"]:
        if not isinstance(content["html"][key], str):
            raise BuildError("%s: html.%s must be a string (an HTML fragment)" % (name, key))
    sections = content["page"]["sections"]
    if not isinstance(sections, list) or not sections:
        raise BuildError("%s: page.sections must be a non-empty list" % name)
    for section in sections:
        if not isinstance(section, str) or not isinstance(content["html"].get(section), str):
            raise BuildError("%s: page.sections names %s but [html] has no such fragment"
                             % (name, short(section)))
    return content


def sha256_source(text: str) -> str:
    return "sha256-" + base64.b64encode(hashlib.sha256(text.encode("utf-8")).digest()).decode()


FAVICON = ("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'%3E"
           "%3Cpath d='M2 3h4v5h4v5h4' fill='none' stroke='%23257de0' stroke-width='2'/%3E"
           "%3C/svg%3E")


def chart_data(boards: list[Board], content: dict) -> dict:
    """What the chart tooltips show, one entry per position a reader can step to.

    Each entry is a list of rows {"s": colour slot, "b": bold text, "t": text},
    every key optional. site.js writes them with textContent only."""
    L = content["labels"]
    sep = " %s " % MIDDOT
    charts = {}
    for b in boards:
        C = b.conf
        rows = []
        for i, r in enumerate(b.rows):
            if i:
                absolute, relative = change_text(b, i, exact=True)
                change = "%s (%s) %s %d" % (absolute, relative, L["versus_entry"], b.rows[i - 1].entry)
                share = "%s%% %s" % (b.pct(b.value(r), b.baseline), L["of_baseline"])
            else:
                change = L["baseline_word"][:1].upper() + L["baseline_word"][1:]
                share = ""
            title = ["%s %d" % (L["entry_word"], r.entry)]
            if r.label is not None:
                title.append(r.label)
            title.append(r.date.isoformat())
            entry = [{"b": "%s %s" % (b.exact(b.value(r)), C["unit_short"])},
                     {"t": sep.join(title)}, {"t": change}]
            if share:
                entry.append({"t": share})
            if i < len(b.compared):
                entry.append({"t": L["compared_tip"]})
            for a in b.also():
                v = r.measure(a["measure"])
                if v is not None:
                    entry.append({"t": "%s %s" % (fmt_int(v, C["format"]["group"]), a["tip"])})
            entry.append({"t": who_text(r, content)})
            rows.append(entry)
        charts["board-" + b.id] = rows

    # The overview: at each position, every board's record standing at that time.
    lay = overview_layout(boards, OVERVIEW_WIDE)
    entries = []
    for snap in lay["snaps"]:
        rows = []
        when = None
        for b, (offsets, _, _) in zip(boards, lay["lines"]):
            standing = [i for i, o in enumerate(offsets) if o <= snap]
            if not standing:
                continue
            i = standing[-1]
            r = b.rows[i]
            if offsets[i] == snap:
                when = r.date
            rows.append({"s": b.conf["slot"], "b": "%s%%" % b.pct(b.value(r), b.baseline),
                         "t": "%s, %s %d" % (b.conf["name"], L["entry_word"].lower(), r.entry)})
        entries.append([{"t": fmt_date_long(when, L["months_long"])}] + rows)
    charts["overview"] = entries
    return {"charts": charts}


def board_values(board: Board, content: dict) -> dict:
    """The placeholders of one leaderboard, to be prefixed with its id."""
    L = content["labels"]
    first, last = board.rows[0], board.last
    return {
        "name": board.conf["name"],
        "unit": board.unit("unit"),
        "score": board.number(board.value(last)),
        "baseline_score": board.number(board.baseline),
        "reduction_pct": board.pct(board.baseline - board.value(last), board.baseline),
        "record_no": last.n,
        "entry": last.entry,
        "entry_name": entry_name(last, content),
        "record_count": len(board.records),
        "submitter": untrusted(last.submitter),
        "models": untrusted(models_text(last, content)),
        "who": untrusted(who_text(last, content)),
        "date_iso": last.date.isoformat(),
        "date_long": fmt_date_long(last.date, L["months_long"]),
        "baseline_submitter": untrusted(first.submitter),
        "baseline_date_iso": first.date.isoformat(),
        "baseline_date_long": fmt_date_long(first.date, L["months_long"]),
    }


def load_judge() -> dict:
    """judge/config.json. The page takes from it the directory of each leaderboard and the minimum
    improvement of a record (improvement.rule_for; RULES.md, section 7)."""
    return json.loads((JUDGE_DIR / "config.json").read_text(encoding="utf-8"))


def listed(names: list[str]) -> str:
    """Names in a sentence: "A", "A and B", "A, B and C"."""
    return " and ".join([", ".join(names[:-1])] * (len(names) > 1) + names[-1:])


def minimum_values(boards: list[Board], rules: dict, content: dict) -> dict:
    """The placeholders about the minimum improvement. The text of the page gives one percentage
    and one time from which on it holds, those of the first board. {{minimum_boards}} names the
    boards where it has held from the start instead."""
    L = content["labels"]
    common = rules[boards[0].id]
    since = improvement.read_time(common["from"])
    always = [b for b in boards if improvement.read_time(rules[b.id]["from"]) < since]
    for b in boards:
        if improvement.minimum(rules[b.id]) != improvement.minimum(common) or (
                b not in always and rules[b.id]["from"] != common["from"]):
            raise BuildError("judge/config.json: the page has no words for the minimum improvement "
                             "of %s, which is not that of %s" % (b.id, boards[0].id))
    return {
        "minimum_pct": improvement.minimum(common),
        "minimum_from": fill(esc(L["minimum_from"]), {
            "date": fmt_date_long(since.date(), L["months_long"]), "time": since.strftime("%H:%M")},
            "labels.minimum_from"),
        "minimum_boards": cat(" ", fill(esc(L["minimum_always"]), {"names": listed([b.conf["name"] for b in always])},
                                        "labels.minimum_always")) if always else "",
    }


def fragments(boards: list[Board], key: str, values: dict) -> Markup:
    """One of the html fragments of every board shown, those that are not empty."""
    return Markup("\n".join(
        fill(b.conf["html"][key], values, "boards.%s.html.%s" % (b.id, key)).strip("\n")
        for b in boards if b.conf["html"][key].strip()))


def build_page(boards: list[Board], content: dict, chart_mode: str, notice: str | None,
               css: str, js: str, measured: Instructions | None = None) -> str:
    site, base, L = content["site"], content["base"], content["labels"]
    repo = site["repo_url"]
    for name, text in (("style.css", css), ("site.js", js)):
        lowered = text.lower()
        if "</style" in lowered or "</script" in lowered or "<!--" in lowered:
            raise BuildError("%s: must not contain </style, </script or <!--" % name)

    values = {
        "repo_url": repo,
        "rules_url": "%s/blob/%s/RULES.md" % (repo, site["default_branch"]),
        "readme_url": "%s/blob/%s/README.md" % (repo, site["default_branch"]),
        "records_json": "records.json",
        "lean_version": base["lean_version"], "lean_url": base["lean_url"],
        "mathlib_rev": base["mathlib_rev"], "mathlib_url": base["mathlib_url"],
    }
    judge = load_judge()
    missing = [b.id for b in boards if b.id not in judge["boards"]]
    if missing:
        raise BuildError("judge/config.json has no leaderboard %s" % missing[0])
    rules = {b.id: improvement.rule_for(judge, b.id) for b in boards}
    values.update(minimum_values(boards, rules, content))
    values["board_directories"] = cat(*[
        el("li", None, fill(esc(L["board_directory"]), {
            "dir": el("code", None, judge["boards"][b.id]["proof_dir"] + "/"),
            "name": b.conf["name"]}, "labels.board_directory")) for b in boards])
    counted = counted_with([r for b in boards for r in b.records], measured)
    if counted:
        values["checking_lean"], values["checking_counter"] = counted
    values["checking_ranks"] = cat(*[cat(" ", fill(esc(L["checking_ranks"]), {
        "name": el("a", {"href": "#" + b.id}, b.conf["name"])}, "labels.checking_ranks"))
        for b in boards if b.conf["ranked"] == COST])
    for board in boards:
        for key, value in board_values(board, content).items():
            values["%s_%s" % (board.id, key)] = value
    # The board fragments may use every placeholder above; the generated parts follow.
    values["board_methods"] = fragments(boards, "method", values)
    values["board_submits"] = fragments(boards, "submit", values)
    values["tiles"] = render_tiles(boards, content, rules, [
        b.id for b in boards if judge["boards"][b.id].get("tokens_must_not_rise")])
    values["overview"] = render_overview(boards, content)
    values["recent"] = render_recent(boards, content)
    values["boards"] = render_boards(boards, content, chart_mode, dict(values))

    names = content["page"]["sections"]
    inner = [name for name in names if name not in ("masthead", "footer")]
    body = []
    if notice:
        body.append(el("div", {"class": "notice", "role": "note"},
                       el("div", {"class": "wrap"}, clean_text(notice, 300))))
    body.append(el("a", {"class": "skip", "href": "#content"}, L["skip_link"]))
    for name in names:
        if inner and name == inner[0]:
            body.append(Markup('<main id="content">'))
        body.append(Markup(fill(content["html"][name], values, "html." + name).strip("\n")))
        if inner and name == inner[-1]:
            body.append(Markup("</main>"))

    csp = "; ".join([
        "default-src 'none'", "style-src '%s'" % sha256_source(css),
        "script-src '%s'" % sha256_source(js), "img-src data:",
        "base-uri 'none'", "form-action 'none'",
    ])
    head = [
        el("meta", {"charset": "utf-8"}),
        el("meta", {"http-equiv": "Content-Security-Policy", "content": csp}),
        el("meta", {"name": "viewport", "content": "width=device-width, initial-scale=1"}),
        el("meta", {"name": "color-scheme", "content": "light dark"}),
        el("meta", {"name": "referrer", "content": "no-referrer"}),
        el("meta", {"name": "description", "content": site["description"]}),
        el("title", None, "%s: %s" % (site["title"], site["subtitle"])),
        el("link", {"rel": "icon", "href": FAVICON}),
        cat(Markup("<style>"), Markup(css), Markup("</style>")),
    ]
    tail = [
        cat(Markup('<script type="application/json" id="chart-data">'),
            safe_json(chart_data(boards, content)), Markup("</script>")),
        cat(Markup("<script>"), Markup(js), Markup("</script>")),
    ]
    page = "\n".join([
        "<!doctype html>",
        el("html", {"lang": site["lang"]}, "")[:-len("</html>")],
        "<head>", *head, "</head>",
        "<body>", *body, *tail, "</body>",
        "</html>", "",
    ])
    check_page(page)
    return page


# ---------------------------------------------------------------------------
# Output checks
# ---------------------------------------------------------------------------

class _PageChecker(HTMLParser):
    """Checks that tags are balanced and that ids are unique."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.stack: list[str] = []
        self.ids: set[str] = set()
        self.problems: list[str] = []

    def _attrs(self, attrs):
        for name, value in attrs:
            if name == "id":
                if value in self.ids:
                    self.problems.append("duplicate id %s" % short(value))
                self.ids.add(value)

    def handle_starttag(self, tag, attrs):
        self._attrs(attrs)
        if tag not in VOID_TAGS:
            self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        self._attrs(attrs)

    def handle_endtag(self, tag):
        line = self.getpos()[0]
        if tag in VOID_TAGS:
            self.problems.append("line %d: </%s> closes a void element" % (line, tag))
        elif not self.stack or self.stack[-1] != tag:
            self.problems.append("line %d: </%s> does not match <%s>"
                                 % (line, tag, self.stack[-1] if self.stack else "nothing"))
            if tag in self.stack:
                while self.stack.pop() != tag:
                    pass
        else:
            self.stack.pop()


def check_page(page: str) -> None:
    """Fail loudly if the generated page is not well formed."""
    checker = _PageChecker()
    checker.feed(page)
    checker.close()
    problems = checker.problems + ["<%s> is never closed" % t for t in checker.stack]
    if problems:
        raise BuildError("the generated page is not well formed (check the [html] fragments "
                         "in content.toml): " + "; ".join(problems[:8]))


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------

def build(records_dir: Path, out_dir: Path | None, content_path: Path,
          chart_mode: str | None = None, notice: str | None = None,
          strict: bool = False, instructions: Path | None = None,
          formatted: Path | None = None) -> Diagnostics:
    """Validate the records and render the site; write it unless out_dir is None."""
    diag = Diagnostics(strict)
    content = load_content(content_path)
    # the two files of counts are not there if they could not be read
    if instructions is None and (records_dir / INSTRUCTIONS_FILE).exists():
        instructions = records_dir / INSTRUCTIONS_FILE
    if formatted is None and (records_dir / FORMATTED_FILE).exists():
        formatted = records_dir / FORMATTED_FILE
    measured = load_counts(read_instructions, instructions, "the checking cost", diag) if instructions else None
    lines = load_counts(read_formatted, formatted, "the lines after formatting", diag) if formatted else None
    boards = load_records(records_dir, content, diag, measured, lines)
    try:
        css = (content_path.parent / "style.css").read_text(encoding="utf-8")
        js = (content_path.parent / "site.js").read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as err:
        raise BuildError(str(err)) from None
    # a notice given on the command line wins; otherwise the optional [site] notice of content.toml
    if notice is None:
        notice = content["site"].get("notice") or None
    page = build_page(boards, content, chart_mode or content["chart"]["x"], notice, css, js,
                      measured)
    payload = {"schema": SCHEMA_VERSION, "repository": content["site"]["repo_url"],
               "boards": {b.id: [r.as_json() for r in b.records] for b in boards},
               "baselines": {b.id: compared_json(b.compared[0]) for b in boards if b.compared},
               "comparisons": {b.id: [compared_json(r) for r in b.compared[1:]] for b in boards if b.compared}}
    records_json = json.dumps(payload, ensure_ascii=True, sort_keys=True, indent=1) + "\n"
    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "index.html").write_bytes(page.encode("utf-8"))
        (out_dir / "records.json").write_bytes(records_json.encode("utf-8"))
    return diag


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Build the FLTspeedrun site.")
    parser.add_argument("--records", type=Path, default=REPO_DIR / "records",
                        help="directory with one subdirectory of NNNN.json records per "
                             "leaderboard, named by its id (default: records/)")
    parser.add_argument("--out", type=Path, default=REPO_DIR / "_site",
                        help="output directory (default: _site/)")
    parser.add_argument("--content", type=Path, default=SITE_DIR / "content.toml",
                        help="content file; style.css and site.js are read from beside it")
    parser.add_argument("--instructions", type=Path, default=None,
                        help="the checking costs (default: instructions.json beside the records)")
    parser.add_argument("--formatted", type=Path, default=None,
                        help="the lines after formatting (default: formatted.json beside the records)")
    parser.add_argument("--chart-x", choices=CHART_MODES, default=None,
                        help="override chart.x from the content file")
    parser.add_argument("--notice", default=None,
                        help="plain text shown in a banner at the top of the page")
    parser.add_argument("--strict", action="store_true",
                        help="treat warnings (sanitized text, rejected links) as errors")
    parser.add_argument("--check", action="store_true",
                        help="validate and render, but write nothing")
    args = parser.parse_args(argv)
    try:
        diag = build(args.records, None if args.check else args.out, args.content,
                     args.chart_x, args.notice, args.strict, args.instructions, args.formatted)
    except BuildError as err:
        print("error: %s" % err, file=sys.stderr)
        return 1
    for warning in diag.warnings:
        print("warning: %s" % warning, file=sys.stderr)
    if not args.check:
        print("wrote %s" % (args.out / "index.html"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
