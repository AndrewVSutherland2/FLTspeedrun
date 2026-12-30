#!/usr/bin/env python3
"""Tests for .github/scripts/fltci.py and for the shape of the workflows.

    python3 .github/scripts/tests/test_fltci.py

No network and no GitHub token: the gh command is replaced by a table of canned answers.
Needs the zstd command (as the workflows do).
"""
import base64
import hashlib
import io
import json
import os
import random
import re
import signal
import socket
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import warnings
import zipfile
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
GITHUB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.dirname(HERE))
import fltci as F  # noqa: E402

REPO = "owner/repo"
SHA_A, SHA_B, SHA_C = "a" * 40, "b" * 40, "c" * 40
HEX = "0123456789abcdef" * 4
EXPRESSION = "$" + "{{"


class FakeGitHub:
    """Stands in for fltci.gh: answers 'gh api' calls from a dictionary of routes."""

    def __init__(self, routes=None, default=None):
        self.routes = dict(routes or {})
        self.default = default                 # answer for GET paths that have no route
        self.calls = []

    def __call__(self, args, stdin=None, retries=0):
        args = list(args)
        self.calls.append((args, stdin))
        if args[0] != "api":
            return b""
        method = args[args.index("--method") + 1] if "--method" in args else "GET"
        path = [x for x in args[1:] if x.startswith("repos/")][0]
        key = path if method == "GET" else method + " " + path
        if key not in self.routes and method == "GET" and self.default is not None:
            return json.dumps(self.default).encode()
        if key not in self.routes:
            raise F.Fail("gh api failed: gh: Not Found (HTTP 404) [%s]" % key)
        value = self.routes[key]
        if isinstance(value, Answers):
            value = value.next()
        if "/releases?" in key and isinstance(value, list):
            value = [self.sized(rel) for rel in value]
        if isinstance(value, Exception):
            raise value
        return value if isinstance(value, bytes) else json.dumps(value).encode()

    def sized(self, rel):
        """A release of the listing, with the size of its record.json as the asset's route gives it."""
        assets = []
        for x in rel.get("assets", []):
            body = self.routes.get("repos/%s/releases/assets/%s" % (REPO, x["id"]))
            if x.get("size") is None:
                x = dict(x, size=len(body) if isinstance(body, bytes) else len(json.dumps(body).encode()) if
                         isinstance(body, dict) else 300)
            assets.append(x)
        return dict(rel, assets=assets)

    def sent(self, prefix):
        """(path, body) of the calls that changed something under the given path prefix."""
        found = []
        for args, stdin in self.calls:
            if "--method" not in args or args[args.index("--method") + 1] == "GET":
                continue
            path = [x for x in args[1:] if x.startswith("repos/")][0]
            if path.startswith(prefix):
                found.append((path, json.loads(stdin) if stdin else None))
        return found


class Answers:
    """Successive answers of one route, for state that changes between two calls (the tip of main):
    each call takes the next, and the last is repeated."""

    def __init__(self, *values):
        self.values = list(values)

    def next(self):
        return self.values.pop(0) if len(self.values) > 1 else self.values[0]


def tip_route(sha, branch="main"):
    """The API's answer for the tip of a branch."""
    return {"repos/%s/git/ref/heads/%s" % (REPO, branch): {"ref": "refs/heads/" + branch,
                                                           "object": {"sha": sha, "type": "commit"}}}


def pull(number, sha, head_repo="fork/repo", ref="branch", base="main", state="open", title="t", login="me",
         opened="2026-12-20T09:00:00Z"):
    return {"number": number, "state": state, "title": title, "user": {"login": login, "type": "User"},
            "created_at": opened,
            "head": {"sha": sha, "ref": ref, "repo": {"full_name": head_repo}},
            "base": {"ref": base, "repo": {"full_name": REPO}}}


ASSET_IDS = {"main": 500, "axioms": 700, "tokens": 900, "cost": 1100, "lines": 1300}


def release(board, n, draft=False, prerelease=False, created=None):
    out = {"id": 1000 + ASSET_IDS[board] + n, "tag_name": "%s-%04d" % (board, n), "draft": draft,
           "prerelease": prerelease, "assets": [{"id": ASSET_IDS[board] + n, "name": "record.json", "size": None}]}
    if created:
        out["created_at"] = created
    return out


def record(board, n, ranked, commit=SHA_A, sha=HEX, date="2026-12-20", entry=None):
    """A record.json as judge/make_record.py writes it: "score" is always the canonical bytes
    above the base, "total" the numbers from the axioms, "source"."tokens" the source tokens,
    and "cost"."instructions" and "lines"."lines" the checking cost and the lines, which only the
    boards cost and lines have; a record of lines has ten times as many tokens here.
    'ranked' is the number of the record's board."""
    main, total, tokens = {"main": (ranked, ranked * 5, None), "axioms": (max(1, ranked // 5), ranked, None),
                           "tokens": (ranked * 7, ranked * 30, ranked), "cost": (7, 30, None), "lines": (7, 30, ranked * 10)}[board]
    source = {"commit": commit, "dir": F.BOARDS[board]}
    if tokens is not None:
        source["tokens"] = tokens
    out = {"board": board, "record": n, "date": date, "score": main, "total": {"score": total},
           "source": source, "export": {"sha256": sha, "bytes": 10, "zst_bytes": 5}}
    if board == "cost":
        out["cost"] = {"instructions": ranked, "lean": "4.36.0", "counter": "DynamoRIO 11.3.0"}
    if board == "lines":
        out["lines"] = {"lines": ranked, "counter": "a counter"}
    if entry is not None:                       # records published before entry numbers have none
        out["entry"] = entry
    return out


def store_routes(records, created=None):
    """Routes for a record store holding the given record.json objects (both boards); created:
    {(board, record): the time the release was created}, for the releases that have one."""
    other = {"id": 1, "tag_name": "base-v1", "draft": False, "prerelease": False, "assets": []}
    routes = {"repos/%s/releases?per_page=100&page=1" % REPO:
              [release(r["board"], r["record"], created=(created or {}).get((r["board"], r["record"])))
               for r in records] + [other]}
    for r in records:
        routes["repos/%s/releases/assets/%d" % (REPO, ASSET_IDS[r["board"]] + r["record"])] = r
    return routes


def trees(commit, main="t1", axioms="a1", tokens="k1", cost=None, lines=None):
    """The API's listing of the root tree of a commit, with three proof directories, or more."""
    entries = [{"path": "README.md", "type": "blob", "sha": "x"}]
    entries += [{"path": d, "type": "tree", "sha": s}
                for d, s in (("proof", main), ("proof-axioms", axioms), ("proof-tokens", tokens), ("proof-cost", cost),
                             ("proof-lines", lines)) if s]
    return {"repos/%s/git/trees/%s" % (REPO, commit): {"tree": entries}}


def verdict(status, score=90, sha=HEX, board="main", **more):
    """A verdict.json as judge/judge.py writes it (the fields the workflows read)."""
    ok = status == "record"
    v = {"schema": 2, "board": board, "verdict": status, "valid": ok, "record": ok, "score": score,
         "export": {"sha256": sha},
         "kernels": [{"name": "Lean kernel", "result": "pass"}, {"name": "nanoda", "result": "pass"}] if ok else []}
    v.update(more)
    return v


class FakeHistory(F.History):
    """The history of main from a table: [(commit, {board: tree}, metadata file or None)], oldest first."""

    def __init__(self, rows):
        commits = [row[0] for row in rows]
        self.setup(commits, {c: commits[i - 1] if i else None for i, c in enumerate(commits)})
        self._roots = {c: {F.BOARDS[b]: t for b, t in trees.items() if t} for c, trees, _ in rows}
        self._metadata = {c: m for c, _, m in rows}


def three_commits(routes=None, c_metadata="submissions/c.json"):
    """main with the commits A, B and C, each a submission.  The trees of B and C are those that the
    routes list (trees()); A differs from B in every directory."""
    listed = {}
    for sha in (SHA_A, SHA_B, SHA_C):
        answer = (routes or {}).get("repos/%s/git/trees/%s" % (REPO, sha))
        if answer:
            by_dir = {e["path"]: e["sha"] for e in answer["tree"] if e["type"] == "tree"}
            listed[sha] = {b: by_dir.get(d) for b, d in F.BOARDS.items()}
    return FakeHistory([(SHA_A, listed.get(SHA_A, {"main": "t0", "axioms": "a0", "tokens": "k0"}), "submissions/a.json"),
                        (SHA_B, listed.get(SHA_B, {"main": "t1", "axioms": "a1", "tokens": "k1"}), "submissions/b.json"),
                        (SHA_C, listed.get(SHA_C, {"main": "t2", "axioms": "a2", "tokens": "k2"}), c_metadata)])


class Base(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = self._tmp.name
        self._gh, self._environ = F.gh, dict(os.environ)
        os.environ.update(GITHUB_REPOSITORY=REPO, GITHUB_RUN_ID="77")
        os.environ.pop("GITHUB_OUTPUT", None)
        F.RETRY_DELAYS = (0, 0, 0)

    def tearDown(self):
        F.gh = self._gh
        os.environ.clear()
        os.environ.update(self._environ)
        self._tmp.cleanup()

    def fake(self, routes=None, default=None):
        F.gh = FakeGitHub(routes, default)
        return F.gh

    def quiet(self, fn, *args, **kw):
        buf = io.StringIO()
        with redirect_stdout(buf):
            result = fn(*args, **kw)
        return result, buf.getvalue()

    def outputs(self, text):
        return dict(line.strip()[len("output "):].split("=", 1) for line in text.splitlines()
                    if line.strip().startswith("output "))


# ------------------------------------------------------------------------------ artifacts

def zstd(data):
    return subprocess.run(["zstd", "-q", "-c"], input=data, stdout=subprocess.PIPE, check=True).stdout


EXPORT = b'{"meta":{}}\n' * 500
GOOD = [("export.ndjson.zst", zstd(EXPORT)), ("build.json", b"{}"), ("source.json", b"{}"), ("meta.json", b"{}")]


class Artifacts(Base):
    def make(self, members, **kw):
        path = os.path.join(self.tmp, "a%d.zip" % len(os.listdir(self.tmp)))
        with zipfile.ZipFile(path, "w", **kw) as zf:
            for name, data in members:
                zf.writestr(name, data)
        return path

    def unpack(self, path, limit=F.MAX_ARTIFACT_ZIP):
        out = tempfile.mkdtemp(dir=self.tmp)
        return F.unpack_artifact(path, out, limit), out

    def refused(self, path, why, limit=F.MAX_ARTIFACT_ZIP):
        with self.assertRaises(F.Fail) as cm:
            self.unpack(path, limit)
        self.assertIn(why, str(cm.exception))

    def test_good(self):
        for kw in ({}, {"compression": zipfile.ZIP_DEFLATED}):
            sizes, out = self.unpack(self.make(GOOD, **kw))
            self.assertEqual(sorted(os.listdir(out)), sorted(n for n, _ in GOOD))
            self.assertEqual(sizes["build.json"], 2)

    def test_optional_members(self):
        sizes, _ = self.unpack(self.make(GOOD[:2]))
        self.assertEqual(sorted(sizes), ["build.json", "export.ndjson.zst"])
        self.refused(self.make(GOOD[1:]), "no export.ndjson.zst")

    def test_names_are_never_paths(self):
        for bad in ("../../evil.sh", "/etc/passwd", "sub/build.json", "build.json ", "BUILD.JSON"):
            self.refused(self.make(GOOD + [(bad, b"x")]), "unexpected")
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "evil.sh")))

    def test_directory_entries_are_ignored(self):
        _, out = self.unpack(self.make(GOOD + [("dir/", b"")]))
        self.assertEqual(sorted(os.listdir(out)), sorted(n for n, _ in GOOD))

    def test_many_entries(self):
        self.refused(self.make(GOOD + [("f%d" % i, b"") for i in range(3000)]), "too many entries")

    def test_bomb_in_a_small_member(self):
        path = self.make([GOOD[0], ("build.json", b"\0" * (64 << 20))], compression=zipfile.ZIP_DEFLATED)
        self.assertLess(os.path.getsize(path), 1 << 20)
        self.refused(path, "build.json is larger")

    def test_declared_size_is_not_trusted(self):
        path = self.make([GOOD[0], ("build.json", b" " * (4 << 20))], compression=zipfile.ZIP_DEFLATED)
        with open(path, "rb") as f:
            raw = bytearray(f.read())
        i = raw.rfind(b"PK\x01\x02", 0, raw.rfind(b"PK\x05\x06"))
        struct.pack_into("<L", raw, i + 24, 10)            # uncompressed size in the directory
        with open(path, "wb") as f:
            f.write(raw)
        self.refused(path, "damaged")

    def test_symlink_and_duplicates(self):
        path = os.path.join(self.tmp, "sym.zip")
        with zipfile.ZipFile(path, "w") as zf:
            zf.writestr(*GOOD[0])
            info = zipfile.ZipInfo("build.json")
            info.external_attr = (stat.S_IFLNK | 0o777) << 16
            zf.writestr(info, "/etc/passwd")
        self.refused(path, "not a regular file")
        path = os.path.join(self.tmp, "dup.zip")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            with zipfile.ZipFile(path, "w") as zf:
                for name, data in GOOD + [("build.json", b"{}")]:
                    zf.writestr(name, data)
        self.refused(path, "duplicate")

    def test_zip64_and_garbage(self):
        path = os.path.join(self.tmp, "z64.zip")
        with zipfile.ZipFile(path, "w") as zf:
            for name, data in GOOD:
                with zf.open(zipfile.ZipInfo(name), "w", force_zip64=True) as f:
                    f.write(data)
        self.assertEqual(len(self.unpack(path)[0]), 4)
        self.refused(__file__, "not a zip file")
        self.refused(self.make(GOOD), "too large", limit=64)

    def test_zip64_record_cannot_hide_a_large_directory(self):
        # A normal end record with a small directory, preceded by a zip64 record and locator
        # that announce a huge one.  Some readers believe the zip64 record.
        for where in ("adjacent", "recorded"):
            path = self.make(GOOD)
            with open(path, "rb") as f:
                raw = f.read()
            end = raw.rfind(b"PK\x05\x06")
            record = b"PK\x06\x06" + struct.pack("<QHHLLQQQQ", 44, 45, 45, 0, 0, 4, 4, 1 << 40, 0)
            if where == "adjacent":
                body = raw[:end] + record + b"PK\x06\x07" + struct.pack("<LQL", 0, 0, 1) + raw[end:]
            else:
                body = record + raw[:end] + b"PK\x06\x07" + struct.pack("<LQL", 0, 0, 1) + raw[end:]
            with open(path, "wb") as f:
                f.write(body)
            self.assertGreaterEqual(F.zip_directory_size(path), 1 << 40, where)
            self.refused(path, "too many entries")

    def test_zstd_limits(self):
        src, dest = os.path.join(self.tmp, "e.zst"), os.path.join(self.tmp, "e")

        def put(data):
            with open(src, "wb") as f:
                f.write(data)

        put(GOOD[0][1])
        size, digest = F.zstd_decompress(src, dest, 1 << 20)
        with open(dest, "rb") as f:
            self.assertEqual((size, f.read()), (len(EXPORT), EXPORT))
        self.assertEqual(digest, F.sha256_file(dest))
        with self.assertRaises(F.Fail):
            F.zstd_decompress(src, dest + "2", len(EXPORT) - 1)
        self.assertFalse(os.path.exists(dest + "2"))
        put(zstd(b"\0" * (256 << 20)))                               # 256 MiB in a few kilobytes
        self.assertLess(os.path.getsize(src), 1 << 20)
        with self.assertRaises(F.Fail):
            F.zstd_decompress(src, dest + "3", 8 << 20)
        put(b"this is not zstd")
        with self.assertRaises(F.Fail):
            F.zstd_decompress(src, dest + "4", 1 << 20)


class BaseTable(Base):
    TABLE = b"# base table\n" + b"0123\tthm\tNat.add_comm\n" * 1000

    def run_it(self, **cfg):
        packed = zstd(self.TABLE)
        table = {"url": "https://github.com/owner/repo/releases/download/base-v1/base.table.zst",
                 "sha256": F.hashlib.sha256(self.TABLE).hexdigest(), "bytes": len(self.TABLE),
                 "zst_sha256": F.hashlib.sha256(packed).hexdigest()}
        table.update(cfg)
        config = os.path.join(self.tmp, "config.json")
        F.write_json(config, {"base_table": table})

        def fake_fetch(url, dest, limit, tries=4):
            self.fetched = url
            with open(dest, "wb") as f:
                f.write(packed)

        saved, F.fetch_url = F.fetch_url, fake_fetch
        try:
            out = os.path.join(self.tmp, "base.table")
            code, _ = self.quiet(F.main, ["base-table", "--out", out, "--config", config])
        finally:
            F.fetch_url = saved
        return code, out

    def test_pinned_table(self):
        code, out = self.run_it()
        self.assertEqual(code, 0)
        with open(out, "rb") as f:
            self.assertEqual(f.read(), self.TABLE)
        self.assertEqual(os.listdir(self.tmp).count("base.table.download"), 0)

    def test_the_table_of_a_board_with_a_base_of_its_own(self):
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            config = json.load(f)
        packed = zstd(self.TABLE)
        table = {"url": "https://github.com/owner/repo/releases/download/base-v9/base.table.zst", "bytes": len(self.TABLE),
                 "sha256": F.hashlib.sha256(self.TABLE).hexdigest(), "zst_sha256": F.hashlib.sha256(packed).hexdigest()}
        config["bases"][config["boards"]["lines"]["base"]]["base_table"] = table
        path, out = os.path.join(self.tmp, "c.json"), os.path.join(self.tmp, "t")
        F.write_json(path, config)

        def fake_fetch(url, dest, limit, tries=4):
            self.fetched = url
            with open(dest, "wb") as f:
                f.write(packed)

        saved, F.fetch_url = F.fetch_url, fake_fetch
        try:
            self.assertEqual(self.quiet(F.main, ["base-table", "--board", "lines", "--out", out, "--config", path])[0], 0)
            self.assertEqual((self.fetched, F.sha256_file(out)), (table["url"], table["sha256"]))
            for board in ([], ["--board", "main"], ["--board", "cost"]):        # that of the season, which this is not
                code, text = self.quiet(F.main, ["base-table", "--out", out, "--config", path] + board)
                self.assertEqual((code, self.fetched), (1, config["base_table"]["url"]))
                self.assertIn("does not match its pinned hash", text)
            self.assertEqual(self.quiet(F.main, ["base-table", "--board", "none", "--out", out, "--config", path])[0], 1)
        finally:
            F.fetch_url = saved

    def test_anything_else_is_refused(self):
        for bad in ({"sha256": "0" * 64}, {"zst_sha256": "0" * 64}, {"sha256": ""}, {"bytes": 10},
                    {"url": "https://example.org/base.table.zst"}, {"url": "http://github.com/x.zst"}):
            self.assertEqual(self.run_it(**bad)[0], 1, bad)


# ------------------------------------------------------------------------------ pull requests

class PullRequests(Base):
    def test_found_by_head_sha(self):
        self.fake({"repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_A):
                   [pull(7, SHA_A), pull(8, SHA_B), pull(9, SHA_A, base="other"), pull(10, SHA_A, state="closed")]})
        self.assertEqual(F.find_pull_request(REPO, SHA_A, "main")["number"], 7)

    def test_branch_decides_between_equal_heads(self):
        self.fake({"repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_A):
                   [pull(7, SHA_A, "x/repo", "one"), pull(8, SHA_A, "y/repo", "two")]})
        self.assertEqual(F.find_pull_request(REPO, SHA_A, "main", "y/repo", "two")["number"], 8)
        self.assertEqual(F.find_pull_request(REPO, SHA_A, "main", "z/repo", "none")["number"], 7)

    def test_hostile_branch_name_is_only_a_query_value(self):
        hostile = 'x"; rm -rf / #&state=all\n$(id)' + chr(96) + "id" + chr(96)
        gh = self.fake({"repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_A):
                        F.Fail("gh: No commit found for SHA (HTTP 422)")}, default=[])
        self.assertIsNone(F.find_pull_request(REPO, SHA_A, "main", "evil/repo", hostile))
        query = gh.calls[-1][0][-1]
        self.assertTrue(query.startswith("repos/%s/pulls?" % REPO))
        for ch in ' "\n' + chr(96):
            self.assertNotIn(ch, query)
        self.assertEqual(query.count("state="), 1)

    def test_only_full_commit_ids_and_plain_branch_names(self):
        self.fake()
        for bad in ("main", "A" * 40, "a" * 39, "--upload-pack=x"):
            with self.assertRaises(F.Fail):
                F.find_pull_request(REPO, bad, "main")
            with self.assertRaises(F.Fail):
                F.fetch_pr_objects(REPO, 1, bad, "main", os.path.join(self.tmp, "g"))
        with self.assertRaises(F.Fail):
            F.fetch_pr_objects(REPO, 1, SHA_A, "--mirror", os.path.join(self.tmp, "g"))
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "g")))


# ------------------------------------------------------------------------------ boards

JUDGE = os.path.join(os.path.dirname(GITHUB), "judge")
CHECK_SOURCE = os.path.join(JUDGE, "check_source.py")
ME = "submissions/me.json"                     # the metadata file of a submission in these tests


def meta(who):
    """A metadata file that judge/check_source.py accepts."""
    return json.dumps({"submitter": who, "models": [], "summary": "Shorter."}) + "\n"


class Boards(Base):
    @unittest.skipUnless(os.path.isfile(os.path.join(JUDGE, "config.json")), "judge/config.json is not here")
    def test_same_boards_as_the_judge(self):
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            boards = json.load(f)["boards"]
        self.assertEqual({b: v["proof_dir"] for b, v in boards.items()}, F.BOARDS)
        self.assertEqual(F.BOARDS, {"main": "proof", "axioms": "proof-axioms", "tokens": "proof-tokens", "cost": "proof-cost",
                                    "lines": "proof-lines"})
        for board, v in boards.items():
            self.assertEqual(v["release_tag_prefix"] + "0007", F.record_tag(board, 7))
            self.assertTrue(F.RECORD_TAG_RE.match(F.record_tag(board, 7)))
        self.assertFalse(F.RECORD_TAG_RE.match("base-0001") or F.RECORD_TAG_RE.match("tokensx-0001"))
        self.assertEqual((F.TOKEN_BOARDS, F.COST_BOARDS, F.LINE_BOARDS, F.SOURCE_BOARDS),
                         (["tokens"], ["cost"], ["lines"], ["tokens", "lines"]))
        # the names a user sees: no board is "the main leaderboard"
        self.assertEqual(F.BOARD_NAMES, {"main": "Bytes above Mathlib", "axioms": "Bytes from the axioms",
                                         "tokens": "Source tokens", "cost": "Checking cost", "lines": "Lines of code"})
        self.assertEqual([F.build_limit(b) for b in F.BOARDS], [None, None, 1800, None, 1800])
        self.assertEqual([F.BOARD_CONFIG[b].get("base") for b in F.BOARDS], [None] * 4 + ["v4.38.0-rc2"])

    def test_ranked_score_of_each_board(self):
        for board, n in (("main", 90), ("axioms", 500), ("tokens", 1046985), ("cost", 1311256721542), ("lines", 89356)):
            self.assertEqual(F.ranked_score(record(board, 0, n), board), n)
        self.assertIsNone(F.ranked_score(record("main", 0, 90), "tokens"))       # main records have no count
        self.assertIsNone(F.ranked_score(record("main", 0, 90), "cost"))
        self.assertIsNone(F.ranked_score(record("main", 0, 90), "lines"))

    def test_identical_directories_are_built_once(self):
        same = {"main": "t", "axioms": "t", "tokens": "t"}
        self.assertEqual(F.assign_builds(["main", "axioms"], same), {"main": "main", "axioms": "main"})
        meta = {"main": "parent", "axioms": "none", "tokens": "parent"}
        self.assertEqual(F.build_matrix(F.assign_builds(["axioms", "main"], same), "x", meta),
                         [{"dir": "proof", "artifact": "x-main", "metadata": "parent", "board": "main"}])
        differ = {"main": "t", "axioms": "u", "tokens": "v"}
        self.assertEqual(F.build_matrix(F.assign_builds(["main", "axioms"], differ), "x", meta),
                         [{"dir": "proof", "artifact": "x-main", "metadata": "parent", "board": "main"},
                          {"dir": "proof-axioms", "artifact": "x-axioms", "metadata": "none", "board": "axioms"}])
        self.assertEqual(F.build_matrix(F.assign_builds(["axioms"], same), "x", meta),
                         [{"dir": "proof-axioms", "artifact": "x-axioms", "metadata": "none", "board": "axioms"}])
        self.assertEqual(F.build_matrix(F.assign_builds([], same), "x", meta), [])
        # the board tokens has a time limit of its own, so it is never built with the others
        self.assertEqual(F.assign_builds(["main", "axioms", "tokens"], same),
                         {"main": "main", "axioms": "main", "tokens": "tokens"})
        self.assertEqual(F.build_matrix(F.assign_builds(["tokens", "main"], same), "x", meta),
                         [{"dir": "proof", "artifact": "x-main", "metadata": "parent", "board": "main"},
                          {"dir": "proof-tokens", "artifact": "x-tokens", "metadata": "parent", "board": "tokens"}])


# ------------------------------------------------------------------------------ git objects

class Repository(Base):
    """A local repository that stands in for the one on GitHub."""

    PROOF = {"FLT.lean": "import FLT.A\n", "FLT/A.lean": "theorem a : True := trivial\n", "lakefile.toml": "x\n"}

    def setUp(self):
        super().setUp()
        self._host = F.GIT_HOST
        F.GIT_HOST = "file://" + self.tmp + "/"
        self.origin = os.path.join(self.tmp, REPO + ".git")
        self.wt = os.path.join(self.tmp, "wt")
        os.makedirs(self.origin)
        self.run_git(self.origin, "init", "-q", "--bare", "-b", "main")
        for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
            self.run_git(self.origin, "config", key, "true")
        self.run_git(self.tmp, "clone", "-q", self.origin, self.wt)
        files = {"README.md": "r\n", ".github/workflows/judge.yml": "v1\n", "submissions/first.json": "{}\n"}
        for d in F.BOARDS.values():
            files.update({d + "/" + name: text for name, text in self.PROOF.items()})
        self.commit(files, "base")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/heads/main")
        self.n = 0

    def tearDown(self):
        F.GIT_HOST = self._host
        super().tearDown()

    def run_git(self, cwd, *args):
        e = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org", GIT_COMMITTER_NAME="t",
                 GIT_COMMITTER_EMAIL="t@example.org", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
        p = subprocess.run(["git", "-C", cwd, "-c", "protocol.file.allow=always"] + list(args), env=e,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(p.returncode, 0, p.stderr.decode())
        return p.stdout.decode().strip()

    def commit(self, files, message, symlinks=(), remove=()):
        for path, text in files.items():
            full = os.path.join(self.wt, path)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w") as f:
                f.write(text)
        for path, target in symlinks:
            os.makedirs(os.path.dirname(os.path.join(self.wt, path)), exist_ok=True)
            os.symlink(target, os.path.join(self.wt, path))
        for path in remove:
            self.run_git(self.wt, "rm", "-q", "-r", path)
        self.run_git(self.wt, "add", "-A")
        self.run_git(self.wt, "commit", "-q", "-m", message)
        return self.run_git(self.wt, "rev-parse", "HEAD")

    def merge(self, files, message="merged", remove=()):
        """A commit on main, as a squash merge makes it."""
        self.run_git(self.wt, "fetch", "-q", "origin")
        self.run_git(self.wt, "checkout", "-q", "-B", "main", "origin/main")
        sha = self.commit(files, message, remove=remove)
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/heads/main")
        return sha


@unittest.skipUnless(os.path.isfile(CHECK_SOURCE), "judge/check_source.py is not here")
class GitObjects(Repository):
    """fetch_pr_objects, fetch_commit_objects, the gate and the real judge/check_source.py on
    local repositories."""

    def pull_request(self, files, symlinks=(), remove=()):
        """A pull request head: a branch from main with one commit, published as refs/pull/N/head."""
        self.n += 1
        self.run_git(self.wt, "fetch", "-q", "origin")
        self.run_git(self.wt, "checkout", "-q", "-B", "pr%d" % self.n, "origin/main")
        sha = self.commit(files, "change", symlinks, remove)
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/%d/head" % self.n)
        return self.n, sha

    def paths(self, number, sha):
        git_dir = os.path.join(self.tmp, "pr%d.git" % number)
        base, tip = F.fetch_pr_objects(REPO, number, sha, "main", git_dir)
        kinds = subprocess.run("git --git-dir %s cat-file --batch-all-objects --batch-check" % git_dir, shell=True,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.decode()
        self.assertNotIn(" blob ", kinds)                       # no file contents were fetched
        return F.run_diff_check(git_dir, base, sha, CHECK_SOURCE)

    def test_a_submission_passes(self):
        for files in ({"proof/FLT/A.lean": "theorem a : True := .intro\n", "proof/FLT/B.lean": "\n",
                       ME: '{"a": 1}\n'},
                      {"proof-axioms/FLT/A.lean": "-- x\n", ME: '{"a": 2}\n'},
                      {"proof/FLT/A.lean": "-- y\n", "proof-axioms/FLT/A.lean": "-- y\n", ME: '{"a": 3}\n'},
                      {"proof/FLT/A.lean": "-- w\n", "submissions/first.json": '{"mine": "again"}\n'}):  # modified
            ok, text = self.paths(*self.pull_request(files))
            self.assertTrue(ok, text)
            self.assertIn("metadata: " + [f for f in files if f.startswith("submissions/")][0], text)

    def test_a_submission_must_add_or_update_its_metadata_file(self):
        # otherwise the record could be credited to nobody
        for files in ({"proof/FLT/A.lean": "-- z\n"},
                      {"proof/FLT/A.lean": "-- z\n", "proof-axioms/FLT/A.lean": "-- z\n"}):
            ok, text = self.paths(*self.pull_request(files))
            self.assertFalse(ok)
            self.assertIn("no file under submissions/ is added or changed", text)

    def test_exactly_one_metadata_file_with_a_permitted_name(self):
        lean = {"proof/FLT/A.lean": "-- m\n"}
        for more, needle in (({ME: "{}\n", "submissions/you.json": "{}\n"}, "exactly one file under submissions/"),
                             ({ME: "{}\n", "submissions/first.json": "{ }\n"}, "exactly one file under submissions/"),
                             ({"submissions/.me.json": "{}\n"}, "not a permitted name"),
                             ({"submissions/me/me.json": "{}\n"}, "not a permitted name"),
                             ({"submissions/" + "m" * 65 + ".json": "{}\n"}, "not a permitted name"),
                             ({"submissions/m" + chr(0xe9) + ".json": "{}\n"}, "not a permitted name"),
                             ({"submissions/me.txt": "{}\n"}, "not a permitted name"),
                             ({"submissions/FIRST.json": "{}\n"}, "differ only in letter case"),
                             ({"submission.json": "{}\n"}, "submissions/YOUR-GITHUB-LOGIN.json"),
                             ({ME: "{}\n", "submission.json": "{}\n"}, "submissions/YOUR-GITHUB-LOGIN.json")):
            ok, text = self.paths(*self.pull_request(dict(lean, **more)))
            self.assertFalse(ok, more)
            self.assertIn(needle, text)
        ok, text = self.paths(*self.pull_request(dict(lean, **{ME: "{}\n"}), remove=["submissions/first.json"]))
        self.assertFalse(ok)
        self.assertIn("may not delete or rename", text)
        self.run_git(self.wt, "checkout", "-q", "-B", "renamed", "origin/main")
        self.run_git(self.wt, "mv", "submissions/first.json", ME)
        sha = self.commit(lean, "rename")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/70/head")
        ok, text = self.paths(70, sha)
        self.assertFalse(ok)
        self.assertIn("may not delete or rename", text)
        ok, text = self.paths(*self.pull_request(lean, symlinks=[(ME, "first.json")]))
        self.assertFalse(ok)
        self.assertIn(ME + ": not a regular file", text)

    def test_two_submissions_do_not_conflict_and_stay_valid_after_merging_main(self):
        # Two open pull requests, each with its own metadata file.  The first is merged; the
        # second merges main into its branch, which needs no conflict to be resolved, and the
        # diff from the new merge base still has exactly one file under submissions/.
        first = self.pull_request({"proof/FLT/A.lean": "-- one\n", "submissions/one.json": meta("One")})
        number, before = self.pull_request({"proof/FLT/B.lean": "-- two\n", "proof/FLT.lean": "import FLT.A\nimport FLT.B\n",
                                            "submissions/two.json": meta("Two")})
        self.assertTrue(self.paths(number, before)[0])
        self.run_git(self.wt, "push", "-q", "origin", first[1] + ":refs/heads/main")       # the first is merged
        old_base, tip = F.fetch_pr_objects(REPO, number, before, "main", os.path.join(self.tmp, "behind.git"))
        self.assertNotEqual(old_base, tip)                                               # the second is now behind
        self.run_git(self.wt, "fetch", "-q", "origin")
        self.run_git(self.wt, "merge", "-q", "--no-edit", "origin/main")                 # no conflict
        after = self.run_git(self.wt, "rev-parse", "HEAD")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/%d/head" % number)
        git_dir = os.path.join(self.tmp, "merged.git")
        base, tip = F.fetch_pr_objects(REPO, number, after, "main", git_dir)
        self.assertEqual((base, tip), (first[1], first[1]))
        ok, text = F.run_diff_check(git_dir, base, after, CHECK_SOURCE, "two")             # as the gate runs it
        self.assertTrue(ok, text)
        self.assertIn("metadata: submissions/two.json", text)
        # and the build of that head finds the same file, whatever the last commit changed
        src = os.path.join(self.tmp, "merged-src.git")
        F.fetch_commit_objects(REPO, after, src, base)
        code, text, dest = self.extract(src, after, "proof", base)
        self.assertEqual(code, 0, text)
        self.assertEqual(self.read(dest, "submission.json"), meta("Two"))

    def test_other_paths_are_refused(self):
        for files in ({".github/workflows/judge.yml": "evil\n"}, {".github/workflows/new.yml": "x\n"},
                      {"judge/fltscore.py": "x\n"}, {"proof/lakefile.toml": "y\n"}, {"proof/build.sh": "x\n"},
                      {"proof-axioms/lakefile.toml": "y\n"}, {"proof-axioms/.gitattributes": "* text\n"},
                      {"proof/.gitattributes": "* text eol=crlf\n"}, {"README.md": "x\n"}, {"site/site.js": "x\n"},
                      {"proof/Other.lean": "\n"}, {"proof/FLT/a b.lean": "\n"}, {"proof-other/FLT.lean": "\n"},
                      {".github/CODEOWNERS": "* @mallory\n"}, {"submissions.json": "{}\n"}):
            ok, text = self.paths(*self.pull_request(dict(files, **{"proof/FLT/A.lean": "-- x\n", ME: "{}\n"})))
            self.assertFalse(ok, files)
            self.assertIn("may not touch", text)

    def test_symlinks_are_refused(self):
        for link in ("proof/FLT/L.lean", "proof-axioms/FLT/L.lean"):
            ok, text = self.paths(*self.pull_request({ME: "{}\n"}, symlinks=[(link, "/etc/passwd")]))
            self.assertFalse(ok)
            self.assertIn("not a regular file", text)

    def test_moved_head_and_unrelated_history(self):
        number, sha = self.pull_request({"proof/FLT/A.lean": "-- 1\n"})
        with self.assertRaises(F.Superseded):
            F.fetch_pr_objects(REPO, number, SHA_A, "main", os.path.join(self.tmp, "m.git"))
        self.run_git(self.wt, "checkout", "-q", "--orphan", "island")
        sha = self.commit({"proof/FLT/A.lean": "-- island\n"}, "unrelated")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/99/head")
        with self.assertRaises(F.Fail) as cm:
            F.fetch_pr_objects(REPO, 99, sha, "main", os.path.join(self.tmp, "u.git"))
        self.assertIn("no common ancestor", str(cm.exception))

    def test_a_revert_hidden_behind_two_merge_bases_is_refused(self):
        # main: base -> merge(B1, B2), where B2 fixes the workflow.  The pull request merges B1 and
        # B2 itself but keeps the OLD workflow.  Against the merge base B1 it "changes" nothing
        # forbidden, yet merging it would undo the fix.  It has two merge bases and is refused.
        self.run_git(self.wt, "checkout", "-q", "-B", "b1", "origin/main")
        b1 = self.commit({"proof/FLT/A.lean": "-- b1\n"}, "b1")
        self.run_git(self.wt, "checkout", "-q", "-B", "b2", "origin/main")
        b2 = self.commit({".github/workflows/judge.yml": "v2 fixed\n"}, "b2")
        self.run_git(self.wt, "checkout", "-q", "-B", "m", b1)
        self.run_git(self.wt, "merge", "-q", "--no-ff", "-m", "merge", b2)
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/heads/main")
        self.run_git(self.wt, "checkout", "-q", "-B", "evil", b1)
        self.run_git(self.wt, "merge", "-q", "--no-ff", "--no-commit", b2)
        sha = self.commit({".github/workflows/judge.yml": "v1\n", "proof/FLT/A.lean": "-- smaller\n"}, "evil merge")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/50/head")
        with self.assertRaises(F.Fail) as cm:
            F.fetch_pr_objects(REPO, 50, sha, "main", os.path.join(self.tmp, "x.git"))
        self.assertIn("several merge bases", str(cm.exception))

    def builds(self, number, sha):
        code, text = self.quiet(F.main, ["pr-objects", "--pr", str(number), "--head", sha, "--default-branch", "main",
                                         "--git-dir", os.path.join(self.tmp, "b%d.git" % number),
                                         "--artifact", "submission-export"])
        out = self.outputs(text)
        return code, json.loads(out["builds"]) if "builds" in out else None

    def test_what_a_pull_request_builds(self):
        base = self.run_git(self.origin, "rev-parse", "refs/heads/main")     # the metadata is found against it
        main = {"dir": "proof", "artifact": "submission-export-main", "metadata": base, "board": "main"}
        axioms = {"dir": "proof-axioms", "artifact": "submission-export-axioms", "metadata": base, "board": "axioms"}
        tokens = {"dir": "proof-tokens", "artifact": "submission-export-tokens", "metadata": base, "board": "tokens"}
        self.assertEqual(self.builds(*self.pull_request({"proof/FLT/A.lean": "-- 1\n"})), (0, [main]))
        self.assertEqual(self.builds(*self.pull_request({"proof-axioms/FLT/A.lean": "-- 1\n"})), (0, [axioms]))
        both = {"proof/FLT/A.lean": "-- 2\n", "proof-axioms/FLT/A.lean": "-- 2\n"}
        self.assertEqual(self.builds(*self.pull_request(both)), (0, [main]))             # identical: one build
        differ = {"proof/FLT/A.lean": "-- 3\n", "proof-axioms/FLT/A.lean": "-- 4\n"}
        self.assertEqual(self.builds(*self.pull_request(differ)), (0, [main, axioms]))
        self.assertEqual(self.builds(*self.pull_request({ME: "{ }\n"})), (0, []))
        self.assertEqual(self.builds(*self.pull_request({}, remove=["proof-axioms"]))[0], 1)
        self.assertEqual(self.builds(*self.pull_request({}, remove=["proof-tokens"]))[0], 1)
        self.assertEqual(self.builds(*self.pull_request({"proof-tokens/FLT/A.lean": "-- 5\n"})), (0, [tokens]))
        # identical to proof/, but with a time limit of its own: built on its own
        three = {"proof/FLT/A.lean": "-- 6\n", "proof-axioms/FLT/A.lean": "-- 6\n", "proof-tokens/FLT/A.lean": "-- 6\n"}
        self.assertEqual(self.builds(*self.pull_request(three)), (0, [main, tokens]))
        # proof-cost/ has the same limit as the first two: identical directories are built once
        cost = {"dir": "proof-cost", "artifact": "submission-export-cost", "metadata": base, "board": "cost"}
        self.assertEqual(self.builds(*self.pull_request({}, remove=["proof-cost"]))[0], 1)
        self.assertEqual(self.builds(*self.pull_request({"proof-cost/FLT/A.lean": "-- 7\n"})), (0, [cost]))
        two = {"proof-axioms/FLT/A.lean": "-- 8\n", "proof-cost/FLT/A.lean": "-- 8\n"}
        self.assertEqual(self.builds(*self.pull_request(two)), (0, [axioms]))
        # proof-lines/ has a base of its own, so it is never built together with another directory
        lines = {"dir": "proof-lines", "artifact": "submission-export-lines", "metadata": base, "board": "lines"}
        self.assertEqual(self.builds(*self.pull_request({}, remove=["proof-lines"]))[0], 1)
        self.assertEqual(self.builds(*self.pull_request({d + "/FLT/A.lean": "-- 9\n" for d in F.BOARDS.values()})),
                         (0, [main, tokens, lines]))

    def gate(self, number, sha, conclusion="success", stale=(), records=("main", "axioms", "tokens"), login="me",
             tokens_record=100, opened="2026-12-20T09:00:00Z"):
        os.environ.update(HEAD_SHA=sha, RUN_ID="5", RUN_CONCLUSION=conclusion, DEFAULT_BRANCH="main",
                          HEAD_REPO="fork/repo", HEAD_BRANCH="branch")
        tip = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        stored = [record("main", 0, 100, SHA_A), record("main", 1, 90, SHA_B), record("axioms", 0, 500, SHA_B),
                  record("tokens", 0, tokens_record, SHA_B), record("cost", 0, 1602451006588, SHA_B),
                  record("lines", 0, 89356, SHA_B)]
        routes = store_routes([r for r in stored if r["board"] in records])
        routes["repos/%s/commits/%s/pulls?per_page=100" % (REPO, sha)] = [pull(number, sha, login=login, opened=opened)]
        routes["POST repos/%s/statuses/%s" % (REPO, sha)] = {}
        routes.update(trees(tip, "t1", "a1", "k1", "c1", "l1"))
        routes.update(trees(SHA_B, "t0" if "main" in stale else "t1", "a0" if "axioms" in stale else "a1",
                            "k0" if "tokens" in stale else "k1", "c0" if "cost" in stale else "c1",
                            "l0" if "lines" in stale else "l1"))
        gh = self.fake(routes)
        work = os.path.join(self.tmp, "gate%d" % len(os.listdir(self.tmp)))
        code, text = self.quiet(F.main, ["gate", "--work", work, "--check-source", CHECK_SOURCE])
        out = self.outputs(text)
        return code, out, json.loads(out["gate"]) if out.get("gate") else {}, gh

    def test_gate(self):
        good = self.pull_request({"proof/FLT/A.lean": "theorem a : True := .intro\n", ME: '{"s": 1}\n'})
        code, out, gate, gh = self.gate(*good)
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "true", "1", "go"))
        self.assertEqual(json.loads(out["matrix"]), [{"board": "main", "dir": "proof", "current_score": "90",
                                                      "artifact": "submission-export-main", "count": "false",
                                                      "counter": "false", "lines": "false", "built": "true",
                                                      "opened": "2026-12-20T09:00:00Z"}])
        self.assertEqual(gate["boards"]["main"]["current_record"], 1)
        (path, status), = gh.sent("repos/%s/statuses/" % REPO)
        self.assertEqual((path.rsplit("/", 1)[1], status["state"]), (good[1], "pending"))
        code, out, gate, gh = self.gate(*good, conclusion="action_required")
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", "1", "awaiting-approval"))
        self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])
        code, out, gate, _ = self.gate(*good, conclusion="timed_out")
        self.assertEqual((out["go"], gate["kind"], gate["details"]), ("false", "build-failed", "timed_out"))
        code, out, gate, _ = self.gate(*good, stale=["main"])
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", "1", "not-current"))
        code, out, gate, _ = self.gate(*good, stale=["axioms"])          # the other board does not matter
        self.assertEqual(gate["kind"], "go")
        code, out, gate, _ = self.gate(*good, records=["axioms"])        # an error is reported, then fails
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (1, "false", "1", "error"))
        code, out, gate, _ = self.gate(*good, records=["main", "axioms"])  # a board without records: irrelevant here
        self.assertEqual(gate["kind"], "go")

    def test_the_judge_gets_the_time_at_which_the_pull_request_was_opened(self):
        # The minimum improvement of RULES.md, section 7, depends on it.  It is the API's: what the pull
        # request says about itself does not count.
        both = self.pull_request({"proof/FLT/A.lean": "-- o\n", "proof-tokens/FLT/A.lean": "theorem a : True := trivial -- o\n",
                                  ME: '{"created_at": "2026-12-01T00:00:00Z"}\n'})
        for conclusion, boards in (("success", 2), ("failure", 1)):          # also when tokens are only counted
            code, out, gate, _ = self.gate(*both, opened="2026-12-28T00:00:00Z", conclusion=conclusion)
            self.assertEqual((code, [m["opened"] for m in json.loads(out["matrix"])]), (0, ["2026-12-28T00:00:00Z"] * boards))
        # Without it nobody can say which rule holds: an error, and nothing is judged by either.
        for opened in (None, "", 1766880000, "2026-12-28", "2026-12-28T00:00:00Z\n", "2026-12-28T00:00:00+00:00"):
            for conclusion in ("success", "failure"):
                code, out, gate, gh = self.gate(*both, opened=opened, conclusion=conclusion)
                self.assertEqual((code, out["go"], out["matrix"], gate["kind"]), (1, "false", "[]", "error"), opened)
                self.assertIn("when the pull request was opened", gate["details"])
                self.assertEqual(F.outcome(gate, {})[0], "error")
                self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])

    def test_gate_refuses_a_pull_request_that_is_not_current(self):
        # The rule is per board: main may move in other directories and other files.
        one = self.pull_request({"proof/FLT/A.lean": "-- one\n", ME: meta("Me")})
        two = self.pull_request({"proof/FLT/A.lean": "-- two\n", "proof-axioms/FLT/A.lean": "-- two\n", ME: meta("Me")})
        self.merge({"proof-axioms/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O")})   # a record of axioms
        self.merge({"judge/x.py": "x\n", "site/y.js": "y\n", "submissions/third.json": meta("T")})   # and more
        code, out, gate, gh = self.gate(*one)
        self.assertEqual((code, out["go"], gate["kind"], gate["changed"]), (0, "true", "go", ["main"]))
        self.assertNotEqual(gate["merge_base"], gate["base_tip"])            # behind main, which does not matter
        self.assertEqual(gate["base_trees"], {"main": self.run_git(self.origin, "rev-parse", gate["merge_base"] + ":proof")})
        code, out, gate, gh = self.gate(*two)                                # a directory of its own changed
        self.assertEqual((code, out["go"], out["pr"], out["matrix"], gate["kind"], gate["stale"], gate["details"]),
                         (0, "false", "2", "[]", "stale", ["axioms"], "proof-axioms/"))
        self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])          # not even pending: nothing is judged
        self.assertEqual(F.outcome(gate, {})[:2],
                         ("failure", "main changed proof-axioms/ after this branch was last updated: merge main and push"))
        self.merge({"proof/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O 2")})          # a record of main
        for conclusion in ("success", "action_required", "failure"):        # nothing to approve or to report first
            code, out, gate, _ = self.gate(*one, conclusion=conclusion)
            self.assertEqual((out["go"], gate["kind"], gate["stale"]), ("false", "stale", ["main"]), conclusion)
        self.assertEqual(self.gate(*two)[2]["stale"], ["main", "axioms"])
        # The author merges main and pushes: current again, and judged.
        self.run_git(self.wt, "checkout", "-q", "pr1")
        self.run_git(self.wt, "fetch", "-q", "origin")
        self.run_git(self.wt, "merge", "-q", "--no-edit", "origin/main")
        after = self.run_git(self.wt, "rev-parse", "HEAD")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/1/head")
        code, out, gate, _ = self.gate(1, after)
        self.assertEqual((code, out["go"], gate["kind"], gate["merge_base"], gate["base_tip"]),
                         (0, "true", "go", gate["base_tip"], self.run_git(self.origin, "rev-parse", "refs/heads/main")))

    def test_gate_judges_each_changed_board(self):
        both = self.pull_request({"proof/FLT/A.lean": "-- 2\n", "proof-axioms/FLT/A.lean": "-- 2\n", ME: '{"s": 2}\n'})
        code, out, gate, _ = self.gate(*both)
        self.assertEqual([(m["board"], m["artifact"], m["current_score"]) for m in json.loads(out["matrix"])],
                         [("main", "submission-export-main", "90"), ("axioms", "submission-export-main", "500")])
        differ = self.pull_request({"proof/FLT/A.lean": "-- 3\n", "proof-axioms/FLT/A.lean": "-- 4\n", ME: '{"s": 3}\n'})
        code, out, gate, _ = self.gate(*differ)
        self.assertEqual([m["artifact"] for m in json.loads(out["matrix"])],
                         ["submission-export-main", "submission-export-axioms"])
        only = self.pull_request({"proof-axioms/FLT/A.lean": "-- 5\n", ME: '{"s": 5}\n'})
        code, out, gate, _ = self.gate(*only, stale=["main"])
        self.assertEqual((gate["kind"], [m["board"] for m in json.loads(out["matrix"])]), ("go", ["axioms"]))
        # the judge job of the board ranked by the checking cost installs the counter, and only that one
        counted = self.pull_request({"proof-axioms/FLT/A.lean": "-- 6\n", "proof-cost/FLT/A.lean": "-- 6\n", ME: '{"s": 6}\n'})
        code, out, gate, _ = self.gate(*counted, records=("main", "axioms", "tokens", "cost"))
        self.assertEqual([(m["board"], m["artifact"], m["current_score"], m["count"], m["counter"], m["built"])
                          for m in json.loads(out["matrix"])],
                         [("axioms", "submission-export-axioms", "500", "false", "false", "true"),
                          ("cost", "submission-export-axioms", "1602451006588", "false", "true", "true")])
        code, out, gate, _ = self.gate(*counted, records=("main", "axioms", "tokens", "cost"), stale=["cost"])
        self.assertEqual((code, out["go"], gate["kind"]), (0, "false", "not-current"))
        # nothing was built, so there is nothing to count
        code, out, gate, _ = self.gate(*counted, records=("main", "axioms", "tokens", "cost"), conclusion="failure")
        self.assertEqual((out["go"], out["matrix"], gate["kind"]), ("false", "[]", "build-failed"))
        # The board ranked by lines: its judge job counts them, also after a failed build, as for source tokens.
        # Its proof has a base of its own, so it is built on its own even if it is identical to another.
        lines = self.pull_request({"proof/FLT/A.lean": "-- 7\n", "proof-lines/FLT/A.lean": "-- 7\n", ME: '{"s": 7}\n'})
        code, out, gate, _ = self.gate(*lines, records=("main", "lines"))
        self.assertEqual([(m["board"], m["artifact"], m["current_score"], m["count"], m["lines"], m["built"])
                          for m in json.loads(out["matrix"])],
                         [("main", "submission-export-main", "90", "false", "false", "true"),
                          ("lines", "submission-export-lines", "89356", "false", "true", "true")])
        code, out, gate, _ = self.gate(*lines, records=("main", "lines"), conclusion="failure")
        self.assertEqual([(m["board"], m["artifact"], m["lines"], m["built"]) for m in json.loads(out["matrix"])],
                         [("lines", "", "true", "false")])
        self.assertEqual((out["go"], gate["kind"]), ("true", "build-failed"))
        self.assertEqual(self.gate(*lines, records=("main", "lines"), stale=["lines"])[2]["kind"], "not-current")
        self.assertEqual(self.gate(*lines, records=("main",))[2]["kind"], "error")            # no record 0 yet
        nothing = self.pull_request({ME: "{ }\n"})
        code, out, gate, _ = self.gate(*nothing)
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", str(nothing[0]), "no-proof"))

    def blobs_under(self, top):
        """The blob objects in all the git repositories below top."""
        found = []
        for d, subdirs, _ in os.walk(top):
            if os.path.isfile(os.path.join(d, "HEAD")) and os.path.isdir(os.path.join(d, "objects")):
                kinds = subprocess.run(["git", "--git-dir", d, "cat-file", "--batch-all-objects", "--batch-check"],
                                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.decode()
                found += [line for line in kinds.splitlines() if " blob " in line]
        return found

    def test_gate_reads_no_file_of_the_pull_request(self):
        # The gate holds the token that writes statuses: commits and trees only, as on the other
        # boards.  The board ranked by source tokens gets a judge job that counts (count: true).
        good = self.pull_request({"proof-tokens/FLT/A.lean": "theorem a : True := .intro -- shorter\n", ME: meta("Me")})
        code, out, gate, gh = self.gate(*good)
        self.assertEqual((code, out["go"], gate["kind"]), (0, "true", "go"))
        self.assertEqual(json.loads(out["matrix"]), [{"board": "tokens", "dir": "proof-tokens", "current_score": "100",
                                                      "artifact": "submission-export-tokens", "count": "true",
                                                      "counter": "false", "lines": "false", "built": "true",
                                                      "opened": "2026-12-20T09:00:00Z"}])
        self.assertNotIn("tokens", gate["boards"]["tokens"])
        work = os.path.join(self.tmp, sorted(d for d in os.listdir(self.tmp) if d.startswith("gate"))[-1])
        self.assertEqual(self.blobs_under(work), [])
        # waiting for approval: the answer needs no file content either
        code, out, gate, gh = self.gate(*good, conclusion="action_required", tokens_record=8)
        self.assertEqual((code, out["go"], out["matrix"], gate["kind"]), (0, "false", "[]", "awaiting-approval"))
        self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])
        # a failed build (the build workflow refuses a token directory before building): a judge
        # job counts proof-tokens/ again, without an export, so that the comment gives the count
        both = self.pull_request({"proof/FLT/A.lean": "-- 7\n", "proof-tokens/FLT/A.lean": "theorem a : True := trivial -- 7\n",
                                  ME: meta("Me")})
        code, out, gate, gh = self.gate(*both, conclusion="failure")
        self.assertEqual((code, out["go"], gate["kind"], gate["details"]), (0, "true", "build-failed", "failure"))
        self.assertEqual([(m["board"], m["count"], m["built"], m["artifact"]) for m in json.loads(out["matrix"])],
                         [("tokens", "true", "false", "")])
        self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])
        code, out, gate, _ = self.gate(*both)
        self.assertEqual([(m["board"], m["count"]) for m in json.loads(out["matrix"])], [("main", "false"), ("tokens", "true")])
        # a failed build of proof/ alone: nothing to count
        main_only = self.pull_request({"proof/FLT/A.lean": "-- 8\n", ME: meta("Me")})
        code, out, gate, _ = self.gate(*main_only, conclusion="failure")
        self.assertEqual((out["go"], out["matrix"], gate["kind"]), ("false", "[]", "build-failed"))
        # no record of the board yet, or proof-tokens/ on main is not the record: nothing to compare with
        self.assertEqual(self.gate(*good, conclusion="failure", records=["main", "axioms"])[1]["go"], "false")
        self.assertEqual(self.gate(*good, conclusion="failure", stale=["tokens"])[1]["go"], "false")
        self.assertEqual(self.gate(*good, stale=["tokens"])[2]["kind"], "not-current")
        self.assertEqual(self.gate(*good, records=["main", "axioms"])[2]["kind"], "error")

    def source_tokens(self, sha, tokens_record=100, limits=None):
        """fltci.py source-tokens as the judge job runs it: the API's listing of the trees (with
        sizes) from the local repository, the files fetched from it.  Returns (exit, outputs, report)."""
        routes = store_routes([record("tokens", 0, tokens_record, SHA_B)])
        root = self.run_git(self.origin, "ls-tree", sha)
        routes["repos/%s/git/trees/%s" % (REPO, sha)] = {"tree": [
            {"path": line.split("\t")[1], "type": line.split()[1], "sha": line.split()[2]} for line in root.splitlines()]}
        tree = self.run_git(self.origin, "rev-parse", sha + ":proof-tokens")
        listing = self.run_git(self.origin, "ls-tree", "-r", "-l", tree)
        entries = []
        for line in listing.splitlines():
            meta_, path = line.split("\t")
            mode, kind, oid, size = meta_.split()
            entries.append({"path": path, "mode": mode, "type": kind, "sha": oid, "size": int(size)})
        routes["repos/%s/git/trees/%s?recursive=1" % (REPO, tree)] = {"tree": entries, "truncated": False}
        self.fake(routes)
        work = os.path.join(self.tmp, "st%d" % len(os.listdir(self.tmp)))
        saved = F.source_limits
        if limits:
            F.source_limits = lambda: dict(saved(), **limits)
        try:
            code, text = self.quiet(F.main, ["source-tokens", "--board", "tokens", "--head", sha, "--work", work])
        finally:
            F.source_limits = saved
        report = json.load(open(os.path.join(work, "report.json"))) if os.path.exists(os.path.join(work, "report.json")) else None
        return code, self.outputs(text), report, work

    def test_the_judge_job_counts_the_source_tokens(self):
        # The tiny proof of these tests: "import FLT.A" (2 tokens) and "theorem a : True := ..." (6).
        number, sha = self.pull_request({"proof-tokens/FLT/A.lean": "theorem a : True := .intro -- shorter\n",
                                         "proof/FLT/A.lean": "-- not fetched\n", ME: meta("Me")})
        code, out, report, work = self.source_tokens(sha)
        self.assertEqual((code, out["judge"], out["tokens"]), (0, "true", "8"))
        self.assertEqual((report["tokens"], report["ok"], report["current_record"], report["problem"]), (8, True, 100, None))
        # only the Lean files of proof-tokens/ were fetched
        lean = {line.split()[2] for line in self.run_git(self.origin, "ls-tree", "-r", sha, "--", "proof-tokens").splitlines()
                if line.endswith(".lean")}
        self.assertEqual({line.split()[0] for line in self.blobs_under(work)}, lean)
        # not fewer than the record
        code, out, report, _ = self.source_tokens(sha, tokens_record=8)
        self.assertEqual((code, out["judge"], report["tokens"]), (0, "false", 8))
        # the rules of the board
        bad = self.pull_request({"proof-tokens/FLT/A.lean": "theorem a : True := by\n  aesop\n", ME: meta("Me")})
        code, out, report, _ = self.source_tokens(bad[1])
        self.assertEqual((code, out["judge"], report["ok"], report["counts"]), (0, "false", False, {"vocabulary": 1}))
        self.assertEqual(report["violations"][0]["word"], "aesop")
        # over the source limits of judge/config.json, seen in the listing: no file is fetched
        for limits in ({"max_file_bytes": 30}, {"max_total_bytes": 40}, {"max_files": 1}):
            code, out, report, work = self.source_tokens(sha, limits=limits)
            self.assertEqual((code, out["judge"], report["tokens"]), (0, "false", None), limits)
            self.assertIn("the limit is", report["problem"])
            self.assertEqual(self.blobs_under(work), [])
        # the verdicts: judge.py decides from the report without an export
        for (s, rec), want in (((sha, 8), "not-a-record"), ((bad[1], 100), "invalid"), ((sha, 100), "error")):
            _, _, _, work = self.source_tokens(s, tokens_record=rec)
            p = subprocess.run([sys.executable, "-I", os.path.join(GITHUB, "..", "judge", "judge.py"), "verify",
                                "--board", "tokens", "--export", os.path.join(work, "none.ndjson"), "--base-table",
                                os.path.join(work, "none.table"), "--current-record", str(rec), "--token-report",
                                os.path.join(work, "report.json"), "--out", os.path.join(work, "verdict")],
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            v = json.load(open(os.path.join(work, "verdict", "verdict.json")))
            self.assertEqual(v["verdict"], want, p.stdout.decode())
            if want == "invalid":
                self.assertTrue(any("aesop" in r for r in v["reasons"]), v["reasons"])
            if want == "error":                                     # fewer tokens, but there is no export here
                self.assertEqual(v["tokens"], 8)

    # What judge/lines/measure.py does (judge/tests/test_lines.py tests the real one), for a counter that says that a file
    # has one line for each line, and a token for each word.  It leaves its environment and its files for the test.
    MEASURE = """import json, os, sys
a = dict(zip(sys.argv[1::2], sys.argv[2::2]))
files = {os.path.relpath(os.path.join(d, f), a["--proof"]): open(os.path.join(d, f)).read() for d, _, fs in os.walk(a["--proof"]) for f in fs}
json.dump({"env": dict(os.environ), "files": files, "args": a}, open(a["--out"] + ".seen", "w"))
bad = [{"rule": "command", "file": f, "line": 1, "word": "notation", "message": "::error::not permitted"} for f, t in files.items() if "notation" in t]
if any("broken" in t for t in files.values()):
    print("::error::the counter failed"); sys.exit(2)
problem = "it took too long" if any("slow" in t for t in files.values()) else None
json.dump({"board": a["--board"], "ok": not bad and not problem, "problem": None, "lines": None if problem else sum(t.count("\\n") for t in files.values()),
           "tokens": None if problem else sum(len(t.split()) for t in files.values()), "violations": bad,
           "counts": {"command": len(bad)} if bad else {}, "error": problem, "counter": {"name": "x", "seconds": 1, "peak_memory_mb": 1},
           "config_sha256": "0" * 64}, open(a["--out"], "w"))
"""

    def lines_job(self, command, args, no_rise=False, routes=None, work=None, token=""):
        """fltci.py fetch-lines, source-lines or line-check with that measure.py.  Returns (exit, outputs, text, WORK)."""
        stub, work = os.path.join(self.tmp, "measure.py"), work or os.path.join(self.tmp, "ln%d" % len(os.listdir(self.tmp)))
        with open(stub, "w") as f:
            f.write(self.MEASURE)
        saved = F.MEASURE_LINES, F.BOARD_CONFIG["lines"]
        F.MEASURE_LINES, F.BOARD_CONFIG["lines"] = stub, dict(saved[1], tokens_must_not_rise=no_rise)
        kept = {k: os.environ.pop(k, None) for k in ("GH_TOKEN", "GITHUB_TOKEN")}
        if token:
            os.environ["GH_TOKEN"] = token
        try:
            self.fake(routes or {})
            code, text = self.quiet(F.main, [command, "--board", "lines", "--work", work] + args
                                    + ([] if command == "fetch-lines" else ["--base", "/base", "--counter", "/counter"]))
        finally:
            F.MEASURE_LINES, F.BOARD_CONFIG["lines"] = saved
            os.environ.pop("GH_TOKEN", None)
            os.environ.update({k: v for k, v in kept.items() if v is not None})
        return code, self.outputs(text), text, work

    def tree_routes(self, sha, directory):
        """The API's listings that fetch_board_files reads, from the local repository."""
        listing = lambda *a: [line.split("\t") for line in self.run_git(self.origin, "ls-tree", *a).splitlines()]
        tree = self.run_git(self.origin, "rev-parse", sha + ":" + directory)
        entries = []
        for meta_, path in listing("-r", "-l", tree):
            mode, kind, oid, size = meta_.split()
            entries.append({"path": path, "mode": mode, "type": kind, "sha": oid, "size": int(size)})
        return {"repos/%s/git/trees/%s" % (REPO, sha): {"tree": [{"path": p, "type": m.split()[1], "sha": m.split()[2]} for m, p in listing(sha)]},
                "repos/%s/git/trees/%s?recursive=1" % (REPO, tree): {"tree": entries, "truncated": False}}

    def source_lines(self, sha, lines_record=100, **kw):
        routes = dict(store_routes([record("lines", 0, lines_record, SHA_B)]), **self.tree_routes(sha, "proof-lines"))
        code, out, text, work = self.lines_job("fetch-lines", ["--head", sha], routes=routes, token="secret", **kw)
        self.assertEqual((code, out), (0, {}), text)
        self.assertFalse(os.path.exists(os.path.join(work, "report.json")))
        # the next step has no token, and nothing to ask GitHub for
        code, out, text, work = self.lines_job("source-lines", [], work=work, **kw)
        path = os.path.join(work, "report.json")
        return code, out, F.read_json(path) if os.path.exists(path) else None, text, work

    def verdict_of(self, report, *more, current="100"):
        """The verdict of the real judge.py for a report, without an export."""
        out = os.path.join(self.tmp, "vd%d" % len(os.listdir(self.tmp)))
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--board", "lines", "--export", "none", "--base-table",
                            "none", "--current-record", current, "--current-tokens", "1000", "--line-report", report, "--out", out] + list(more),
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertTrue(os.path.exists(os.path.join(out, "verdict.json")), p.stdout.decode())
        return F.read_json(os.path.join(out, "verdict.json"))["verdict"]

    def test_the_judge_job_counts_the_lines(self):
        # Two files, of one line each here: "import FLT.A" and "theorem a : True := .intro -- shorter".
        number, sha = self.pull_request({"proof-lines/FLT/A.lean": "theorem a : True := .intro -- shorter\n",
                                         "proof/FLT/A.lean": "-- not fetched\n", ME: meta("Me")})
        code, out, report, text, work = self.source_lines(sha)
        self.assertEqual((code, out), (0, {"judge": "true", "lines": "2", "current_tokens": ""}), text)
        self.assertEqual((report["lines"], report["tokens"], report["ok"]), (2, 10, True))
        # it sees the Lean files of proof-lines/ and nothing else, and no token
        seen = F.read_json(os.path.join(work, "measured.json.seen"))
        self.assertEqual(sorted(seen["files"]), ["FLT.lean", "FLT/A.lean"])
        self.assertEqual({k: seen["args"][k] for k in ("--board", "--base", "--counter")}, {"--board": "lines", "--base": "/base", "--counter": "/counter"})
        self.assertFalse([k for k in seen["env"] if "TOKEN" in k or "GITHUB" in k], seen["env"])
        lean = {line.split()[2] for line in self.run_git(self.origin, "ls-tree", "-r", sha, "--", "proof-lines").splitlines() if line.endswith(".lean")}
        self.assertEqual({line.split()[0] for line in self.blobs_under(work)}, lean)
        self.assertEqual(self.verdict_of(os.path.join(work, "report.json")), "error")                   # good, but there is no export
        # not fewer than the record; fewer lines, and as many tokens as the record (20 for 2 lines, 30 for 3)
        for rec, no_rise, judge, needle in ((2, False, "false", "not strictly fewer"), (3, False, "true", "fewer than the record 3"),
                                              (3, True, "true", "fewer than the record 3")):
            code, out, report, text, work = self.source_lines(sha, lines_record=rec, no_rise=no_rise)
            self.assertEqual((code, out["judge"], out["current_tokens"]), (0, judge, "30" if no_rise else ""), text)
            self.assertIn(needle, text)
        self.assertEqual(self.verdict_of(os.path.join(work, "report.json"), current="2"), "not-a-record")
        # 10 tokens a line in the record; as many are permitted, and more are not
        for words, judge in ((24, "true"), (25, "false")):
            equal = self.pull_request({"proof-lines/FLT/A.lean": "theorem a : True := .intro " + "- " * (words - 2) + "\n", ME: meta("Me")})[1]
            code, out, report, text, _ = self.source_lines(equal, lines_record=3, no_rise=True)
            self.assertEqual((report["tokens"] - words, out["judge"]), (6, judge), text)
        long = self.pull_request({"proof-lines/FLT/A.lean": "theorem a : True := .intro " + "-- " * 30 + "\n", ME: meta("Me")})
        code, out, report, text, _ = self.source_lines(long[1], lines_record=3, no_rise=True)
        self.assertEqual((code, out["judge"], out["current_tokens"], report["ok"]), (0, "false", "30", True))
        self.assertIn("It has 38 tokens, and the current record 30", text)
        self.assertEqual(self.source_lines(long[1], lines_record=3)[1]["judge"], "true")               # without the condition
        # the rules of the board: invalid; a limit that was reached: an error, and no score.  Neither needs an export
        for body, needle, verdict in (("notation\n", "  | command: FLT/A.lean:1: notation: ::error::not permitted", "invalid"), ("slow\n", "it took too long", "error")):
            code, out, report, text, work = self.source_lines(self.pull_request({"proof-lines/FLT/A.lean": body, ME: meta("Me")})[1])
            self.assertEqual((code, out["judge"], report["ok"]), (0, "false", False), text)
            self.assertIn(needle, text)
            self.assertNotIn("\n::error::", text)                               # untrusted lines are indented
            self.assertEqual(self.verdict_of(os.path.join(work, "report.json")), verdict)
        # something is missing on the machine: no report, so no verdict
        code, out, report, text, work = self.source_lines(self.pull_request({"proof-lines/FLT/A.lean": "broken\n", ME: meta("Me")})[1])
        self.assertEqual((code, out, report), (1, {}, None))
        self.assertIn("could not be counted (exit 2)", text)

    def test_the_files_that_are_measured(self):
        # Paths are checked before anything is written; a file that is not permitted is a problem of the submission.
        for path in ("Other.lean", "FLT/a b.lean", "FLT/a.b.lean"):
            sha = self.pull_request({"proof-lines/" + path: "theorem b : True := .intro\n", ME: meta("Me")})[1]
            code, out, report, text, work = self.source_lines(sha)
            self.assertEqual((code, out["judge"], report["lines"], report["ok"]), (0, "false", None, False), path)
            self.assertIn("is not a file that a submission may contain", report["problem"])
            self.assertEqual(self.verdict_of(os.path.join(work, "report.json")), "invalid")
            self.assertFalse(os.path.exists(os.path.join(work, "measured.json.seen")))
        saved = F.source_limits
        F.source_limits = lambda: dict(saved(), max_file_bytes=20)
        try:
            code, out, report, text, work = self.source_lines(sha)
        finally:
            F.source_limits = saved
        self.assertEqual((code, out["judge"], report["lines"]), (0, "false", None))
        self.assertIn("the limit is", report["problem"])
        self.assertEqual(self.blobs_under(work), [])
        # no record 0: an error, and nothing is counted
        routes = dict(store_routes([record("main", 0, 100)]), **self.tree_routes(sha, "proof-lines"))
        code, out, text, work = self.lines_job("fetch-lines", ["--head", sha], routes=routes, token="secret")
        self.assertEqual((code, out), (1, {}))
        self.assertIn("has no record yet", text)
        for args in (["fetch-lines", "--head", sha], ["source-lines", "--base", "b", "--counter", "c"]):
            code, text = self.quiet(F.main, args + ["--board", "tokens", "--work", os.path.join(self.tmp, "no")])
            self.assertEqual(code, 1); self.assertIn("is not ranked by lines", text)

    def test_the_counter_has_no_token(self):
        # The counter reads hostile files.  The step that runs it refuses to start with a token in its environment.
        sha = self.pull_request({"proof-lines/FLT/A.lean": "theorem b : True := .intro\n", ME: meta("Me")})[1]
        routes = dict(store_routes([record("lines", 0, 100, SHA_B)]), **self.tree_routes(sha, "proof-lines"))
        work = self.lines_job("fetch-lines", ["--head", sha], routes=routes, token="secret")[3]
        code, out, text, _ = self.lines_job("source-lines", [], work=work, token="secret")
        self.assertEqual((code, out), (1, {}))
        self.assertIn("must not have a token", text)
        self.assertEqual(sorted(os.listdir(work)), ["fetched.json", "files", "files.git"])
        self.assertEqual(self.lines_job("source-lines", [], work=work)[1]["judge"], "true")
        flows = workflows()
        for name, id_ in (("judge.yml", "judge"), ("record-board.yml", "publish"), ("build.yml", "build")):
            one = step(job(flows[name], id_), "Lines and the rules of their board" if id_ == "build" else "Count the lines")
            self.assertNotIn("TOKEN", one); self.assertNotIn("github.token", one); self.assertNotIn("secrets", one)

    def test_the_advisory_check_of_the_lines(self):
        # build.yml, in the job that builds the directory: the same refusal before the build, without a token
        proof = os.path.join(self.tmp, "proof-lines")
        os.makedirs(proof)
        saved = F.public_record
        try:
            for body, current, no_rise, want, needle in (
                    ("a b\n", record("lines", 3, 2), False, 0, "1 lines, fewer than the record 2"),
                    ("a b\n", record("lines", 3, 1), False, 1, "::error::Not built: Lines of code: 1 lines, not fewer than the record 1"),
                    ("a b\n", None, False, 0, "could not be read here"), ("a notation\n", None, False, 1, "breaks the rules"),
                    ("slow\n", record("lines", 3, 2), False, 0, "could not be counted: it took too long"), ("broken\n", None, False, 1, "could not be counted (exit 2)"),
                    ("a " * 20 + "\n", record("lines", 3, 2), True, 0, "1 lines, fewer than the record 2"),
                    ("a " * 21 + "\n", record("lines", 3, 2), True, 1, "21 tokens, more than the 20 of the record"),
                    ("a " * 20 + "\n", record("lines", 3, 2), False, 0, "1 lines, fewer than the record 2")):
                F.public_record = lambda repo, board, current=current: current
                with open(os.path.join(proof, "FLT.lean"), "w") as f:
                    f.write(body)
                code, out, text, work = self.lines_job("line-check", ["--proof", proof], no_rise=no_rise)
                self.assertEqual(code, want, text)
                self.assertIn(needle, text)
        finally:
            F.public_record = saved

    def test_flttokens_runs_with_an_empty_environment_and_limits(self):
        fake = os.path.join(self.tmp, "fake_flttokens.py")
        with open(fake, "w") as f:
            f.write("import json, os, resource, sys\n"
                    "out = sys.argv[sys.argv.index('--json') + 1]\n"
                    "json.dump({'total': 5, 'ok': True, 'env': dict(os.environ),\n"
                    "           'as': resource.getrlimit(resource.RLIMIT_AS)[0],\n"
                    "           'cpu': resource.getrlimit(resource.RLIMIT_CPU)[0]}, open(out, 'w'))\n")
        saved = F.FLTTOKENS
        F.FLTTOKENS = fake
        os.environ["GH_TOKEN"] = "secret"
        try:
            report = F.token_report(self.tmp, SHA_A, "tokens", os.path.join(self.tmp, "t"))
            got = json.load(open(os.path.join(self.tmp, "t", "tokens-check.json")))
            self.assertEqual((report["tokens"], report["ok"]), (5, True))
            self.assertEqual({k: v for k, v in got["env"].items() if k != "LC_CTYPE"}, {})      # not even PATH
            self.assertEqual((got["as"], got["cpu"]), (F.TOKENS_MEMORY, F.TOKENS_SECONDS))
            # exit 2: the files are refused; exit 3 (git failed, an internal error) or a crash: an error
            with open(fake, "w") as f:
                f.write("import sys\nsys.stderr.write('flttokens: too large\\n')\nsys.exit(2)\n")
            self.assertEqual(F.token_report(self.tmp, SHA_A, "tokens", os.path.join(self.tmp, "t"))["problem"],
                             "flttokens: too large")
            for body in ("import sys\nsys.exit(3)\n", "raise MemoryError\n", "import os\nos.kill(os.getpid(), 9)\n"):
                with open(fake, "w") as f:
                    f.write(body)
                with self.assertRaises(F.Fail):
                    F.token_report(self.tmp, SHA_A, "tokens", os.path.join(self.tmp, "t"))
        finally:
            F.FLTTOKENS = saved

    def test_the_advisory_check_before_the_build(self):
        # build.yml, first job: the same refusal, without a token (the record comes from the public release)
        saved = F.public_current_record
        try:
            for files, current, want, needle in (
                    ({"proof-tokens/FLT/A.lean": "theorem a : True := .intro\n"}, 100, 0, "8 tokens, fewer than the record 100"),
                    ({"proof-tokens/FLT/A.lean": "theorem a : True := .intro\n"}, 8, 1, "not fewer than the record 8"),
                    ({"proof-tokens/FLT/A.lean": "theorem a : True := .intro\n"}, None, 0, "could not be read here"),
                    ({"proof-tokens/FLT/A.lean": "theorem a : True := by\n  aesop\n"}, None, 1, "breaks the rules"),
                    ({"proof/FLT/A.lean": "theorem a : True := by\n  aesop\n"}, 8, 0, "No directory of a board ranked")):
                F.public_current_record = lambda repo, board, current=current: current
                number, sha = self.pull_request(dict(files, **{ME: meta("Me")}))
                pr_git = os.path.join(self.tmp, "tc%d.git" % number)
                base, _ = F.fetch_pr_objects(REPO, number, sha, "main", pr_git)
                code, text = self.quiet(F.main, ["token-check", "--head", sha, "--merge-base", base, "--pr-git-dir", pr_git,
                                                 "--git-dir", os.path.join(self.tmp, "tk%d.git" % number)])
                self.assertEqual(code, want, text)
                self.assertIn(needle, text)
                if want:
                    self.assertIn("::error::Not built: Source tokens:", text)
                    self.assertNotIn("\n::error::tactic", text)               # untrusted lines are indented
        finally:
            F.public_current_record = saved

    def test_gate_refuses_other_paths_whatever_the_build_says(self):
        bad = self.pull_request({"proof/FLT/A.lean": "-- x\n", ".github/workflows/submission.yml": "evil\n",
                                 ME: "{}\n"})
        for conclusion in ("success", "action_required", "failure"):
            code, out, gate, gh = self.gate(*bad, conclusion=conclusion)
            self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", "1", "paths"), conclusion)
            self.assertIn("may not touch", gate["details"])
            self.assertEqual(out["matrix"], "[]")
        gone = self.pull_request({ME: "{}\n"}, remove=["proof-axioms"])
        self.assertEqual(self.gate(*gone)[2]["kind"], "paths")

    def test_gate_refuses_a_submission_without_its_own_metadata_file(self):
        # The author of these pull requests is "me": the messages name the file required.
        for files, needle in (({"proof/FLT/A.lean": "-- x\n"}, "this pull request must add or update " + ME),
                              ({"proof/FLT/A.lean": "-- x\n", "submission.json": "{}\n"}, "Put the metadata in " + ME),
                              ({"proof/FLT/A.lean": "-- x\n", ME: "{}\n", "submissions/you.json": "{}\n"}, "exactly one"),
                              ({"submission.json": "{}\n"}, "Put the metadata in " + ME)):
            number, sha = self.pull_request(files)
            code, out, gate, gh = self.gate(number, sha)
            self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", str(number), "paths"), files)
            self.assertIn(needle, gate["details"])
            state, description, text = F.outcome(gate, {})
            self.assertEqual(state, "failure")
            self.assertIn("submissions/YOUR-GITHUB-LOGIN.json", text)
            self.assertIn(needle, text)                     # the reason reaches the comment

    def test_gate_requires_the_metadata_file_named_after_the_author(self):
        # The login comes from the API's record of the pull request, not from anything in it.
        lean = {"proof/FLT/A.lean": "-- n\n"}
        mine = self.pull_request(dict(lean, **{ME: meta("Me")}))
        for login in ("me", "Me", "ME"):                             # GitHub logins ignore letter case
            self.assertEqual(self.gate(*mine, login=login)[2]["kind"], "go", login)
        upper = self.pull_request(dict(lean, **{"submissions/ME.json": meta("Me")}))
        self.assertEqual(self.gate(*upper)[2]["kind"], "go")
        code, out, gate, gh = self.gate(*mine, login="weiwensangsang")
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", str(mine[0]), "paths"))
        self.assertIn("the metadata file of this pull request must be submissions/weiwensangsang.json", gate["details"])
        self.assertEqual(gh.sent("repos/%s/statuses/" % REPO), [])                     # nothing else happened
        state, description, text = F.outcome(gate, {})
        self.assertEqual(state, "failure")
        self.assertIn("must be submissions/weiwensangsang.json", text)                 # it reaches the comment
        # the file of another contestant, with or without a change of a proof
        for files in (dict(lean, **{"submissions/first.json": meta("Me")}), {"submissions/first.json": meta("Me")}):
            code, out, gate, _ = self.gate(*self.pull_request(files))
            self.assertEqual(gate["kind"], "paths", files)
            self.assertIn("must be %s or submissions/me.TAG.json (named after the GitHub login of its author), "
                          "not submissions/first.json" % ME, gate["details"])
        # ... which its owner may update
        own = self.pull_request(dict(lean, **{"submissions/first.json": meta("First")}))
        self.assertEqual(self.gate(*own, login="First")[2]["kind"], "go")
        # a file of one's own with a tag, so that two pull requests of one author need not share a file
        tagged = self.pull_request(dict(lean, **{"submissions/me.axioms.json": meta("Me")}))
        for login in ("me", "ME"):
            self.assertEqual(self.gate(*tagged, login=login)[2]["kind"], "go", login)
        code, out, gate, _ = self.gate(*tagged, login="m")                 # a login that is only a prefix
        self.assertEqual(gate["kind"], "paths")
        self.assertIn("must be submissions/m.json or submissions/m.TAG.json", gate["details"])
        for name, needle in (("submissions/me.a.b.json", "not a permitted name"), ("submissions/me.json.json", "not a permitted name"),
                             ("submissions/me..json", "not a permitted name"), ("submissions/mee.t.json", "must be " + ME)):
            code, out, gate, _ = self.gate(*self.pull_request(dict(lean, **{name: meta("Me")})))
            self.assertEqual(gate["kind"], "paths", name)
            self.assertIn(needle, gate["details"])
        # an account whose login cannot name a file cannot submit
        for login in ("dependabot[bot]", "", None):
            code, out, gate, _ = self.gate(*mine, login=login)
            self.assertEqual((code, gate["kind"]), (0, "paths"), login)
            self.assertIn("cannot be the LOGIN of submissions/LOGIN.json", gate["details"])

    def test_gate_ignores_a_superseded_build(self):
        number, old = self.pull_request({"proof/FLT/A.lean": "-- 1\n"})
        self.commit({"proof/FLT/A.lean": "-- 2\n"}, "more")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/pull/%d/head" % number)
        code, out, gate, _ = self.gate(number, old)                      # the API still lists the old head
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", "", "none"))
        os.environ.update(HEAD_SHA=SHA_C, RUN_ID="5", RUN_CONCLUSION="success", DEFAULT_BRANCH="main")
        self.fake({}, default=[])                                        # no pull request has this head
        code, text = self.quiet(F.main, ["gate", "--work", os.path.join(self.tmp, "g")])
        self.assertEqual((code, self.outputs(text)["pr"]), (0, ""))

    def extract(self, git_dir, sha, directory="proof", metadata=None):
        """judge/check_source.py --extract, as the workflows run it.  Returns (exit status, output, DEST)."""
        dest = os.path.join(self.tmp, "x%d" % len(os.listdir(self.tmp)))
        p = subprocess.run([sys.executable, "-I", CHECK_SOURCE, "--repo", git_dir, "--proof-dir", directory,
                            "--extract", sha, dest] + (["--metadata", metadata] if metadata else []),
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return p.returncode, p.stdout.decode(), dest

    def read(self, dest, name):
        with open(os.path.join(dest, name)) as f:
            return f.read()

    def files_of(self, dest):
        return sorted(os.path.relpath(os.path.join(d, f), dest) for d, _, fs in os.walk(dest) for f in fs)

    def test_extract_writes_only_the_permitted_files_of_one_directory(self):
        base = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        number, sha = self.pull_request({"proof-axioms/FLT/B.lean": "-- b\n", ME: meta("Me"), "judge/evil.py": "x\n"})
        git_dir = os.path.join(self.tmp, "src.git")
        F.fetch_commit_objects(REPO, sha, git_dir, base)
        for directory, expect in (("proof", ["FLT.lean", "FLT/A.lean", "lakefile.toml"]),
                                  ("proof-axioms", ["FLT.lean", "FLT/A.lean", "FLT/B.lean", "lakefile.toml"])):
            code, text, dest = self.extract(git_dir, sha, directory, base)
            self.assertEqual(code, 0, text)
            # the metadata file is written under a fixed name, whatever it is called
            self.assertEqual(self.files_of(dest), sorted([directory + "/" + e for e in expect] + ["submission.json"]))
            self.assertEqual(self.read(dest, "submission.json"), meta("Me"))
        code, text, dest = self.extract(git_dir, sha, "proof", "none")
        self.assertEqual((code, "submission.json" in self.files_of(dest)), (0, False), text)
        # what the metadata file says is checked where it is read, under its own name
        number, sha = self.pull_request({"proof/FLT/A.lean": "-- c\n", ME: '{"submitter": "Me"}\n'})
        git_dir = os.path.join(self.tmp, "src2.git")
        F.fetch_commit_objects(REPO, sha, git_dir, base)
        code, text, dest = self.extract(git_dir, sha, "proof", base)
        self.assertEqual(code, 1)
        self.assertIn(ME + " must have exactly the fields", text)
        with self.assertRaises(F.Fail):
            F.fetch_commit_objects(REPO, SHA_A, os.path.join(self.tmp, "none.git"))
        for bad in ("main", "HEAD~1", "", "submissions/me.json", SHA_A[:39]):
            with self.assertRaises(F.Fail):
                F.fetch_commit_objects(REPO, sha, os.path.join(self.tmp, "bad.git"), bad)
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "bad.git")))

    def test_the_metadata_of_a_commit_of_main(self):
        # record.yml: the one file under submissions/ in which the commit differs from its first parent
        record = self.merge({"proof/FLT/A.lean": "-- record\n", "submissions/winner.json": meta("W 1")})
        later = self.merge({"README.md": "maintenance\n"})
        again = self.merge({"proof-axioms/FLT/A.lean": "-- record 2\n", "submissions/winner.json": meta("W 2")})
        both = self.merge({"submissions/a.json": meta("A"), "submissions/b.json": meta("B")})
        gone = self.merge({}, remove=["submissions/a.json"])
        tagged = self.merge({"proof-tokens/FLT/A.lean": "-- record 3\n", "submissions/winner.tokens.json": meta("W 3")})

        def metadata(sha, how=None):
            git_dir = os.path.join(self.tmp, "c%d.git" % len(os.listdir(self.tmp)))
            code, _ = self.quiet(F.main, ["commit-objects", "--sha", sha, "--git-dir", git_dir]
                                 + (["--metadata", how] if how else []))
            self.assertEqual(code, 0)
            code, text, dest = self.extract(git_dir, sha, "proof", how)
            return code, text, self.read(dest, "submission.json") if "submission.json" in self.files_of(dest) else None

        for how in (None, "parent"):
            code, text, found = metadata(record, how)
            self.assertEqual((code, found), (0, meta("W 1")), text)
            self.assertIn("metadata: submissions/winner.json", text)
        self.assertEqual(metadata(again)[::2], (0, meta("W 2")))                 # a file that existed, modified
        code, text, found = metadata(tagged)                                     # a tagged file of the same author
        self.assertEqual((code, found), (0, meta("W 3")), text)
        self.assertIn("metadata: submissions/winner.tokens.json", text)
        code, text, found = metadata(later)                                      # a commit that is no submission
        self.assertEqual((code, found), (1, None))
        self.assertIn("no file under submissions/ is added or changed", text)
        self.assertIn("relative to its first parent " + record[:12], text)
        self.assertEqual(metadata(later, "none")[::2], (0, None))                # verifying needs none
        code, text, found = metadata(both)
        self.assertEqual((code, found), (1, None))
        self.assertIn("exactly one file under submissions/", text)
        code, text, found = metadata(gone)
        self.assertEqual((code, found), (1, None))
        self.assertIn("may not delete or rename", text)
        # fetched without the parent, the commit cannot say what it changed
        alone = os.path.join(self.tmp, "alone.git")
        F.fetch_commit_objects(REPO, record, alone, "none")
        code, text, _ = self.extract(alone, record, "proof", "parent")
        self.assertEqual(code, 1)
        self.assertIn("has no parent in this repository", text)

    def test_a_record_merged_after_main_moved_in_other_files(self):
        # The new normal: a pull request judged against main at M is merged after main has moved on in
        # other files (a record of another board with its contestant's metadata, a maintenance commit).
        # The squash merge leaves proof/ exactly as judged, and record.yml publishes it: the plan sees
        # a candidate of main only, and the metadata is found relative to the first parent, which is
        # not M.
        m = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        number, head = self.pull_request({"proof/FLT/A.lean": "-- judged\n", "proof/FLT/B.lean": "-- b\n",
                                          "proof/FLT.lean": "import FLT.A\nimport FLT.B\n", ME: meta("Me")})
        axioms = self.merge({"proof-axioms/FLT/A.lean": "-- axioms record\n", "submissions/other.json": meta("O")})
        later = self.merge({"judge/x.py": "x\n", "site/y.js": "y\n", "README.md": "r2\n"})
        tree = self.run_git(self.origin, "merge-tree", "--write-tree", later, head)      # what a squash merge makes
        merged = self.run_git(self.origin, "commit-tree", tree, "-p", later, "-m", "Shorter (#%d)" % number)
        self.run_git(self.origin, "update-ref", "refs/heads/main", merged)

        def rev(commit, path):
            return self.run_git(self.origin, "rev-parse", "%s:%s" % (commit, path))

        self.assertEqual(rev(merged, "proof"), rev(head, "proof"))                     # the tree that was judged
        self.assertEqual(rev(merged, "proof-axioms"), rev(axioms, "proof-axioms"))     # the record of axioms
        self.assertNotEqual(rev(later, "submissions"), rev(m, "submissions"))
        # record.yml, plan, and record-board.yml, plan
        routes = store_routes([record("main", 0, 100, m), record("axioms", 0, 500, axioms), record("tokens", 0, 1000, m)])
        routes["repos/%s/commits/%s/pulls?per_page=100" % (REPO, merged)] = [
            {"number": number, "merged_at": "x", "merge_commit_sha": merged}]
        os.environ.update(GITHUB_SHA=merged, GITHUB_REF="refs/heads/main", DEFAULT_BRANCH="main",
                          GITHUB_EVENT_NAME="push", RUNNER_TEMP=self.tmp)
        self.fake(routes)
        code, text = self.quiet(F.main, ["plan-record"])
        self.assertEqual(code, 0, text)
        self.assertEqual(json.loads(self.outputs(text)["boards"]), [{"board": "main", "commit": merged}])
        os.environ.update(BOARD="main", COMMIT=merged, RUNNER_TEMP=os.path.join(self.tmp, "plan-board"))
        code, text = self.quiet(F.main, ["plan-board"])
        out = self.outputs(text)
        self.assertEqual(code, 0, text)
        self.assertEqual((out["mode"], out["metadata"], out["pull_request"], out["entry"]),
                         ("candidate", "parent", str(number), "2"))        # base and axioms are entries 0 and 1
        self.assertEqual(json.loads(out["builds"]), [{"dir": "proof", "artifact": "record-export-main",
                                                      "metadata": "parent", "board": "main"}])
        # the build and the publish job: the files of proof/ as judged, and the metadata of the submission
        git_dir = os.path.join(self.tmp, "merged.git")
        F.fetch_commit_objects(REPO, merged, git_dir, "parent")
        code, text, dest = self.extract(git_dir, merged, "proof", "parent")
        self.assertEqual(code, 0, text)
        self.assertIn("metadata: " + ME, text)
        self.assertEqual(self.read(dest, "submission.json"), meta("Me"))
        self.assertEqual(self.read(dest, "proof/FLT/A.lean"), "-- judged\n")
        self.assertEqual(sorted(f for f in self.files_of(dest) if f.startswith("proof/FLT")),
                         ["proof/FLT.lean", "proof/FLT/A.lean", "proof/FLT/B.lean"])

    def mark(self, listing, statuses=None, comments=None, broken=None):
        """fltci.py mark-stale on the local repositories.  listing: the API's open pull requests;
        statuses and comments: what the API has already for a head commit and a pull request;
        broken: {pull request: the error of the API when its status is written}.  Returns (exit,
        output, fake)."""
        os.environ.update(DEFAULT_BRANCH="main", GITHUB_REF="refs/heads/main")
        routes = {}
        for page in range(0, max(1, len(listing)), 100):
            routes["repos/%s/pulls?state=open&base=main&per_page=100&page=%d" % (REPO, page // 100 + 1)] = listing[page:page + 100]
        for p in listing:
            n, sha = p["number"], p["head"]["sha"]
            routes["repos/%s/commits/%s/status" % (REPO, sha)] = (statuses or {}).get(sha, {"state": "pending", "statuses": []})
            routes["repos/%s/issues/%d/comments?per_page=100&page=1" % (REPO, n)] = (comments or {}).get(n, [])
            routes["POST repos/%s/statuses/%s" % (REPO, sha)] = F.Fail(broken[n]) if n in (broken or {}) else {}
            routes["POST repos/%s/issues/%d/comments" % (REPO, n)] = {}
            routes["PATCH repos/%s/issues/comments/%d" % (REPO, 9000 + n)] = {}
        gh = self.fake(routes)
        work = os.path.join(self.tmp, "mark%d" % len(os.listdir(self.tmp)))
        code, text = self.quiet(F.main, ["mark-stale", "--work", work])
        self.assertEqual(self.blobs_under(work), [])                       # commits and trees only
        return code, text, gh

    def written(self, gh):
        """{head commit: the statuses written, pull request number: the comments written} from the
        calls of the fake (the comment of pull request N, if there is one, has the id 9000 + N)."""
        out = {}
        for path, body in gh.sent("repos/%s/" % REPO):
            kind, what = path.split("/")[3:5]
            if kind == "issues" and what == "comments":
                what = str(int(path.split("/")[5]) - 9000)
            out.setdefault(what, []).append(body)
        return out

    def test_the_marker(self):
        hostile = dict(title="$(touch /tmp/pwned) ::error::x\n[skip ci]", ref="; rm -rf ~ #\n::warning::")
        main_only = self.pull_request({"proof/FLT/A.lean": "-- 1\n", ME: meta("Me")})
        axioms_only = self.pull_request({"proof-axioms/FLT/A.lean": "-- 2\n", ME: meta("Me")})
        both = self.pull_request({"proof/FLT/A.lean": "-- 3\n", "proof-axioms/FLT/A.lean": "-- 3\n", ME: meta("Me")})
        metadata_only = self.pull_request({ME: meta("Me")})
        maintenance = self.pull_request({"judge/x.py": "x\n"})
        tokens_only = self.pull_request({"proof-tokens/FLT/A.lean": "-- 6\n", ME: meta("Me")})
        prs = [main_only, axioms_only, both, metadata_only, maintenance, tokens_only]
        listing = [pull(n, sha, **hostile) for n, sha in prs]
        # nothing has changed yet: nothing to mark, and nothing is read but the listing
        code, text, gh = self.mark(listing)
        self.assertEqual((code, gh.sent("repos/%s/" % REPO)), (0, []))
        self.assertEqual([a[3] for a, _ in gh.calls], ["repos/%s/pulls?state=open&base=main&per_page=100&page=1" % REPO])
        self.assertIn("current 6, not current 0", text)
        # a maintenance commit and a record of tokens: only the pull request on tokens
        self.merge({"judge/y.py": "y\n", "site/z.js": "z\n"})
        self.merge({"proof-tokens/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O")})
        code, text, gh = self.mark(listing)
        self.assertEqual(sorted(self.written(gh)), sorted([tokens_only[1], str(tokens_only[0])]))
        # a record of main: the pull requests on main, whatever else they change, and no other
        self.merge({"proof/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O 2")})
        code, text, gh = self.mark(listing)
        self.assertEqual(code, 0)
        written = self.written(gh)
        self.assertEqual(sorted(written), sorted([main_only[1], both[1], tokens_only[1], str(main_only[0]),
                                                  str(both[0]), str(tokens_only[0])]))
        self.assertEqual(written[main_only[1]], [{"state": "failure", "context": "FLTspeedrun judge",
                                                  "description": "main changed proof/ after this branch was last "
                                                                 "updated: merge main and push",
                                                  "target_url": "https://github.com/owner/repo/actions/runs/77"}])
        self.assertEqual(written[both[1]][0]["description"],
                         "main changed proof/ after this branch was last updated: merge main and push")
        note = written[str(main_only[0])][0]["body"]
        self.assertTrue(note.startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START))
        self.assertIn("This note is about commit %s." % main_only[1], note)
        for word in ("pwned", "rm -rf", "::warning::", "skip ci"):            # the listing is data
            self.assertNotIn(word, text)
            self.assertNotIn(word, json.dumps(written))
        # Again, with what the first run wrote now on GitHub: nothing is written twice.
        marked = {sha: {"state": "failure", "statuses": [dict(written[sha][0], state="failure")]}
                  for sha in (main_only[1], both[1], tokens_only[1])}
        comments = {n: [{"id": 9000 + n, "user": {"login": "github-actions[bot]"}, "body": written[str(n)][0]["body"]}]
                    for n in (main_only[0], both[0], tokens_only[0])}
        code, text, gh = self.mark(listing, marked, comments)
        self.assertEqual((code, gh.sent("repos/%s/" % REPO)), (0, []))
        self.assertIn("already marked", text)
        # The judge's comment gets the note at its top, its verdict kept below; a comment of somebody
        # else with the marker is not touched.  A note for proof/ only becomes one for both directories.
        judged = (F.COMMENT_MARKER + "\n\n**Bytes above Mathlib** (%sproof/%s)\n\n## FLTspeedrun judge, board main: "
                  "new record\n\nfile <!-- /fltspeedrun-stale --> name\n\nCommit x." % (F.TICK, F.TICK))
        theirs = {"id": 1, "user": {"login": "mallory"}, "body": F.COMMENT_MARKER + " mine"}
        comments = {main_only[0]: [theirs, {"id": 9000 + main_only[0], "user": {"login": "github-actions[bot]"}, "body": judged}]}
        code, text, gh = self.mark(listing, marked, comments)
        self.assertNotIn("repos/%s/issues/comments/1" % REPO, [p for p, _ in gh.sent("repos/%s/issues/" % REPO)])
        (path, body), = [x for x in gh.sent("repos/%s/issues/" % REPO) if x[0].endswith("/%d" % (9000 + main_only[0]))]
        self.assertTrue(body["body"].startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START))
        self.assertTrue(body["body"].endswith("\n\n" + judged[len(F.COMMENT_MARKER):].lstrip("\n")))
        self.merge({"proof-axioms/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O 3")})
        comments = {both[0]: [{"id": 9000 + both[0], "user": {"login": "github-actions[bot]"},
                               "body": F.with_stale_block(judged, F.stale_block(["main"], "main", both[1]))}]}
        code, text, gh = self.mark(listing, marked, comments)
        new = dict(self.written(gh))
        self.assertEqual(new[both[1]][0]["description"],
                         "main changed proof/ and proof-axioms/ after this branch was last updated: merge main and push")
        body = new[str(both[0])][0]["body"]
        self.assertEqual(body.count(F.STALE_START), 1)
        self.assertIn("has changed %sproof/%s and %sproof-axioms/%s since" % ((F.TICK,) * 4), body)
        self.assertTrue(body.endswith(judged[len(F.COMMENT_MARKER):].lstrip("\n")))
        self.assertEqual(new[axioms_only[1]][0]["description"],
                         "main changed proof-axioms/ after this branch was last updated: merge main and push")

    def test_the_marker_goes_on_after_a_failure(self):
        prs = [self.pull_request({"proof/FLT/A.lean": "-- %d\n" % i, ME: meta("Me")}) for i in range(3)]
        self.merge({"proof/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O")})
        # #2 cannot be marked, #9 is listed but has no head (closed meanwhile), and #3 moved on after
        # the listing (its new judgment checks it): the others are marked, and the run fails at the end
        listing = [pull(n, sha) for n, sha in prs] + [pull(9, SHA_C)]
        listing[2] = pull(3, SHA_A)
        code, text, gh = self.mark(listing, broken={2: "gh api failed: HTTP 500"})
        self.assertEqual(code, 1)
        # (the status of #2 was tried, and its comment was not written)
        self.assertEqual(sorted(self.written(gh)), sorted([prs[0][1], prs[1][1], "1"]))
        self.assertIn("#2: FAILED", text)
        self.assertIn("#9: FAILED: its head could not be fetched", text)
        self.assertIn("#3: its head moved after the listing", text)
        self.assertIn("2 pull request(s) could not be checked or marked (#2, #9)", text)
        # with the API's rate limit reached, the rest is left for the next run
        code, text, gh = self.mark([pull(n, sha) for n, sha in prs],
                                   broken={1: "gh api failed: HTTP 403: API rate limit exceeded for installation"})
        self.assertEqual((code, sorted(self.written(gh))), (1, [prs[0][1]]))            # tried, and nothing after it
        self.assertIn("the remaining pull requests are left for the next run", text)
        self.assertIn("3 pull request(s) could not be checked or marked (#1, #2, #3)", text)
        # zero open pull requests
        code, text, gh = self.mark([])
        self.assertEqual((code, gh.sent("repos/%s/" % REPO)), (0, []))
        self.assertIn("0 open pull request(s) into main", text)

    def test_the_marker_with_many_pull_requests(self):
        # 150 heads, made with plumbing in the origin: one in three on main (proof/), the others on
        # proof-axioms/ or only on submissions/.  Then a record of main: exactly the first third is marked.
        base = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        index = os.path.join(self.tmp, "index")
        heads, on_main = [], []
        for i in range(150):
            d = ("proof", "proof-axioms", "submissions")[i % 3]
            blob = subprocess.run(["git", "--git-dir", self.origin, "hash-object", "-w", "--stdin"],
                                  input=("-- %d\n" % i).encode(), stdout=subprocess.PIPE, check=True).stdout.decode().strip()
            e = dict(os.environ, GIT_INDEX_FILE=index, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org",
                     GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.org")
            subprocess.run(["git", "--git-dir", self.origin, "read-tree", base], env=e, check=True)
            path = "submissions/p%d.json" % i if d == "submissions" else d + "/FLT/A.lean"
            subprocess.run(["git", "--git-dir", self.origin, "update-index", "--add", "--cacheinfo", "100644,%s,%s" % (blob, path)],
                           env=e, check=True)
            tree = subprocess.run(["git", "--git-dir", self.origin, "write-tree"], env=e, stdout=subprocess.PIPE,
                                  check=True).stdout.decode().strip()
            sha = subprocess.run(["git", "--git-dir", self.origin, "commit-tree", tree, "-p", base, "-m", "pr %d" % i], env=e,
                                 stdout=subprocess.PIPE, check=True).stdout.decode().strip()
            self.run_git(self.origin, "update-ref", "refs/pull/%d/head" % (100 + i), sha)
            heads.append((100 + i, sha))
            if d == "proof":
                on_main.append((100 + i, sha))
        self.merge({"proof/FLT/B.lean": "-- record\n", "submissions/other.json": meta("O")})
        listing = [pull(n, sha) for n, sha in reversed(heads)]               # the API lists the newest first
        code, text, gh = self.mark(listing)
        self.assertEqual(code, 0, text[-500:])
        self.assertIn("150 open pull request(s)", text)
        self.assertIn("current 100, not current 50 (newly marked 50)", text)
        written = self.written(gh)
        self.assertEqual(sorted(k for k in written if len(k) == 40), sorted(sha for _, sha in on_main))
        self.assertEqual(sorted(int(k) for k in written if len(k) < 40), [n for n, _ in on_main])
        # the order of the work is the order of the pull requests, oldest first
        marked = [int(line.split(":")[0][1:]) for line in text.splitlines() if line.startswith("#")]
        self.assertEqual(marked, sorted(marked))
        # the API: two pages of listing, then per stale pull request one status read and one comment
        # read, one status and one comment written; nothing for the 100 that are current
        self.assertEqual(len(gh.calls), 2 + 50 * 4)

    def test_the_metadata_of_a_commit_in_the_old_layout(self):
        # The first records were made from commits with one shared submission.json at the top of
        # the tree.  Such a commit is still read as it was: the file is its metadata, whether or
        # not the commit changed it.
        self.run_git(self.wt, "checkout", "-q", "--orphan", "old")
        files = {"README.md": "r\n", "submission.json": meta("Old 1")}
        for d in F.BOARDS.values():
            files.update({d + "/" + name: text for name, text in self.PROOF.items()})
        self.run_git(self.wt, "rm", "-q", "-r", "--cached", "submissions")
        os.remove(os.path.join(self.wt, "submissions", "first.json"))
        seed = self.commit(files, "seed 0")
        record = self.commit({"proof/FLT/A.lean": "-- old record\n", "submission.json": meta("Old 2")}, "record")
        fix = self.commit({"README.md": "fixed\n"}, "maintenance")
        self.run_git(self.wt, "push", "-q", "origin", "HEAD:refs/heads/old")
        for sha, want in ((seed, meta("Old 1")), (record, meta("Old 2")), (fix, meta("Old 2"))):
            git_dir = os.path.join(self.tmp, "o%d.git" % len(os.listdir(self.tmp)))
            F.fetch_commit_objects(REPO, sha, git_dir)
            code, text, dest = self.extract(git_dir, sha)
            self.assertEqual(code, 0, text)
            self.assertIn("metadata: submission.json", text)
            self.assertEqual(self.read(dest, "submission.json"), want)
            self.assertEqual([f for f in self.files_of(dest) if not f.startswith("proof/")], ["submission.json"])


# ------------------------------------------------------------------------------ record store

class Records(Base):
    def test_an_unreadable_release_is_named(self):
        for body in (b"not json", b"\xff\xfe", json.dumps([1]).encode(), json.dumps({"record": 0, "source": 3}).encode()):
            routes = store_routes([record("main", 0, 100)])
            routes["repos/%s/releases/assets/%d" % (REPO, ASSET_IDS["main"])] = body
            self.fake(routes)
            with self.assertRaises(F.Fail) as cm:
                F.read_records(REPO, "main")
            self.assertIn("main-0000", str(cm.exception), body)
        routes = store_routes([record("main", 0, 100)])
        routes["repos/%s/releases/assets/%d" % (REPO, ASSET_IDS["main"])] = F.Fail("gh api failed: HTTP 502")
        self.fake(routes)
        with self.assertRaises(F.Fail) as cm:
            F.entry_for(REPO, SHA_C, three_commits())
        self.assertIn("release main-0000: record.json cannot be downloaded", str(cm.exception))

    def test_records_are_read_from_their_public_addresses(self):
        # curl is a stand-in that knows some addresses; the API is asked only for what it did not deliver
        records = [record("main", n, 100 - n, SHA_A, entry=n) for n in range(7)]
        routes = store_routes(records)
        address = "https://github.com/%s/releases/download/%s/record.json"
        for r, rel in zip(records, routes["repos/%s/releases?per_page=100&page=1" % REPO]):
            rel["assets"][0].update(browser_download_url=address % (REPO, rel["tag_name"]),
                                    digest="sha256:" + hashlib.sha256(json.dumps(r).encode()).hexdigest())
        routes["repos/%s/releases?per_page=100&page=1" % REPO][3]["assets"][0]["browser_download_url"] = "https://evil.example/x"
        # 0 and 4 arrive; 1 is an error page, 2 is too large, 3 has another address; 5 is another record of the
        # same length, 6 the right one with a blank more
        served = {address % (REPO, "main-0000"): json.dumps(records[0]), address % (REPO, "main-0001"): "<html>",
                  address % (REPO, "main-0002"): " " * (F.MAX_RECORD_JSON + 1), address % (REPO, "main-0004"): json.dumps(records[4]),
                  address % (REPO, "main-0005"): json.dumps(dict(records[5], score=11)),
                  address % (REPO, "main-0006"): json.dumps(records[6]) + " "}
        self.assertEqual(len(served[address % (REPO, "main-0005")]), len(json.dumps(records[5])))
        bin_dir = os.path.join(self.tmp, "bin")
        os.makedirs(bin_dir)
        with open(os.path.join(self.tmp, "served.json"), "w") as f:
            json.dump(served, f)
        with open(os.path.join(bin_dir, "curl"), "w") as f:
            f.write("#!%s\nimport json, sys\nserved = json.load(open(%r))\na = sys.argv\nopen(%r, 'a').write(' '.join(a[1:]) + '\\n')\n"
                    "for i, x in enumerate(a):\n    if x == '--output' and a[i + 2] in served:\n"
                    "        open(a[i + 1], 'w').write(served[a[i + 2]])\nsys.exit(22)\n"
                    % (sys.executable, os.path.join(self.tmp, "served.json"), os.path.join(self.tmp, "curl.log")))
        os.chmod(os.path.join(bin_dir, "curl"), 0o755)
        os.environ.update(PATH=bin_dir + os.pathsep + os.environ["PATH"], RUNNER_TEMP=self.tmp)
        saved, F._downloaded = F._downloaded, {}
        try:
            gh = self.fake(routes)
            for again in range(2):
                self.assertEqual([r["score"] for r in F.read_records(REPO, "main")], [100, 99, 98, 97, 96, 95, 94])
            asked = [a[-1].rsplit("/", 1)[1] for a, _ in gh.calls if "/assets/" in a[-1]]
            self.assertEqual(asked, ["501", "502", "503", "505", "506"] * 2)   # the other two were downloaded, once
            with open(os.path.join(self.tmp, "curl.log")) as f:
                first, second = f.read().splitlines()
            self.assertNotIn("evil.example", first + second)
            self.assertNotIn("main-0000", second)
            for option in ("--proto =https", "--fail", "--max-filesize %d" % F.MAX_RECORD_JSON):
                self.assertIn(option, first)
        finally:
            F._downloaded = saved

    def test_a_record_must_be_the_file_of_the_listing(self):
        # also when it comes from the API: the threshold and the entry numbers are read from it
        routes = store_routes([record("main", 0, 100, SHA_A, entry=0)])
        asset = routes["repos/%s/releases?per_page=100&page=1" % REPO][0]["assets"][0]
        raw = json.dumps(record("main", 0, 100, SHA_A, entry=0)).encode()
        for change, ok in (({}, True), ({"size": len(raw)}, True), ({"size": len(raw) + 1}, False),
                           ({"digest": "sha256:" + hashlib.sha256(raw).hexdigest()}, True), ({"digest": None}, True),
                           ({"digest": "sha256:" + "0" * 64}, False), ({"digest": "sha256:"}, False)):
            asset.clear()
            asset.update({"id": 500, "name": "record.json", "size": None}, **change)
            self.fake(routes)
            if ok:
                self.assertEqual(F.read_records(REPO, "main")[0]["score"], 100)
            else:
                with self.assertRaisesRegex(F.Fail, "release main-0000: what was downloaded is not its record.json"):
                    F.read_records(REPO, "main")

    def test_each_board_has_its_own_numbering(self):
        routes = store_routes([record("main", 1, 90), record("main", 0, 100), record("axioms", 0, 500)])
        routes["repos/%s/releases?per_page=100&page=1" % REPO] += [release("main", 2, draft=True),
                                                                    release("axioms", 1, prerelease=True)]
        self.fake(routes)
        self.assertEqual([r["score"] for r in F.read_records(REPO, "main")], [100, 90])
        self.assertEqual([r["score"] for r in F.read_records(REPO, "axioms")], [500])     # ranked by "total"
        self.assertEqual(F.read_records(REPO, "main", last=1)[0]["record"], 1)
        out = os.path.join(self.tmp, "records")
        code, text = self.quiet(F.main, ["records", "--out", out])
        self.assertEqual((code, self.outputs(text)),
                         (0, {"count": "3", "ready": "true", "main": "2", "axioms": "1", "tokens": "0", "cost": "0",
                              "lines": "0"}))
        self.assertEqual(sorted(os.listdir(out)), ["axioms", "main"])         # no directory for a board without records
        self.assertEqual(sorted(os.listdir(os.path.join(out, "main"))), ["0000.json", "0001.json"])
        self.assertEqual(os.listdir(os.path.join(out, "axioms")), ["0000.json"])
        # a board ranked by source tokens reads its records the same way
        self.fake(store_routes([record("main", 0, 100), record("tokens", 0, 2121001), record("tokens", 1, 1514035)]))
        self.assertEqual([r["score"] for r in F.read_records(REPO, "tokens")], [2121001, 1514035])
        # and so does the board ranked by the checking cost, which is in no other place of the record
        routes = store_routes([record("main", 0, 100), record("cost", 0, 1909160063232), record("cost", 1, 1809156712345)])
        self.fake(routes)
        self.assertEqual([r["score"] for r in F.read_records(REPO, "cost")], [1909160063232, 1809156712345])
        good = record("cost", 1, 1809156712345)
        for bad in (dict(good, cost=None), dict(good, cost=5), dict(good, cost={}), dict(good, cost=[5]),
                    dict(good, cost={"instructions": "5"}), dict(good, cost={"instructions": 0}),
                    dict(good, cost={"instructions": True}), dict(good, cost={"instructions": 5.0})):
            routes["repos/%s/releases/assets/1101" % REPO] = bad
            self.fake(routes)
            with self.assertRaises(F.Fail, msg=bad["cost"]):
                F.read_records(REPO, "cost")
        # the board ranked by lines; its tokens are read for the condition that they fall as well
        routes = store_routes([record("lines", 0, 89356), record("lines", 1, 80000)])
        self.fake(routes)
        self.assertEqual([(r["score"], r["tokens"]) for r in F.read_records(REPO, "lines")], [(89356, 893560), (80000, 800000)])
        good = record("lines", 1, 80000)
        no_tokens = dict(good, source={"commit": SHA_A})
        for bad in (dict(good, lines=None), dict(good, lines=5), dict(good, lines={}), dict(good, lines={"lines": "5"}),
                    dict(good, source={"commit": SHA_A, "tokens": 0}), dict(good, source={"commit": SHA_A, "tokens": "7"})):
            routes["repos/%s/releases/assets/1301" % REPO] = bad
            self.fake(routes)
            with self.assertRaises(F.Fail, msg=str(bad)):
                F.read_records(REPO, "lines")
        routes["repos/%s/releases/assets/1301" % REPO] = no_tokens
        self.fake(routes)
        with self.assertRaises(F.Fail):
            F.read_records(REPO, "lines")
        saved = F.BOARD_CONFIG["lines"]
        F.BOARD_CONFIG["lines"] = dict(saved, tokens_must_not_rise=False)
        try:
            self.assertEqual(F.read_records(REPO, "lines", last=1)[0]["tokens"], None)
        finally:
            F.BOARD_CONFIG["lines"] = saved

    def test_gaps_and_mismatches_are_errors(self):
        self.fake(store_routes([record("main", 0, 100), record("main", 2, 80)]))
        with self.assertRaises(F.Fail):
            F.read_records(REPO, "main")
        self.assertEqual(F.read_records(REPO, "axioms"), [])
        routes = store_routes([record("main", 0, 100)])
        good = record("main", 0, 100)
        for bad in (record("main", 5, 100), record("axioms", 0, 100), dict(good, score="1"), dict(good, score=True),
                    dict(good, score=0), dict(good, source={"commit": "x"}), dict(good, export={"sha256": "x"})):
            routes["repos/%s/releases/assets/500" % REPO] = bad
            self.fake(routes)
            with self.assertRaises(F.Fail):
                F.read_records(REPO, "main")

    def test_empty_store(self):
        self.fake({"repos/%s/releases?per_page=100&page=1" % REPO: []})
        out = os.path.join(self.tmp, "records")
        code, text = self.quiet(F.main, ["records", "--out", out])
        self.assertEqual((code, self.outputs(text)["ready"]), (0, "false"))
        self.assertEqual(os.listdir(out), [])
        # The page shows every board that has a record: a board just added, without records yet,
        # is left out and does not stop the page of the others.
        self.fake(store_routes([record("main", 0, 100), record("axioms", 0, 500)]))
        code, text = self.quiet(F.main, ["records", "--out", os.path.join(self.tmp, "r2")])
        self.assertEqual((self.outputs(text)["ready"], self.outputs(text)["tokens"]), ("true", "0"))
        self.assertEqual(sorted(os.listdir(os.path.join(self.tmp, "r2"))), ["axioms", "main"])


# ------------------------------------------------------------------------------ verdicts and reports

class Verdicts(Base):
    # The gate found the pull request current: proof/ on main (commit B) is t1, as at its merge base.
    GATE = {"kind": "go", "pr": 7, "head_sha": SHA_A, "build_run": 5, "merge_base": SHA_B, "base_tip": SHA_B,
            "details": "", "default_branch": "main", "submitted": "2026-12-21T10:00:05Z",
            "changed": ["main"], "base_trees": {"main": "t1"},
            "boards": {"main": {"dir": "proof", "artifact": "submission-export-main",
                                "current_score": 100, "current_record": 3}}}
    BOTH = dict(GATE, changed=["main", "axioms"], base_trees={"main": "t1", "axioms": "a1"},
                boards=dict(GATE["boards"], axioms={"dir": "proof-axioms", "current_score": 500,
                                                    "artifact": "submission-export-axioms",
                                                    "current_record": 0}))
    STALE_MAIN = "main changed proof/ after this branch was last updated: merge main and push"

    def test_only_a_well_formed_record_is_a_pass(self):
        self.assertEqual(F.summarize_verdict(verdict("record", 5), "main"),
                         {"status": "record", "score": 5, "sha256": HEX, "largest": None})
        self.assertEqual(F.summarize_verdict(verdict("not-a-record", 99, largest_record=95), "main")["largest"], 95)
        self.assertEqual(F.summarize_verdict(verdict("invalid", None, None), "main")["status"], "invalid")
        one_failed = [{"name": "Lean kernel", "result": "pass"}, {"name": "nanoda", "result": "timeout"}]
        for bad in ({}, [], verdict("accepted", 5), verdict("Record", 5), verdict("record", None),
                    verdict("record", "5"), verdict("record", True), verdict("record", -1),
                    verdict("record", 5, None), verdict("record", 5, "zz"), verdict("record", 5, schema=1),
                    verdict("record", 5, valid=False), verdict("record", 5, record="true"),
                    verdict("invalid", 5, record=True), verdict("not-a-record", 5, valid=True),
                    verdict("record", 5, kernels=[]), verdict("record", 5, kernels=one_failed),
                    verdict("record", 5, board="axioms"), verdict("record", 5, board="other"),
                    verdict("record", 5, largest_record="9"), verdict("record", 5, largest_record=True),
                    verdict("record", 5, largest_record=-1),
                    {"status": "record", "score": 5}):
            with self.assertRaises(F.Fail):
                F.summarize_verdict(bad, "main")

    def test_a_record_of_the_checking_cost_has_a_count(self):
        n = 1311256721542
        good = verdict("record", n, board="cost", instructions=n)
        self.assertEqual(F.summarize_verdict(good, "cost")["score"], n)
        for bad in (verdict("record", n, board="cost"), dict(good, instructions=None), dict(good, instructions=n - 1),
                    dict(good, score=n - 1), dict(good, instructions=str(n)), dict(good, score=None, instructions=None)):
            with self.assertRaises(F.Fail):
                F.summarize_verdict(bad, "cost")
        for status in ("invalid", "error", "not-a-record"):            # without a count: never a record
            got = F.summarize_verdict(verdict(status, None, board="cost", instructions=None), "cost")
            self.assertEqual((got["status"], got["score"]), (status, None))
            gate = dict(self.GATE, boards={"cost": {"dir": "proof-cost", "artifact": "x", "current_score": 1602451006588,
                                                    "current_record": 0}})
            self.assertNotEqual(F.outcome(gate, {"cost": (got, "")})[0], "success")

    def test_a_record_of_lines_has_a_count(self):
        good = verdict("record", 80000, board="lines", lines=80000, tokens=900000)
        self.assertEqual(F.summarize_verdict(good, "lines")["score"], 80000)
        for bad in (verdict("record", 80000, board="lines"), dict(good, lines=None), dict(good, lines=79999), dict(good, score=79999),
                    dict(good, lines="80000")):
            with self.assertRaises(F.Fail):
                F.summarize_verdict(bad, "lines")
        # nothing was built because the build workflow refused the directory: the comment gives the count
        boards = {"lines": {"dir": "proof-lines", "artifact": "", "current_score": 80000, "current_record": 0}}
        gate = dict(self.GATE, kind="build-failed", details="failure", boards=boards)
        got = F.summarize_verdict(verdict("not-a-record", 80000, board="lines", lines=80000), "lines")
        self.assertEqual(F.outcome(gate, {"lines": (got, "")})[:2], ("failure", "Not built: lines not a record (80,000)"))

    def test_status_for_every_outcome(self):
        def v(status, score=90):
            return ({"status": status, "score": score, "sha256": HEX}, "report")

        def gate(kind, **kw):
            return dict(self.GATE, kind=kind, **kw)

        expect = [(gate("go"), {"main": v("record")}, "success"),
                  (gate("go"), {"main": v("not-a-record", 100)}, "failure"),
                  (gate("go"), {"main": v("not-a-record", None)}, "failure"),
                  (gate("go"), {"main": v("invalid")}, "failure"), (gate("go"), {"main": v("error")}, "error"),
                  (gate("go"), {}, "error"), (gate("go"), {"axioms": v("record")}, "error"),
                  (gate("paths", details="x"), {}, "failure"), (gate("no-proof"), {}, "failure"),
                  (gate("build-failed", details="failure"), {}, "failure"),
                  (gate("awaiting-approval"), {}, "pending"), (gate("not-current", details="proof/"), {}, "error"),
                  (gate("stale", stale=["main"], details="proof/"), {}, "failure"),
                  (gate("stale", stale=["main"], details="proof/"), {"main": v("record")}, "failure"),
                  (gate("error"), {"main": v("record")}, "error"), (gate("paths"), {"main": v("record")}, "failure"),
                  (gate("go", boards={}), {"main": v("record")}, "error")]
        states = []
        for g, verdicts, state in expect:
            got = F.outcome(g, verdicts)
            states.append(got[0])
            self.assertEqual(got[0], state, (g["kind"], verdicts))
            self.assertLessEqual(len(got[1]), 140)
        self.assertEqual(states.count("success"), 1)

    def test_every_changed_board_must_be_a_record(self):
        def v(status, score):
            return ({"status": status, "score": score, "sha256": HEX}, "report on " + status)

        cases = [({"main": v("record", 90), "axioms": v("record", 450)}, "success"),
                 ({"main": v("record", 90), "axioms": v("not-a-record", 500)}, "failure"),
                 ({"main": v("invalid", None), "axioms": v("record", 450)}, "failure"),
                 ({"main": v("record", 90)}, "error"),                   # no verdict for the other board
                 ({"main": v("not-a-record", 100)}, "failure"),
                 ({"main": v("record", 90), "axioms": v("error", None)}, "error")]
        for verdicts, state in cases:
            got = F.outcome(self.BOTH, verdicts)
            self.assertEqual(got[0], state, verdicts)
            self.assertLessEqual(len(got[1]), 140)
            self.assertEqual(got[2].count("---"), 1)                     # one section per judged board
            self.assertLess(got[2].index("Bytes above Mathlib"), got[2].index("Bytes from the axioms"))
        three = dict(self.BOTH, boards=dict(self.BOTH["boards"], tokens={"dir": "proof-tokens", "current_score": 1046985,
                                                                        "artifact": "submission-export-tokens",
                                                                        "current_record": 8, "tokens": 1046983}))
        for verdicts, state in (({"main": v("record", 90), "axioms": v("record", 450), "tokens": v("record", 1046983)},
                                 "success"),
                                ({"main": v("record", 90), "axioms": v("record", 450), "tokens": v("not-a-record", 1046985)},
                                 "failure"),
                                ({"main": v("record", 90), "axioms": v("record", 450)}, "error")):
            got = F.outcome(three, verdicts)
            self.assertEqual(got[0], state, verdicts)
            self.assertLessEqual(len(got[1]), 140)
            self.assertEqual(got[2].count("---"), 2)
            self.assertIn("**Source tokens** (%sproof-tokens/%s)" % (F.TICK, F.TICK), got[2])
        big = {"main": v("record", 33900000), "axioms": v("record", 158000000)}
        boards = {"main": dict(self.BOTH["boards"]["main"], current_score=33920067),
                  "axioms": dict(self.BOTH["boards"]["axioms"], current_score=158727714)}
        self.assertLessEqual(len(F.outcome(dict(self.BOTH, boards=boards), big)[1]), 140)

    def test_no_count_of_the_lines_is_explained(self):
        # The counter reached a limit: an error, and the comment has the judge's report.  On the other boards it has not.
        boards = {b: {"dir": F.BOARDS[b], "artifact": "x", "current_score": 100, "current_record": 0} for b in ("lines", "main")}
        for board, shown in (("lines", True), ("main", False)):
            gate = dict(self.GATE, boards={board: boards[board]})
            v = {"status": "error", "score": None, "sha256": None}
            state, line, text = F.outcome(gate, {board: (v, "OAI/A.lean takes more than 120 s to count")})
            self.assertEqual((state, line), ("error", "No verdict: %s: no verdict" % board))
            self.assertEqual("takes more than 120 s" in text, shown, text)

    def test_the_status_line_of_a_record(self):
        # The maintainer's merge tool reads this line: its form is fixed.
        gate = dict(self.GATE, boards={"main": dict(self.GATE["boards"]["main"], current_score=13810345)})
        for more in ({}, {"largest": 13741293}):
            v = dict({"status": "record", "score": 13790961, "sha256": HEX}, **more)
            self.assertEqual(F.outcome(gate, {"main": (v, "")})[:2],
                             ("success", "Valid: main 13,790,961 (record 13,810,345)"))

    def test_too_small_an_improvement(self):
        records = {"main": 13810345, "axioms": 35111861, "tokens": 590266}
        largest = {"main": 13741293, "axioms": 34936301, "tokens": 587314}
        small = {"main": 13790961, "axioms": 35111860, "tokens": 587315}
        big = {"main": 13000000, "axioms": 33000000, "tokens": 500000}

        def line(scores, kind="go"):
            boards = {b: {"dir": F.BOARDS[b], "artifact": "x", "current_record": 1, "current_score": records[b]} for b in scores}
            return F.outcome(dict(self.GATE, kind=kind, details="failure", boards=boards), {
                b: ({"status": "record" if s <= largest[b] else "not-a-record", "score": s, "sha256": HEX, "largest": largest[b]},
                    "report") for b, s in scores.items()})

        self.assertEqual(line({"main": small["main"]})[:2], (
            "failure", "Not accepted: main only 19,384 (0.140%) smaller, needs 13,741,293 or less; small gains can be collected"))
        self.assertEqual(line({"axioms": small["axioms"]})[1], "Not accepted: axioms only 1 (0.0000028%) smaller, "
                         "needs 34,936,301 or less; small gains can be collected")
        self.assertEqual(line({"tokens": small["tokens"]})[1], "Not accepted: tokens only 2,951 (0.499%) smaller, "
                         "needs 587,314 or less; small gains can be collected")
        self.assertEqual(line({"tokens": records["tokens"]})[1], "Not accepted: tokens not a record (590,266)")
        # Several boards: as much as fits into the 140 characters of GitHub, and never a number cut in the middle.
        self.assertEqual(line({"main": small["main"], "tokens": small["tokens"]})[1], "Not accepted: main only 19,384 (0.140%) "
                         "smaller, needs 13,741,293 or less; tokens only 2,951 (0.499%) smaller, needs 587,314 or less")
        self.assertEqual(line(dict(small))[1], "Not accepted: main not a record (13,810,345); axioms not a record "
                         "(35,111,861); tokens not a record (590,266)")
        for main in (small, big):
            for axioms in (small, big):
                for tokens in (small, big):
                    state, text, _ = line({"main": main["main"], "axioms": axioms["axioms"], "tokens": tokens["tokens"]})
                    self.assertEqual(state, "success" if main is axioms is tokens is big else "failure")
                    self.assertLessEqual(len(text), 140)
        # Four boards with long numbers: without the word "record", and what is needed is in the comment.
        records["cost"], largest["cost"] = 1602451006588, 1594438751555
        small["cost"], big["cost"] = 1602000000000, 1311256721542
        self.assertEqual(line(dict(big))[:2], ("success", "Valid: main 13,000,000 < 13,810,345; axioms 33,000,000 < 35,111,861; "
                                               "tokens 500,000 < 590,266; cost 1,311,256,721,542 < 1,602,451,006,588"))
        self.assertEqual(line(dict(big, main=small["main"]))[:2], (
            "failure", "Not accepted: main not a record; axioms 33,000,000 < 35,111,861; tokens 500,000 < 590,266; "
            "cost 1,311,256,721,542 < 1,602,451,006,588"))
        self.assertEqual(line({"cost": small["cost"]})[1], "Not accepted: cost only 451,006,588 (0.028%) smaller, needs "
                         "1,594,438,751,555 or less; small gains can be collected")
        # All five: without the records, if it is too long with them.
        records["lines"], largest["lines"], small["lines"], big["lines"] = 89356, 88909, 89000, 80000
        self.assertEqual(line(dict(big))[:2], ("success", "Valid: main 13,000,000; axioms 33,000,000; tokens 500,000; cost 1,311,256,721,542; lines 80,000"))
        self.assertEqual(line({b: n for b, n in big.items() if b != "cost"})[1], "Valid: main 13,000,000 < 13,810,345; axioms 33,000,000 < 35,111,861; "
                         "tokens 500,000 < 590,266; lines 80,000 < 89,356")
        for choice in range(32):
            scores = {b: (small if choice >> k & 1 else big)[b] for k, b in enumerate(F.BOARDS)}
            state, text, _ = line(scores)
            self.assertEqual(state, "success" if choice == 0 else "failure")
            self.assertLessEqual(len(text), 140)
        # The build workflow does not refuse too small an improvement (token_refusal), so after a failed
        # build it is not the reason: the build itself failed.
        self.assertEqual(line({"tokens": small["tokens"]}, kind="build-failed")[:2], ("failure", "The build did not succeed"))

    def test_untrusted_text_is_inert(self):
        nasty = ("@admin <script>x</script>\n" + chr(96) * 3 + "\n[a](http://e) #1\x1b[31m\x00" + chr(0x202E)
                 + "\n" + "y" * 500)
        block = F.plain_block(nasty)
        self.assertTrue(all(line.startswith("    ") for line in block.splitlines()))
        self.assertNotIn("\x1b", block)
        self.assertNotIn(chr(0x202E), block)
        self.assertTrue(all(len(line) <= 164 for line in block.splitlines()))
        self.assertEqual(len(F.plain_block("a\n" * 1000).splitlines()), 41)
        tamed = F.tame("thanks @someone and a@b.c\x07", limit=1000)
        self.assertNotIn("@someone", tamed)
        self.assertNotIn("\x07", tamed)
        self.assertLess(len(F.tame("x" * 5000, limit=100)), 200)
        self.assertEqual(F.plain_inline("proof/, <b>@x</b>"), "proof/, ?b??x?/b?")

    def report(self, gate, routes, verdicts=None):
        """Run the report with the given verdict.json per board (None: the judge job left nothing)."""
        os.environ["GATE"] = json.dumps(gate)
        gh = self.fake(routes)
        saved = F.read_artifact_members

        def members(repo, run_id, name, wanted, work):
            v = (verdicts or {}).get(name[len("verdict-"):])
            self.assertEqual(run_id, 77)
            if v is None:
                return None
            return {"verdict.json": json.dumps(v).encode(), "verdict.md": b"Score 90. cc @everyone"}

        F.read_artifact_members = members
        try:
            code, _ = self.quiet(F.main, ["report", "--work", os.path.join(self.tmp, "r")])
        finally:
            F.read_artifact_members = saved
        return gh, code

    def routes(self, head=SHA_A, comments=(), title="t", tip=SHA_B, **on_main):
        """The API as the report sees it.  tip: the tip of main when the report looks; on_main: the
        trees of its proof directories, if not those of the merge base (t1, a1, k1)."""
        routes = {"repos/%s/pulls/7" % REPO: pull(7, head, title=title),
                  "repos/%s/issues/7/comments?per_page=100&page=1" % REPO: list(comments),
                  "POST repos/%s/statuses/%s" % (REPO, SHA_A): {}, "POST repos/%s/issues/7/comments" % REPO: {},
                  "PATCH repos/%s/issues/comments/55" % REPO: {}}
        routes.update(tip_route(tip))
        routes.update(trees(SHA_B))
        routes.update(trees(tip, **on_main))
        return routes

    def comment(self, gh):
        (_, body), = gh.sent("repos/%s/issues/7" % REPO)
        return body["body"]

    def statuses(self, gh):
        return gh.sent("repos/%s/statuses/" % REPO)

    def test_record_candidate(self):
        gh, code = self.report(self.GATE, self.routes(), {"main": verdict("record")})
        self.assertEqual(code, 0)
        (path, status), = self.statuses(gh)
        self.assertEqual(path, "repos/%s/statuses/%s" % (REPO, SHA_A))           # bound to the judged commit
        self.assertEqual((status["state"], status["context"]), ("success", "FLTspeedrun judge"))
        (_, comment), = gh.sent("repos/%s/issues/7/comments" % REPO)
        self.assertTrue(comment["body"].startswith(F.COMMENT_MARKER))
        self.assertIn(SHA_A, comment["body"])
        self.assertNotIn("@everyone", comment["body"])

    def test_two_boards_one_comment_one_status(self):
        gh, code = self.report(self.BOTH, self.routes(), {"main": verdict("record"),
                                                          "axioms": verdict("record", 450, board="axioms")})
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "success"))
        body = gh.sent("repos/%s/issues/7/comments" % REPO)[0][1]["body"]
        self.assertIn("proof-axioms/", body)
        self.assertEqual(len(gh.sent("repos/%s/issues/" % REPO)), 1)
        gh, code = self.report(self.BOTH, self.routes(), {"main": verdict("record"),
                                                          "axioms": verdict("not-a-record", 500, board="axioms")})
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "failure"))
        # a verdict that names the other board is not accepted for this one
        gh, code = self.report(self.BOTH, self.routes(), {"main": verdict("record"), "axioms": verdict("record", 450)})
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (1, "error"))
        gh, code = self.report(self.BOTH, self.routes(), {"main": verdict("record")})
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (1, "error"))

    def test_comment_is_updated_not_repeated_and_only_the_bots(self):
        theirs = {"id": 54, "user": {"login": "mallory"}, "body": F.COMMENT_MARKER + " fake"}
        ours = {"id": 55, "user": {"login": "github-actions[bot]"}, "body": F.COMMENT_MARKER + " old"}
        gh, _ = self.report(self.GATE, self.routes(comments=[theirs, ours]), {"main": verdict("invalid", None)})
        self.assertEqual(len(gh.sent("repos/%s/issues/comments/55" % REPO)), 1)
        self.assertEqual(len(gh.sent("repos/%s/issues/7/comments" % REPO)), 0)
        gh, _ = self.report(self.GATE, self.routes(comments=[theirs]), {"main": verdict("invalid", None)})
        self.assertEqual(len(gh.sent("repos/%s/issues/7/comments" % REPO)), 1)

    def test_moved_head_gets_no_comment(self):
        gh, code = self.report(self.GATE, self.routes(head=SHA_C), {"main": verdict("record")})
        self.assertEqual(code, 0)
        self.assertEqual(len(self.statuses(gh)), 1)
        self.assertEqual(len(gh.sent("repos/%s/issues/" % REPO)), 0)

    def test_missing_or_broken_verdict_is_an_error_not_a_pass(self):
        for verd in (None, {"status": "passed"}, verdict("error", None), verdict("record", 90, valid=False)):
            gh, code = self.report(self.GATE, self.routes(), {"main": verd})
            self.assertEqual(code, 1)
            self.assertEqual(self.statuses(gh)[0][1]["state"], "error")

    def test_gate_outcomes(self):
        gh, code = self.report(dict(self.GATE, kind="paths", details="M .github/workflows/judge.yml\n@x"),
                               self.routes(), {"main": verdict("record", 1)})
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "failure"))
        body = gh.sent("repos/%s/issues/7" % REPO)[0][1]["body"]
        self.assertIn("    M .github/workflows/judge.yml", body)
        self.assertIn("exactly one metadata file, %ssubmissions/YOUR-GITHUB-LOGIN.json%s or "
                      "%ssubmissions/YOUR-GITHUB-LOGIN.TAG.json%s, named after the GitHub login" % ((F.TICK,) * 4), body)
        self.assertNotIn("submission.json", body)
        gh, code = self.report(dict(self.GATE, kind="awaiting-approval"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "pending"))
        self.assertEqual(len(gh.sent("repos/%s/issues/" % REPO)), 0)
        gh, code = self.report(dict(self.GATE, kind="no-proof", boards={}), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "failure"))
        self.assertIn("proof-tokens/", gh.sent("repos/%s/issues/7" % REPO)[0][1]["body"])
        # after a failed build, the judge job of a board ranked by source tokens counted it again:
        # a refusal by the count or the rules is what the comment says, with the judge's report
        tokens_gate = dict(self.GATE, kind="build-failed", details="failure",
                           boards={"tokens": {"dir": "proof-tokens", "artifact": "", "current_score": 8,
                                              "current_record": 0}})
        gh, code = self.report(tokens_gate, self.routes(), {"tokens": verdict("not-a-record", 8, board="tokens")})
        (_, status), = self.statuses(gh)
        self.assertEqual((code, status["state"], status["description"]), (0, "failure", "Not built: tokens not a record (8)"))
        body = gh.sent("repos/%s/issues/7" % REPO)[0][1]["body"]
        self.assertIn("refused the pull request before it built anything", body)
        self.assertIn("Source tokens", body)
        gh, code = self.report(tokens_gate, self.routes(), {"tokens": verdict("error", None, None, board="tokens")})
        (_, status), = self.statuses(gh)
        self.assertEqual((code, status["state"], status["description"]), (0, "failure", "The build did not succeed"))
        gh, code = self.report(dict(self.GATE, kind="not-current", details="proof-axioms/"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "error"))
        # not current when the gate looked: nothing was judged, and the comment says what to do
        gh, code = self.report(dict(self.GATE, kind="stale", stale=["axioms"], details="proof-axioms/", boards={},
                                    changed=["main", "axioms"]), self.routes())
        (_, status), = self.statuses(gh)
        self.assertEqual((code, status["state"], status["description"]),
                         (0, "failure", "main changed proof-axioms/ after this branch was last updated: merge main and push"))
        body = self.comment(gh)
        self.assertIn("%smain%s has changed %sproof-axioms/%s since this branch was created or last updated"
                      % ((F.TICK,) * 4), body)
        self.assertNotIn("For information only", body)
        gh, code = self.report(dict(self.GATE, kind="error", details="API down"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (1, "error"))

    def test_notes(self):
        # Behind main, in files that do not matter: no note about it, and the verdict counts.
        gh, _ = self.report(dict(self.GATE, base_tip=SHA_C), self.routes(title="smaller [skip ci]", tip=SHA_C,
                                                                        axioms="a2", tokens="k2"),
                            {"main": verdict("record")})
        self.assertEqual(self.statuses(gh)[0][1]["state"], "success")
        body = self.comment(gh)
        self.assertNotIn("behind", body)
        self.assertNotIn(F.STALE_START, body)
        self.assertIn("skip workflows", body)
        # when the pull request received the commit (RULES.md, section 7, orders by it)
        self.assertIn("Commit %s, submitted 2026-12-21 10:00:05 UTC. [Build log]" % SHA_A, body)
        gh, _ = self.report(dict(self.GATE, submitted=""), self.routes(), {"main": verdict("record")})
        self.assertIn("Commit %s. [Build log]" % SHA_A, self.comment(gh))

    def test_a_pull_request_that_main_overtook_is_not_a_pass(self):
        # The gate found it current.  While the judge jobs ran, a record on the same board was
        # merged: proof/ on main is now t2.  The verdict is shown for information, and it fails.
        gh, code = self.report(self.GATE, self.routes(tip=SHA_C, main="t2"), {"main": verdict("record")})
        self.assertEqual(code, 0)
        (path, status), = self.statuses(gh)
        self.assertEqual((path, status["state"], status["description"]),
                         ("repos/%s/statuses/%s" % (REPO, SHA_A), "failure", self.STALE_MAIN))
        body = self.comment(gh)
        self.assertTrue(body.startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START + "\n## FLTspeedrun judge: not current"))
        self.assertIn("merge %smain%s into it, resolve the conflicts if GitHub reports any, and push. The judge then "
                      "runs again" % (F.TICK, F.TICK), body)
        self.assertIn("This note is about commit %s." % SHA_A, body)
        self.assertLess(body.index(F.STALE_END), body.index("**For information only.**"))
        self.assertLess(body.index("**For information only.**"), body.index("Score 90"))     # the verdict, below
        # A record on another board, a change of other files: it stays a pass.
        gh, _ = self.report(self.GATE, self.routes(tip=SHA_C, axioms="a2", tokens="k2"), {"main": verdict("record")})
        self.assertEqual([s["state"] for _, s in self.statuses(gh)], ["success"])
        # Two boards: not current if either changed, and the description names what changed.
        two = {"main": verdict("record"), "axioms": verdict("record", 450, board="axioms")}
        for change, dirs in (({"main": "t2"}, "proof/"), ({"axioms": "a2"}, "proof-axioms/"),
                             ({"main": "t2", "axioms": "a2"}, "proof/ and proof-axioms/")):
            gh, code = self.report(self.BOTH, self.routes(tip=SHA_C, **change), two)
            (_, status), = self.statuses(gh)
            self.assertEqual((code, status["state"], status["description"]),
                             (0, "failure", "main changed %s after this branch was last updated: merge main and push" % dirs))
            self.assertEqual(self.comment(gh).count("---"), 1)                  # both sections, for information
        # Not a record, or a failed build: it fails anyway, and the comment says what to do first.
        gh, _ = self.report(self.GATE, self.routes(tip=SHA_C, main="t2"), {"main": verdict("not-a-record", 100)})
        self.assertEqual(self.statuses(gh)[0][1]["description"], self.STALE_MAIN)
        gh, _ = self.report(dict(self.GATE, kind="build-failed", details="failure", boards={}),
                            self.routes(tip=SHA_C, main="t2"))
        self.assertEqual(self.statuses(gh)[0][1]["description"], self.STALE_MAIN)
        self.assertIn("the build failed", self.comment(gh))

    def test_a_judgment_that_began_before_the_push_cannot_undo_the_mark(self):
        # The interleaving of stale.yml and judge.yml.  The gate saw main at B, where the pull request
        # was current, and the kernels started.  Then a record of proof/ was merged (main at C) and
        # stale.yml set the status of the head to failure.  The report that ends this judgment must
        # not set it back to success: it reads the tip of main itself.
        gh, code = self.report(self.GATE, self.routes(tip=SHA_C, main="t2"), {"main": verdict("record")})
        self.assertEqual([(s["state"], s["description"]) for _, s in self.statuses(gh)], [("failure", self.STALE_MAIN)])
        # The push lands between the report's look at main and its status: the report writes success,
        # looks again, and writes failure.  (A push after that starts stale.yml, which marks it then.)
        routes = self.routes()
        routes.update(trees(SHA_C, main="t2"))
        routes["repos/%s/git/ref/heads/main" % REPO] = Answers(*[tip_route(c)["repos/%s/git/ref/heads/main" % REPO]
                                                                 for c in (SHA_B, SHA_C)])
        gh, code = self.report(self.GATE, routes, {"main": verdict("record")})
        self.assertEqual((code, [s["state"] for _, s in self.statuses(gh)]), (0, ["success", "failure"]))
        self.assertEqual(self.statuses(gh)[-1][1]["description"], self.STALE_MAIN)
        self.assertIn(F.STALE_START, self.comment(gh))                       # the comment says the last word
        # ... in another directory only: the success stands
        routes = self.routes()
        routes.update(trees(SHA_C, axioms="a2"))
        routes["repos/%s/git/ref/heads/main" % REPO] = Answers(*[tip_route(c)["repos/%s/git/ref/heads/main" % REPO]
                                                                 for c in (SHA_B, SHA_C)])
        gh, code = self.report(self.GATE, routes, {"main": verdict("record")})
        self.assertEqual((code, [s["state"] for _, s in self.statuses(gh)]), (0, ["success"]))
        # main cannot be read: never success (the run fails, a maintainer runs the judge again)
        for answers in ((F.Fail("gh api failed: HTTP 502"),), (tip_route(SHA_B)["repos/%s/git/ref/heads/main" % REPO],
                                                               F.Fail("gh api failed: HTTP 502"))):
            routes = self.routes()
            routes["repos/%s/git/ref/heads/main" % REPO] = Answers(*answers)
            gh, code = self.report(self.GATE, routes, {"main": verdict("record")})
            self.assertEqual(code, 1)
            self.assertEqual(self.statuses(gh)[-1][1]["state"], "error")
            self.assertNotIn("success", [s["state"] for _, s in self.statuses(gh)][-1:])
            self.assertIn("could not check whether %smain%s changed" % (F.TICK, F.TICK), self.comment(gh))

    def test_a_gate_of_the_previous_version(self):
        # A judgment in progress when this version is merged: its gate recorded neither the changed
        # boards, nor their trees, nor the default branch, and its workflow gives the report no
        # DEFAULT_BRANCH.  The report takes them from the boards judged, the API and the repository.
        old = {k: v for k, v in self.GATE.items() if k not in ("changed", "base_trees", "default_branch", "submitted")}
        os.environ.pop("DEFAULT_BRANCH", None)
        routes = dict(self.routes(tip=SHA_C, main="t2"), **{"repos/%s" % REPO: {"default_branch": "main"}})
        gh, code = self.report(old, routes, {"main": verdict("record")})
        self.assertEqual(self.statuses(gh)[0][1]["description"], self.STALE_MAIN)
        gh, code = self.report(old, dict(self.routes(tip=SHA_C, axioms="a2"), **{"repos/%s" % REPO: {"default_branch": "main"}}),
                               {"main": verdict("record")})
        self.assertEqual(self.statuses(gh)[0][1]["state"], "success")

    def test_verdict_artifact_is_read_as_data(self):
        path = os.path.join(self.tmp, "v.zip")
        with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("verdict.json", json.dumps(verdict("record")))
            zf.writestr("verdict.md", "report")
            zf.writestr("kernels/lean.log", "x" * 100000)
            zf.writestr("../escape", "x")
        saved = F.find_artifact, F.download_retry

        def fake_download(args, dest, limit, tries=4):
            with open(path, "rb") as src, open(dest, "wb") as out:
                out.write(src.read())

        F.find_artifact = lambda repo, run, name: {"id": 9, "size_in_bytes": os.path.getsize(path)}
        F.download_retry = fake_download
        try:
            work = os.path.join(self.tmp, "w")
            got = F.read_artifact_members(REPO, 77, "verdict-main", {"verdict.json": F.MIB, "verdict.md": F.MIB}, work)
            self.assertEqual(sorted(got), ["verdict.json", "verdict.md"])
            self.assertEqual(os.listdir(work), [])                       # nothing was extracted
            with self.assertRaises(F.Fail):
                F.read_artifact_members(REPO, 77, "verdict-main", {"verdict.json": 10}, work)
            F.find_artifact = lambda repo, run, name: None
            self.assertIsNone(F.read_artifact_members(REPO, 77, "verdict-main", {"verdict.json": 10}, work))
        finally:
            F.find_artifact, F.download_retry = saved


# ------------------------------------------------------------------------------ record.yml

def store(*extra, axioms=True, tokens=True, cost=None, lines=None):
    records = [record("main", 0, 100, SHA_A, date="2026-12-14"), record("main", 1, 90, SHA_B, date="2026-12-19")]
    if axioms:
        records.append(record("axioms", 0, 500, SHA_B, date="2026-12-19"))
    if tokens:
        records.append(record("tokens", 0, 1000, SHA_B, date="2026-12-19"))
    if cost:
        records.append(record("cost", 0, cost, SHA_B, date="2026-12-19"))
    records += [record("lines", n, r, SHA_B, date="2026-12-19") for n, r in enumerate(lines or [])]
    routes = store_routes(records)
    for e in extra:
        routes.update(e)
    return routes


MERGED = {"repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_C):
          [{"number": 12, "merged_at": "x", "merge_commit_sha": SHA_C}]}


class Plans(Base):
    TOKENS = 990          # what the source tokens of proof-tokens/ at SHA_C come to in these tests

    def plan(self, routes, history=None, **environ):
        """plan-record, and then plan-board for each board that it gives, as record.yml and
        record-board.yml run them.  Returns the exit code (0 only if all are 0) and
        {"boards": {board: commit}, "records": [the outputs of plan-board, if there is something to do],
        "builds": [every build], "page", "publish"}."""
        os.environ.update(GITHUB_SHA=SHA_C, GITHUB_REF="refs/heads/main", DEFAULT_BRANCH="main",
                          GITHUB_EVENT_NAME="push", RUNNER_TEMP=self.tmp, BEFORE="")
        for name in [k for k in os.environ if k.startswith("INPUT_")]:
            del os.environ[name]
        os.environ.update(environ)
        self.fake(routes)
        # The history of main is a table here, and the count of a board ranked by tokens, which is
        # made from git objects, a stand-in (GitObjects and Parallel test the real ones).
        saved = F.fetch_history, F.fetch_commit_objects, F.token_report
        self.counted = []
        F.fetch_history = lambda repo, branch, git_dir, commit=None: history or three_commits(routes)
        F.fetch_commit_objects = lambda repo, sha, git_dir, metadata="parent": None
        F.token_report = lambda git_dir, sha, board, work: (self.counted.append((sha, board)) or
                                                            {"tokens": self.TOKENS, "ok": True, "violations": [],
                                                             "counts": {}, "problem": None})
        try:
            code, self.text = self.quiet(F.main, ["plan-record"])
            top = self.outputs(self.text)
            out = {"boards": {b["board"]: b["commit"] for b in json.loads(top.get("boards", "[]"))}, "records": [],
                   "builds": [], "page": top.get("page"), "publish": top.get("publish")}
            for board, commit in out["boards"].items():
                os.environ.update(BOARD=board, COMMIT=commit)
                if out["publish"] == "false" or environ.get("GITHUB_EVENT_NAME"):
                    os.environ["INPUT_BOARD"] = board                    # as record-board.yml passes it
                one, text = self.quiet(F.main, ["plan-board"])
                self.text += text
                code = code or one
                got = self.outputs(text)
                if one == 0:
                    self.assertTrue(all(isinstance(v, str) for v in got.values()))
                    out["builds"] += json.loads(got["builds"])
                    if got["mode"] != "none":
                        out["records"].append(dict(got, board=board, commit=commit))
        finally:
            F.fetch_history, F.fetch_commit_objects, F.token_report = saved
        return code, out


class RecordRun(Plans):
    def test_push_that_changes_one_directory(self):
        code, out = self.plan(store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), MERGED))
        self.assertEqual(code, 0, self.text)
        self.assertEqual((out["boards"], out["page"], out["publish"]), ({"main": SHA_C}, "true", "true"))
        # a commit that may become a record needs its metadata: the build looks for it too
        self.assertEqual(out["builds"], [{"dir": "proof", "artifact": "record-export-main", "metadata": "parent",
                                          "board": "main"}])
        (rec,) = out["records"]
        self.assertEqual({k: rec[k] for k in ("board", "dir", "mode", "publish", "next", "threshold", "pull_request",
                                              "artifact", "metadata", "tokens", "counter", "entry", "commit")},
                         {"board": "main", "dir": "proof", "mode": "candidate", "publish": "true", "next": "2",
                          "threshold": "90", "pull_request": "12", "artifact": "record-export-main",
                          "metadata": "parent", "tokens": "", "counter": "false", "entry": "2", "commit": SHA_C})
        self.assertEqual(self.counted, [])                                     # nothing to count for this board

    def test_push_that_changes_both(self):
        code, out = self.plan(store(trees(SHA_C, "t2", "a2"), trees(SHA_B, "t1", "a1"), MERGED))
        self.assertEqual([(r["board"], r["next"], r["threshold"], r["artifact"]) for r in out["records"]],
                         [("main", "2", "90", "record-export-main"), ("axioms", "1", "500", "record-export-axioms")])
        self.assertEqual(len(out["builds"]), 2)
        # Each board builds for itself, also when the directories are identical: it waits only for
        # the earlier runs of its own board, and so cannot use the build of the other.
        code, out = self.plan(store(trees(SHA_C, "same", "same"), trees(SHA_B, "t1", "a1"), MERGED))
        self.assertEqual([(b["dir"], b["artifact"], b["board"]) for b in out["builds"]],
                         [("proof", "record-export-main", "main"), ("proof-axioms", "record-export-axioms", "axioms")])
        self.assertEqual([r["artifact"] for r in out["records"]], ["record-export-main", "record-export-axioms"])

    def test_push_that_changes_all_three(self):
        code, out = self.plan(store(trees(SHA_C, "same", "same", "same"), trees(SHA_B, "t1", "a1", "k1"), MERGED))
        self.assertEqual(code, 0, self.text)
        self.assertEqual([(r["board"], r["next"], r["threshold"], r["artifact"], r["tokens"]) for r in out["records"]],
                         [("main", "2", "90", "record-export-main", ""), ("axioms", "1", "500", "record-export-axioms", ""),
                          ("tokens", "1", "1000", "record-export-tokens", "990")])
        self.assertEqual([(b["dir"], b["board"]) for b in out["builds"]],
                         [("proof", "main"), ("proof-axioms", "axioms"), ("proof-tokens", "tokens")])
        self.assertEqual(self.counted, [(SHA_C, "tokens")])                     # counted from the commit itself
        code, out = self.plan(store(trees(SHA_C, "t1", "a1", "k2"), trees(SHA_B, "t1", "a1", "k1"), MERGED))
        (rec,) = out["records"]
        self.assertEqual((rec["board"], rec["mode"], rec["tokens"], rec["metadata"]), ("tokens", "candidate", "990", "parent"))

    def test_a_push_leaves_other_boards_alone(self):
        # C changes proof-tokens/ only, while the record of B on main is still being built: proof/ on
        # the default branch is ahead of main-0000 as well, but that is the business of B's run.
        records = [record("main", 0, 100, SHA_A), record("tokens", 0, 1000, SHA_A), record("axioms", 0, 500, SHA_A)]
        history = FakeHistory([(SHA_A, {"main": "t0", "axioms": "a0", "tokens": "k0"}, "submissions/a.json"),
                               (SHA_B, {"main": "t1", "axioms": "a0", "tokens": "k0"}, "submissions/b.json"),
                               (SHA_C, {"main": "t1", "axioms": "a0", "tokens": "k1"}, "submissions/c.json")])
        routes = dict(store_routes(records), **MERGED)
        code, out = self.plan(routes, history)
        self.assertEqual(code, 0, self.text)
        self.assertEqual(out["boards"], {"tokens": SHA_C})
        self.assertEqual([(r["board"], r["entry"], r["next"]) for r in out["records"]], [("tokens", "2", "1")])
        # By hand, without a commit, the missing record of main is found, with its own commit and entry.
        routes["repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_B)] = [
            {"number": 11, "merged_at": "x", "merge_commit_sha": SHA_B}]
        code, out = self.plan(routes, history, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="main")
        self.assertEqual(code, 0, self.text)
        self.assertEqual([(r["board"], r["commit"], r["entry"], r["next"], r["pull_request"]) for r in out["records"]],
                         [("main", SHA_B, "1", "1", "11")])
        # The same after C has been published on tokens, and when the head is not a submission at all.
        head = "d" * 40
        later = FakeHistory([(c, history.trees(c), history.metadata(c)) for c in history.commits]
                            + [(head, history.trees(SHA_C), None)])
        routes.update(store_routes(records + [record("tokens", 1, 990, SHA_C, entry=2)]))
        for more in ({}, {"INPUT_REF": SHA_B}, {"INPUT_REF": SHA_C}):
            code, out = self.plan(routes, later, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="main",
                                  GITHUB_SHA=head, **more)
            self.assertEqual((code, [(r["board"], r["commit"], r["entry"]) for r in out["records"]]),
                             (0, [("main", SHA_B, "1")]), self.text)
        # a commit named without a board stands for the boards that it changed, and no others
        code, out = self.plan(routes, later, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", GITHUB_SHA=head,
                              INPUT_REF=SHA_B)
        self.assertEqual((code, out["boards"]), (0, {"main": SHA_B}))
        code, out = self.plan(routes, later, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", GITHUB_SHA=head,
                              INPUT_REF=head)
        self.assertEqual((code, out["boards"]), (1, {}))
        self.assertIn("changes no proof directory", self.text)

    def test_a_push_of_several_commits(self):
        # Merges push one commit.  Should a push have several, no board that it changed is missed.
        records = [record("main", 0, 100, SHA_A), record("tokens", 0, 1000, SHA_A), record("axioms", 0, 500, SHA_A)]
        history = FakeHistory([(SHA_A, {"main": "t0", "axioms": "a0", "tokens": "k0"}, "submissions/a.json"),
                               (SHA_B, {"main": "t1", "axioms": "a0", "tokens": "k0"}, "submissions/b.json"),
                               (SHA_C, {"main": "t1", "axioms": "a0", "tokens": "k1"}, "submissions/c.json")])
        for before, want in ((SHA_A, {"main": SHA_B, "tokens": SHA_C}), (SHA_B, {"tokens": SHA_C}), ("", {"tokens": SHA_C}),
                             ("0" * 40, {"tokens": SHA_C}), (SHA_C, {"tokens": SHA_C})):
            code, out = self.plan(dict(store_routes(records), **MERGED), history, BEFORE=before)
            self.assertEqual((code, out["boards"]), (0, want), before)

    def test_the_order_of_a_board_is_that_of_the_commits(self):
        # B and C both change proof/ and neither has a record: C must not be published first.
        records = [record("main", 0, 100, SHA_A), record("axioms", 0, 500, SHA_A), record("tokens", 0, 1000, SHA_A)]
        history = FakeHistory([(SHA_A, {"main": "t0", "axioms": "a0", "tokens": "k0"}, "submissions/a.json"),
                               (SHA_B, {"main": "t1", "axioms": "a0", "tokens": "k0"}, "submissions/b.json"),
                               (SHA_C, {"main": "t2", "axioms": "a0", "tokens": "k0"}, "submissions/c.json")])
        routes = dict(store_routes(records), **MERGED)
        code, out = self.plan(routes, history)
        self.assertEqual((code, out["records"]), (1, []))
        self.assertIn("NOT PUBLISHED: main: an earlier submission to this leaderboard, commit %s" % SHA_B[:12], self.text)
        by_hand = dict(GITHUB_EVENT_NAME="workflow_dispatch", INPUT_BOARD="main")
        self.assertEqual(self.plan(routes, history, INPUT_PUBLISH="true", **by_hand)[0], 1)
        self.assertEqual(self.plan(routes, history, INPUT_PUBLISH="false", **by_hand)[0], 0)      # only a trial
        # naming the commit gives the earlier one up, and says so
        code, out = self.plan(routes, history, INPUT_PUBLISH="true", INPUT_REF=SHA_C, **by_hand)
        self.assertEqual((code, [(r["commit"], r["entry"], r["next"]) for r in out["records"]]), (0, [(SHA_C, "2", "1")]))
        self.assertIn("::warning::main: an earlier submission", self.text)
        # once B is published, C follows without further ado
        routes = dict(store_routes(records + [record("main", 1, 90, SHA_B, entry=1)]), **MERGED)
        code, out = self.plan(routes, history)
        self.assertEqual((code, [(r["commit"], r["entry"], r["next"], r["threshold"]) for r in out["records"]]),
                         (0, [(SHA_C, "2", "2", "90")]))
        # and if C was published while B was given up, B is refused for good, by a push run and by hand
        routes = dict(store_routes(records + [record("main", 1, 80, SHA_C, entry=2)]), **MERGED)
        for more in (dict(GITHUB_SHA=SHA_B), dict(by_hand, INPUT_PUBLISH="true", INPUT_REF=SHA_B)):
            self.assertEqual(self.plan(routes, history, **more)[0], 1)
            self.assertIn("is from a later commit", self.text)
        # running the workflow of a published commit again does nothing, whatever came after it
        routes = dict(store_routes(records + [record("main", 1, 90, SHA_B, entry=1), record("main", 2, 80, SHA_C, entry=2)]),
                      **MERGED)
        for sha in (SHA_B, SHA_C):
            code, out = self.plan(routes, history, GITHUB_SHA=sha)
            self.assertEqual((code, out["records"], out["builds"]), (0, [], []), self.text)

    def test_a_restored_directory_is_not_held_up(self):
        # B failed for good, D restored the directory, C is the next submission: B is no obstacle, and
        # it keeps its entry number.  D is no submission and has none.
        d = "d" * 40
        records = [record("main", 0, 100, SHA_A), record("axioms", 0, 500, SHA_A), record("tokens", 0, 1000, SHA_A)]
        history = FakeHistory([(SHA_A, {"main": "t0", "axioms": "a0", "tokens": "k0"}, "submissions/a.json"),
                               (SHA_B, {"main": "t1", "axioms": "a0", "tokens": "k0"}, "submissions/b.json"),
                               (d, {"main": "t0", "axioms": "a0", "tokens": "k0"}, None),
                               (SHA_C, {"main": "t2", "axioms": "a0", "tokens": "k0"}, "submissions/c.json")])
        routes = dict(store_routes(records), **MERGED)
        code, out = self.plan(routes, history)
        self.assertEqual((code, [(r["commit"], r["entry"], r["next"]) for r in out["records"]]), (0, [(SHA_C, "2", "1")]))
        code, out = self.plan(routes, FakeHistory([(c, history.trees(c), history.metadata(c)) for c in history.commits[:3]]),
                              GITHUB_SHA=d)
        self.assertEqual((code, out["boards"], out["records"]), (0, {"main": d}, []))       # restored: nothing to do
        # a commit that changes a proof directory without metadata is refused, before anything is built
        history._metadata[SHA_C] = None
        code, out = self.plan(routes, history)
        self.assertEqual((code, out["records"], out["builds"]), (1, [], []))
        self.assertIn("is not a submission, so it has no entry number", self.text)

    def test_a_board_being_seeded_is_never_a_candidate_of_a_push(self):
        # tokens has records 0 and 1 so far; their commits are those of main 0 and 1, which have no
        # proof-tokens/.  A submission to proof/ is merged: tokens must not become a candidate.
        recs = [record("main", 0, 100, SHA_A, date="2026-12-14"), record("main", 1, 90, SHA_B, date="2026-12-19"),
                record("axioms", 0, 500, SHA_B, date="2026-12-19"),
                record("tokens", 0, 2000, SHA_A, date="2026-12-14"), record("tokens", 1, 1500, SHA_B, date="2026-12-19")]
        routes = store_routes(recs)
        routes.update(trees(SHA_C, "t2", "a1", "k1"))
        routes.update(trees(SHA_B, "t1", "a1", None))          # the commit of record 1: no proof-tokens/
        routes.update(MERGED)
        code, out = self.plan(routes)
        self.assertEqual(code, 0)
        self.assertEqual([(r["board"], r["mode"]) for r in out["records"]], [("main", "candidate")])
        self.assertEqual(self.counted, [])
        # a manual run may (the organizers seed the board that way)
        code, out = self.plan(routes, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="false", INPUT_BOARD="tokens")
        self.assertEqual([(r["board"], r["mode"], r["publish"]) for r in out["records"]], [("tokens", "candidate", "false")])

    def test_entry_numbers(self):
        # The store of these tests: main 0 (commit A) and 1, axioms 0, tokens 0 (commit B), all
        # published before entry numbers existed, so their entries come from their commits:
        # A is 0, B is 1, the largest is 1.
        self.fake(store())
        self.assertEqual([r["entry"] for b in F.BOARDS for r in F.read_records(REPO, b)], [None] * 4)
        self.assertEqual([r["entry"] for rs in F.all_records(REPO).values() for r in rs], [0, 1, 1, 1])
        self.assertEqual(F.entry_for(REPO, SHA_C, three_commits()), 2)
        self.assertEqual(F.entry_for(REPO, SHA_A, three_commits()), 0)     # a commit that has a record keeps its entry
        # two boards published from one commit share its entry
        code, out = self.plan(store(trees(SHA_C, "t2", "a2"), trees(SHA_B, "t1", "a1"), MERGED))
        self.assertEqual([(r["board"], r["entry"]) for r in out["records"]], [("main", "2"), ("axioms", "2")])
        # ... and so do all three
        code, out = self.plan(store(trees(SHA_C, "t2", "a2", "k2"), trees(SHA_B, "t1", "a1", "k1"), MERGED))
        self.assertEqual([r["entry"] for r in out["records"]], ["2", "2", "2"])
        # verifying the current records publishes nothing and needs no entry
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true")
        self.assertEqual([r["entry"] for r in out["records"]], ["", "", ""])
        # The re-run case: main was published for C, axioms failed and is run again for the
        # same commit: it has the entry of main.
        rerun = store_routes([record("main", 0, 100, SHA_A), record("main", 1, 90, SHA_B),
                              record("main", 2, 80, SHA_C, entry=2), record("axioms", 0, 500, SHA_B),
                              record("tokens", 0, 1000, SHA_B)])
        rerun.update(trees(SHA_C, "t2", "a2"))
        rerun.update(trees(SHA_B, "t1", "a1"))
        rerun.update(MERGED)
        code, out = self.plan(rerun, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="axioms")
        (rec,) = out["records"]
        self.assertEqual((code, rec["board"], rec["mode"], rec["entry"]), (0, "axioms", "candidate", "2"))
        # two published records of one commit with different entries are a contradiction
        self.fake(store_routes([record("main", 0, 100, SHA_A, entry=0), record("axioms", 0, 500, SHA_A, entry=1)]))
        with self.assertRaises(F.Fail):
            F.entry_for(REPO, SHA_A, three_commits())
        for bad in (-1, "3", True, 1.5):
            self.fake(store_routes([record("main", 0, 100, SHA_A, entry=bad)]))
            with self.assertRaises(F.Fail):
                F.read_records(REPO, "main")

    def test_entry_numbers_do_not_depend_on_what_is_published(self):
        # Ten submissions after A, on three boards, some on two; maintenance commits in between.
        rows, tree, n = [(SHA_A, {"main": "t", "axioms": "a", "tokens": "k"}, "submissions/a.json")], 0, 0
        want = {SHA_A: 0}
        now = dict(rows[0][1])
        for i, boards in enumerate((["main"], [], ["tokens"], ["main", "axioms"], ["tokens"], [], ["axioms"], ["tokens"],
                                    ["main"], ["main", "tokens"], ["axioms"], ["tokens"])):
            sha = "%040x" % (0xd000 + i)
            for b in boards:
                tree += 1
                now[b] = "%s%d" % (b, tree)
            rows.append((sha, dict(now), "submissions/x%d.json" % i if boards else None))
            if boards:
                n += 1
                want[sha] = n
        history = FakeHistory(rows)
        self.assertEqual(n, 10)
        rng = random.Random(7)
        for trial in range(300):
            # any set of them is published already, each with its number: the others get theirs
            published = {SHA_A} | {c for c in want if rng.random() < rng.choice((0.1, 0.5, 0.9))}
            count = dict.fromkeys(F.BOARDS, 0)
            stores = {b: [] for b in F.BOARDS}
            for c in history.commits:
                if c in published:
                    for b in history.changed(c):
                        if rng.random() < 0.7 or c == SHA_A:            # on one of its boards, or on both
                            stores[b].append({"board": b, "record": count[b], "commit": c, "entry": want[c]})
                            count[b] += 1
            for c in want:
                self.assertEqual(F.entry_for(REPO, c, history, stores), want[c])
        # a contradiction in the store is refused, not papered over
        stores = {"main": [{"commit": SHA_A, "entry": 0}], "axioms": [], "tokens": [{"commit": rows[5][0], "entry": 1}]}
        with self.assertRaisesRegex(F.Fail, "entry 1 is already that of commit"):
            F.entry_for(REPO, rows[1][0], history, stores)
        stores["tokens"] = [{"commit": rows[1][0], "entry": 9}, {"commit": rows[3][0], "entry": 3}]
        with self.assertRaisesRegex(F.Fail, "do not follow the order of the commits"):
            F.entry_for(REPO, rows[4][0], history, stores)

    def test_push_that_does_not_change_a_proof(self):
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")))
        self.assertEqual((code, out["builds"], out["records"]), (0, [], []))

    def test_manual_verification_uses_the_previous_thresholds(self):
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true")
        self.assertEqual([(r["board"], r["mode"], r["publish"], r["threshold"], r["tokens"]) for r in out["records"]],
                         [("main", "verify", "false", "100", ""), ("axioms", "verify", "false", "none", ""),
                          ("tokens", "verify", "false", "none", "990")])
        # Verifying publishes nothing, so it needs no metadata.  The head of main is then
        # usually a commit that changes no file under submissions/, and the run must not fail.
        self.assertEqual([r["metadata"] for r in out["records"]], ["none", "none", "none"])
        self.assertEqual([b["metadata"] for b in out["builds"]], ["none", "none", "none"])
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_BOARD="axioms")
        self.assertEqual([r["board"] for r in out["records"]], ["axioms"])

    def test_only_a_candidate_needs_metadata(self):
        # main is a candidate, axioms is verified again: each job is told what it needs
        code, out = self.plan(store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), MERGED),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="both")
        self.assertEqual([(r["board"], r["mode"], r["metadata"]) for r in out["records"]],
                         [("main", "candidate", "parent"), ("axioms", "verify", "none"), ("tokens", "verify", "none")])
        self.assertEqual([(b["dir"], b["metadata"]) for b in out["builds"]],
                         [("proof", "parent"), ("proof-axioms", "none"), ("proof-tokens", "none")])
        # identical directories: each board is told on its own account
        routes = store(trees(SHA_C, "same", "same"), trees(SHA_B, "same", "a1"), MERGED)
        code, out = self.plan(routes, GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="all")
        self.assertEqual([(r["board"], r["mode"], r["metadata"]) for r in out["records"]],
                         [("main", "verify", "none"), ("axioms", "candidate", "parent"), ("tokens", "verify", "none")])
        self.assertEqual(out["builds"], [{"dir": "proof", "artifact": "record-export-main", "metadata": "none",
                                          "board": "main"},
                                         {"dir": "proof-axioms", "artifact": "record-export-axioms", "metadata": "parent",
                                          "board": "axioms"},
                                         {"dir": "proof-tokens", "artifact": "record-export-tokens", "metadata": "none",
                                          "board": "tokens"}])
        # a dry run of a candidate asks for it as well: without metadata it could not be published
        code, out = self.plan(store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), MERGED),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_BOARD="main", INPUT_PUBLISH="false")
        self.assertEqual([(r["mode"], r["publish"], r["metadata"]) for r in out["records"]],
                         [("candidate", "false", "parent")])

    def test_the_record_must_be_on_the_branch(self):
        routes = dict(store_routes([record("main", 0, 100, "e" * 40), record("axioms", 0, 500, SHA_A),
                                    record("tokens", 0, 1000, SHA_A)]), **MERGED)
        self.assertEqual(self.plan(routes)[0], 1)
        self.assertIn("main-0000 is not on a commit of the default branch", self.text)

    def test_a_board_without_records(self):
        routes = store(trees(SHA_C, "t1", "a1", "k2"), trees(SHA_B, "t1", "a1"), axioms=False, tokens=False)
        code, out = self.plan(dict(routes))
        self.assertEqual((code, out["records"]), (0, []))                       # a push never seeds a board
        code, out = self.plan(dict(routes, **MERGED), GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true",
                              INPUT_BOARD="axioms", INPUT_EXPECT="0", INPUT_DATE="2026-12-14")
        (rec,) = out["records"]
        self.assertEqual((code, rec["board"], rec["mode"], rec["next"], rec["threshold"], rec["date"]),
                         (0, "axioms", "candidate", "0", "none", "2026-12-14"))
        empty = dict({"repos/%s/releases?per_page=100&page=1" % REPO: []}, **trees(SHA_C, "t1", None, None))
        code, out = self.plan(dict(empty, **MERGED), GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true",
                              INPUT_BOARD="both", INPUT_EXPECT="", INPUT_DATE="")
        self.assertEqual([r["board"] for r in out["records"]], ["main"])        # no proof-axioms/, proof-tokens/
        empty = dict({"repos/%s/releases?per_page=100&page=1" % REPO: []}, **trees(SHA_C, "t1", None, "k1"))
        code, out = self.plan(dict(empty, **MERGED), GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true",
                              INPUT_BOARD="tokens", INPUT_EXPECT="0", INPUT_DATE="2026-12-14")
        (rec,) = out["records"]
        self.assertEqual((code, rec["board"], rec["mode"], rec["next"], rec["threshold"], rec["tokens"]),
                         (0, "tokens", "candidate", "0", "none", "990"))

    def test_the_board_of_the_checking_cost(self):
        # The plan tells the publish job to install the counter, on this board only.
        old = trees(SHA_B, "t1", "a1", "k1", "c1")
        code, out = self.plan(store(trees(SHA_C, "t2", "a1", "k1", "c2"), old, MERGED, cost=1602451006588))
        self.assertEqual([(r["board"], r["mode"], r["next"], r["threshold"], r["tokens"], r["counter"], r["dir"])
                          for r in out["records"]],
                         [("main", "candidate", "2", "90", "", "false", "proof"),
                          ("cost", "candidate", "1", "1602451006588", "", "true", "proof-cost")])
        self.assertEqual(self.counted, [])
        # verified again by hand
        code, out = self.plan(store(trees(SHA_C, "t1", "a1", "k1", "c1"), old, cost=1602451006588),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="cost")
        self.assertEqual([(r["board"], r["mode"], r["publish"], r["threshold"], r["counter"]) for r in out["records"]],
                         [("cost", "verify", "false", "none", "true")])
        # The commit that adds proof-cost/ changes a proof directory, but the board has no record yet: a push
        # does not seed it, and does not fail.
        code, out = self.plan(store(trees(SHA_C, "t1", "a1", "k1", "c1"), trees(SHA_B, "t1", "a1", "k1")),
                              three_commits(dict(trees(SHA_C, "t1", "a1", "k1", "c1"), **trees(SHA_B, "t1", "a1", "k1")), None))
        self.assertEqual((code, out["records"], out["builds"]), (0, [], []), self.text)

    def test_the_board_of_the_lines(self):
        # The plan tells the publish job to count, on this board only, and does not count itself.
        old = trees(SHA_B, "t1", "a1", "k1", None, "l1")
        saved = F.BOARD_CONFIG["lines"]
        try:
            for no_rise in (False, True):
                F.BOARD_CONFIG["lines"] = dict(saved, tokens_must_not_rise=no_rise)
                code, out = self.plan(store(trees(SHA_C, "t2", "a1", "k1", None, "l2"), old, MERGED, lines=[900, 800]))
                self.assertEqual([(r["board"], r["mode"], r["next"], r["threshold"], r["tokens"], r["counter"], r["lines"], r["current_tokens"],
                                   r["dir"]) for r in out["records"]],
                                 [("main", "candidate", "2", "90", "", "false", "false", "", "proof"),
                                  ("lines", "candidate", "2", "800", "", "false", "true", "8000" if no_rise else "", "proof-lines")])
                self.assertEqual([(b["dir"], b["board"]) for b in out["builds"]], [("proof", "main"), ("proof-lines", "lines")])
                # verified again by hand: against the numbers that the record had to beat
                by_hand = dict(GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_BOARD="lines")
                same = trees(SHA_C, "t1", "a1", "k1", None, "l1")
                for scores, threshold, tokens in (([900, 800], "900", "9000"), ([900], "none", "")):
                    code, out = self.plan(store(same, old, lines=scores), **by_hand)
                    self.assertEqual([(r["board"], r["mode"], r["publish"], r["threshold"], r["current_tokens"]) for r in out["records"]],
                                     [("lines", "verify", "false", threshold, tokens if no_rise else "")])
                # record 0, by hand; a push does not seed the board
                before = trees(SHA_B, "t1", "a1", "k1")
                code, out = self.plan(store(same, before, MERGED), INPUT_EXPECT="0", **by_hand)
                self.assertEqual([(r["mode"], r["next"], r["threshold"], r["lines"], r["current_tokens"]) for r in out["records"]],
                                 [("candidate", "0", "none", "true", "")])
                code, out = self.plan(store(same, before), three_commits(dict(same, **before), None))
                self.assertEqual((code, out["records"], out["builds"]), (0, [], []), self.text)
        finally:
            F.BOARD_CONFIG["lines"] = saved
        self.assertEqual(self.counted, [])

    def test_inputs_are_validated(self):
        base = store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), MERGED)
        ok = dict(GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_REF="", INPUT_DATE="",
                  INPUT_EXPECT="", INPUT_BOARD="both")
        self.assertEqual(self.plan(dict(base), **ok)[0], 0)
        self.assertEqual(self.plan(dict(base), **dict(ok, INPUT_BOARD="main", INPUT_EXPECT="2"))[0], 0)
        for board in ("all", "both", "main", "axioms", "tokens", "cost"):
            self.assertEqual(self.plan(dict(base), **dict(ok, INPUT_BOARD=board))[0], 0, board)
        for bad in ({"INPUT_REF": "main"}, {"INPUT_REF": "$(id)"}, {"INPUT_DATE": "tomorrow"},
                    {"INPUT_DATE": "2026-02-31"}, {"INPUT_DATE": "2999-01-01"}, {"INPUT_DATE": "2026-12-01"},
                    {"INPUT_EXPECT": "2"}, {"INPUT_BOARD": "main", "INPUT_EXPECT": "7"},
                    {"INPUT_BOARD": "main", "INPUT_EXPECT": "x"}, {"INPUT_BOARD": "everything"},
                    {"INPUT_BOARD": "proof-tokens"},
                    {"GITHUB_REF": "refs/heads/feature"}):
            code, _ = self.plan(dict(base), **dict(ok, **bad))
            self.assertEqual(code, 1, bad)

    def decide(self, verd, board="main", mode="candidate", publish="true", nxt=None, export_sha="f" * 64):
        work = os.path.join(self.tmp, "d%d" % len(os.listdir(self.tmp)))
        F.write_json(os.path.join(work, "artifact", "artifact.json"), {"export_sha256": export_sha, "export_bytes": 10})
        if verd is not None:
            F.write_json(os.path.join(work, "verdict", "verdict.json"), verd)
        os.environ.update(BOARD=board, MODE=mode, PUBLISH=publish, PROOF_SHA=SHA_C, ENTRY="2",
                          NEXT=nxt or {"main": "2", "axioms": "1", "tokens": "1", "cost": "1", "lines": "1"}[board])
        self.fake(store(cost=1000000, lines=[1000]))
        code, text = self.quiet(F.main, ["decide", "--work", work])
        self.last_text = text
        return code, self.outputs(text), work

    def test_decide(self):
        def v(status, score, board="main"):
            return verdict(status, score, "f" * 64, board)

        code, out, work = self.decide(v("record", 80))
        self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "main-0002"))
        self.assertTrue(out["export_url"].endswith("/releases/download/main-0002/export.ndjson.zst"))
        self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["commit"], SHA_C)
        self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["entry"], 2)
        os.environ["ENTRY"] = ""
        work = os.path.join(self.tmp, "noentry")
        F.write_json(os.path.join(work, "artifact", "artifact.json"), {"export_sha256": "f" * 64, "export_bytes": 10})
        F.write_json(os.path.join(work, "verdict", "verdict.json"), v("record", 80))
        os.environ.update(BOARD="main", MODE="candidate", PUBLISH="true", NEXT="2")
        self.fake(store())
        self.assertEqual(self.quiet(F.main, ["decide", "--work", work])[0], 1)     # a record needs its entry number
        self.assertEqual(self.decide(v("record", 80), publish="false")[1]["action"], "none")
        for verd in (v("record", 90), v("record", 95), v("not-a-record", 95), v("invalid", None),
                     v("error", None), None, {"status": "record", "score": 1}, v("record", 80, "axioms")):
            self.assertEqual(self.decide(verd)[0], 1, verd)                   # fails loudly, publishes nothing
        self.assertEqual(self.decide(v("record", 80), nxt="5")[0], 1)         # the store moved meanwhile
        self.assertEqual(self.decide(verdict("record", 80, "e" * 64))[0], 1)  # verdict about another export
        # the same export as the current record, from a directory that differs from it: nothing
        # can be published and the directory must be restored, so the run fails, whatever the verdict
        for verd in (verdict("not-a-record", 90), verdict("record", 90)):
            code, out, _ = self.decide(verd, export_sha=HEX)
            self.assertEqual((code, out.get("action")), (1, None))

    def test_decide_on_the_axioms_board(self):
        def v(status, score):
            return verdict(status, score, "f" * 64, "axioms")

        code, out, _ = self.decide(v("record", 450), board="axioms")
        self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "axioms-0001"))
        self.assertEqual(self.decide(v("record", 500), board="axioms")[0], 1)   # its record is 500, not 90
        self.assertEqual(self.decide(verdict("record", 80, "f" * 64), board="axioms")[0], 1)   # a main verdict

    def test_decide_on_the_token_board(self):
        def v(status, score, sha="f" * 64):
            return verdict(status, score, sha, "tokens")

        code, out, work = self.decide(v("record", 999), board="tokens")
        self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "tokens-0001"))
        self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["score"], 999)
        # Fewer tokens with the same export (parentheses removed, say) is a record on this board:
        # the export of the record is not what decides here.
        code, out, _ = self.decide(v("record", 999, HEX), board="tokens", export_sha=HEX)
        self.assertEqual((code, out["action"]), (0, "publish"))
        # A directory that differs from the record but has as many tokens (a comment) cannot be
        # published, and must be restored: the run fails and says so.
        for verd, sha in ((v("not-a-record", 1000, HEX), HEX), (v("not-a-record", 1000), "f" * 64),
                          (v("not-a-record", 1200), "f" * 64)):
            code, out, _ = self.decide(verd, board="tokens", export_sha=sha)
            self.assertEqual((code, out.get("action")), (1, None))
        self.decide(v("not-a-record", 1000), board="tokens")
        self.assertIn("NOT PUBLISHED: proof-tokens/ on the default branch differs from tokens-0000 but does not have "
                      "fewer tokens (1000, record 1000). Restore the directory", self.last_text)
        self.assertEqual(self.decide(v("record", 999), board="tokens", nxt="2")[0], 1)
        self.assertEqual(self.decide(verdict("record", 999, "f" * 64), board="tokens")[0], 1)    # a main verdict
        self.assertEqual(self.decide(v("record", 1000, HEX), board="tokens", mode="verify", export_sha=HEX)[:2],
                         (0, {"action": "none"}))
        self.assertEqual(self.decide(v("record", 999, HEX), board="tokens", mode="verify", export_sha=HEX)[0], 1)

    def test_decide_on_the_board_of_the_checking_cost(self):
        def v(status, score, sha="f" * 64, **more):
            return verdict(status, score, sha, "cost", **dict({"instructions": score}, **more))

        code, out, work = self.decide(v("record", 999999), board="cost")
        self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "cost-0001"))
        self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["score"], 999999)
        for verd in (v("record", 1000000), v("not-a-record", 1000001), v("invalid", None), v("error", None), None,
                     v("record", 999999, instructions=None), v("record", 999999, instructions=5), verdict("record", 80, "f" * 64)):
            self.assertEqual(self.decide(verd, board="cost")[0], 1, verd)
        # The export of the record: the same proof, however small this count of it is.
        for verd in (v("record", 999000, HEX), v("not-a-record", 1000400, HEX)):
            code, out, _ = self.decide(verd, board="cost", export_sha=HEX)
            self.assertEqual((code, out.get("action")), (1, None))
            self.assertIn("NOT PUBLISHED", self.last_text)
        # Verified again: the same export, and a count that differs by at most 0.5%.  Nothing is published.
        for n in (1000000, 999000, 1001000, 995000, 1005000):
            self.assertEqual(self.decide(v("record", n, HEX), board="cost", mode="verify", export_sha=HEX)[:2],
                             (0, {"action": "none"}), n)
            self.assertIn("cost-0000 verified again: same export, score 1000000 (counted now: %d)" % n, self.last_text)
        for n in (994999, 1005001, 5):
            self.assertEqual(self.decide(v("record", n, HEX), board="cost", mode="verify", export_sha=HEX)[0], 1, n)
            self.assertIn("RE-VERIFICATION FAILED: same export, but this run counted %d instructions" % n, self.last_text)
        self.assertEqual(self.decide(v("record", 1000000), board="cost", mode="verify")[0], 1)       # another export
        self.assertIn("no longer reproduces the export of cost-0000", self.last_text)
        self.assertEqual(self.decide(v("record", 1000000, HEX, instructions=None), board="cost", mode="verify", export_sha=HEX)[0], 1)

    def test_decide_on_the_board_of_the_lines(self):
        def v(status, score, sha="f" * 64, **more):
            return verdict(status, score, sha, "lines", **dict({"lines": score, "tokens": 5}, **more))

        # as on the token board: the count decides, whatever the export is
        for sha in ("f" * 64, HEX):
            code, out, work = self.decide(v("record", 990, sha), board="lines", export_sha=sha)
            self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "lines-0001"))
            self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["score"], 990)
        code, out, _ = self.decide(v("not-a-record", 1000, HEX), board="lines", export_sha=HEX)
        self.assertEqual((code, out.get("action")), (1, None))
        self.assertIn("NOT PUBLISHED: proof-lines/ on the default branch differs from lines-0000 but does not have "
                      "fewer lines (1000, record 1000). Restore the directory", self.last_text)
        for verd in (v("not-a-record", 990), v("invalid", None), v("error", None), None, v("record", 990, lines=None),
                     v("record", 990, lines=5), verdict("record", 80, "f" * 64)):
            self.assertEqual(self.decide(verd, board="lines")[0], 1, verd)
        self.assertEqual(self.decide(v("record", 1000, HEX), board="lines", mode="verify", export_sha=HEX)[:2], (0, {"action": "none"}))
        for verd, sha in ((v("record", 999, HEX), HEX), (v("record", 1000), "f" * 64)):
            self.assertEqual(self.decide(verd, board="lines", mode="verify", export_sha=sha)[0], 1)

    def test_verify_mode(self):
        self.assertEqual(self.decide(verdict("record"), mode="verify", export_sha=HEX)[:2], (0, {"action": "none"}))
        self.assertEqual(self.decide(verdict("record", 90, "f" * 64), mode="verify")[0], 1)   # another export
        self.assertEqual(self.decide(verdict("record", 91), mode="verify", export_sha=HEX)[0], 1)   # another score
        self.assertEqual(self.decide(verdict("invalid", None), mode="verify", export_sha=HEX)[0], 1)

    def test_stage_record(self):
        def stage(board, number, routes):
            work = os.path.join(self.tmp, "s%d" % len(os.listdir(self.tmp)))
            F.write_json(os.path.join(work, "decision.json"), {"board": board, "record": number})
            F.write_json(os.path.join(work, "record.json"), record(board, number, 80))
            self.fake(routes)
            code, _ = self.quiet(F.main, ["stage-record", "--work", work])
            records = os.path.join(work, "records")
            found = {b: sorted(os.listdir(os.path.join(records, b))) for b in sorted(os.listdir(records))} if code == 0 else None
            return code, found, work

        code, found, _ = stage("main", 2, store())
        self.assertEqual((code, found), (0, {"main": ["0000.json", "0001.json", "0002.json"], "axioms": ["0000.json"],
                                             "tokens": ["0000.json"]}))
        self.assertEqual(stage("main", 3, store())[0], 1)                # the store is at 2
        code, found, _ = stage("tokens", 1, store())
        self.assertEqual((code, found["tokens"]), (0, ["0000.json", "0001.json"]))
        # A board without records has no directory, and the page leaves it out: no stand-in.
        code, found, work = stage("main", 0, {"repos/%s/releases?per_page=100&page=1" % REPO: []})
        self.assertEqual((code, found), (0, {"main": ["0000.json"]}))
        code, found, work = stage("main", 2, store(tokens=False))
        self.assertEqual((code, sorted(found)), (0, ["axioms", "main"]))

    def test_publish_checks_the_record_against_the_run(self):
        work = os.path.join(self.tmp, "p")
        os.makedirs(os.path.join(work, "verdict"))
        decision = {"board": "axioms", "record": 1, "tag": "axioms-0001", "commit": SHA_C, "score": 450,
                    "previous_score": 500, "export_sha256": "f" * 64, "export_bytes": 10, "entry": 2}
        with open(os.path.join(work, "export.ndjson.zst"), "wb") as f:
            f.write(b"z" * 7)
        F.write_json(os.path.join(work, "verdict", "verdict.json"), {})
        good = {"board": "axioms", "record": 1, "entry": 2, "score": 90, "total": {"score": 450}, "source": {"commit": SHA_C},
                "export": {"sha256": "f" * 64, "bytes": 10, "zst_bytes": 7}}
        done = {"repos/%s/releases/tags/axioms-0001" % REPO:
                {"draft": False, "immutable": True, "assets": [{"name": n} for n in F.RECORD_ASSETS]},
                "repos/%s/git/ref/tags/axioms-0001" % REPO: {"object": {"sha": SHA_C}}}

        def run(rec, dec=decision, routes=None, history=None):
            F.write_json(os.path.join(work, "decision.json"), dec)
            F.write_json(os.path.join(work, "record.json"), rec)
            gh = self.fake(dict(store(), **done) if routes is None else routes)
            saved, F.fetch_history = F.fetch_history, lambda repo, branch, git_dir, commit=None: history or three_commits()
            os.environ["DEFAULT_BRANCH"] = "main"
            try:
                code, text = self.quiet(F.main, ["publish", "--work", work])
            finally:
                F.fetch_history = saved
            created = [a for a, _ in gh.calls if a[:2] == ["release", "create"]]
            return code, created

        code, created = run(good)
        self.assertEqual((code, len(created)), (0, 1))
        self.assertEqual(created[0][2:7], ["axioms-0001", "--repo", REPO, "--target", SHA_C])
        for bad in (dict(good, board="main"), dict(good, record=2), dict(good, total={"score": 451}),
                    dict(good, source={"commit": SHA_A}), dict(good, export=dict(good["export"], zst_bytes=8)),
                    dict(good, export=dict(good["export"], sha256="e" * 64)), dict(good, entry=3), dict(good, entry="2"),
                    {k: v for k, v in good.items() if k != "entry"}):
            self.assertEqual(run(bad), (1, []), bad)
        self.assertEqual(run(dict(good, entry=5), dict(decision, entry=5)), (1, []))          # not what the store says
        self.assertEqual(run(good, dict(decision, record=2, tag="axioms-0002")), (1, []))     # store is at 1
        # the same if record.json agrees with the decision: a number is never left out
        self.assertEqual(run(dict(good, record=2), dict(decision, record=2, tag="axioms-0002")), (1, []))
        self.assertEqual(run(good, dict(decision, tag="main-0001")), (1, []))                 # tag of another board
        taken = store()
        taken["repos/%s/releases?per_page=100&page=1" % REPO].append(release("axioms", 1))
        taken["repos/%s/releases/assets/701" % REPO] = record("axioms", 1, 460)
        self.assertEqual(run(good, routes=taken), (1, []))                                    # already published
        # A later submission on another board was published while this run was at work: with the entry
        # after ours.  Ours is still what the plan said.
        later = "d" * 40
        history = FakeHistory([(c, three_commits().trees(c), "submissions/x.json") for c in (SHA_A, SHA_B, SHA_C)]
                              + [(later, {"main": "t2", "axioms": "a2", "tokens": "k9"}, "submissions/d.json")])
        overtaken = dict(store(), **done)
        overtaken["repos/%s/releases?per_page=100&page=1" % REPO].append(release("tokens", 1))
        overtaken["repos/%s/releases/assets/901" % REPO] = record("tokens", 1, 900, later, entry=3)
        code, created = run(good, routes=dict(overtaken), history=history)
        self.assertEqual((code, len(created)), (0, 1))
        self.assertEqual(run(dict(good, entry=4), dict(decision, entry=4), dict(overtaken), history), (1, []))


# ------------------------------------------------------------------------------ merged, not yet published

def person(who, **more):
    return json.dumps(dict({"submitter": who, "models": ["Model of " + who], "summary": "By %s." % who}, **more)) + "\n"


@unittest.skipUnless(os.path.isfile(CHECK_SOURCE), "judge/check_source.py is not here")
class Pending(Repository):
    """The history of main as fltci.py reads it from a repository, and the submissions that the page
    lists before they are records."""

    def setUp(self):
        super().setUp()
        self.root = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        self.base = self.merge(dict({d + "/FLT/A.lean": "-- seed\n" for d in F.BOARDS.values()},
                                    **{"submissions/seed.json": person("Seed")}))
        self.records = [record("main", 0, 100, self.base, entry=0), record("axioms", 0, 500, self.base, entry=0),
                        record("tokens", 0, 1000, self.base, entry=0)]
        self.runs, self.jobs, self.more, self.number = [], {}, {}, 40
        self.pulls = {}
        os.environ.update(DEFAULT_BRANCH="main", RUNNER_TEMP=self.tmp)

    def read(self):
        return F.fetch_history(REPO, "main", os.path.join(self.tmp, "h%d.git" % len(os.listdir(self.tmp))))

    def submit(self, files, who, score="Valid: main 90 (record 100)", state="success", creator=F.BOT_LOGIN):
        """A merged submission, with the pull request and the status that the judge left on its head."""
        self.number += 1
        sha = self.merge(dict(files, **{"submissions/%s.json" % who.lower(): person(who)}))
        head = "%040x" % (0xfee000 + self.number)
        self.pulls[sha] = self.number
        self.more["repos/%s/commits/%s/pulls?per_page=100" % (REPO, sha)] = [
            {"number": self.number, "merged_at": "x", "merge_commit_sha": sha, "head": {"sha": head}}]
        self.more["repos/%s/git/trees/%s" % (REPO, head)] = self.listing(sha)
        self.more["repos/%s/commits/%s/statuses?per_page=100" % (REPO, head)] = [
            {"context": "another", "state": "failure", "creator": {"login": "x"}, "description": "no"},
            {"context": F.STATUS_CONTEXT, "state": state, "creator": {"login": creator}, "description": score},
            {"context": F.STATUS_CONTEXT, "state": "pending", "creator": {"login": F.BOT_LOGIN}, "description": "Checking"}]
        return sha

    def listing(self, sha):
        return {"tree": [{"path": line.split("\t")[1], "type": line.split()[1], "sha": line.split()[2]}
                         for line in self.run_git(self.origin, "ls-tree", sha).splitlines()]}

    def run_of(self, sha, status="in_progress", event="push", title="", jobs=(), number=None, conclusion=None):
        run = {"id": number or 900 + len(self.runs), "event": event, "head_sha": sha, "status": status, "display_title": title,
               "conclusion": conclusion}
        self.runs.insert(0, run)
        self.more["repos/%s/actions/runs/%d/jobs?per_page=100" % (REPO, run["id"])] = {
            "jobs": [{"name": n, "status": "completed" if c else "in_progress", "conclusion": c} for n, c in jobs]}
        return run["id"]

    def pending(self, **more):
        """What the page of this moment would list: {(board, commit): entry of pending.json}."""
        routes = dict(store_routes(self.records), **self.more)
        routes["repos/%s/actions/workflows/record.yml/runs?per_page=100" % REPO] = {"workflow_runs": self.runs}
        for line in self.run_git(self.origin, "ls-tree", "-r", "refs/heads/main", "submissions").splitlines():
            oid = line.split()[2]
            raw = subprocess.run(["git", "--git-dir", self.origin, "cat-file", "blob", oid], stdout=subprocess.PIPE).stdout
            routes["repos/%s/git/blobs/%s" % (REPO, oid)] = {"encoding": "base64", "size": len(raw),
                                                             "content": F.base64.encodebytes(raw).decode()}
        routes.update(more)
        self.fake(routes)
        out = os.path.join(self.tmp, "o%d" % len(os.listdir(self.tmp)))
        saved, F.counted_tokens = F.counted_tokens, lambda repo, commit, board, work: self.tokens
        try:
            code, self.text = self.quiet(F.main, ["records", "--pending", "--out", out])
        finally:
            F.counted_tokens = saved
        self.assertEqual(code, 0, self.text)
        path = os.path.join(out, "pending.json")
        self.out = out
        if not os.path.exists(path):
            return {}
        return {(p["board"], p["commit"]): p for p in F.read_json(path)["pending"]}

    tokens = 900

    def test_which_commits_are_submissions(self):
        # History.metadata must agree with judge/check_source.py, which decides at the publication
        made = [self.root, self.base,
                self.merge({"proof/FLT/A.lean": "-- 1\n", "submissions/a.json": person("A")}),
                self.merge({"proof/FLT/A.lean": "-- 2\n", "submissions/a.json": person("A 2")}),
                self.merge({"proof-tokens/FLT/A.lean": "-- 1\n", "submissions/a.tok-1.json": person("A 3")}),
                self.merge({"proof/FLT/A.lean": "-- 3\n"}),
                self.merge({"proof/FLT/A.lean": "-- 4\n", "submissions/a.json": person("A 4"), "submissions/b.json": person("B")}),
                self.merge({"proof/FLT/A.lean": "-- 5\n", "submissions/b.json": person("B 2")}, remove=["submissions/a.json"]),
                self.merge({"proof/FLT/A.lean": "-- 6\n", "submissions/a b.json": person("C")}),
                self.merge({"proof/FLT/A.lean": "-- 7\n", "submissions/x.y.z.json": person("C")}),
                self.merge({"README.md": "r3\n"})]
        history = self.read()
        self.assertEqual(history.commits, made)
        self.assertEqual([history.is_submission(c) for c in made], [False, True, True, True, True] + [False] * 6)
        self.assertEqual([history.changed(c) for c in made[1:5]], [list(F.BOARDS), ["main"], ["main"], ["tokens"]])
        for i, c in enumerate(made[1:]):
            git_dir = os.path.join(self.tmp, "cs%d.git" % i)
            F.fetch_commit_objects(REPO, c, git_dir, "parent")
            p = subprocess.run([sys.executable, "-I", CHECK_SOURCE, "--repo", git_dir, "--proof-dir", "proof", "--extract", c,
                                os.path.join(self.tmp, "x%d" % i), "--metadata", "parent"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertEqual(p.returncode == 0, history.metadata(c) is not None, (c, p.stdout.decode()))
        # no contents were fetched, and nothing of the trees is missing
        kinds = self.run_git(history.git_dir, "cat-file", "--batch-all-objects", "--batch-check")
        self.assertNotIn(" blob ", kinds)

    def test_a_commit_that_is_not_there_yet(self):
        late, seen, real = [], [], F.git

        def slow(git_dir, *args, **kw):
            if "fetch" in args:
                seen.append(1)
                if len(seen) == 3:                            # the push becomes visible at the third fetch
                    late.append(self.merge({"README.md": "late\n"}))
            return real(git_dir, *args, **kw)

        F.git = slow
        try:
            with self.assertRaisesRegex(F.Fail, "is not a commit of main"):
                F.fetch_history(REPO, "main", os.path.join(self.tmp, "never.git"), "9" * 40)
            self.assertEqual(len(seen), 1 + len(F.RETRY_DELAYS))
            self.assertEqual(F.fetch_history(REPO, "main", os.path.join(self.tmp, "now.git"), late[0]).tip, late[0])
        finally:
            F.git = real

    def test_from_the_merge_to_the_record(self):
        self.assertEqual(self.pending(), {})
        a = self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        self.run_of(a, jobs=[("Plan", "success")])
        got = self.pending()
        self.assertEqual(list(got), [("main", a)])
        entry = got["main", a]
        self.assertEqual({k: entry[k] for k in ("dir", "state", "entry", "submitter", "models", "summary", "pr", "score")},
                         {"dir": "proof", "state": "verifying", "entry": 1, "submitter": "Ann", "models": ["Model of Ann"],
                          "summary": "By Ann.", "pr": 41, "score": 90})
        self.assertRegex(entry["date"], F.DATE_RE)
        # a submission to tokens, while main is at work, is listed next to it, with its own number
        t = self.submit({"proof-tokens/FLT/A.lean": "-- t\n"}, "Tom", "Valid: tokens 1 (record 2)")
        self.run_of(t, "queued")
        got = self.pending()
        self.assertEqual([(k, p["entry"], p["state"], p["score"]) for k, p in got.items()],
                         [(("main", a), 1, "verifying", 90), (("tokens", t), 2, "verifying", 900)])   # tokens are counted
        # tokens is published first, then main: each disappears when it is, and no number changes
        self.records.append(record("tokens", 1, 900, t, entry=2))
        self.assertEqual([(k, p["entry"]) for k, p in self.pending().items()], [(("main", a), 1)])
        self.records.append(record("main", 1, 90, a, entry=1))
        self.assertEqual(self.pending(), {})
        self.assertFalse(os.path.exists(os.path.join(self.out, "pending.json")))

    def test_two_boards_of_one_submission(self):
        both = self.submit({"proof/FLT/A.lean": "-- b\n", "proof-axioms/FLT/A.lean": "-- b\n"}, "Bea",
                           "Valid: main 80 (record 100); axioms 400 (record 500)")
        run = self.run_of(both, jobs=[("Plan", "success")])
        got = self.pending()
        self.assertEqual({k: (p["entry"], p["score"], p["state"]) for k, p in got.items()},
                         {("main", both): (1, 80, "verifying"), ("axioms", both): (1, 400, "verifying")})
        # one board is done and the other failed, while the run goes on
        self.records.append(record("main", 1, 80, both, entry=1))
        self.more["repos/%s/actions/runs/%d/jobs?per_page=100" % (REPO, run)] = {"jobs": [
            {"name": "Plan", "status": "completed", "conclusion": "success"},
            {"name": "Record (main) / Verify and publish", "status": "completed", "conclusion": "success"},
            {"name": "Record (axioms) / Verify and publish", "status": "completed", "conclusion": "failure"},
            {"name": "Record (axioms) / Leaderboard / Build the page", "status": "in_progress", "conclusion": None}]}
        self.assertEqual({k: p["state"] for k, p in self.pending().items()}, {("axioms", both): "failed"})

    def test_how_the_verification_stands(self):
        a = self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        other = self.submit({"proof-tokens/FLT/A.lean": "-- t\n"}, "Tom")
        by_hand = "Record run by hand: board %s, commit %s, publish %s"
        plan, publish = "Record (main) / Plan", "Record (main) / Verify and publish"
        cases = [
            ("merged", []),                                                       # no run yet
            ("merged", [dict(sha=other)]),                                        # the run of another commit
            ("verifying", [dict(sha=a, status="queued")]),
            ("verifying", [dict(sha=a, status="waiting")]),
            ("verifying", [dict(sha=a, jobs=[("Plan", None)])]),
            ("verifying", [dict(sha=a, jobs=[("Plan", "success"), (plan, "success"), (publish, None)])]),
            ("verifying", [dict(sha=a, jobs=[("Plan", "success"), (publish, "success")])]),      # the release is there now
            ("failed", [dict(sha=a, jobs=[("Plan", "failure")])]),
            ("failed", [dict(sha=a, jobs=[("Plan", "success"), (plan, "failure"), (publish, "skipped")])]),
            ("failed", [dict(sha=a, jobs=[("Plan", "success"), (publish, "failure")])]),
            ("failed", [dict(sha=a, jobs=[("Plan", "success"), (publish, "cancelled")])]),
            ("failed", [dict(sha=a, status="completed")]),
            # cancelled by hand, before or after the plan of the board: no longer being verified
            ("failed", [dict(sha=a, status="completed", conclusion="cancelled")]),
            ("failed", [dict(sha=a, status="completed", conclusion="cancelled", jobs=[("Plan", "success"), (plan, "cancelled")])]),
            ("failed", [dict(sha=a, jobs=[("Plan", "success"), (plan, "cancelled"), (publish, "skipped")])]),
            # a run by hand takes over from the run that failed
            ("verifying", [dict(sha=a, status="completed"), dict(sha=other, event="workflow_dispatch",
                                                                 title=by_hand % ("main", a, "true"))]),
            ("verifying", [dict(sha=a, status="completed"), dict(sha=other, event="workflow_dispatch",
                                                                 title=by_hand % ("all", "head", "true"))]),
            ("failed", [dict(sha=a, status="completed"), dict(sha=other, event="workflow_dispatch",
                                                              title=by_hand % ("all", "head", "false"))]),     # only a trial
            ("failed", [dict(sha=a, status="completed"), dict(sha=other, event="workflow_dispatch",
                                                              title=by_hand % ("tokens", "head", "true"))]),
            ("failed", [dict(sha=a, status="completed"), dict(sha=other, event="workflow_dispatch", title="FLTspeedrun record")]),
        ]
        for want, runs in cases:
            self.runs = []
            for r in runs:
                self.run_of(**r)
            self.assertEqual(self.pending()["main", a]["state"], want, runs)
        # if the runs cannot be read, the page does not claim that it is being verified
        self.run_of(a)
        for bad in (F.Fail("gh api failed: HTTP 403: Resource not accessible by integration"), {"message": "?"}):
            got = self.pending(**{"repos/%s/actions/workflows/record.yml/runs?per_page=100" % REPO: bad})
            self.assertEqual(got["main", a]["state"], "merged")

    def test_the_score_is_only_what_the_judge_said(self):
        a = self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        head = [k for k in self.more if "/statuses?" in k][0]
        good = self.more[head]
        self.assertEqual(self.pending()["main", a]["score"], 90)

        def ours(**change):
            return [good[0], dict(good[1], **change), good[2]]

        for form in ("Valid: main 89 (record 1,000)", "Valid: main 89 < 1,000"):
            self.assertEqual(self.pending(**{head: ours(description=form)})["main", a]["score"], 89)
        for bad in (ours(state="failure"), ours(creator={"login": "ann"}), ours(creator=None), [good[0]], [], [good[2]] + good,
                    ours(description="Valid: main 90 (record 90)"), ours(description="Valid: main 100 (record 200)"),
                    ours(description="Valid: main 90 < 90"), ours(description="Valid: main 100 < 200"),
                    ours(description="Valid: main 100 < 90"),
                    ours(description="Valid: axioms 90 (record 100)"), ours(description=None),
                    ours(description="Valid: main 90 (record 100); tokens 5 (record 6)"),
                    ours(description="Valid: main 90 (record 100); main 80 (record 100)"),
                    ours(description="Valid: main 9000 (record 10000)"), ours(description="Valid: main 0,090 (record 0,100)"),
                    ours(description="Valid: main 90 (record 100) "), ours(description="valid: main 90 (record 100)"),
                    ours(description="Valid: main 90 (record 100); "), F.Fail("gh api failed: HTTP 404"), {"message": "?"}):
            got = self.pending(**{head: bad})["main", a]
            self.assertEqual((got["score"], got["entry"], got["submitter"], got["pr"]), (None, 1, "Ann", 41), bad)
        # the head whose status it is must have the directory that was merged
        tree = [k for k in self.more if "/git/trees/" in k][0]
        self.assertIsNone(self.pending(**{tree: {"tree": [{"path": "proof", "type": "tree", "sha": "1" * 40}]}})["main", a]["score"])
        # without its pull request there is no score, and no link
        pulls = [k for k in self.more if k.endswith("/pulls?per_page=100")][0]
        got = self.pending(**{pulls: []})["main", a]
        self.assertEqual((got["score"], got["pr"], got["submitter"]), (None, None, "Ann"))

    def test_the_status_line_is_read_back_as_it_is_written(self):
        gate = {"kind": "go", "head_sha": SHA_A, "boards": {
            b: {"dir": F.BOARDS[b], "artifact": "x", "current_score": 1234567 * (k + 1)} for k, b in enumerate(F.BOARDS)}}
        verdicts = {b: ({"status": "record", "score": 1200 + k, "sha256": HEX}, "") for k, b in enumerate(F.BOARDS)}
        state, description, _ = F.outcome(gate, verdicts)
        self.assertEqual((state, F.judged_scores(description[:140])),
                         ("success", {b: (1200 + k, 1234567 * (k + 1)) for k, b in enumerate(F.BOARDS)}))
        for other in ("Not accepted: main not valid", "", description[:60]):
            self.assertEqual(F.judged_scores(other), {})
        # Both forms: four boards with long numbers need the one without the word "record".
        numbers = {"main": (13000000, 13810345), "axioms": (33000000, 35111861), "tokens": (500000, 590266),
                   "cost": (1311256721542, 1602451006588)}
        for boards, short in ((("main",), False), (("main", "axioms", "cost"), False), (tuple(numbers), True)):
            gate["boards"] = {b: {"dir": F.BOARDS[b], "artifact": "x", "current_score": numbers[b][1]} for b in boards}
            verdicts = {b: ({"status": "record", "score": numbers[b][0], "sha256": HEX}, "") for b in boards}
            state, description, _ = F.outcome(gate, verdicts)
            self.assertEqual((state, " < " in description, len(description) <= 140), ("success", short, True), description)
            self.assertEqual(F.judged_scores(description), {b: numbers[b] for b in boards})
        for bad in ("Valid: main 90 <100", "Valid: main 90 < 100)", "Valid: main 90 (record < 100)", "Valid: main 90 < 1000",
                    "Valid: main 90 (record 100", "Valid: main 90 < 100 (record 100)"):
            self.assertEqual(F.judged_scores(bad), {}, bad)

    def test_a_directory_that_was_restored(self):
        a = self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        self.run_of(a, "completed")
        self.assertEqual(self.pending()["main", a]["state"], "failed")
        self.merge({"proof/FLT/A.lean": "-- seed\n"}, "Restore proof/")
        self.assertEqual(self.pending(), {})
        # the next one stands alone, and the failed one keeps its number
        b = self.submit({"proof/FLT/A.lean": "-- b\n"}, "Bob")
        got = self.pending()
        self.assertEqual([(k, p["entry"]) for k, p in got.items()], [(("main", b), 2)])

    def test_several_submissions_to_one_board(self):
        made = [self.submit({"proof/FLT/A.lean": "-- %d\n" % i}, "Ann%d" % i, "Valid: main %d (record 100)" % (90 - i))
                for i in range(5)]
        got = self.pending()
        self.assertEqual([(k[1], p["entry"]) for k, p in got.items()], list(zip(made, range(1, 6)))[-F.MAX_PENDING:])

    def test_a_server_that_does_not_answer(self):
        # git reaches a server that accepts the connection and then says nothing: after the time limit the
        # page is built without them, and nothing of the look-up goes on
        self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        server = socket.create_server(("127.0.0.1", 0))
        saved = F.GIT_HOST, F.PENDING_SECONDS
        F.GIT_HOST, F.PENDING_SECONDS = "http://127.0.0.1:%d/" % server.getsockname()[1], 1.5
        began = time.monotonic()
        try:
            self.assertEqual(self.pending(), {})
        finally:
            F.GIT_HOST, F.PENDING_SECONDS = saved
            server.close()
        self.assertLess(time.monotonic() - began, 20)
        self.assertIn("::warning::The page is built without the submissions that are being verified: looking for them took "
                      "more than 1.5 seconds", self.text)
        self.assertTrue(os.path.exists(os.path.join(self.out, "main", "0000.json")))
        self.assertEqual(signal.getitimer(signal.ITIMER_REAL)[0], 0)
        self.assertEqual([p for p in os.listdir(self.tmp) if p.startswith("pending-")], [])       # cleaned up

    def test_the_time_limit(self):
        # it also ends a program that hangs, and work that catches the errors of single entries
        self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        saved, F.PENDING_SECONDS = (F.submission_metadata, F.PENDING_SECONDS), 1.5
        F.submission_metadata = lambda *a: subprocess.run(["sleep", "60"])
        began = time.monotonic()
        try:
            self.assertEqual(self.pending(), {})
        finally:
            F.submission_metadata, F.PENDING_SECONDS = saved
        self.assertLess(time.monotonic() - began, 20)
        self.assertFalse(issubclass(F.OutOfTime, F.PENDING_ERRORS))
        # well below the limit of the job, whose other steps need their time too
        build = job(workflows()["page.yml"], "build")
        self.assertLessEqual(F.PENDING_SECONDS * 3, 60 * int(re.search(r"timeout-minutes: (\d+)", build).group(1)))
        with F.time_limit(5, "this"):
            pass
        time.sleep(0.01)                                                   # nothing is left behind
        self.assertEqual(signal.getitimer(signal.ITIMER_REAL)[0], 0)

    def test_a_stalled_fetch_is_tried_again(self):
        # the plan jobs have no limit of their own but that of the job: a quiet connection is given up
        server, seen = socket.create_server(("127.0.0.1", 0)), []

        def count():
            while True:
                try:
                    seen.append(server.accept())
                except OSError:
                    return

        threading.Thread(target=count, daemon=True).start()
        saved = F.GIT_HOST, F.STALLED_SECONDS
        F.GIT_HOST, F.STALLED_SECONDS = "http://127.0.0.1:%d/" % server.getsockname()[1], 1
        try:
            with self.assertRaisesRegex(F.Fail, "cannot fetch main"):
                self.read()
        finally:
            F.GIT_HOST, F.STALLED_SECONDS = saved
            server.close()
            for connection, _ in seen:
                connection.close()
        self.assertGreaterEqual(len(seen), 4)

    def test_hostile_metadata(self):
        # The judge refuses such a file before the merge.  If one were merged, the page would still be built.
        a = self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        blob = "repos/%s/git/blobs/%s" % (REPO, self.run_git(self.origin, "rev-parse", a + ":submissions/ann.json"))

        def as_blob(text, **more):
            raw = text.encode()
            return dict({"encoding": "base64", "size": len(raw), "content": F.base64.b64encode(raw).decode()}, **more)

        got = self.pending(**{blob: as_blob(person("<script>" + chr(0x202E) + "x" * 200, summary="::error::x " + "y" * 400))})
        entry = got["main", a]
        self.assertEqual((len(entry["submitter"]), len(entry["summary"])), (80, 300))
        self.assertNotIn(chr(0x202E), entry["submitter"])
        self.assertNotIn("::error::", self.text)                       # and nothing of it is in the log
        for bad in (as_blob("{"), as_blob("[1]"), as_blob("[" * 100000), as_blob('{"submitter": 3, "models": [], "summary": "x"}'),
                    as_blob(person("A", models="x")), as_blob(person("A", models=["m"] * 9)), as_blob(person("A"), size=10 ** 9),
                    as_blob(person("A"), encoding="none"), {"message": "Not Found"}, F.Fail("gh api failed: HTTP 404")):
            got = self.pending(**{blob: bad})["main", a]
            self.assertEqual((got["submitter"], got["models"], got["summary"], got["entry"], got["score"]),
                             (None, None, None, 1, 90))

    def test_the_page_is_built_without_them_if_need_be(self):
        self.submit({"proof/FLT/A.lean": "-- a\n"}, "Ann")
        saved = F.fetch_history
        F.fetch_history = lambda *a, **kw: (_ for _ in ()).throw(F.Fail("cannot fetch main\n::error::x"))
        try:
            self.assertEqual(self.pending(), {})
        finally:
            F.fetch_history = saved
        self.assertIn("::warning::The page is built without the submissions that are being verified: cannot fetch main?", self.text)
        self.assertTrue(os.path.exists(os.path.join(self.out, "main", "0000.json")))
        self.assertEqual(self.outputs(self.text)["ready"], "true")
        # without --pending (a maintainer), nothing is looked up
        self.fake(store_routes(self.records))
        self.assertEqual(self.quiet(F.main, ["records", "--out", os.path.join(self.tmp, "plain")])[0], 0)


# ------------------------------------------------------------------------------ cost.yml

COUNTS = "repos/%s/contents/instructions.json" % REPO
E1, E2, E3, E4 = ("%064x" % n for n in range(1, 5))          # exports
OLD, NEW = 1809156712345, 1738206157811                      # counts
COUNTED = b'{"instructions": %d, "accepted": true}' % NEW     # what a job hands over


class CheckingCost(Base):
    def file(self, exports, blob="1" * 40, **more):
        """The API's answer for the file of counts on its branch."""
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            lean = json.load(f)["judging"]["lean_version"]
        d = {"lean": lean, "counter": "Some Program 9", "unit": "user-space instructions"}
        raw = (json.dumps(dict(d, exports=exports, **more), indent=1) + "\n").encode()
        return {"type": "file", "encoding": "base64", "sha": blob,
                "content": base64.encodebytes(raw).decode()}

    def routes(self, *files, **more):
        """Two records of main, one of axioms with the export of main-0001, and two of tokens, the
        first with the export of main-0000 and none in its release.  files: the file of counts at
        successive reads."""
        routes = store_routes([record("main", 0, 100, sha=E1), record("main", 1, 90, sha=E2),
                               record("axioms", 0, 500, sha=E2), record("tokens", 0, 1000, sha=E1),
                               record("tokens", 1, 900, sha=E3)])
        for rel in routes["repos/%s/releases?per_page=100&page=1" % REPO]:
            if rel["tag_name"] not in ("tokens-0000", "base-v1"):
                rel["assets"].append({"id": 9, "name": "export.ndjson.zst", "size": 5})
        if files:
            routes[COUNTS + "?ref=checking-cost"] = Answers(*files)
        return dict(routes, **more)

    def plan(self, *files, only=""):
        os.environ["ONLY"] = only
        self.fake(self.routes(*files))
        code, text = self.quiet(F.main, ["cost-plan"])
        if code:
            return text
        return [(x["sha"], x["tag"]) for x in json.loads(self.outputs(text)["exports"])]

    def test_the_plan(self):
        # each export once, with a release that has it, whatever the boards of its records
        one, two, three = (E1, "main-0000"), (E2, "main-0001"), (E3, "tokens-0001")
        self.assertEqual(self.plan(self.file({})), [one, two, three])
        self.assertEqual(self.plan(self.file({E2: OLD, E4: OLD})), [one, three])
        self.assertEqual(self.plan(self.file({E1: OLD, E2: OLD, E3: OLD})), [])
        # one export by hand, also if it has a count
        for counted in ({}, {E2: OLD}):
            self.assertEqual(self.plan(self.file(counted), only=" %s " % E2), [two])
        self.assertIn("no release of a record has this export", self.plan(self.file({}), only=E4))
        for bad in ("main-0001", E2[:-1], E2 + "0", E2[:-1] + "A", "$(id)", E2 + "\n" + E1):
            self.assertIn("only must be the SHA-256", self.plan(self.file({}), only=bad))
        saved, F.MAX_COUNTED = F.MAX_COUNTED, 2
        try:
            self.assertEqual(self.plan(self.file({})), [one, two])
        finally:
            F.MAX_COUNTED = saved

    def test_exports_of_another_base_are_not_counted(self):
        # Lean's kernel of the season cannot read the export of a board with another Lean.
        seeded = self.routes
        listing = "repos/%s/releases?per_page=100&page=1" % REPO
        rel = release("lines", 0)
        rel["assets"].append({"id": 9, "name": "export.ndjson.zst", "size": 5})
        self.routes = lambda *files, **more: dict(seeded(*files, **more), **{
            "repos/%s/releases/assets/1300" % REPO: record("lines", 0, 89356, sha=E4), listing: seeded()[listing] + [rel]})
        self.assertEqual(self.plan(self.file({})), [(E1, "main-0000"), (E2, "main-0001"), (E3, "tokens-0001")])
        self.assertIn("no release of a record has this export", self.plan(self.file({}), only=E4))

    def test_an_export_that_the_judge_counted(self):
        # E3 is a record of the board cost, so its count is in that record: it is not counted for the file, and
        # a count that is made all the same (it was a record of tokens first, or by hand) is not stored.
        seeded = self.routes
        self.routes = lambda *files, **more: dict(seeded(*files, **more), **{
            "repos/%s/releases/assets/1100" % REPO: record("cost", 0, OLD, sha=E3),
            "repos/%s/releases?per_page=100&page=1" % REPO:
                seeded()["repos/%s/releases?per_page=100&page=1" % REPO] + [release("cost", 0)]})
        one, two, three = (E1, "main-0000"), (E2, "main-0001"), (E3, "tokens-0001")
        self.assertEqual(self.plan(self.file({})), [one, two])
        self.assertEqual(self.plan(self.file({}), only=E3), [three])
        code, text, sent = self.store({E3: COUNTED, E2: COUNTED}, self.file({}))
        self.assertEqual((code, self.outputs(text), len(sent)), (0, {"stored": "true"}, 1))
        self.assertEqual(json.loads(base64.b64decode(sent[0]["content"]))["exports"], {E2: NEW})
        self.assertIn("%s has the count 1,809,156,712,345 already, which stays." % E3, text)
        code, text, sent = self.store({E3: COUNTED}, self.file({}))
        self.assertEqual((code, self.outputs(text), sent), (0, {"stored": "false"}, []))

    def test_nothing_is_counted_for_a_file_that_cannot_take_it(self):
        self.assertIn("there is no instructions.json on the branch checking-cost", self.plan())
        good = self.file({})
        for bad, why in ((self.file({E1: 0}), "exports.%s" % E1),
                         (self.file({}, unit="cycles"), "unit"),
                         (self.file({}, more=1), "unknown key"),
                         (self.file({}, lean="4.35.0"), "those of Lean 4.35.0"),
                         (dict(good, content="AAAA"), "not valid JSON"),
                         (dict(good, encoding="none", content=""), "cannot be read"),
                         ([], "cannot be read")):
            self.assertIn(why, self.plan(bad))

    def test_the_export_of_a_release(self):
        def fetch(tag, sha, packed=zstd(EXPORT), limit=len(EXPORT)):
            def fake_fetch(url, dest, limit, tries=4):
                self.fetched = url, limit
                with open(dest, "wb") as f:
                    f.write(packed)

            config, out = os.path.join(self.tmp, "config.json"), tempfile.mkdtemp(dir=self.tmp)
            F.write_json(config, {"export": {"max_bytes": limit}})
            self.fake()                                              # the API is not asked
            saved, F.fetch_url = F.fetch_url, fake_fetch
            try:
                code, text = self.quiet(F.main, ["cost-export", "--tag", tag, "--sha", sha,
                                                 "--out", out, "--config", config])
            finally:
                F.fetch_url = saved
            return code, text, out

        sha = hashlib.sha256(EXPORT).hexdigest()
        code, _, out = fetch("main-0001", sha)
        self.assertEqual((code, os.listdir(out)), (0, ["export.ndjson"]))
        self.assertEqual(F.sha256_file(os.path.join(out, "export.ndjson")), sha)
        url = "https://github.com/%s/releases/download/main-0001/export.ndjson.zst" % REPO
        self.assertEqual(self.fetched, (url, F.MAX_ARTIFACT_ZIP))
        for args, why in ((("main-0001", E1), "does not have the SHA-256"),
                          (("base-v1", sha), "bad release tag"),
                          (("main-0001/../x", sha), "bad release tag"),
                          (("main-0001", "x"), "bad release tag"),
                          (("main-0001", sha, b"no zstd"), "not valid zstd data"),
                          (("main-0001", sha, zstd(EXPORT), len(EXPORT) - 1), "is larger than")):
            code, text, _ = fetch(*args)
            self.assertEqual(code, 1)
            self.assertIn(why, text)

    def test_what_a_job_hands_over(self):
        self.assertEqual(F.handed_over(b'{"instructions": %d, "accepted": true}' % OLD), OLD)
        self.assertEqual(F.handed_over(b'{"accepted":true,"instructions":%d}\n' % OLD), OLD)
        n = str(OLD).encode()
        for bad in (b"", b"\xff", n, b"[" * F.MAX_COUNT_JSON,
                    b'[["instructions", %s], ["accepted", true]]' % n,
                    b'{"instructions": %s}' % n, b'{"instructions": %s, "accepted": false}' % n,
                    b'{"instructions": %s, "accepted": 1}' % n,
                    b'{"instructions": %s, "accepted": true, "x": 1}' % n,
                    b'{"instructions": %s, "accepted": true} x' % n) + tuple(
                b'{"instructions": %s, "accepted": true}' % v
                for v in (b"0", b"-" + n, b'"%s"' % n, n + b".0", b"1e12", b"true", b"null", b"NaN",
                          b"[%s]" % n, b"999999999", b"1000000000000001", b"9" * 900)):
            with self.assertRaises(F.Fail, msg=bad):
                F.handed_over(bad)

    def store(self, results, *files, put=({},)):
        """cost-store for the exports of 'results': {SHA-256: what its job handed over, or None}.
        put: the answers to the attempts to write.  Returns (exit status, output, what was sent)."""
        tags = {E1: "main-0000", E2: "main-0001", E3: "tokens-0001"}
        os.environ["EXPORTS"] = F.compact([{"sha": sha, "tag": tags[sha]} for sha in results])

        def members(repo, run_id, name, wanted, work):
            self.assertTrue(name.startswith("count-"), name)
            raw = results[name[len("count-"):]]
            return None if raw is None else {"result.json": raw} if isinstance(raw, bytes) else raw

        gh = self.fake(self.routes(*files, **{"PUT " + COUNTS: Answers(*put)}))
        saved, F.read_artifact_members = F.read_artifact_members, members
        try:
            code, text = self.quiet(F.main, ["cost-store", "--work", self.tmp])
        finally:
            F.read_artifact_members = saved
        self.assertEqual([path for path, _ in gh.sent("repos/")], [COUNTS] * len(gh.sent(COUNTS)))
        return code, text, [body for _, body in gh.sent(COUNTS)]

    def test_the_counts_are_stored(self):
        # E1 has a count, which stays; E3 sorts after E2, so the file stays in order
        old = self.file({E1: OLD, E4: 5}, blob="a" * 40)
        code, text, sent = self.store({E1: COUNTED, E3: COUNTED, E2: COUNTED}, old)
        self.assertEqual((code, self.outputs(text)), (0, {"stored": "true"}))
        self.assertEqual(len(sent), 1)
        self.assertEqual((sent[0]["branch"], sent[0]["sha"], sorted(sent[0])),
                         ("checking-cost", "a" * 40, ["branch", "content", "message", "sha"]))
        raw = base64.b64decode(sent[0]["content"])
        want = self.file({E1: OLD, E2: NEW, E3: NEW, E4: 5})
        self.assertEqual(raw, base64.b64decode(want["content"]))      # otherwise as it was
        self.assertEqual(raw.count(b"\n  "), 4)                           # one line for each export
        self.assertIn("%s has the count 1,809,156,712,345 already, which stays. "
                      "This run counted 1,738,206,157,811." % E1, text)
        # nothing new: nothing is written, and the page is not built
        code, text, sent = self.store({E1: COUNTED}, old)
        self.assertEqual((code, self.outputs(text), sent), (0, {"stored": "false"}, []))

    def test_what_is_usable_is_stored_when_other_jobs_failed(self):
        code, text, sent = self.store({E1: None, E2: COUNTED}, self.file({}))
        self.assertEqual((code, self.outputs(text), len(sent)), (0, {"stored": "true"}, 1))
        self.assertIn("::warning::main-0000: no count", text)
        self.assertEqual(sent[0]["message"], "Checking cost of main-0001")
        for bad in (b"::error::x", b'{"instructions": 7, "accepted": true}', {}):
            code, text, sent = self.store({E1: bad, E2: COUNTED}, self.file({}))
            self.assertEqual((code, self.outputs(text), len(sent)), (1, {"stored": "true"}, 1), bad)
            self.assertIn("::error::unusable counts: main-0000: not ", text)
        code, text, sent = self.store({E1: None, E2: b""}, self.file({}))
        self.assertEqual((code, self.outputs(text), sent), (1, {"stored": "false"}, []))

    def test_the_file_changed_meanwhile(self):
        conflict = F.Fail("gh api failed: gh: instructions.json does not match x (HTTP 409)")
        first, second = self.file({}), self.file({E3: 7, E2: OLD}, blob="2" * 40)
        # (the first read is for the log, the second for the first attempt)
        code, text, sent = self.store({E1: COUNTED, E2: COUNTED}, first, first, second,
                                      put=(conflict, {}))
        self.assertEqual((code, self.outputs(text)["stored"]), (0, "true"))
        self.assertEqual([b["sha"] for b in sent], ["1" * 40, "2" * 40])
        exports = json.loads(base64.b64decode(sent[1]["content"]))["exports"]
        self.assertEqual(exports, {E1: NEW, E2: OLD, E3: 7})
        # the attempt did store the count, although its answer was lost (gh() repeats a call that
        # ends with a 5xx, and the second call then meets the new file)
        code, text, sent = self.store({E1: COUNTED}, first, first, self.file({E1: NEW}),
                                      put=(conflict,))
        self.assertEqual((code, self.outputs(text)["stored"], len(sent)), (0, "true", 1))
        # it never works; it fails for another reason, which is not tried again; the file has gone
        code, text, sent = self.store({E1: COUNTED}, first, put=(conflict,))
        self.assertEqual((code, self.outputs(text), len(sent)), (1, {}, 1 + len(F.RETRY_DELAYS)))
        code, _, sent = self.store({E1: COUNTED}, first, put=(F.Fail("gh: Forbidden (HTTP 403)"),))
        self.assertEqual((code, len(sent)), (1, 1))
        code, text, sent = self.store({E1: COUNTED})
        self.assertEqual((code, sent), (1, []))
        self.assertIn("there is no instructions.json on the branch checking-cost", text)

    def test_the_page_gets_the_counts(self):
        sys.path.insert(0, F.SITE_DIR)
        import build
        import test_build as T                                      # records the page accepts
        records = [T.sample_record("main", n, 50000000 - n, 175000000 - n, "2026-12-20", entry=n)
                   for n in range(2)]
        counts = self.file({records[1]["export"]["sha256"]: OLD})

        def page(name, *more):
            """(the page as page.yml builds it, the warnings of fltci.py and of build.py)"""
            out = os.path.join(self.tmp, name)
            routes = store_routes(records)
            routes.update(more)
            self.fake(routes)
            code, text = self.quiet(F.main, ["records", "--out", out])
            self.assertEqual((code, self.outputs(text)["ready"]), (0, "true"))
            diag = build.build(build.Path(out), build.Path(out + "-site"),
                               build.SITE_DIR / "content.toml", strict=True)
            with open(os.path.join(out + "-site", "index.html"), encoding="utf-8") as f:
                return f.read(), re.findall("::warning::.*", text) + diag.warnings

        address = COUNTS + "?ref=checking-cost"
        good, warnings = page("good", (address, counts))
        self.assertEqual((good.count("1,809 bn"), warnings), (1, []))
        with open(os.path.join(self.tmp, "good", "instructions.json"), "rb") as f:
            self.assertEqual(f.read(), base64.b64decode(counts["content"]))
        # no branch, no answer, or a bad file: one remark, and the page has no such column
        for k, answer in enumerate((None, F.Fail("gh: Bad\n::error::x (HTTP 502)"), {"encoding": 5},
                                    dict(counts, content="AAAA"), self.file({}, lean="<b>"))):
            text, warnings = page("bad%d" % k, *([(address, answer)] if answer else []))
            self.assertNotIn("Checking cost", text)
            self.assertEqual(len(warnings), 1, warnings)
            self.assertIn("the page is built without the checking cost", warnings[0].lower())


# ------------------------------------------------------------------------------ formatted.yml

FORMATTED = "repos/%s/contents/formatted.json" % REPO


def lines_of(n, own=3):
    return {"lines": n, "own": own}


class FormattedLines(Base):
    TAGS = ["main-0000", "main-0001", "axioms-0000", "tokens-0000", "cost-0000"]          # in the order of the boards

    def file(self, counts, blob="1" * 40, **more):
        """The API's answer for the file on its branch, written as fltci.py writes it."""
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            cfg = json.load(f)
        d = {"lean": F.for_board(cfg, "lines")["build"]["lean_version"], "counter": "fltlines-open 1", "unit": "lines", "records": counts}
        raw = json.dumps(dict(d, **more)).encode() if more else F.dump_formatted(d)
        return {"type": "file", "encoding": "base64", "sha": blob, "content": base64.encodebytes(raw).decode()}

    def routes(self, *files, **more):
        routes = store_routes([record("main", 0, 100, commit=SHA_A), record("main", 1, 90, commit=SHA_B), record("axioms", 0, 500, commit=SHA_B),
                               record("tokens", 0, 1000, commit=SHA_C), record("cost", 0, OLD, commit=SHA_C), record("lines", 0, 81800, commit=SHA_C)])
        if files:
            routes[FORMATTED + "?ref=checking-cost"] = Answers(*files)
        return dict(routes, **more)

    def plan(self, *files, only=""):
        os.environ["ONLY"] = only
        self.fake(self.routes(*files))
        code, text = self.quiet(F.main, ["formatted-plan"])
        return text if code else json.loads(self.outputs(text)["records"])

    def test_the_plan(self):
        # every record of the four boards, each with the commit and the directory of its own; none of lines
        want = [{"tag": tag, "commit": commit, "dir": d} for tag, commit, d in zip(self.TAGS, (SHA_A, SHA_B, SHA_B, SHA_C, SHA_C), (
            "proof", "proof", "proof-axioms", "proof-tokens", "proof-cost"))]
        self.assertEqual(self.plan(self.file({})), want)
        self.assertEqual(self.plan(self.file({"main-0001": lines_of(5), "cost-0000": lines_of(7, 0)})), [want[0], want[2], want[3]])
        self.assertEqual(self.plan(self.file({tag: lines_of(5) for tag in self.TAGS})), [])
        # one record by hand, also if it has a count
        for counted in ({}, {"axioms-0000": lines_of(5)}):
            self.assertEqual(self.plan(self.file(counted), only=" axioms-0000 "), [want[2]])
        self.assertIn("there is no record main-0002", self.plan(self.file({}), only="main-0002"))
        for bad in ("lines-0000", "base-v1", "main-1", "main-00000", "x", "main-0000\nmain-0001", "$(id)"):
            self.assertIn("only must be the tag of a record", self.plan(self.file({}), only=bad))
        saved, F.MAX_COUNTED = F.MAX_COUNTED, 2
        try:
            self.assertEqual(self.plan(self.file({})), want[:2])
        finally:
            F.MAX_COUNTED = saved

    def test_the_directory_is_that_of_the_record(self):
        # records 0 to 7 of tokens have their files in proof/, records 0 to 12 of cost in proof-axioms/
        old = [record("tokens", 0, 1000, commit=SHA_A), record("tokens", 1, 900, commit=SHA_B), record("cost", 0, OLD, commit=SHA_C)]
        old[0]["source"]["dir"], old[2]["source"]["dir"] = "proof", "proof-axioms"
        self.fake(dict(store_routes(old), **{FORMATTED + "?ref=checking-cost": self.file({})}))
        code, text = self.quiet(F.main, ["formatted-plan"])
        self.assertEqual((code, json.loads(self.outputs(text)["records"])), (0, [
            {"tag": "tokens-0000", "commit": SHA_A, "dir": "proof"}, {"tag": "tokens-0001", "commit": SHA_B, "dir": "proof-tokens"},
            {"tag": "cost-0000", "commit": SHA_C, "dir": "proof-axioms"}]))
        # it goes to git and into a path: only a proof directory of a board
        for bad in (None, "", ".", "judge", "proof/..", "proof-tokens/", "../proof", "$(id)", 5, ["proof"], {}):
            old[1]["source"]["dir"] = bad
            self.fake(dict(store_routes(old), **{FORMATTED + "?ref=checking-cost": self.file({})}))
            code, text = self.quiet(F.main, ["formatted-plan"])
            self.assertEqual(code, 1, bad)
            self.assertIn("record.json of tokens-0001 names no proof directory", text)
        del old[1]["source"]["dir"]
        self.fake(dict(store_routes(old), **{FORMATTED + "?ref=checking-cost": self.file({})}))
        self.assertEqual(self.quiet(F.main, ["formatted-plan"])[0], 1)

    def test_without_the_file_nothing_is_counted(self):
        # that is no error: the file is added by hand, once
        self.fake(self.routes())
        code, text = self.quiet(F.main, ["formatted-plan"])
        self.assertEqual((code, self.outputs(text)), (0, {"records": "[]"}))
        self.assertIn("::notice::Nothing is counted: there is no formatted.json on the branch checking-cost", text)
        self.assertEqual(self.plan(only="main-0000"), [])

    def test_a_file_that_cannot_take_a_count(self):
        good = self.file({})
        for bad, why in ((self.file({"main-0000": lines_of(0)}), "records.main-0000 is not a count"), (self.file({"main-0000": lines_of(5, -1)}), "not a count"),
                         (self.file({}, records={"main-0000": 5}), "not a count"), (self.file({}, records={"main-0000": {"lines": 5}}), "not a count"),
                         (self.file({}, records={"main-0000": {"lines": True, "own": 1}}), "not a count"), (self.file({}, records={"main-0000": dict(lines_of(5), x=1)}), "not a count"),
                         (self.file({"lines-0000": lines_of(5)}), "not a count"), (self.file({"main-0": lines_of(5)}), "not a count"), (self.file({}, records=[]), "does not have the keys"),
                         (self.file({}, more=1), "does not have the keys"), (self.file({}, unit="instructions"), "has other counts than those of"),
                         (self.file({}, lean="4.36.0"), "has other counts than those of"), (self.file({}, counter="fltlines 1"), "has other counts than those of"),
                         (dict(good, content=base64.b64encode(b'{"lean": 1, "lean": 2}').decode()), "a key twice"),
                         (dict(good, content="AAAA"), "not valid JSON"), (dict(good, encoding="none", content=""), "cannot be read"), ([], "cannot be read")):
            text = self.plan(bad)
            self.assertIsInstance(text, str, why)
            self.assertIn(why, text)

    def test_what_a_job_hands_over(self):
        self.assertEqual(F.handed_over_lines(b'{"tag": "main-0001", "lines": 58749, "own": 409}\n', "main-0001"), lines_of(58749, 409))
        good = {"tag": "main-0001", "lines": 5, "own": 0}
        for bad in (b"", b"\xff", b"5", b"[" * F.MAX_COUNT_JSON, b'[["tag", "main-0001"], ["lines", 5], ["own", 0]]', b'{"tag": "main-0001", "lines": NaN, "own": 0}',
                    json.dumps(good).encode() + b" x") + tuple(json.dumps(dict(good, **x)).encode() for x in (
                        {"tag": "main-0000"}, {"tag": "main-0001 "}, {"tag": None}, {"tag": ["main-0001"]}, {"x": 1}, {"lines": 0}, {"lines": -5}, {"lines": 5.0}, {"lines": "5"},
                        {"lines": True}, {"lines": None}, {"lines": 10 ** 7 + 1}, {"own": -1}, {"own": 10 ** 5 + 1}, {"own": False}, {"own": [0]})) + tuple(
                    json.dumps({k: v for k, v in good.items() if k != left}).encode() for left in good):
            with self.assertRaises(F.Fail, msg=bad):
                F.handed_over_lines(bad, "main-0001")

    def store(self, results, *files, put=({},)):
        """formatted-store for the records of 'results': {tag: what its job handed over, or None}, as in CheckingCost."""
        os.environ["RECORDS"] = F.compact([{"tag": tag, "commit": SHA_A, "dir": "proof"} for tag in results])

        def members(repo, run_id, name, wanted, work):
            self.assertTrue(name.startswith("formatted-"), name)
            self.assertEqual(wanted, {"result.json": 1024})
            raw = results[name[len("formatted-"):]]
            return None if raw is None else {"result.json": raw} if isinstance(raw, bytes) else raw

        gh = self.fake(self.routes(*files, **{"PUT " + FORMATTED: Answers(*put)}))
        saved, F.read_artifact_members = F.read_artifact_members, members
        try:
            code, text = self.quiet(F.main, ["formatted-store", "--work", self.tmp])
        finally:
            F.read_artifact_members = saved
        self.assertEqual([path for path, _ in gh.sent("repos/")], [FORMATTED] * len(gh.sent(FORMATTED)))       # it writes nothing else
        return code, text, [body for _, body in gh.sent(FORMATTED)]

    def made(self, tag, n, own=3):
        return json.dumps({"tag": tag, "lines": n, "own": own}).encode()

    def test_the_counts_are_stored(self):
        old = self.file({"main-0000": lines_of(7), "tokens-0000": lines_of(8)}, blob="a" * 40)
        code, text, sent = self.store({"main-0000": self.made("main-0000", 6), "main-0001": self.made("main-0001", 5, 0),
                                       "axioms-0000": self.made("axioms-0000", 9)}, old)
        self.assertEqual((code, self.outputs(text), len(sent)), (0, {"stored": "true"}, 1))
        self.assertEqual((sent[0]["branch"], sent[0]["sha"], sorted(sent[0])), ("checking-cost", "a" * 40, ["branch", "content", "message", "sha"]))
        self.assertEqual(sent[0]["message"], "Formatted lines of main-0000, main-0001, axioms-0000")
        # a count that is there stays; the file is in order, one line for each record
        raw = base64.b64decode(sent[0]["content"])
        self.assertEqual(raw.decode(), """{
 "lean": "4.38.0-rc2",
 "counter": "fltlines-open 1",
 "unit": "lines",
 "records": {
  "axioms-0000": {"lines": 9, "own": 3},
  "main-0000": {"lines": 7, "own": 3},
  "main-0001": {"lines": 5, "own": 0},
  "tokens-0000": {"lines": 8, "own": 3}
 }
}
""")
        self.assertEqual(F.dump_formatted(F.parse_formatted(raw)), raw)
        self.assertIn("main-0000 has the count 7 lines and 3 own commands already, which stays. This run counted 6 lines and 3 own commands.", text)
        # nothing new: nothing is written, and the page is not built
        code, text, sent = self.store({"main-0000": self.made("main-0000", 6)}, old)
        self.assertEqual((code, self.outputs(text), sent), (0, {"stored": "false"}, []))

    def test_a_job_can_only_count_its_own_record(self):
        # the proof of main-0001 makes the counter answer for another record, or for two
        for bad in (self.made("main-0000", 1), json.dumps([{"tag": "main-0001", "lines": 5, "own": 0}, {"tag": "main-0000", "lines": 1, "own": 0}]).encode(),
                    json.dumps({"tag": "main-0001", "lines": 5, "own": 0, "main-0000": lines_of(1)}).encode(), {}, {"other.json": b"1"}):
            code, text, sent = self.store({"main-0001": bad, "axioms-0000": self.made("axioms-0000", 9)}, self.file({}))
            self.assertEqual((code, self.outputs(text), len(sent)), (1, {"stored": "true"}, 1), bad)
            self.assertEqual(json.loads(base64.b64decode(sent[0]["content"]))["records"], {"axioms-0000": lines_of(9)})
            self.assertIn("::error::unusable counts: main-0001: not ", text)
        # a job that failed left nothing; the next run counts this record again
        code, text, sent = self.store({"main-0001": None, "axioms-0000": self.made("axioms-0000", 9)}, self.file({}))
        self.assertEqual((code, len(sent)), (0, 1))
        self.assertIn("::warning::main-0001: no count, because its job did not finish", text)
        code, text, sent = self.store({"lines-0000": self.made("lines-0000", 5)}, self.file({}))
        self.assertEqual((code, sent), (1, []))
        self.assertIn("the plan is damaged", text)

    def test_the_branch_moved_meanwhile(self):
        # cost.yml wrote instructions.json (the first conflict), or somebody this file (the second)
        for message in ("is at %s but expected %s" % (SHA_A, SHA_B), "formatted.json does not match x"):
            conflict = F.Fail("gh api failed: gh: %s (HTTP 409)" % message)
            first, second = self.file({"main-0000": lines_of(7)}), self.file({"main-0000": lines_of(7), "cost-0000": lines_of(8)}, blob="2" * 40)
            code, text, sent = self.store({"main-0001": self.made("main-0001", 5), "cost-0000": self.made("cost-0000", 5)}, first, first, second, put=(conflict, {}))
            self.assertEqual((code, self.outputs(text)["stored"], [b["sha"] for b in sent]), (0, "true", ["1" * 40, "2" * 40]))
            self.assertEqual(json.loads(base64.b64decode(sent[1]["content"]))["records"], {"main-0000": lines_of(7), "main-0001": lines_of(5), "cost-0000": lines_of(8)})
        code, text, sent = self.store({"main-0001": self.made("main-0001", 5)}, first, put=(conflict,))
        self.assertEqual((code, self.outputs(text), len(sent)), (1, {}, 1 + len(F.RETRY_DELAYS)))
        code, text, sent = self.store({"main-0001": self.made("main-0001", 5)})
        self.assertEqual((code, sent), (1, []))
        self.assertIn("there is no formatted.json on the branch checking-cost", text)

    def test_the_page_gets_the_counts(self):
        def fetch(name, *more):
            out = os.path.join(self.tmp, name)
            routes = self.routes()
            routes.update(more)
            self.fake(routes)
            code, text = self.quiet(F.main, ["records", "--out", out])
            self.assertEqual((code, self.outputs(text)["ready"]), (0, "true"))
            raw, path = None, os.path.join(out, "formatted.json")
            if os.path.exists(path):
                with open(path, "rb") as f:
                    raw = f.read()
            return raw, [w for w in re.findall("::warning::.*", text) if "formatted" in w], text

        answer, address = self.file({"main-0000": lines_of(5)}), FORMATTED + "?ref=checking-cost"
        self.assertEqual(fetch("good", (address, answer))[:2], (base64.b64decode(answer["content"]), []))
        # as long as nobody has added the file, there is nothing to warn of
        raw, warnings, text = fetch("none")
        self.assertEqual((raw, warnings), (None, []))
        self.assertIn("there is no formatted.json on the branch checking-cost", text)
        raw, warnings, _ = fetch("bad", (address, F.Fail("gh: Bad\n::error::x (HTTP 502)")))
        self.assertEqual((raw, warnings), (None, ["::warning::The page is built without the formatted lines: gh: Bad?::error::x (HTTP 502)"]))

    def test_the_counter_is_the_one_of_the_file(self):
        sys.path.insert(0, JUDGE)
        try:
            from lines.open import measure
        finally:
            sys.path.remove(JUDGE)
        self.assertEqual((measure.NAME, measure.BOARD, (1, measure.MAX_LINES), (0, measure.MAX_OWN)),
                         (F.FORMATTED_COUNTER, F.LINE_BOARDS[0], F.FORMATTED_LIMITS["lines"], F.FORMATTED_LIMITS["own"]))
        for board in F.FORMATTED_BOARDS:
            self.assertTrue(measure.TAG.fullmatch(F.record_tag(board, 12)))


# ------------------------------------------------------------------------------ the workflows as text

ALLOWED_ACTIONS = {"actions/checkout", "actions/upload-artifact", "actions/upload-pages-artifact",
                   "actions/deploy-pages"}
# how every job installs the counter of judge/cost/ (setup.sh can be repeated)
INSTALL_COUNTER = ('| sudo install -d -o "$USER" /opt/softcount '
                   '.github/scripts/retry.sh 3 judge/cost/setup.sh /opt/softcount/tools')


def workflows():
    d = os.path.join(GITHUB, "workflows")
    found = {}
    for name in sorted(os.listdir(d)):
        with open(os.path.join(d, name), encoding="utf-8") as f:
            found[name] = f.read()
    return found


def run_blocks(text):
    """The scripts of all 'run:' keys, found by indentation (the standard library has no YAML parser)."""
    lines, blocks, i = text.splitlines(), [], 0
    while i < len(lines):
        m = re.match(r"^(\s*)(- )?run:\s*(.*)$", lines[i])
        i += 1
        if not m:
            continue
        indent = len(m.group(1)) + (2 if m.group(2) else 0)
        body = [m.group(3)]
        while i < len(lines) and (not lines[i].strip() or len(lines[i]) - len(lines[i].lstrip()) > indent):
            body.append(lines[i])
            i += 1
        blocks.append("\n".join(body))
    return blocks


def job(text, name):
    """The text of one job of a workflow."""
    m = re.search(r"(?ms)^  %s:\n(.*?)(?=^  [a-z-]+:\n|\Z)" % re.escape(name), text)
    return m.group(1)


def settings(text, key, indent=4):
    """{name: value} of a block "key:" of a job, or of a step (indent 8): one line for each, comments left out."""
    m = re.search(r"(?m)^ {%d}%s:\n((?: {%d}.*\n|\n)+)" % (indent, re.escape(key), indent + 2), text)
    lines = [re.sub(r"\s+#.*", "", line) for line in m.group(1).splitlines()]
    return dict(line.strip().split(": ", 1) for line in lines if line.strip())


def settings_block(text, key):
    """The text below a key of a job."""
    return re.search(r"(?m)^    %s:\n((?:      .*\n)+)" % re.escape(key), text).group(1)


def setting(text, key):
    """The value of a key of a job that is written on one line."""
    return re.search(r"(?m)^    %s: (.*)$" % re.escape(key), text).group(1)


def step(text, name):
    """The text of one step of a job."""
    return re.search(r"(?ms)^      - name: %s\n(.*?)(?=^      - |^      #|\Z)" % re.escape(name), text).group(1)


def x(expression):
    return EXPRESSION + " " + expression + " }}"


class Workflows(unittest.TestCase):
    def test_actions_are_pinned_and_few(self):
        for name, text in workflows().items():
            for use in re.findall(r"^\s*(?:- )?uses:\s*(\S+)", text, re.M):
                if use.startswith("./"):
                    continue
                action, _, ref = use.partition("@")
                self.assertIn(action, ALLOWED_ACTIONS, name)
                self.assertRegex(ref, r"^[0-9a-f]{40}$", "%s: %s is not pinned to a commit" % (name, use))

    def test_no_expression_reaches_a_shell(self):
        for name, text in workflows().items():
            blocks = run_blocks(text)
            self.assertEqual(len(blocks), len(re.findall(r"^\s*(?:- )?run:", text, re.M)), name)
            for block in blocks:
                self.assertNotIn(EXPRESSION, block, "%s: expression inside a run script" % name)

    def test_least_privilege(self):
        write = {}
        for name, text in workflows().items():
            self.assertRegex(text, r"(?m)^permissions: \{\}$", name)
            self.assertNotIn("pull_request_target", text, name)
            self.assertNotRegex(text, r"\bsecrets\.\w", name)
            self.assertNotIn("write-all", text, name)
            self.assertNotIn("actions/cache", text, name)
            self.assertEqual(text.count("uses: actions/checkout@"), text.count("persist-credentials: false"), name)
            write[name] = sorted(set(re.findall(r"^\s+([a-z-]+): write\b", text, re.M)))
        self.assertEqual(write, {"build.yml": [], "ci.yml": [], "submission.yml": [],
                                 "cost.yml": ["contents", "id-token", "pages"],
                                 "formatted.yml": ["contents", "id-token", "pages"],
                                 "judge.yml": ["pull-requests", "statuses"],
                                 "page.yml": ["id-token", "pages"],
                                 "pages.yml": ["id-token", "pages"],
                                 "record.yml": ["contents", "id-token", "pages"],
                                 "record-board.yml": ["contents", "id-token", "pages"],
                                 "stale.yml": ["pull-requests", "statuses"]})

    def test_the_permissions_of_the_record_workflows(self):
        # What each job that runs on a runner may do.  (A job that calls another workflow runs
        # nothing: its permissions are a limit for the jobs of that workflow, which state theirs.)
        flows, found, calls = workflows(), {}, {}
        for name in ("record.yml", "record-board.yml", "page.yml", "pages.yml", "build.yml",
                     "cost.yml", "formatted.yml"):
            jobs = flows[name][flows[name].index("\njobs:\n") + len("\njobs:"):]
            for key in re.findall(r"(?m)^  ([a-z-]+):$", jobs):
                text = job(jobs, key)
                block = re.search(r"(?m)^    permissions:\n((?:      .*\n)+)", text)
                self.assertIsNotNone(block, (name, key))
                granted = dict(re.findall(r"^      ([a-z-]+): (read|write)\b", block.group(1), re.M))
                (calls if re.search(r"(?m)^    uses: \./", text) else found)[name, key] = granted
        read = {"contents": "read"}
        deploy = {"pages": "write", "id-token": "write"}
        self.assertEqual(found, {
            ("record.yml", "plan"): read,
            ("record-board.yml", "plan"): {"contents": "read", "pull-requests": "read"},
            ("record-board.yml", "publish"): {"contents": "write", "actions": "read"},
            ("page.yml", "build"): read, ("page.yml", "deploy"): deploy,
            ("build.yml", "plan"): read, ("build.yml", "build"): read,
            ("cost.yml", "plan"): read, ("cost.yml", "measure"): read,
            ("cost.yml", "store"): {"contents": "write", "actions": "read"},
            ("formatted.yml", "plan"): read, ("formatted.yml", "count"): read,
            ("formatted.yml", "store"): {"contents": "write", "actions": "read"}})
        self.assertEqual(calls, {
            ("record.yml", "merged"): dict(read, **deploy), ("record-board.yml", "page"): dict(read, **deploy),
            ("pages.yml", "page"): dict(read, **deploy), ("cost.yml", "page"): dict(read, **deploy),
            ("formatted.yml", "page"): dict(read, **deploy),
            ("record-board.yml", "build"): read,
            ("record.yml", "record"): dict(deploy, contents="write", actions="read", **{"pull-requests": "read"})})

    def test_the_concurrency_of_the_record_workflows(self):
        flows = workflows()

        def groups(name):
            """[(where: a job, or "" for the whole workflow, group, its other settings)]"""
            text, out = flows[name], []
            for m in re.finditer(r"(?m)^( *)concurrency:\n((?:\1  .*\n)+)", text):
                before = re.findall(r"(?m)^  ([a-z-]+):$", text[:m.start()])
                settings = dict(line.strip().split(": ", 1) for line in m.group(2).splitlines())
                out.append((before[-1] if m.group(1) else "", settings.pop("group"), settings))
            return out

        waits = {"cancel-in-progress": "false", "queue": "max"}         # nothing is cancelled or replaced
        self.assertEqual(groups("record.yml"), [
            ("plan", "record-plan", waits), ("merged", "page", waits),
            ("record", "record-" + EXPRESSION + " matrix.board }}", waits)])
        self.assertEqual(groups("record-board.yml"), [
            ("publish", "publish-" + EXPRESSION + " inputs.board }}", waits), ("page", "page", waits)])
        self.assertEqual(groups("pages.yml"), [("page", "page", waits)])
        self.assertEqual(groups("page.yml"), [("deploy", "pages-deploy", waits)])
        self.assertEqual(groups("cost.yml"), [("", "checking-cost", waits), ("page", "page", waits)])
        # a workflow of its own, so that neither of the two waits for the other
        self.assertEqual(groups("formatted.yml"), [("", "formatted-lines", waits), ("page", "page", waits)])
        # A job in a group that calls a workflow whose jobs wait for the same group would wait for
        # itself.  The groups of a caller and of what it calls are different.
        for caller, called in (("record.yml", "record-board.yml"), ("record-board.yml", "page.yml"), ("record.yml", "page.yml"),
                               ("pages.yml", "page.yml"), ("record-board.yml", "build.yml"),
                               ("cost.yml", "page.yml"), ("formatted.yml", "page.yml")):
            jobs = flows[caller][flows[caller].index("\njobs:"):] + "\n"
            holding = {g for where, g, _ in groups(caller) if not where
                       or "uses: ./.github/workflows/%s\n" % called in job(jobs, where)}
            self.assertFalse(holding & {g for _, g, _ in groups(called)}, (caller, called))
        # every call of page.yml is in the group "page" and has a name of its own within its run
        keys = []
        for name in ("record.yml", "record-board.yml", "pages.yml", "cost.yml", "formatted.yml"):
            for part in flows[name].split("    uses: ./.github/workflows/page.yml")[1:]:
                keys.append(re.match(r"\n    with:\n      key: (.*)\n", part).group(1))
        self.assertEqual(keys, ["merged", EXPRESSION + " inputs.board }}", "page", "counts", "formatted"])
        self.assertFalse({"merged", "page", "counts", "formatted"} & set(F.BOARDS))
        name = "github-pages-" + EXPRESSION + " inputs.key }}-" + EXPRESSION + " github.run_attempt }}"
        self.assertEqual(flows["page.yml"].count(name), 2)

    def test_the_planned_commit_reaches_the_release(self):
        # What the plan of record.yml found (the commit of each board, and whether to publish) must reach every job
        # unchanged.  The commit is not github.sha when a missing record is published by hand after main has
        # moved on, and no later check would notice: the record would be an immutable release on a wrong commit.
        flows = workflows()
        top, one = flows["record.yml"], flows["record-board.yml"] + "\n"
        inputs = {"INPUT_REF": x("inputs.ref"), "INPUT_BOARD": x("inputs.board"), "INPUT_PUBLISH": x("inputs.publish"),
                  "INPUT_EXPECT": x("inputs.expect-record"), "INPUT_DATE": x("inputs.date")}
        branch = {"DEFAULT_BRANCH": x("github.event.repository.default_branch")}
        # record.yml: the plan gets the event as it is, and its outputs are those of its one step
        plan = job(top, "plan")
        find = step(plan, "Find the leaderboards of this run")
        self.assertEqual(settings(find, "env", 8), dict(inputs, BEFORE=x("github.event.before"), **branch))
        self.assertIn("run: python3 -I .github/scripts/fltci.py plan-record\n", find)
        self.assertEqual(settings(plan, "outputs"), {k: x("steps.plan.outputs." + k) for k in ("boards", "publish", "page")})
        self.assertEqual(plan.count("id: plan\n"), 1)
        # one job for each board of the plan, called with the board and the commit of the plan
        record = job(top, "record")
        self.assertEqual(setting(record, "needs"), "plan")
        self.assertEqual(setting(record, "if"), "needs.plan.outputs.boards != '[]'")
        self.assertEqual(settings(settings_block(record, "strategy"), "matrix", 6), {"include": x("fromJSON(needs.plan.outputs.boards)")})
        self.assertEqual(setting(record, "uses"), "./.github/workflows/record-board.yml")
        self.assertEqual(settings(record, "with"), {
            "board": x("matrix.board"), "commit": x("matrix.commit"), "publish": x("needs.plan.outputs.publish == 'true'"),
            "ref": x("inputs.ref"), "expect-record": x("inputs.expect-record"), "date": x("inputs.date"), "label": x("inputs.label")})
        # record-board.yml: every input is declared, and the ones that decide have no default
        declared = one[one.index("  workflow_call:"):one.index("\npermissions:")]
        self.assertEqual(re.findall(r"(?m)^      ([a-z-]+):$", declared), list(settings(record, "with")))
        for name in ("board", "commit", "publish"):
            self.assertRegex(declared, r"(?m)^      %s:\n        description: .*\n        type: \w+\n        required: true$" % name)
        plan = job(one, "plan")
        compare = step(plan, "Compare the commit with the current record")
        self.assertEqual(settings(compare, "env", 8), dict(inputs, GH_TOKEN=x("github.token"), BOARD=x("inputs.board"),
                                                           COMMIT=x("inputs.commit"), **branch))
        self.assertIn("run: python3 -I .github/scripts/fltci.py plan-board\n", compare)
        # the build is that of the planned commit, with the judge of the run
        build = job(one, "build")
        self.assertEqual(setting(build, "needs"), "plan")
        self.assertEqual(setting(build, "if"), "needs.plan.outputs.mode != 'none'")
        self.assertEqual(settings(build, "with"), {"trusted-ref": x("github.sha"), "proof-ref": x("inputs.commit"),
                                                   "builds": x("needs.plan.outputs.builds")})
        # the publish job: only after a plan that succeeded and found something to do
        publish = job(one, "publish")
        self.assertEqual(setting(publish, "needs"), "[plan, build]")
        self.assertEqual(setting(publish, "if"),
                         x("!cancelled() && needs.plan.result == 'success' && needs.plan.outputs.mode != 'none'"))
        self.assertEqual(settings(publish, "env"), {
            "PROOF_SHA": x("inputs.commit"), "BOARD": x("inputs.board"), "PROOF_DIR": x("needs.plan.outputs.dir"),
            "MODE": x("needs.plan.outputs.mode"), "PUBLISH": x("needs.plan.outputs.publish"),
            "NEXT": x("needs.plan.outputs.next"), "METADATA": x("needs.plan.outputs.metadata"),
            "ENTRY": x("needs.plan.outputs.entry")})
        self.assertEqual(settings(step(publish, "Score and verify"), "env", 8),
                         {"THRESHOLD": x("needs.plan.outputs.threshold"), "TOKENS": x("needs.plan.outputs.tokens"),
                          "COUNTER": x("needs.plan.outputs.counter == 'true' && '/opt/softcount/tools' || ''"),
                          "LINE_REPORT": x("needs.plan.outputs.lines == 'true' && 'lines.json' || ''"),
                          "CURRENT_TOKENS": x("needs.plan.outputs.current_tokens")})
        self.assertEqual(settings(step(publish, "Write the record"), "env", 8), {
            "GH_TOKEN": x("github.token"), "RECORD_DATE": x("needs.plan.outputs.date"), "RECORD_LABEL": x("inputs.label"),
            "PULL_REQUEST": x("needs.plan.outputs.pull_request"), "EXPORT_URL": x("steps.decide.outputs.export_url")})
        self.assertEqual(settings(step(publish, "Publish the release"), "env", 8), dict(GH_TOKEN=x("github.token"), **branch))
        # a record is written and published only if the step "Decide" says so
        for name in ("Write the record", "Publish the release"):
            self.assertEqual(re.findall(r"(?m)^        if: (.*)$", step(publish, name)), ["steps.decide.outputs.action == 'publish'"])
        for name in ("Decide", "Write the record", "Publish the release"):
            self.assertNotIn("continue-on-error", step(publish, name))
        self.assertIn('--commit "$PROOF_SHA"', step(publish, "Write the record"))
        self.assertIn('--record "$NEXT" --entry "$ENTRY"', step(publish, "Write the record"))
        self.assertEqual(publish.count('"$PROOF_SHA"'), 3)               # fetched, extracted, written
        # no other mention of the commit of the run than the judge's own ref
        self.assertEqual(one.count("github.sha"), 1)
        self.assertNotIn("github.sha", top)

    def test_the_page_is_built_from_the_head_of_main(self):
        # A record run may be two hours old when it builds the page: site/ and fltci.py must be those of main now,
        # or it would put an old version of the page over a newer one.  A run on another branch builds its own
        # commit, and deploys nothing.
        flows = workflows()
        page = flows["page.yml"]
        build, deploy = job(page, "build"), job(page, "deploy")
        self.assertEqual(settings(step(build, "Check out the site generator"), "with", 8), {
            "ref": x("github.ref == 'refs/heads/main' && 'refs/heads/main' || github.sha"), "persist-credentials": "false"})
        self.assertEqual(page.count("actions/checkout@"), 1)
        self.assertEqual(setting(deploy, "if"), "github.ref == 'refs/heads/main' && needs.build.outputs.ready == 'true'")
        # both commands that the page needs come from that checkout, and nowhere else is there a second one
        self.assertIn('fltci.py records --pending --out "$RUNNER_TEMP/records"', build)
        self.assertEqual(build.count('site/build.py --records "$RUNNER_TEMP/records" --out "$RUNNER_TEMP/_site"'), 2)
        # The jobs that judge and publish keep the commit of their run: a record is made by one version of
        # the judge from beginning to end.
        for name in ("record.yml", "record-board.yml"):
            for part in flows[name].split("uses: actions/checkout@")[1:]:
                self.assertNotIn("ref:", part.split("      - name:")[0].split("\n\n")[0])
        # when the page is built: after the plan, also one that failed, and after each board, whatever happened there
        self.assertEqual(setting(job(flows["record.yml"], "merged"), "if"),
                         x("!cancelled() && (needs.plan.outputs.page == 'true' || needs.plan.result == 'failure')"))
        again = job(flows["record-board.yml"] + "\n", "page")
        self.assertEqual(setting(again, "if"), x("always() && inputs.publish && needs.plan.outputs.mode != 'none'"))
        self.assertEqual(setting(again, "needs"), "[plan, build, publish]")

    def test_the_names_that_are_read_back(self):
        # fltci.py (verification) and the maintainer's merge tool find jobs by their names, and a run by
        # hand by its title.
        flows = workflows()
        self.assertIn("\n  plan:\n    name: %s\n" % F.PLAN_JOB, flows["record.yml"])
        self.assertIn("\n    name: Record (" + EXPRESSION + " matrix.board }})\n", flows["record.yml"])
        for constant in (F.BOARD_PLAN_JOB, F.BOARD_PUBLISH_JOB):
            caller, called = (constant % "main").split(" / ")
            self.assertEqual(caller, "Record (main)")
            self.assertIn("\n    name: %s\n" % called, flows["record-board.yml"])
        title = re.search(r"format\('([^']*)', inputs\.board, inputs\.ref \|\| 'head', inputs\.publish\)", flows["record.yml"]).group(1)
        for args in (("all", "head", "true"), ("tokens", "a" * 40, "false")):
            m = F.BY_HAND_RE.fullmatch(title.format(*args))
            self.assertEqual(m.groups(), args)
        self.assertIn(F.RUN_WORKFLOW, flows)

    def test_the_minimum_improvement_is_applied_before_the_merge_only(self):
        flows = workflows()
        score = step(job(flows["judge.yml"], "judge"), "Score and verify")
        self.assertEqual(settings(score, "env", 8)["OPENED"], x("matrix.opened"))
        self.assertIn('--opened "$OPENED" ', score)
        # After the merge a score has to be strictly smaller only.  A record that is verified again may
        # have been set by less than the minimum.
        self.assertEqual([name for name, text in sorted(flows.items()) if '--opened "' in text], ["judge.yml"])

    def test_submitted_code_never_meets_a_token(self):
        flows = workflows()
        self.assertEqual(set(re.findall(r"^\s+([a-z-]+): (?:read|write)\b", flows["build.yml"], re.M)), {"contents"})
        for name in ("submission.yml", "build.yml", "ci.yml"):
            self.assertNotIn("GH_TOKEN", flows[name], name)
            self.assertNotIn("github.token", flows[name], name)
        # elsewhere the token is given to single steps, never to a whole job, and never to
        # the step that runs the kernels on the export
        for name in ("judge.yml", "record.yml", "record-board.yml", "page.yml", "pages.yml",
                     "stale.yml", "cost.yml"):
            for line in flows[name].splitlines():
                if "GH_TOKEN:" in line:
                    self.assertTrue(line.startswith(" " * 10 + "GH_TOKEN"), "%s: %r" % (name, line))
            for block in re.split(r"\n      - name: ", flows[name]):
                if "judge.py verify" in block:
                    self.assertNotIn("GH_TOKEN", block, name)

    def test_the_jobs_that_read_exports_cannot_write(self):
        judge = workflows()["judge.yml"]
        self.assertNotIn("ref:", judge)                              # the judge never checks out a ref
        self.assertIn("workflows: [FLTspeedrun submission]", judge)
        self.assertIn("name: FLTspeedrun submission", workflows()["submission.yml"])
        self.assertNotIn(": write", job(judge, "judge"))
        self.assertIn("judge.py verify", job(judge, "judge"))
        self.assertEqual(sorted(re.findall(r"([a-z-]+): write", job(judge, "gate"))), ["statuses"])
        report = job(judge, "report")
        self.assertEqual(sorted(re.findall(r"([a-z-]+): write", report)), ["pull-requests", "statuses"])
        for word in ("fetch-artifact", "judge.py", "export", "prepare_host"):
            self.assertNotIn(word, report)

    def test_every_board_is_wired(self):
        flows = workflows()
        for name in ("submission.yml", "record.yml"):
            for path in ["'%s/**'" % d for d in F.BOARDS.values()] + ["'submissions/**'"]:
                self.assertIn("      - " + path, flows[name], name)
        for name in ("judge.yml", "record-board.yml"):
            self.assertIn("judge.py verify --board", flows[name], name)
        # the score of a board ranked by source tokens never comes from the build: record-board.yml has it
        # from its plan job, judge.yml counts it in the judge job (read-only token) before anything else
        one = flows["record-board.yml"]
        self.assertEqual(one.count("TOKENS: " + EXPRESSION + " needs.plan.outputs.tokens }}"), 1)
        self.assertEqual(one.count('${TOKENS:+--tokens "$TOKENS"}'), 1)
        judge = job(flows["judge.yml"], "judge")
        self.assertIn("fltci.py source-tokens --board", judge)
        self.assertIn("if: matrix.count == 'true'", judge)
        self.assertIn('more=(--token-report "$RUNNER_TEMP/judge/tokens/report.json")', judge)
        self.assertLess(judge.index("source-tokens"), judge.index("Prepare the runner"))
        self.assertEqual(judge.count("if: matrix.built == 'true' && steps.count.outputs.judge != 'false' && steps.lines.outputs.judge != 'false'\n"), 2)
        self.assertIn("if: matrix.lines == 'true' || (matrix.built == 'true' && steps.count.outputs.judge != 'false')\n",
                      step(judge, "Prepare the runner"))
        # the base of each board: its toolchains, its limit for the export, its base table
        for text in (judge, job(one + "\n", "publish")):
            self.assertIn('python3 -I judge/cfg.py --board "$BOARD" judging.toolchain', step(text, "Prepare the runner"))
            for name in ("Download the export (as data, under size limits)", "Download the base table"):
                self.assertIn('--board "$BOARD"', step(text, name))
        build = job(flows["build.yml"], "build")
        self.assertIn('python3 -I judge/cfg.py ${BOARD:+--board "$BOARD"} build.toolchain', step(build, "Prepare the runner"))
        self.assertEqual(settings(step(build, "Prepare the frozen base and the exporter"), "env", 8), {"FLT_JUDGE_BOARD": x("matrix.board")})
        self.assertNotIn("token", job(flows["judge.yml"], "gate").replace("GH_TOKEN: " + EXPRESSION + " github.token }}", ""))
        self.assertIn("make_record.py --board", one)
        # the entry number comes from the plan job
        self.assertEqual(one.count("ENTRY: " + EXPRESSION + " needs.plan.outputs.entry }}"), 1)
        self.assertIn('--entry "$ENTRY"', one)
        self.assertEqual(flows["build.yml"].count('--proof-dir "$PROOF_DIR"'), 2)
        self.assertEqual(one.count('--proof-dir "$PROOF_DIR"'), 2)
        # every output that a step or a job uses is one that the plan job writes
        wanted = set(re.findall(r"needs\.plan\.outputs\.([a-z_]+)", one))
        self.assertEqual(wanted, set(re.findall(r"(?m)^      ([a-z_]+): \$\{\{ steps\.plan\.outputs\.\1 \}\}$", one)))
        self.assertIn("options: [all, %s]" % ", ".join(F.BOARDS), flows["record.yml"])
        # each build has the time limit of its board
        self.assertEqual(flows["build.yml"].count("\n      BOARD: " + EXPRESSION + " matrix.board }}"), 1)
        self.assertIn('${BOARD:+--board "$BOARD"}', flows["build.yml"])
        # only a build that is not for a pull request has the longer limit, in the script and for the job
        self.assertIn('${RECORD:+--record}', flows["build.yml"])
        self.assertEqual(flows["build.yml"].count("--record"), 1)
        self.assertEqual(flows["build.yml"].count("RECORD: " + EXPRESSION + " inputs.pull-request == 0 && '1' || '' }}"), 1)
        minutes = re.search(r"timeout-minutes: \$\{\{ inputs\.pull-request == 0 && (\d+) \|\| (\d+) \}\}",
                            job(flows["build.yml"], "build"))
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            limits = json.load(f)["limits"]
        for m, key in zip(minutes.groups(), ("record_build_export_seconds", "build_export_seconds")):
            self.assertGreaterEqual(int(m) * 60, limits[key] + 1800)       # the other steps of the job need time too
        self.assertRegex(flows["submission.yml"], r"pull-request: \$\{\{ github\.event\.pull_request\.number \}\}")
        # the first job of a pull request's build refuses a token directory before anything is built
        plan = job(flows["build.yml"], "plan")
        self.assertIn("fltci.py token-check", plan)
        self.assertLess(plan.index("check_source.py --repo"), plan.index("fltci.py token-check"))
        self.assertNotIn("fltci.py token-check", job(flows["build.yml"], "build"))

    def test_the_marker_is_wired(self):
        flows = workflows()
        stale = flows["stale.yml"]
        # every push to main that changes a proof directory, and by hand; nothing else
        on = stale[stale.index("\non:"):stale.index("\npermissions:")]
        self.assertEqual(re.findall(r"^\s+- '([^']+)'$", on, re.M), ["%s/**" % d for d in F.BOARDS.values()])
        self.assertIn("    branches: [main]", on)
        self.assertEqual(re.findall(r"^  ([a-z_]+):", on, re.M), ["push", "workflow_dispatch"])
        # one job, with exactly the permissions it needs, reading the code of main and nothing of a pull request
        mark = job(stale, "mark")
        self.assertEqual(re.findall(r"^\s+([a-z-]+): (read|write)\b", mark, re.M),
                         [("contents", "read"), ("pull-requests", "write"), ("statuses", "write")])
        self.assertNotIn("ref:", stale)
        self.assertEqual([b for b in run_blocks(stale) if "shell: bash" not in b],       # (defaults: run: shell:)
                         ['python3 -I .github/scripts/fltci.py mark-stale --work "$RUNNER_TEMP/stale"'])
        self.assertIn("DEFAULT_BRANCH: " + EXPRESSION + " github.event.repository.default_branch }}", mark)
        self.assertIn("cancel-in-progress: false", stale)
        # judge.yml: the gate passes the time of the build run, the report the default branch
        judge = flows["judge.yml"]
        self.assertIn("RUN_CREATED: " + EXPRESSION + " github.event.workflow_run.created_at }}", job(judge, "gate"))
        self.assertIn("DEFAULT_BRANCH: " + EXPRESSION + " github.event.repository.default_branch }}", job(judge, "report"))

    def test_the_checking_cost_is_wired(self):
        flows = workflows()
        cost = flows["cost.yml"]
        # after every record run on main, whatever its outcome, and by hand
        on = cost[cost.index("\non:"):cost.index("\npermissions:")]
        self.assertEqual(re.findall(r"^  ([a-z_]+):", on, re.M),
                         ["workflow_run", "workflow_dispatch"])
        self.assertEqual(settings(on, "workflow_run", 2),
                         {"workflows": "[FLTspeedrun record]", "types": "[completed]",
                          "branches": "[main]"})
        self.assertIn("\nname: FLTspeedrun record\n", flows["record.yml"])
        self.assertNotIn("github.event", cost)                       # nothing of that run is used
        self.assertNotIn("conclusion", cost)
        self.assertNotIn("ref:", cost)
        plan, measure, store = job(cost, "plan"), job(cost, "measure"), job(cost, "store")
        self.assertIn("ONLY: " + x("inputs.only") + "\n", plan)
        # the kernel reads the export of a stranger in a job without a token
        self.assertNotIn("token }}", measure)
        self.assertNotIn("GH_TOKEN", measure)
        download = step(measure, "Download the export (as data, under size limits)")
        self.assertEqual(settings(download, "env", 8),
                         {"TAG": x("matrix.tag"), "SHA": x("matrix.sha")})
        # the counter is where the kernel can see it in the sandbox of lake, and bubblewrap is there
        prepare = " ".join(step(measure, "Prepare the runner").replace("\\\n", " ").split())
        self.assertIn("prepare_host.sh --free-disk 12 --sandbox --toolchain", prepare)
        self.assertEqual([" ".join(b.split()) for b in run_blocks("      - name: x\n" + step(measure, "Install the instruction counter"))],
                         [INSTALL_COUNTER])
        count = " ".join(step(measure, "Count the instructions").replace("\\\n", " ").split())
        self.assertIn('python3 -I judge/cost/count.py --tools /opt/softcount/tools '
                      '--lean "$lean" --challenge "$PWD/judge/challenge" '
                      '--export "$RUNNER_TEMP/cost/export.ndjson" '
                      '--out "$RUNNER_TEMP/cost/result.json" '
                      '> "$RUNNER_TEMP/cost/count.log" 2>&1', count)
        # an export that fails does not stop the others, and the limit of the step is met first
        self.assertIn("      fail-fast: false ", measure)
        whole, install, counting = [int(re.search(r"timeout-minutes: ([0-9]+)", part).group(1)) for part in (
            measure, step(measure, "Install the instruction counter"), step(measure, "Count the instructions"))]
        self.assertGreaterEqual(whole, install + counting + 5)
        shown = step(measure, "Show the end of the log")
        order = [shown.index(part) for part in ('echo "::stop-commands::$token"', "count.log",
                                                'echo "::$token::"')]
        self.assertEqual(order, sorted(order))
        self.assertEqual(cost.count("count.log"), 2)
        self.assertIn("name: " + F.COUNT_ARTIFACT % x("matrix.sha") + "\n", measure)
        self.assertIn("path: " + x("runner.temp") + "/cost/result.json\n", measure)
        # the job that may write runs our script on what the plan named, and nothing else
        run = 'python3 -I .github/scripts/fltci.py cost-store --work "$RUNNER_TEMP/cost"'
        self.assertEqual([b.strip() for b in run_blocks(store)], [run])
        self.assertIn("EXPORTS: " + x("needs.plan.outputs.exports") + "\n", store)
        self.assertIn("&& github.ref == 'refs/heads/main' }}", store)
        self.assertEqual(setting(job(cost, "page"), "if"),
                         x("!cancelled() && needs.store.outputs.stored == 'true'"))
        counter = os.path.join(JUDGE, "cost")
        self.assertTrue(os.access(os.path.join(counter, "setup.sh"), os.X_OK))
        for name in ("count.py", "icount_client.c"):
            self.assertTrue(os.path.isfile(os.path.join(counter, name)), name)

    def test_the_formatted_lines_are_wired(self):
        flows = workflows()
        text = flows["formatted.yml"]
        # as cost.yml: after every record run on main, and by hand; nothing of that run is used, and with
        # workflow_run GitHub takes this file, and the checkout without a ref the scripts, from main
        on = text[text.index("\non:"):text.index("\npermissions:")]
        self.assertEqual(re.findall(r"^  ([a-z_]+):", on, re.M), ["workflow_run", "workflow_dispatch"])
        self.assertEqual(settings(on, "workflow_run", 2), {"workflows": "[FLTspeedrun record]", "types": "[completed]", "branches": "[main]"})
        for word in ("github.event", "conclusion", "ref:"):
            self.assertNotIn(word, text)
        plan, count, store = job(text, "plan"), job(text, "count"), job(text, "store")
        self.assertIn("ONLY: " + x("inputs.only") + "\n", plan)
        # code of the proof runs in this job: it has no token, and only names that the plan checked
        self.assertNotIn("token }}", count)
        self.assertNotIn("GH_TOKEN", count)
        self.assertEqual(set(re.findall(r"\$\{\{ ([a-z]+\.[a-z_]+)", count)), {"matrix.tag", "matrix.commit", "matrix.dir", "runner.temp"})
        # everything else is on the runner before the files of the record, which are read from git objects
        names = ["Check out the counter", "Prepare the runner", "Prepare the base and the counter", "Fetch the files of the record (as data)", "Count the lines",
                 "Show the end of the log", "Hand over the count"]
        self.assertEqual(re.findall(r"(?m)^      - name: (.*)$", count), names)
        script = lambda name: " ".join(run_blocks("      - name: x\n" + step(count, name))[0].replace("\\\n", " ").split())
        self.assertIn('--sandbox --toolchain "$(python3 -I judge/cfg.py --board lines build.toolchain)" python3 -I judge/sandbox.py --self-test', script(names[1]))
        self.assertEqual(settings(step(count, names[2]), "env", 8), {"FLT_JUDGE_BOARD": F.LINE_BOARDS[0]})
        self.assertEqual(script(names[2]), '| .github/scripts/retry.sh 3 judge/setup_base.sh "$RUNNER_TEMP/base" '
                                           '.github/scripts/retry.sh 3 judge/lines/open/setup.sh "$RUNNER_TEMP/open-counter"')
        self.assertEqual(settings(step(count, names[3]), "env", 8), {"COMMIT": x("matrix.commit"), "PROOF_DIR": x("matrix.dir")})
        self.assertEqual(script(names[3]), '| python3 -I .github/scripts/fltci.py commit-objects --sha "$COMMIT" --git-dir "$RUNNER_TEMP/src.git" --metadata none '
                                           'python3 -I judge/check_source.py --repo "$RUNNER_TEMP/src.git" --proof-dir "$PROOF_DIR" '
                                           '--extract "$COMMIT" "$RUNNER_TEMP/submission" --metadata none')
        self.assertIn('python3 -I judge/lines/open/measure.py --tag "$TAG" --proof "$RUNNER_TEMP/submission/$PROOF_DIR" --base "$RUNNER_TEMP/base" '
                      '--counter "$RUNNER_TEMP/open-counter" --out "$RUNNER_TEMP/lines/result.json" > "$RUNNER_TEMP/lines/count.log" 2>&1', script(names[4]))
        shown = step(count, names[5])
        order = [shown.index(part) for part in ('echo "::stop-commands::$token"', "count.log", 'echo "::$token::"')]
        self.assertEqual((order, text.count("count.log")), (sorted(order), 2))
        self.assertIn("name: " + F.FORMATTED_ARTIFACT % x("matrix.tag") + "\n", count)
        self.assertIn("path: " + x("runner.temp") + "/lines/result.json\n", count)
        # one record on each runner, and the counter reaches its own limit before those of the step and the job
        self.assertIn("      fail-fast: false ", count)
        self.assertIn("      max-parallel: 4 ", count)
        self.assertIn("        include: " + x("fromJSON(needs.plan.outputs.records)") + "\n", count)
        whole = int(re.search(r"(?m)^    timeout-minutes: ([0-9]+)", count).group(1))
        steps = [int(n) for n in re.findall(r"(?m)^        timeout-minutes: ([0-9]+)", count)]
        self.assertGreaterEqual(whole, sum(steps) + 10)
        sys.path.insert(0, JUDGE)
        try:
            from lines.open import measure
        finally:
            sys.path.remove(JUDGE)
        self.assertGreaterEqual(steps[2] * 60, measure.SPEC["seconds"] + 240)
        # the job that may write runs our script on what the plan named, and nothing else
        self.assertEqual([b.strip() for b in run_blocks(store)], ['python3 -I .github/scripts/fltci.py formatted-store --work "$RUNNER_TEMP/lines"'])
        self.assertIn("RECORDS: " + x("needs.plan.outputs.records") + "\n", store)
        self.assertIn("&& github.ref == 'refs/heads/main' }}", store)
        self.assertEqual(setting(job(text, "page"), "if"), x("!cancelled() && needs.store.outputs.stored == 'true'"))
        for name in ("setup.sh", "measure.py"):
            self.assertTrue(os.access(os.path.join(JUDGE, "lines", "open", name), os.X_OK), name)

    def test_the_judge_counts_for_the_board_that_is_ranked_by_it(self):
        flows = workflows()
        for name, key, condition in (
                ("judge.yml", "judge", "matrix.built == 'true' && matrix.counter == 'true'"),
                ("record-board.yml", "publish", "needs.plan.outputs.counter == 'true'")):
            text = job(flows[name] + "\n", key)
            install = step(text, "Install the instruction counter")
            self.assertIn("        if: %s\n" % condition, install)
            self.assertEqual([" ".join(b.split()) for b in run_blocks("      - name: x\n" + install)], [INSTALL_COUNTER])
            self.assertRegex(install, r"\n        timeout-minutes: 15\n")            # a download that hangs does not hold the job
            # it is downloaded and compiled before anything of a submission is on the runner, without a token
            self.assertNotIn("env:", install)
            order = [text.index("- name: " + s) for s in ("Prepare the runner", "Install the instruction counter",
                                                          "Download the export (as data, under size limits)", "Score and verify")]
            self.assertEqual(order, sorted(order))
            self.assertNotIn("continue-on-error", install)
        # the judge gets the counter on this board only: without it, judge.py refuses to judge it
        judge = step(job(flows["judge.yml"], "judge"), "Score and verify")
        self.assertEqual(settings(judge, "env", 8), {"CURRENT_RECORD": x("matrix.current_score"), "OPENED": x("matrix.opened"),
                                                     "COUNT": x("matrix.count"), "COUNTER": x("matrix.counter"),
                                                     "LINE_COUNT": x("matrix.lines"),
                                                     "CURRENT_TOKENS": x("steps.lines.outputs.current_tokens")})
        self.assertIn('if [ "$COUNTER" = true ]; then more=(--counter /opt/softcount/tools); fi\n', judge)
        self.assertIn(' "${more[@]}" ', judge)
        record = step(job(flows["record-board.yml"] + "\n", "publish"), "Score and verify")
        self.assertIn(' ${COUNTER:+--counter "$COUNTER"}\n', record)
        # the record run says that it is one, for the longer time limit of the count, and nothing else does
        self.assertIn('judge.py verify --board "$BOARD" --record\n', record)
        self.assertNotIn("--opened \"", record)
        self.assertIn('judge.py verify --board "$BOARD" \\\n', judge)
        self.assertNotIn("--record", judge)
        # the limits of the judge fit into those of its job, with an hour for the other steps
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            cfg = json.load(f)
        seconds = cfg["limits"]["score_seconds"] + len(cfg["judging"]["kernels"]) * cfg["limits"]["kernel_seconds"]
        for name, key, count in (("judge.yml", "judge", "count_seconds"), ("record-board.yml", "publish", "record_count_seconds")):
            minutes = int(re.search(r"timeout-minutes: (\d+)", job(flows[name] + "\n", key)).group(1))
            self.assertGreaterEqual(minutes * 60, seconds + cfg["judging"][count] + 3600, name)

    def test_the_lines_are_counted_by_the_judge(self):
        flows = workflows()
        judge, publish = job(flows["judge.yml"], "judge"), job(flows["record-board.yml"] + "\n", "publish")
        prepare, download = "Prepare the base and the counter of the lines", "Download the export (as data, under size limits)"
        for text, condition, base, counter, board in (
                (judge, "matrix.lines == 'true'", "judge/base", "judge/line-counter", "matrix.board"),
                (publish, "needs.plan.outputs.lines == 'true'", "base", "line-counter", "inputs.board")):
            one = step(text, prepare)
            for name in (prepare, "Count the lines"):
                self.assertIn("        if: %s\n" % condition, step(text, name))
                self.assertNotIn("continue-on-error", step(text, name))
            # the base of this board and the counter, without a token
            self.assertEqual(settings(one, "env", 8), {"FLT_JUDGE_BOARD": x(board)})
            self.assertEqual([" ".join(b.split()) for b in run_blocks("      - name: x\n" + one)],
                             ['| .github/scripts/retry.sh 3 judge/setup_base.sh "$RUNNER_TEMP/%s" '
                              '.github/scripts/retry.sh 3 judge/lines/setup.sh "$RUNNER_TEMP/%s"' % (base, counter)])
            self.assertIn("matrix.lines == 'true' && '22' || '12'" if text is judge else "needs.plan.outputs.lines == 'true' && '22' || '12'",
                          step(text, "Prepare the runner"))
            # nothing that a build made is on the runner when the lines are counted
            order = [text.index("- name: " + s) for s in ("Prepare the runner", prepare, "Count the lines", download, "Score and verify")]
            self.assertEqual(order, sorted(order))
        count = " ".join(step(judge, "Count the lines").split())
        self.assertIn('fltci.py source-lines --board "$BOARD" --base "$RUNNER_TEMP/judge/base" '
                      '--counter "$RUNNER_TEMP/judge/line-counter" --work "$RUNNER_TEMP/judge/lines"', count)
        self.assertNotIn("env:", count)                 # the step before it has the token, and only fetches files
        fetch = " ".join(step(judge, "Fetch the files whose lines are counted").split())
        self.assertIn('fltci.py fetch-lines --board "$BOARD" --head "$HEAD_SHA" --work "$RUNNER_TEMP/judge/lines"', fetch)
        self.assertIn("HEAD_SHA: " + x("github.event.workflow_run.head_sha"), fetch)
        self.assertLess(judge.index("- name: Fetch the files whose lines"), judge.index("- name: Count the lines"))
        score = step(judge, "Score and verify")
        self.assertIn('if [ "$LINE_COUNT" = true ]; then more=(--line-report "$RUNNER_TEMP/judge/lines/report.json"); fi\n', score)
        self.assertIn('if [ -n "$CURRENT_TOKENS" ]; then more+=(--current-tokens "$CURRENT_TOKENS"); fi\n', score)
        # the record run: the files are those that check_source.py wrote from git objects, and no token is near
        count = " ".join(step(publish, "Count the lines").split())
        self.assertIn('python3 -I judge/lines/measure.py --board "$BOARD" --record --proof "$RUNNER_TEMP/submission/$PROOF_DIR" '
                      '--base "$RUNNER_TEMP/base" --counter "$RUNNER_TEMP/line-counter" --out "$RUNNER_TEMP/record/lines.json"', count)
        self.assertNotIn("env:", count)
        score = step(publish, "Score and verify")
        self.assertIn(' ${LINE_REPORT:+--line-report "$RUNNER_TEMP/record/$LINE_REPORT"} ${CURRENT_TOKENS:+--current-tokens "$CURRENT_TOKENS"}\n', score)
        # the build of a pull request refuses such a directory before it is built, and only there
        build = job(flows["build.yml"], "build")
        check = step(build, "Lines and the rules of their board")
        self.assertEqual(F.LINE_BOARDS, ["lines"])                               # the condition names the board
        self.assertIn("        if: inputs.pull-request != 0 && matrix.board == 'lines'\n", check)
        self.assertIn('fltci.py line-check --board "$BOARD"', check)
        self.assertNotIn("GH_TOKEN", check)
        order = [build.index("- name: " + s) for s in ("Prepare the frozen base and the exporter", "Lines and the rules of their board",
                                                       "Build and export in the sandbox")]
        self.assertEqual(order, sorted(order))
        # the limits of the judge fit into those of its job, with an hour for the other steps
        cfg = F.read_json(os.path.join(JUDGE, "config.json"))
        for board in F.LINE_BOARDS:
            own, kernels = cfg["boards"][board], F.for_board(cfg, board)["judging"]["kernels"]
            for text, before in ((judge, ""), (publish, "record_")):
                minutes = int(re.search(r"timeout-minutes: (\d+)", text).group(1))
                seconds = cfg["limits"]["score_seconds"] + len(kernels) * own[before + "kernel_seconds"] + own["line_counter"][before + "seconds"]
                self.assertGreaterEqual(minutes * 60, seconds + 3600)
        self.assertTrue(os.access(os.path.join(JUDGE, "lines", "setup.sh"), os.X_OK))

    def test_ci_tests_the_counter(self):
        ci = workflows()["ci.yml"]
        self.assertIn("shellcheck .github/scripts/*.sh judge/cost/*.sh judge/lines/*.sh judge/lines/open/*.sh\n", ci)
        steps = [("Install bubblewrap", ".github/scripts/prepare_host.sh --sandbox"),
                 ("Judge tests", 'for t in judge/tests/test_*.py; do'),          # test_count.py needs bubblewrap
                 ("Install the instruction counter", '.github/scripts/retry.sh 3 judge/cost/setup.sh "$RUNNER_TEMP/counter"'),
                 ("Counter tests", 'python3 -I judge/tests/real_counter.py "$RUNNER_TEMP/counter"'),
                 ("Install Lean for the counters of the lines", 'judge/cfg.py --board lines build.toolchain)"'),
                 ("Tests of the counter of the formatted lines", '"$RUNNER_TEMP/line-counter" "$RUNNER_TEMP/open-counter"')]
        for name, command in steps:
            text = step(ci, name)
            self.assertIn(command + "\n", text)
            self.assertNotIn("continue-on-error", text)
            if name != "Judge tests":
                self.assertIn("        timeout-minutes: ", text)
        order = [ci.index("- name: " + name) for name, _ in steps]
        self.assertEqual(order, sorted(order))
        for name in ("real_counter.py", "real_open_counter.py"):
            self.assertTrue(os.path.isfile(os.path.join(JUDGE, "tests", name)))

    def test_the_metadata_is_wired(self):
        flows = workflows()
        # The old shared file still starts the judge for a pull request, which refuses it and
        # says where the metadata goes.  A push to main is no longer about it.
        self.assertIn("      - 'submission.json'", flows["submission.yml"])
        self.assertNotIn("      - 'submission.json'", flows["record.yml"])
        # Each job is told by its matrix where the metadata of the commit is found, and passes
        # that on unchanged to the fetch and to the extraction; the tree check skips it for "none".
        for name, source in (("build.yml", "matrix.metadata"), ("record-board.yml", "needs.plan.outputs.metadata")):
            self.assertEqual(flows[name].count("METADATA: " + EXPRESSION + " " + source + " }}"), 1, name)
            self.assertEqual(flows[name].count('commit-objects --sha'), 1, name)
            self.assertEqual(flows[name].count('--metadata "$METADATA"'), 2, name)
            self.assertEqual(flows[name].count("--metadata none"), 1, name)
        self.assertIn('--submission "$RUNNER_TEMP/submission/submission.json"', flows["record-board.yml"])
        self.assertIn("NOT PUBLISHED", flows["record-board.yml"])

    def test_code_owners_leave_the_files_of_a_submission_alone(self):
        with open(os.path.join(GITHUB, "CODEOWNERS"), encoding="utf-8") as f:
            lines = [line.split() for line in f if line.strip() and not line.startswith("#")]
        self.assertEqual(lines[0][0], "*")
        self.assertGreaterEqual(len(lines[0]), 2)                    # everything else has an owner
        self.assertEqual(sorted(line[0] for line in lines if len(line) == 1),
                         sorted(["/%s/**/*.lean" % d for d in F.BOARDS.values()] + ["/submissions/*.json"]))


# The records as published on GitHub up to record 19 of main and axioms (record.json: date and
# commit; release: created_at), without entry fields.  Record N of the two boards is one commit.
PUBLISHED_DATES = (["2026-12-14"] + ["2026-12-17"] * 5 + ["2026-12-18"] * 3 + ["2026-12-19"] * 8
                   + ["2026-12-20", "2026-12-21", "2026-12-21"])
PUBLISHED_CREATED = ["2026-12-20T20:14:55Z", "2026-12-20T20:14:56Z", "2026-12-20T20:14:56Z", "2026-12-20T20:14:57Z",
                     "2026-12-20T20:14:57Z", "2026-12-20T20:14:58Z", "2026-12-20T20:14:58Z", "2026-12-20T20:14:59Z",
                     "2026-12-20T20:14:59Z", "2026-12-20T20:15:00Z", "2026-12-20T20:15:01Z", "2026-12-20T20:15:01Z",
                     "2026-12-20T20:15:02Z", "2026-12-20T20:15:03Z", "2026-12-20T20:15:04Z", "2026-12-20T20:15:05Z",
                     "2026-12-20T20:15:05Z", "2026-12-20T20:15:06Z", "2026-12-21T09:58:07Z", "2026-12-21T15:49:23Z"]


# main up to 2026-12-23, one line for each commit: its id, the proof directories that it changed (m
# for main, a for axioms, t for tokens), where its metadata is (old: submission.json, new: one file
# under submissions/), its records as published, and their entry number.  tokens-0008 is on the
# commit that introduced proof-tokens/, which is not a submission.
REAL_HISTORY = """
ed76ae8b4b - - - -
e573a44350 ma old m0,a0,t0 0
063d1e2b23 ma old m1,a1,t1 1
327e35fec3 ma old m2,a2,t2 2
1cb9a66f41 ma old m3,a3,t3 3
b17d38c068 ma old m4,a4,t4 4
ec2143878f ma old m5,a5,t5 5
c93a8a0742 ma old m6,a6,t6 6
4842a3df82 ma old m7,a7,t7 7
f70f10f77a ma old m8,a8 8
d550ad2599 ma old m9,a9 9
7c0dc36f06 ma old m10,a10 10
2295075515 ma old m11,a11 11
dbc3849ff4 ma old m12,a12 12
7d3bfe4583 ma old m13,a13 13
622041425f ma old m14,a14 14
8b9d93bdf0 ma old m15,a15 15
df4dac84ea ma old m16,a16 16
c5a24f9886 ma old m17,a17 17
a18b6335f8 - old - -
8f660a28c5 - old - -
158661e380 - old - -
23b5cadb13 - old - -
094ba97a20 - old - -
7c1bacb9b9 - old - -
9051df142a - old - -
bd4ea3b439 - old - -
580d32a4e3 - old - -
184d062b3e - old - -
58b3ab9faf - old - -
f38879ddaf ma old m18,a18 18
cd7e97d950 - old - -
19e2774243 - - - -
fb7393b5d2 ma new m19,a19 19
87a8d2b4b0 m new m20 20
13f548bb28 t - t8 8
40d554c469 a new a20 21
209a71ea44 m new m21 22
b8482dc722 m new m22 23
d6d8ba574f ma new m23,a21 24
6183635868 a new a22 25
9e1e3be01d - - - -
11f566c33e a new a23 26
829b80da0c m new m24 27
59664807fe m new m25 28
989f415d56 t new t9 29
ac9463890b mat new m26,a24,t10 30
6f3700ffbe m new m27 31
e81b408c25 t new t11 32
6603b3679a t new t12 33
67ac09eba0 a new a25 34
b52af9ac4b m new m28 35
34e70ffc5c t new t13 36
af0770f0d6 a new a26 37
e3481f3ba3 t new t14 38
a365de5aad t new t15 39
cdbea9eb89 a new a27 40
bcec87d013 - - - -
f3476a7051 t new t16 41
b63e0869c7 m new m29 42
a09fd46ca0 t new - -
"""


def commit_of(k):
    return "%040x" % (0xabc000 + k)


class RealHistory(Plans):
    """The real commits of main and the records published from them: with the numbers as they are
    worked out now, every one of them would have had the record number and the entry that it has."""

    LETTERS = {"m": "main", "a": "axioms", "t": "tokens"}

    def setUp(self):
        super().setUp()
        self.rows, now, history = [], {}, []
        for i, line in enumerate(REAL_HISTORY.split("\n")[1:-1]):
            sha, changed, meta, published, entry = line.split()
            commit = sha.ljust(40, "0")
            for letter in changed.strip("-"):
                now[self.LETTERS[letter]] = "%s%d" % (letter, i)
            history.append((commit, dict(now), {"old": "submission.json", "new": "submissions/x.json"}.get(meta)))
            records = [(self.LETTERS[p[0]], int(p[1:])) for p in published.split(",") if p != "-"]
            self.rows.append((commit, records, None if entry == "-" else int(entry)))
        self.history = FakeHistory(history)

    def store(self, commits):
        """{board: records} published from these commits, in the order of their numbers."""
        out = {b: [] for b in F.BOARDS}
        for commit, records, entry in self.rows:
            if commit in commits:
                for board, n in records:
                    out[board].append(dict(record(board, n, 10 ** 6 - 1000 * n, commit, entry=entry, date="2026-12-14")))
        return {b: sorted(rs, key=lambda r: r["record"]) for b, rs in out.items()}

    def test_every_entry_number(self):
        submissions = [(c, e) for c, _, e in self.rows if self.history.is_submission(c)]
        self.assertEqual([e for _, e in submissions[:-1]], list(range(43)))     # the invariant holds from the start
        everything = {c for c, records, _ in self.rows if records}
        rng = random.Random(5)
        for commit, entry in submissions[:-1]:
            earlier = {c for c in everything if self.history.position[c] < self.history.position[commit]}
            for known in [everything - {commit}, earlier, set()] + [{c for c in everything if rng.random() < p}
                                                                      for p in (0.1, 0.5, 0.9)]:
                # tokens-0008 has the entry of the commit of main-0008, which was published long before it
                if "f70f10f77a".ljust(40, "0") not in known:
                    known = known - {"13f548bb28".ljust(40, "0")}
                stores = {b: [{"commit": r["source"]["commit"], "entry": r["entry"]} for r in rs]
                          for b, rs in self.store(known).items()}
                self.assertEqual(F.entry_for(REPO, commit, self.history, stores), entry, commit)

    def test_every_record_number(self):
        # Each push since submissions opened, planned with the records that existed before it.
        first = self.history.position["f38879ddaf".ljust(40, "0")]
        done = 0
        for i, (commit, records, entry) in enumerate(self.rows):
            if i < first:
                continue
            seen = {c for c, _, _ in self.rows[:i]}
            stores = self.store(seen)
            code, out = self.plan(dict(store_routes([r for rs in stores.values() for r in rs]),
                                       **{"repos/%s/commits/%s/pulls?per_page=100" % (REPO, commit): []}),
                                  self.history, GITHUB_SHA=commit)
            self.assertEqual(code, 0, self.text)
            if commit == "13f548bb28".ljust(40, "0"):                        # the seeding of tokens, by hand
                self.assertEqual(out["records"], [])
            elif records:
                self.assertEqual({(r["board"], int(r["next"]), int(r["entry"])) for r in out["records"]},
                                 {(b, n, entry) for b, n in records}, commit)
                done += len(records)
        self.assertEqual(done, 75 - 45)
        self.assertEqual([(r["board"], r["next"], r["entry"]) for r in out["records"]], [("tokens", "17", "43")])   # the last

    def test_the_seeds_of_the_board_of_the_checking_cost(self):
        # cost-0000 to cost-0012 are on the commits of records of axioms and have their entries.  cost-0013 is
        # on the commit that adds proof-cost/, which is not a submission, and has the entry of axioms-0023.
        axioms = {n: (commit, entry) for commit, records, entry in self.rows for b, n in records if b == "axioms"}
        adds, after = "1" * 40, "2" * 40
        seeds = [axioms[n] for n in (0, 1, 2, 3, 6, 7, 11, 13, 14, 16, 19, 20, 22)] + [(adds, axioms[23][1])]
        self.assertEqual([entry for _, entry in seeds], [0, 1, 2, 3, 6, 7, 11, 13, 14, 16, 19, 21, 25, 26])
        rows = [(c, self.history.trees(c), self.history.metadata(c)) for c in self.history.commits]
        now = dict(rows[-1][1])
        rows += [(adds, dict(now, cost="c0"), None), (after, dict(now, cost="c1", axioms="new"), "submissions/x.json")]
        history = FakeHistory(rows)
        published = [r for rs in self.store({c for c, _, _ in self.rows}).values() for r in rs]
        pulls = {"repos/%s/commits/%s/pulls?per_page=100" % (REPO, c): [] for c in (adds, after)}
        code, out = self.plan(dict(store_routes(published), **pulls), history, GITHUB_SHA=adds)
        self.assertEqual((code, out["records"], out["builds"]), (0, [], []), self.text)      # the push of that commit
        published += [record("cost", n, 2 * 10 ** 12 - n * 10 ** 10, commit, entry=entry, date="2026-12-14")
                      for n, (commit, entry) in enumerate(seeds)]
        code, out = self.plan(dict(store_routes(published), **pulls), history, GITHUB_SHA=after)
        self.assertEqual((code, [(r["board"], r["mode"], r["next"], r["entry"]) for r in out["records"]]),
                         (0, [("axioms", "candidate", str(max(axioms) + 1), "44"), ("cost", "candidate", "14", "44")]), self.text)
        # cost-0013 is verified again from its commit, as the last step of the seeding
        code, out = self.plan(dict(store_routes(published), **pulls), FakeHistory(rows[:-1]), GITHUB_SHA=adds,
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_BOARD="cost", INPUT_PUBLISH="true")
        self.assertEqual((code, [(r["board"], r["mode"], r["publish"]) for r in out["records"]]),
                         (0, [("cost", "verify", "false")]), self.text)


class EntryNumbers(Base):
    """The entry numbers of the records published before the field existed, derived from their
    commits; site/test_build.py has the same cases for the page, and the last test here builds
    the page from what the records command writes."""

    def published(self):
        """After pull request #16: main 0 to 20 and axioms 0 to 19 without entry fields, record N
        of the two boards from one commit, main 20 alone (its own commit, the day of record 19)."""
        records = [record(b, n, (1000 if b == "main" else 5000) - n, commit_of(n), date=PUBLISHED_DATES[n])
                   for n in range(20) for b in ("main", "axioms")]
        records.append(record("main", 20, 980, commit_of(20), date="2026-12-21"))
        created = {(b, n): PUBLISHED_CREATED[n] for n in range(20) for b in ("main", "axioms")}
        created[("main", 20)] = "2026-12-21T17:30:00Z"
        return records, created

    def entries(self, records, created=None):
        self.fake(store_routes(records, created))
        return {b: [r["entry"] for r in rs] for b, rs in F.all_records(REPO).items() if rs}

    def history(self, *numbers):
        """main with one submission for each number, in this order, and then the commit dd...d."""
        return FakeHistory([(c, {"main": "t%d" % i}, "submissions/x.json")
                            for i, c in enumerate([commit_of(k) for k in numbers] + ["d" * 40])])

    def test_the_published_records(self):
        records, created = self.published()
        want = {"main": list(range(21)), "axioms": list(range(20))}
        self.assertEqual(self.entries(records, created), want)
        self.assertEqual(self.entries(records), want)                       # without the times as well
        self.fake(store_routes(records, created))
        history = self.history(*range(21))
        self.assertEqual(F.entry_for(REPO, commit_of(20), history), 20)
        self.assertEqual(F.entry_for(REPO, commit_of(7), history), 7)
        self.assertEqual(F.entry_for(REPO, "d" * 40, history), 21)

    def test_a_record_of_another_commit_on_the_same_day(self):
        records, created = self.published()
        records.append(record("axioms", 20, 4970, commit_of(99), date="2026-12-21"))
        created[("axioms", 20)] = "2026-12-21T18:00:00Z"
        want = {"main": list(range(21)), "axioms": list(range(20)) + [21]}
        self.assertEqual(self.entries(records, created), want)
        self.assertEqual(self.entries(records), want)
        self.fake(store_routes(records, created))
        self.assertEqual(F.entry_for(REPO, "d" * 40, self.history(*range(21), 99)), 22)
        # had its release been created before that of main 20, it would have been entry 20
        created[("axioms", 20)] = "2026-12-21T17:00:00Z"
        self.assertEqual(self.entries(records, created),
                         {"main": list(range(20)) + [21], "axioms": list(range(21))})

    def test_token_seeds_and_a_later_record_keep_their_entries(self):
        records, created = self.published()
        records.append(record("axioms", 20, 4970, commit_of(99), date="2026-12-21"))
        records += [record("tokens", n, 2000 - n, commit_of(n), date=PUBLISHED_DATES[n], entry=n) for n in range(9)]
        records.append(record("tokens", 9, 1900, commit_of(22), date="2026-12-22", entry=22))
        self.assertEqual(self.entries(records, created),
                         {"main": list(range(21)), "axioms": list(range(20)) + [21],
                          "tokens": list(range(9)) + [22]})
        self.fake(store_routes(records, created))
        history = self.history(*range(21), 99, 22)
        self.assertEqual(F.entry_for(REPO, "d" * 40, history), 23)
        self.assertEqual(F.entry_for(REPO, commit_of(22), history), 22)
        self.assertEqual(F.entry_for(REPO, commit_of(99), history), 21)       # a derived entry counts too

    def test_the_page_numbers_them_alike(self):
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(HERE))), "site"))
        import build
        import test_build as T                                      # records the page accepts
        records = [T.sample_record(b, n, 50000000 - 100000 * n, 175000000 - 100000 * n, PUBLISHED_DATES[n],
                                   commit=commit_of(n)) for n in range(20) for b in ("main", "axioms")]
        records.append(T.sample_record("main", 20, 48000000, 55000000, "2026-12-21", commit=commit_of(20)))
        records.append(T.sample_record("axioms", 20, 400000, 172000000, "2026-12-21", commit=commit_of(99)))
        _, created = self.published()
        created[("axioms", 20)] = "2026-12-21T17:00:00Z"            # created before main 20
        self.fake(store_routes(records, created))
        want = {b: [r["entry"] for r in rs] for b, rs in F.all_records(REPO).items() if rs}
        out = os.path.join(self.tmp, "records")
        code, _ = self.quiet(F.main, ["records", "--out", out])
        self.assertEqual(code, 0)
        with open(os.path.join(out, "published.txt"), encoding="utf-8") as f:
            self.assertIn("axioms-0020 2026-12-21T17:00:00Z\n", f.read())
        content = build.load_content(build.SITE_DIR / "content.toml")
        boards = build.load_records(build.Path(out), content, build.Diagnostics(strict=True))
        self.assertEqual({b.id: [r.entry for r in b.records] for b in boards}, want)
        self.assertEqual(want["axioms"][20], 20)
        os.remove(os.path.join(out, "published.txt"))                # without the times the page
        boards = build.load_records(build.Path(out), content, build.Diagnostics(strict=True))
        self.assertEqual([r.entry for r in boards[0].records][20], 20)      # falls back to the boards' order


if __name__ == "__main__":
    unittest.main()
