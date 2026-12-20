#!/usr/bin/env python3
"""Tests for .github/scripts/fltci.py and for the shape of the workflows.

    python3 .github/scripts/tests/test_fltci.py

No network and no GitHub token: the gh command is replaced by a table of canned answers.
Needs the zstd command (as the workflows do).
"""
import io
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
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
        if isinstance(value, Exception):
            raise value
        return value if isinstance(value, bytes) else json.dumps(value).encode()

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


def pull(number, sha, head_repo="fork/repo", ref="branch", base="main", state="open", title="t"):
    return {"number": number, "state": state, "title": title,
            "head": {"sha": sha, "ref": ref, "repo": {"full_name": head_repo}},
            "base": {"ref": base, "repo": {"full_name": REPO}}}


ASSET_IDS = {"main": 500, "axioms": 700}


def release(board, n, draft=False, prerelease=False):
    return {"id": 1000 + ASSET_IDS[board] + n, "tag_name": "%s-%04d" % (board, n), "draft": draft,
            "prerelease": prerelease, "assets": [{"id": ASSET_IDS[board] + n, "name": "record.json", "size": 300}]}


def record(board, n, ranked, commit=SHA_A, sha=HEX, date="2026-12-20"):
    """A record.json as judge/make_record.py writes it: "score" is always the main-board
    number, "total" the from-the-axioms numbers; 'ranked' is the number of the record's board."""
    main, total = (ranked, ranked * 5) if board == "main" else (max(1, ranked // 5), ranked)
    return {"board": board, "record": n, "date": date, "score": main, "total": {"score": total},
            "source": {"commit": commit}, "export": {"sha256": sha, "bytes": 10, "zst_bytes": 5}}


def store_routes(records):
    """Routes for a record store holding the given record.json objects (both boards)."""
    other = {"id": 1, "tag_name": "base-v1", "draft": False, "prerelease": False, "assets": []}
    routes = {"repos/%s/releases?per_page=100&page=1" % REPO:
              [release(r["board"], r["record"]) for r in records] + [other]}
    for r in records:
        routes["repos/%s/releases/assets/%d" % (REPO, ASSET_IDS[r["board"]] + r["record"])] = r
    return routes


def trees(commit, main="t1", axioms="a1"):
    """The API's listing of the root tree of a commit, with the two proof directories."""
    entries = [{"path": "README.md", "type": "blob", "sha": "x"}]
    entries += [{"path": d, "type": "tree", "sha": s} for d, s in (("proof", main), ("proof-axioms", axioms)) if s]
    return {"repos/%s/git/trees/%s" % (REPO, commit): {"tree": entries}}


def verdict(status, score=90, sha=HEX, board="main", **more):
    """A verdict.json as judge/judge.py writes it (the fields the workflows read)."""
    ok = status == "record"
    v = {"schema": 2, "board": board, "verdict": status, "valid": ok, "record": ok, "score": score,
         "export": {"sha256": sha},
         "kernels": [{"name": "Lean kernel", "result": "pass"}, {"name": "nanoda", "result": "pass"}] if ok else []}
    v.update(more)
    return v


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


class Boards(Base):
    @unittest.skipUnless(os.path.isfile(os.path.join(JUDGE, "config.json")), "judge/config.json is not here")
    def test_same_boards_as_the_judge(self):
        with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as f:
            boards = json.load(f)["boards"]
        self.assertEqual({b: v["proof_dir"] for b, v in boards.items()}, F.BOARDS)
        for board, v in boards.items():
            self.assertEqual(v["release_tag_prefix"] + "0007", F.record_tag(board, 7))
            self.assertTrue(F.RECORD_TAG_RE.match(F.record_tag(board, 7)))

    def test_identical_directories_are_built_once(self):
        same = {"main": "t", "axioms": "t"}
        self.assertEqual(F.assign_builds(["main", "axioms"], same), {"main": "main", "axioms": "main"})
        self.assertEqual(F.build_matrix(F.assign_builds(["axioms", "main"], same), "x"),
                         [{"dir": "proof", "artifact": "x-main"}])
        differ = {"main": "t", "axioms": "u"}
        self.assertEqual(F.build_matrix(F.assign_builds(["main", "axioms"], differ), "x"),
                         [{"dir": "proof", "artifact": "x-main"}, {"dir": "proof-axioms", "artifact": "x-axioms"}])
        self.assertEqual(F.build_matrix(F.assign_builds(["axioms"], same), "x"),
                         [{"dir": "proof-axioms", "artifact": "x-axioms"}])
        self.assertEqual(F.build_matrix(F.assign_builds([], same), "x"), [])


# ------------------------------------------------------------------------------ git objects

@unittest.skipUnless(os.path.isfile(CHECK_SOURCE), "judge/check_source.py is not here")
class GitObjects(Base):
    """fetch_pr_objects, fetch_commit_objects, the gate and the real judge/check_source.py on
    local repositories."""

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
        files = {"README.md": "r\n", ".github/workflows/judge.yml": "v1\n", "submission.json": "{}\n"}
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
            os.symlink(target, os.path.join(self.wt, path))
        for path in remove:
            self.run_git(self.wt, "rm", "-q", "-r", path)
        self.run_git(self.wt, "add", "-A")
        self.run_git(self.wt, "commit", "-q", "-m", message)
        return self.run_git(self.wt, "rev-parse", "HEAD")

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
                       "submission.json": '{"a": 1}\n'},
                      {"proof-axioms/FLT/A.lean": "-- x\n", "submission.json": '{"a": 2}\n'},
                      {"proof/FLT/A.lean": "-- y\n", "proof-axioms/FLT/A.lean": "-- y\n",
                       "submission.json": '{"a": 3}\n'},
                      {"submission.json": '{"b": 2}\n'}):
            ok, text = self.paths(*self.pull_request(files))
            self.assertTrue(ok, text)

    def test_a_submission_must_update_submission_json(self):
        # otherwise the record would be credited to the submitter of the previous one
        for files in ({"proof/FLT/A.lean": "-- z\n"},
                      {"proof/FLT/A.lean": "-- z\n", "proof-axioms/FLT/A.lean": "-- z\n"}):
            ok, text = self.paths(*self.pull_request(files))
            self.assertFalse(ok)
            self.assertIn("submission.json: not changed", text)

    def test_other_paths_are_refused(self):
        for files in ({".github/workflows/judge.yml": "evil\n"}, {".github/workflows/new.yml": "x\n"},
                      {"judge/fltscore.py": "x\n"}, {"proof/lakefile.toml": "y\n"}, {"proof/build.sh": "x\n"},
                      {"proof-axioms/lakefile.toml": "y\n"}, {"proof-axioms/.gitattributes": "* text\n"},
                      {"proof/.gitattributes": "* text eol=crlf\n"}, {"README.md": "x\n"}, {"site/site.js": "x\n"},
                      {"proof/Other.lean": "\n"}, {"proof/FLT/a b.lean": "\n"}, {"proof-other/FLT.lean": "\n"}):
            ok, text = self.paths(*self.pull_request(dict(files, **{"proof/FLT/A.lean": "-- x\n"})))
            self.assertFalse(ok, files)
            self.assertIn("may not touch", text)

    def test_symlinks_are_refused(self):
        for link in ("proof/FLT/L.lean", "proof-axioms/FLT/L.lean"):
            ok, text = self.paths(*self.pull_request({}, symlinks=[(link, "/etc/passwd")]))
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
        main = {"dir": "proof", "artifact": "submission-export-main"}
        axioms = {"dir": "proof-axioms", "artifact": "submission-export-axioms"}
        self.assertEqual(self.builds(*self.pull_request({"proof/FLT/A.lean": "-- 1\n"})), (0, [main]))
        self.assertEqual(self.builds(*self.pull_request({"proof-axioms/FLT/A.lean": "-- 1\n"})), (0, [axioms]))
        both = {"proof/FLT/A.lean": "-- 2\n", "proof-axioms/FLT/A.lean": "-- 2\n"}
        self.assertEqual(self.builds(*self.pull_request(both)), (0, [main]))             # identical: one build
        differ = {"proof/FLT/A.lean": "-- 3\n", "proof-axioms/FLT/A.lean": "-- 4\n"}
        self.assertEqual(self.builds(*self.pull_request(differ)), (0, [main, axioms]))
        self.assertEqual(self.builds(*self.pull_request({"submission.json": "{ }\n"})), (0, []))
        self.assertEqual(self.builds(*self.pull_request({}, remove=["proof-axioms"]))[0], 1)

    def gate(self, number, sha, conclusion="success", stale=(), records=("main", "axioms")):
        os.environ.update(HEAD_SHA=sha, RUN_ID="5", RUN_CONCLUSION=conclusion, DEFAULT_BRANCH="main",
                          HEAD_REPO="fork/repo", HEAD_BRANCH="branch")
        tip = self.run_git(self.origin, "rev-parse", "refs/heads/main")
        stored = [record("main", 0, 100, SHA_A), record("main", 1, 90, SHA_B), record("axioms", 0, 500, SHA_B)]
        routes = store_routes([r for r in stored if r["board"] in records])
        routes["repos/%s/commits/%s/pulls?per_page=100" % (REPO, sha)] = [pull(number, sha)]
        routes["POST repos/%s/statuses/%s" % (REPO, sha)] = {}
        routes.update(trees(tip, "t1", "a1"))
        routes.update(trees(SHA_B, "t0" if "main" in stale else "t1", "a0" if "axioms" in stale else "a1"))
        gh = self.fake(routes)
        work = os.path.join(self.tmp, "gate%d" % len(os.listdir(self.tmp)))
        code, text = self.quiet(F.main, ["gate", "--work", work, "--check-source", CHECK_SOURCE])
        out = self.outputs(text)
        return code, out, json.loads(out["gate"]) if out.get("gate") else {}, gh

    def test_gate(self):
        good = self.pull_request({"proof/FLT/A.lean": "theorem a : True := .intro\n", "submission.json": '{"s": 1}\n'})
        code, out, gate, gh = self.gate(*good)
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "true", "1", "go"))
        self.assertEqual(json.loads(out["matrix"]), [{"board": "main", "dir": "proof", "current_score": "90",
                                                      "artifact": "submission-export-main"}])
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

    def test_gate_judges_each_changed_board(self):
        both = self.pull_request({"proof/FLT/A.lean": "-- 2\n", "proof-axioms/FLT/A.lean": "-- 2\n",
                                  "submission.json": '{"s": 2}\n'})
        code, out, gate, _ = self.gate(*both)
        self.assertEqual([(m["board"], m["artifact"], m["current_score"]) for m in json.loads(out["matrix"])],
                         [("main", "submission-export-main", "90"), ("axioms", "submission-export-main", "500")])
        differ = self.pull_request({"proof/FLT/A.lean": "-- 3\n", "proof-axioms/FLT/A.lean": "-- 4\n",
                                    "submission.json": '{"s": 3}\n'})
        code, out, gate, _ = self.gate(*differ)
        self.assertEqual([m["artifact"] for m in json.loads(out["matrix"])],
                         ["submission-export-main", "submission-export-axioms"])
        only = self.pull_request({"proof-axioms/FLT/A.lean": "-- 5\n", "submission.json": '{"s": 5}\n'})
        code, out, gate, _ = self.gate(*only, stale=["main"])
        self.assertEqual((gate["kind"], [m["board"] for m in json.loads(out["matrix"])]), ("go", ["axioms"]))
        nothing = self.pull_request({"submission.json": "{ }\n"})
        code, out, gate, _ = self.gate(*nothing)
        self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", str(nothing[0]), "no-proof"))

    def test_gate_refuses_other_paths_whatever_the_build_says(self):
        bad = self.pull_request({"proof/FLT/A.lean": "-- x\n", ".github/workflows/submission.yml": "evil\n"})
        for conclusion in ("success", "action_required", "failure"):
            code, out, gate, gh = self.gate(*bad, conclusion=conclusion)
            self.assertEqual((code, out["go"], out["pr"], gate["kind"]), (0, "false", "1", "paths"), conclusion)
            self.assertIn("may not touch", gate["details"])
            self.assertEqual(out["matrix"], "[]")
        gone = self.pull_request({}, remove=["proof-axioms"])
        self.assertEqual(self.gate(*gone)[2]["kind"], "paths")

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

    def test_extract_writes_only_the_permitted_files_of_one_directory(self):
        number, sha = self.pull_request({"proof-axioms/FLT/B.lean": "-- b\n"})
        git_dir = os.path.join(self.tmp, "src.git")
        F.fetch_commit_objects(REPO, sha, git_dir)
        for directory, expect in (("proof", ["FLT.lean", "FLT/A.lean", "lakefile.toml"]),
                                  ("proof-axioms", ["FLT.lean", "FLT/A.lean", "FLT/B.lean", "lakefile.toml"])):
            dest = os.path.join(self.tmp, "sub-" + directory)
            p = subprocess.run([sys.executable, "-I", CHECK_SOURCE, "--repo", git_dir, "--proof-dir", directory,
                                "--extract", sha, dest], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertEqual(p.returncode, 0, p.stdout.decode())
            found = sorted(os.path.relpath(os.path.join(d, f), dest) for d, _, fs in os.walk(dest) for f in fs)
            self.assertEqual(found, sorted([directory + "/" + e for e in expect] + ["submission.json"]))
        with self.assertRaises(F.Fail):
            F.fetch_commit_objects(REPO, SHA_A, os.path.join(self.tmp, "none.git"))


# ------------------------------------------------------------------------------ record store

class Records(Base):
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
        self.assertEqual((code, self.outputs(text)), (0, {"count": "3", "ready": "true", "main": "2", "axioms": "1"}))
        self.assertEqual(sorted(os.listdir(os.path.join(out, "main"))), ["0000.json", "0001.json"])
        self.assertEqual(os.listdir(os.path.join(out, "axioms")), ["0000.json"])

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
        self.assertEqual(sorted(os.listdir(out)), ["axioms", "main"])
        self.fake(store_routes([record("main", 0, 100)]))                # one board alone is not enough
        code, text = self.quiet(F.main, ["records", "--out", os.path.join(self.tmp, "r2")])
        self.assertEqual(self.outputs(text)["ready"], "false")


# ------------------------------------------------------------------------------ verdicts and reports

class Verdicts(Base):
    GATE = {"kind": "go", "pr": 7, "head_sha": SHA_A, "build_run": 5, "merge_base": SHA_B, "base_tip": SHA_B,
            "details": "", "boards": {"main": {"dir": "proof", "artifact": "submission-export-main",
                                               "current_score": 100, "current_record": 3}}}
    BOTH = dict(GATE, boards=dict(GATE["boards"], axioms={"dir": "proof-axioms", "current_score": 500,
                                                           "artifact": "submission-export-axioms",
                                                           "current_record": 0}))

    def test_only_a_well_formed_record_is_a_pass(self):
        self.assertEqual(F.summarize_verdict(verdict("record", 5), "main"),
                         {"status": "record", "score": 5, "sha256": HEX})
        self.assertEqual(F.summarize_verdict(verdict("invalid", None, None), "main")["status"], "invalid")
        one_failed = [{"name": "Lean kernel", "result": "pass"}, {"name": "nanoda", "result": "timeout"}]
        for bad in ({}, [], verdict("accepted", 5), verdict("Record", 5), verdict("record", None),
                    verdict("record", "5"), verdict("record", True), verdict("record", -1),
                    verdict("record", 5, None), verdict("record", 5, "zz"), verdict("record", 5, schema=1),
                    verdict("record", 5, valid=False), verdict("record", 5, record="true"),
                    verdict("invalid", 5, record=True), verdict("not-a-record", 5, valid=True),
                    verdict("record", 5, kernels=[]), verdict("record", 5, kernels=one_failed),
                    verdict("record", 5, board="axioms"), verdict("record", 5, board="other"),
                    {"status": "record", "score": 5}):
            with self.assertRaises(F.Fail):
                F.summarize_verdict(bad, "main")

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
            self.assertLess(got[2].index("Main leaderboard"), got[2].index("From the axioms"))
        big = {"main": v("record", 33900000), "axioms": v("record", 158000000)}
        boards = {"main": dict(self.BOTH["boards"]["main"], current_score=33920067),
                  "axioms": dict(self.BOTH["boards"]["axioms"], current_score=158727714)}
        self.assertLessEqual(len(F.outcome(dict(self.BOTH, boards=boards), big)[1]), 140)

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

    def routes(self, head=SHA_A, comments=(), title="t"):
        return {"repos/%s/pulls/7" % REPO: pull(7, head, title=title),
                "repos/%s/issues/7/comments?per_page=100&page=1" % REPO: list(comments),
                "POST repos/%s/statuses/%s" % (REPO, SHA_A): {}, "POST repos/%s/issues/7/comments" % REPO: {},
                "PATCH repos/%s/issues/comments/55" % REPO: {}}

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
        self.assertIn("    M .github/workflows/judge.yml", gh.sent("repos/%s/issues/7" % REPO)[0][1]["body"])
        gh, code = self.report(dict(self.GATE, kind="awaiting-approval"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "pending"))
        self.assertEqual(len(gh.sent("repos/%s/issues/" % REPO)), 0)
        gh, code = self.report(dict(self.GATE, kind="no-proof", boards={}), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "failure"))
        gh, code = self.report(dict(self.GATE, kind="not-current", details="proof-axioms/"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (0, "error"))
        gh, code = self.report(dict(self.GATE, kind="error", details="API down"), self.routes())
        self.assertEqual((code, self.statuses(gh)[0][1]["state"]), (1, "error"))

    def test_notes(self):
        gh, _ = self.report(dict(self.GATE, base_tip=SHA_C), self.routes(title="smaller [skip ci]"),
                            {"main": verdict("record")})
        body = gh.sent("repos/%s/issues/7" % REPO)[0][1]["body"]
        self.assertIn("behind the default branch", body)
        self.assertIn("skip workflows", body)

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

def store(*extra, axioms=True):
    records = [record("main", 0, 100, SHA_A, date="2026-12-14"), record("main", 1, 90, SHA_B, date="2026-12-19")]
    if axioms:
        records.append(record("axioms", 0, 500, SHA_B, date="2026-12-19"))
    routes = store_routes(records)
    for e in extra:
        routes.update(e)
    return routes


AHEAD = {"repos/%s/compare/%s...%s" % (REPO, SHA_B, SHA_C): {"status": "ahead"}}
MERGED = {"repos/%s/commits/%s/pulls?per_page=100" % (REPO, SHA_C):
          [{"number": 12, "merged_at": "x", "merge_commit_sha": SHA_C}]}


class RecordRun(Base):
    def plan(self, routes, **environ):
        os.environ.update(GITHUB_SHA=SHA_C, GITHUB_REF="refs/heads/main", DEFAULT_BRANCH="main",
                          GITHUB_EVENT_NAME="push")
        os.environ.update(environ)
        self.fake(routes)
        code, text = self.quiet(F.main, ["plan-record"])
        out = self.outputs(text)
        for key in ("builds", "records"):
            if key in out:
                out[key] = json.loads(out[key])
        return code, out

    def test_push_that_changes_one_directory(self):
        code, out = self.plan(store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), AHEAD, MERGED))
        self.assertEqual(code, 0)
        self.assertEqual(out["builds"], [{"dir": "proof", "artifact": "record-export-main"}])
        (rec,) = out["records"]
        self.assertEqual({k: rec[k] for k in ("board", "dir", "mode", "publish", "next", "threshold", "pull_request",
                                              "artifact")},
                         {"board": "main", "dir": "proof", "mode": "candidate", "publish": "true", "next": "2",
                          "threshold": "90", "pull_request": "12", "artifact": "record-export-main"})
        self.assertEqual(out["proof_sha"], SHA_C)
        self.assertTrue(all(isinstance(v, str) for v in rec.values()))        # matrix values are strings

    def test_push_that_changes_both(self):
        code, out = self.plan(store(trees(SHA_C, "t2", "a2"), trees(SHA_B, "t1", "a1"), AHEAD, MERGED))
        self.assertEqual([(r["board"], r["next"], r["threshold"], r["artifact"]) for r in out["records"]],
                         [("main", "2", "90", "record-export-main"), ("axioms", "1", "500", "record-export-axioms")])
        self.assertEqual(len(out["builds"]), 2)
        code, out = self.plan(store(trees(SHA_C, "same", "same"), trees(SHA_B, "t1", "a1"), AHEAD, MERGED))
        self.assertEqual(out["builds"], [{"dir": "proof", "artifact": "record-export-main"}])   # built once
        self.assertEqual([r["artifact"] for r in out["records"]], ["record-export-main", "record-export-main"])

    def test_push_that_does_not_change_a_proof(self):
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")))
        self.assertEqual((code, out["builds"], out["records"]), (0, [], []))

    def test_manual_verification_uses_the_previous_thresholds(self):
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true")
        self.assertEqual([(r["board"], r["mode"], r["publish"], r["threshold"]) for r in out["records"]],
                         [("main", "verify", "false", "100"), ("axioms", "verify", "false", "none")])
        code, out = self.plan(store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1")),
                              GITHUB_EVENT_NAME="workflow_dispatch", INPUT_BOARD="axioms")
        self.assertEqual([r["board"] for r in out["records"]], ["axioms"])

    def test_must_descend_from_the_current_record(self):
        routes = store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"),
                       {"repos/%s/compare/%s...%s" % (REPO, SHA_B, SHA_C): {"status": "diverged"}})
        self.assertEqual(self.plan(routes)[0], 1)

    def test_a_board_without_records(self):
        routes = store(trees(SHA_C, "t1", "a1"), trees(SHA_B, "t1", "a1"), axioms=False)
        code, out = self.plan(dict(routes))
        self.assertEqual((code, out["records"]), (0, []))                       # a push never seeds a board
        code, out = self.plan(dict(routes, **MERGED), GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true",
                              INPUT_BOARD="axioms", INPUT_EXPECT="0", INPUT_DATE="2026-12-14")
        (rec,) = out["records"]
        self.assertEqual((code, rec["board"], rec["mode"], rec["next"], rec["threshold"], rec["date"]),
                         (0, "axioms", "candidate", "0", "none", "2026-12-14"))
        empty = dict({"repos/%s/releases?per_page=100&page=1" % REPO: []}, **trees(SHA_C, "t1", None))
        code, out = self.plan(dict(empty, **MERGED), GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true",
                              INPUT_BOARD="both", INPUT_EXPECT="", INPUT_DATE="")
        self.assertEqual([r["board"] for r in out["records"]], ["main"])        # no proof-axioms/ in the commit

    def test_inputs_are_validated(self):
        base = store(trees(SHA_C, "t2", "a1"), trees(SHA_B, "t1", "a1"), AHEAD, MERGED)
        ok = dict(GITHUB_EVENT_NAME="workflow_dispatch", INPUT_PUBLISH="true", INPUT_REF="", INPUT_DATE="",
                  INPUT_EXPECT="", INPUT_BOARD="both")
        self.assertEqual(self.plan(dict(base), **ok)[0], 0)
        self.assertEqual(self.plan(dict(base), **dict(ok, INPUT_BOARD="main", INPUT_EXPECT="2"))[0], 0)
        for bad in ({"INPUT_REF": "main"}, {"INPUT_REF": "$(id)"}, {"INPUT_DATE": "tomorrow"},
                    {"INPUT_DATE": "2026-02-31"}, {"INPUT_DATE": "2999-01-01"}, {"INPUT_DATE": "2026-12-01"},
                    {"INPUT_EXPECT": "2"}, {"INPUT_BOARD": "main", "INPUT_EXPECT": "7"},
                    {"INPUT_BOARD": "main", "INPUT_EXPECT": "x"}, {"INPUT_BOARD": "all"},
                    {"GITHUB_REF": "refs/heads/feature"}):
            code, _ = self.plan(dict(base), **dict(ok, **bad))
            self.assertEqual(code, 1, bad)

    def decide(self, verd, board="main", mode="candidate", publish="true", nxt=None, export_sha="f" * 64):
        work = os.path.join(self.tmp, "d%d" % len(os.listdir(self.tmp)))
        F.write_json(os.path.join(work, "artifact", "artifact.json"), {"export_sha256": export_sha, "export_bytes": 10})
        if verd is not None:
            F.write_json(os.path.join(work, "verdict", "verdict.json"), verd)
        os.environ.update(BOARD=board, MODE=mode, PUBLISH=publish, PROOF_SHA=SHA_C,
                          NEXT=nxt or {"main": "2", "axioms": "1"}[board])
        self.fake(store())
        code, text = self.quiet(F.main, ["decide", "--work", work])
        return code, self.outputs(text), work

    def test_decide(self):
        def v(status, score, board="main"):
            return verdict(status, score, "f" * 64, board)

        code, out, work = self.decide(v("record", 80))
        self.assertEqual((code, out["action"], out["tag"]), (0, "publish", "main-0002"))
        self.assertTrue(out["export_url"].endswith("/releases/download/main-0002/export.ndjson.zst"))
        self.assertEqual(F.read_json(os.path.join(work, "decision.json"))["commit"], SHA_C)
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
            found = {b: sorted(os.listdir(os.path.join(work, "records", b))) for b in F.BOARDS} if code == 0 else None
            return code, found, work

        code, found, _ = stage("main", 2, store())
        self.assertEqual((code, found), (0, {"main": ["0000.json", "0001.json", "0002.json"], "axioms": ["0000.json"]}))
        self.assertEqual(stage("main", 3, store())[0], 1)                # the store is at 2
        # the very first record: the other board is empty, and gets a stand-in for the check only
        code, found, work = stage("main", 0, {"repos/%s/releases?per_page=100&page=1" % REPO: []})
        self.assertEqual((code, found), (0, {"main": ["0000.json"], "axioms": ["0000.json"]}))
        stand_in = F.read_json(os.path.join(work, "records", "axioms", "0000.json"))
        self.assertEqual((stand_in["board"], stand_in["record"]), ("axioms", 0))

    def test_publish_checks_the_record_against_the_run(self):
        work = os.path.join(self.tmp, "p")
        os.makedirs(os.path.join(work, "verdict"))
        decision = {"board": "axioms", "record": 1, "tag": "axioms-0001", "commit": SHA_C, "score": 450,
                    "previous_score": 500, "export_sha256": "f" * 64, "export_bytes": 10}
        with open(os.path.join(work, "export.ndjson.zst"), "wb") as f:
            f.write(b"z" * 7)
        F.write_json(os.path.join(work, "verdict", "verdict.json"), {})
        good = {"board": "axioms", "record": 1, "score": 90, "total": {"score": 450}, "source": {"commit": SHA_C},
                "export": {"sha256": "f" * 64, "bytes": 10, "zst_bytes": 7}}
        done = {"repos/%s/releases/tags/axioms-0001" % REPO:
                {"draft": False, "immutable": True, "assets": [{"name": n} for n in F.RECORD_ASSETS]},
                "repos/%s/git/ref/tags/axioms-0001" % REPO: {"object": {"sha": SHA_C}}}

        def run(rec, dec=decision, routes=None):
            F.write_json(os.path.join(work, "decision.json"), dec)
            F.write_json(os.path.join(work, "record.json"), rec)
            gh = self.fake(dict(store(), **done) if routes is None else routes)
            code, text = self.quiet(F.main, ["publish", "--work", work])
            created = [a for a, _ in gh.calls if a[:2] == ["release", "create"]]
            return code, created

        code, created = run(good)
        self.assertEqual((code, len(created)), (0, 1))
        self.assertEqual(created[0][2:7], ["axioms-0001", "--repo", REPO, "--target", SHA_C])
        for bad in (dict(good, board="main"), dict(good, record=2), dict(good, total={"score": 451}),
                    dict(good, source={"commit": SHA_A}), dict(good, export=dict(good["export"], zst_bytes=8)),
                    dict(good, export=dict(good["export"], sha256="e" * 64))):
            self.assertEqual(run(bad), (1, []), bad)
        self.assertEqual(run(good, dict(decision, record=2, tag="axioms-0002")), (1, []))     # store is at 1
        self.assertEqual(run(good, dict(decision, tag="main-0001")), (1, []))                 # tag of another board
        taken = store()
        taken["repos/%s/releases?per_page=100&page=1" % REPO].append(release("axioms", 1))
        taken["repos/%s/releases/assets/701" % REPO] = record("axioms", 1, 460)
        self.assertEqual(run(good, routes=taken), (1, []))                                    # already published


# ------------------------------------------------------------------------------ the workflows as text

ALLOWED_ACTIONS = {"actions/checkout", "actions/upload-artifact", "actions/upload-pages-artifact",
                   "actions/deploy-pages"}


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
                                 "judge.yml": ["pull-requests", "statuses"],
                                 "pages.yml": ["id-token", "pages"],
                                 "record.yml": ["contents", "id-token", "pages"]})

    def test_submitted_code_never_meets_a_token(self):
        flows = workflows()
        self.assertEqual(set(re.findall(r"^\s+([a-z-]+): (?:read|write)\b", flows["build.yml"], re.M)), {"contents"})
        for name in ("submission.yml", "build.yml", "ci.yml"):
            self.assertNotIn("GH_TOKEN", flows[name], name)
            self.assertNotIn("github.token", flows[name], name)
        # elsewhere the token is given to single steps, never to a whole job, and never to
        # the step that runs the kernels on the export
        for name in ("judge.yml", "record.yml", "pages.yml"):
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

    def test_both_boards_are_wired(self):
        flows = workflows()
        for name in ("submission.yml", "record.yml"):
            for path in ("'proof/**'", "'proof-axioms/**'", "'submission.json'"):
                self.assertIn(path, flows[name], name)
        for name in ("judge.yml", "record.yml"):
            self.assertIn("judge.py verify --board", flows[name], name)
        self.assertIn("make_record.py --board", flows["record.yml"])
        self.assertEqual(flows["build.yml"].count('--proof-dir "$PROOF_DIR"'), 2)
        self.assertEqual(flows["record.yml"].count('--proof-dir "$PROOF_DIR"'), 2)


if __name__ == "__main__":
    unittest.main()
