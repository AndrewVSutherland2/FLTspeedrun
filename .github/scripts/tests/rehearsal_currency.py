#!/usr/bin/env python3
"""
rehearsal_currency.py -- a rehearsal of the per-board rule on local copies, with the real code: the
gate and the report of judge.yml (fltci.py gate and report, with judge/check_source.py on commits and
trees only), the marker of stale.yml (fltci.py mark-stale), and the plan and the metadata of
record.yml (fltci.py plan-record and plan-board, commit-objects and judge/check_source.py --extract), on
pull requests against a local copy of this repository.  GitHub is replaced by a small stand-in that
keeps state (MiniGitHub): it answers from the local repository (refs, trees, comparisons) and keeps
what the workflows write (statuses, comments, releases), so that a later step reads what an earlier
one wrote.  Pull requests are refs/pull/N/head of the local origin.  A merge is a squash merge made
with git merge-tree, as GitHub makes it.  The build and the judge jobs are not run: for each board
that the gate sends to be judged, the report reads a verdict "record" one below the current record.

  python3 -I .github/scripts/tests/rehearsal_currency.py [--keep DIR]

rehearsal_parallel.py plays record runs that overlap, up to the page, on the same stand-in.

Cases:
  (1) a record merged on board axioms leaves an open submission to main current, mergeable and
      untouched by the marker;
  (2) a record merged on board main marks an open submission to main stale within one run of the
      marker, and leaves a submission to axioms alone;
  (3) a judgment that began before a push and reports after it gives failure, not success;
  (4) a submission to two boards is stale if either changed;
  (5) a maintenance commit that changes only judge/ and site/ marks nothing;
  (6) the marker with zero and with 150 open pull requests (two pages, hostile titles, branch names
      and file names, one listed pull request whose head is gone), and a second run that writes
      nothing;
  (7) after the author merges main, the next judgment reports success again;
  (8) one author with two pull requests open at once: one that changes the same metadata file as
      a merged record is in conflict with main, and one with a file of its own
      (submissions/LOGIN.TAG.json) is not, stays current, and its record is credited from that file;
  (C) after each record: the merged directory is the tree that was judged, record.yml's plan makes
      a candidate of that board only, and the metadata is found relative to the first parent of the
      merged commit, which differs from the commit the pull request was judged against.
Exit status 0 if every case behaves so.
"""
import argparse, io, json, os, re, shutil, subprocess, sys, tempfile, time
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.dirname(HERE))
import fltci as F  # noqa: E402

REPO = "owner/repo"
CHECK_SOURCE = os.path.join(TOP, "judge", "check_source.py")
HOSTILE_TITLE = "Shorter $(touch /tmp/pwned) [skip ci] ::error::title"
HOSTILE_REF = "x; rm -rf ~ #\n::warning::ref"
FAILED = []
HEX = "0123456789abcdef" * 4


def check(case, what, ok, detail=""):
    print("  %s %s%s" % ("ok  " if ok else "FAIL", what, "" if ok or not detail else ": %s" % (detail,)))
    if not ok:
        FAILED.append("(%s) %s" % (case, what))


class Origin:
    """The local origin, a bare repository, changed with plumbing only."""

    def __init__(self, path):
        self.path = path

    def git(self, *args, stdin=None, env=None, ok=(0,)):
        e = dict(os.environ, GIT_AUTHOR_NAME="r", GIT_AUTHOR_EMAIL="r@example.org", GIT_COMMITTER_NAME="r",
                 GIT_COMMITTER_EMAIL="r@example.org", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
        e.update(env or {})
        p = subprocess.run(["git", "--git-dir", self.path] + list(args), input=stdin, env=e, capture_output=True)
        if p.returncode not in ok:
            raise SystemExit("git %s: %s" % (" ".join(args[:3]), p.stderr.decode()))
        return p.stdout.decode().strip()

    def rev(self, what):
        return self.git("rev-parse", what)

    def tree(self, commit, path):
        return self.git("rev-parse", "%s:%s" % (commit, path))

    def commit(self, parent, changes, message):
        """A commit on top of parent: changes is {path: text, or None to append a line to the file}."""
        index = os.path.join(os.path.dirname(self.path), "index.tmp")
        env = {"GIT_INDEX_FILE": index}
        self.git("read-tree", parent, env=env)
        for path, text in changes.items():
            if text is None:
                text = self.git("cat-file", "blob", "%s:%s" % (parent, path)) + "\n-- %s\n" % message[:60]
            blob = self.git("hash-object", "-w", "--stdin", stdin=text.encode())
            self.git("update-index", "--add", "--cacheinfo", "100644,%s,%s" % (blob, path), env=env)
        tree = self.git("write-tree", env=env)
        os.remove(index)
        return self.git("commit-tree", tree, "-p", parent, "-m", message)

    def merged_tree(self, ours, theirs):
        """The tree of the three-way merge of two commits (git merge-tree), or None on a conflict."""
        out = self.git("merge-tree", "--write-tree", ours, theirs, ok=(0, 1))
        first = out.splitlines()[0] if out else ""
        return first if re.fullmatch(r"[0-9a-f]{40}", first) and "CONFLICT" not in out else None


class MiniGitHub:
    """The part of GitHub's API that the workflows use, with state."""

    def __init__(self, origin):
        self.origin, self.pulls, self.statuses, self.comments = origin, {}, {}, {}
        self.releases, self.assets, self.writes, self.calls, self.next_id = [], {}, [], 0, 5000

    def __call__(self, args, stdin=None, retries=0):
        args = list(args)
        if args[0] != "api":
            raise F.Fail("gh %s: not part of this rehearsal" % args[0])
        method = args[args.index("--method") + 1] if "--method" in args else "GET"
        path = [x for x in args[1:] if x.startswith("repos/")][0]
        body = json.loads(stdin) if stdin else None
        self.calls += 1
        if method != "GET":
            self.writes.append((method, path, body))
        return json.dumps(self.answer(method, path, body)).encode()

    def listing(self, commit):
        return {"tree": [{"path": line.split("\t")[1], "type": line.split()[1], "sha": line.split()[2]}
                         for line in self.origin.git("ls-tree", commit).splitlines()]}

    def answer(self, method, path, body):
        R = "repos/" + REPO

        def m(pattern):
            return re.fullmatch(re.escape(R) + pattern, path)

        if method == "GET":
            if path == R:
                return {"default_branch": "main"}
            if m(r"/git/ref/heads/main"):
                return {"ref": "refs/heads/main", "object": {"sha": self.origin.rev("refs/heads/main"), "type": "commit"}}
            if m(r"/git/trees/([0-9a-f]{40})"):
                return self.listing(m(r"/git/trees/([0-9a-f]{40})").group(1))
            if m(r"/compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})"):
                a, b = m(r"/compare/([0-9a-f]{40})\.\.\.([0-9a-f]{40})").groups()
                if a == b:
                    return {"status": "identical"}
                rc = subprocess.run(["git", "--git-dir", self.origin.path, "merge-base", "--is-ancestor", a, b]).returncode
                return {"status": "ahead" if rc == 0 else "diverged"}
            if m(r"/commits/([0-9a-f]{40})/pulls\?per_page=100"):
                sha = m(r"/commits/([0-9a-f]{40})/pulls\?per_page=100").group(1)
                return [p for p in self.pulls.values() if p["head"]["sha"] == sha or p.get("merge_commit_sha") == sha]
            if m(r"/pulls\?state=open&base=main&per_page=100&page=(\d+)"):
                page = int(m(r"/pulls\?state=open&base=main&per_page=100&page=(\d+)").group(1))
                found = sorted((p for p in self.pulls.values() if p["state"] == "open"), key=lambda p: -p["number"])
                return found[100 * (page - 1):100 * page]
            if m(r"/pulls/(\d+)"):
                return self.pulls[int(m(r"/pulls/(\d+)").group(1))]
            if m(r"/commits/([0-9a-f]{40})/status"):
                latest = {}
                for s in self.statuses.get(m(r"/commits/([0-9a-f]{40})/status").group(1), []):
                    latest[s["context"]] = s
                return {"state": "pending", "statuses": list(latest.values())}
            if m(r"/issues/(\d+)/comments\?per_page=100&page=(\d+)"):
                n, page = map(int, m(r"/issues/(\d+)/comments\?per_page=100&page=(\d+)").groups())
                return self.comments.get(n, [])[100 * (page - 1):100 * page]
            if m(r"/releases\?per_page=100&page=1"):
                return self.releases
            if m(r"/releases/assets/(\d+)"):
                return self.assets[int(m(r"/releases/assets/(\d+)").group(1))]
        if method == "POST" and m(r"/statuses/([0-9a-f]{40})"):
            self.statuses.setdefault(m(r"/statuses/([0-9a-f]{40})").group(1), []).append(dict(body))
            return {}
        if method == "POST" and m(r"/issues/(\d+)/comments"):
            self.next_id += 1
            self.comments.setdefault(int(m(r"/issues/(\d+)/comments").group(1)), []).append(
                {"id": self.next_id, "user": {"login": F.BOT_LOGIN}, "body": body["body"]})
            return {"id": self.next_id}
        if method == "PATCH" and m(r"/issues/comments/(\d+)"):
            cid = int(m(r"/issues/comments/(\d+)").group(1))
            for cs in self.comments.values():
                for c in cs:
                    if c["id"] == cid:
                        c["body"] = body["body"]
                        return {}
        raise F.Fail("gh api failed: Not Found (HTTP 404) [%s %s]" % (method, path))

    # --- what the rehearsal looks at
    def status(self, sha):
        got = [s for s in self.statuses.get(sha, []) if s["context"] == F.STATUS_CONTEXT]
        return (got[-1]["state"], got[-1]["description"]) if got else None

    def comment(self, n):
        got = self.comments.get(n) or []
        return got[-1]["body"] if got else ""

    def touched(self, since, number, head):
        """The writes after the first 'since' writes that concern a pull request or its head."""
        ids = {str(c["id"]) for c in self.comments.get(number, [])}
        return [(m, p) for m, p, _ in self.writes[since:]
                if p.endswith("/statuses/" + head) or "/issues/%d/" % number in p
                or ("/issues/comments/" in p and p.rsplit("/", 1)[-1] in ids)]


class Rehearsal:
    def __init__(self, tmp):
        self.tmp = tmp
        os.makedirs(os.path.join(tmp, "owner"))
        self.origin = Origin(os.path.join(tmp, REPO + ".git"))
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.origin.path], check=True)
        for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
            self.origin.git("config", key, "true")
        wt = os.path.join(tmp, "wt")
        os.makedirs(wt)
        archive = subprocess.run(["git", "-C", TOP, "archive", "HEAD"], capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", wt], input=archive, check=True)
        e = dict(os.environ, GIT_AUTHOR_NAME="r", GIT_AUTHOR_EMAIL="r@example.org", GIT_COMMITTER_NAME="r",
                 GIT_COMMITTER_EMAIL="r@example.org", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
        for args in (["init", "-q", "-b", "main"], ["add", "-A"], ["commit", "-q", "-m", "main"],
                     ["push", "-q", self.origin.path, "HEAD:refs/heads/main"]):
            subprocess.run(["git", "-C", wt] + args, env=e, check=True, capture_output=True)
        shutil.rmtree(wt)
        self.gh = MiniGitHub(self.origin)
        F.gh = self.gh
        F.GIT_HOST = "file://" + tmp + "/"
        F.RETRY_DELAYS = (0, 0, 0)
        os.environ.pop("GITHUB_OUTPUT", None)
        os.environ.update(GITHUB_REPOSITORY=REPO, GITHUB_RUN_ID="1", DEFAULT_BRANCH="main", GITHUB_REF="refs/heads/main")
        # the seed: a submission that has a record on every board (entry 0)
        root = self.origin.rev("refs/heads/main")
        seed = {"%s/FLT.lean" % d: None for d in F.BOARDS.values()}         # a comment at its end
        seed["submissions/seed.json"] = json.dumps({"submitter": "Seed", "models": [], "summary": "The seed."}) + "\n"
        self.m0 = self.origin.commit(root, seed, "Seed")
        self.origin.git("update-ref", "refs/heads/main", self.m0)
        self.lean = {d: [p for p in self.origin.git("ls-tree", "-r", "--name-only", self.m0, d).splitlines()
                         if p.endswith(".lean") and "/Rate" not in p and "Diagonal/" not in p]
                     for d in F.BOARDS.values()}
        self.used = {d: 0 for d in F.BOARDS.values()}
        self.meta = {}                  # pull request -> its metadata file
        self.score = {"main": 27960556, "axioms": 149524774, "tokens": 1046985, "cost": 1602451006588, "lines": 74983}
        self.record_count = {}
        for board in F.BOARDS:
            self.publish(board, self.m0, self.score[board], entry=0)
        self.runs = 0
        self.merged = 0                 # submissions after the seed: the entry number of the last one

    # --- the record store
    def publish(self, board, commit, score, entry):
        """What record.yml leaves behind: the release BOARD-NNNN with its record.json."""
        n = self.record_count.get(board, 0)
        self.record_count[board] = n + 1
        rec = {"board": board, "record": n, "entry": entry, "date": "2026-12-21", "score": score,
               "total": {"score": score}, "source": {"commit": commit, "tokens": score}, "cost": {"instructions": score},
               "lines": {"lines": score},
               "export": {"sha256": HEX, "bytes": 1, "zst_bytes": 1}}
        aid = len(self.gh.assets) + 1
        self.gh.assets[aid] = rec
        self.gh.releases.append({"id": 100 + aid, "tag_name": F.record_tag(board, n), "draft": False, "prerelease": False,
                                 "created_at": "2026-12-21T12:00:%02dZ" % aid,
                                 "assets": [{"id": aid, "name": "record.json", "size": len(json.dumps(rec))}]})
        self.score[board] = score

    # --- pull requests
    def open(self, number, login, boards, base=None, extra=None, tag=None):
        """A pull request from base (main) that changes one Lean file in the directory of each board
        and adds or changes the author's metadata file, submissions/LOGIN.json or, with a tag,
        submissions/LOGIN.TAG.json."""
        base = base or self.origin.rev("refs/heads/main")
        changes = {}
        for b in boards:
            d = F.BOARDS[b]
            changes[self.lean[d][self.used[d]]] = None
            self.used[d] += 1
        self.meta[number] = "submissions/%s.json" % (login if tag is None else login + "." + tag)
        changes[self.meta[number]] = json.dumps({"submitter": login.title(), "models": [],
                                                 "summary": "Rehearsal %d." % number}) + "\n"
        changes.update(extra or {})
        head = self.origin.commit(base, changes, "pr %d by %s" % (number, login))
        self.origin.git("update-ref", "refs/pull/%d/head" % number, head)
        self.gh.pulls[number] = {"number": number, "state": "open", "title": HOSTILE_TITLE,
                                 "created_at": "2026-12-20T09:00:00Z",
                                 "user": {"login": login, "type": "User"},
                                 "head": {"sha": head, "ref": HOSTILE_REF, "repo": {"full_name": login + "/repo"}},
                                 "base": {"ref": "main", "repo": {"full_name": REPO}}}
        return head

    def push_head(self, number, head):
        self.origin.git("update-ref", "refs/pull/%d/head" % number, head)
        self.gh.pulls[number]["head"]["sha"] = head

    def head(self, number):
        return self.gh.pulls[number]["head"]["sha"]

    def squash(self, number):
        """GitHub's squash merge of a pull request into main: one commit, one parent."""
        tip, head = self.origin.rev("refs/heads/main"), self.head(number)
        tree = self.origin.merged_tree(tip, head)
        assert tree, "conflict"
        merged = self.origin.git("commit-tree", tree, "-p", tip, "-m", "Shorter (#%d)" % number)
        self.origin.git("update-ref", "refs/heads/main", merged)
        self.gh.pulls[number].update(state="closed", merged_at="2026-12-21T12:00:00Z", merge_commit_sha=merged)
        return merged

    # --- the workflows
    def run(self, argv, **environ):
        os.environ.update(environ)
        self.runs += 1
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = F.main(argv)
        text = buf.getvalue()
        return code, text, dict(line.strip()[len("output "):].split("=", 1) for line in text.splitlines()
                                if line.strip().startswith("output "))

    def work(self):
        return os.path.join(self.tmp, "w%d" % self.runs)

    def gate(self, number):
        code, text, out = self.run(["gate", "--work", self.work(), "--check-source", CHECK_SOURCE],
                                   HEAD_SHA=self.head(number), RUN_ID="2", RUN_CONCLUSION="success", HEAD_REPO="x/repo",
                                   HEAD_BRANCH="b", RUN_CREATED="2026-12-21T10:%02d:00Z" % (number % 60))
        return code, text, json.loads(out["gate"]) if out.get("gate") else None

    def report(self, gate):
        def members(repo, run_id, name, wanted, work):
            board = name[len("verdict-"):]
            score = gate["boards"][board]["current_score"] - 1
            v = {"schema": 2, "board": board, "verdict": "record", "valid": True, "record": True, "score": score,
                 "instructions": score, "lines": score, "export": {"sha256": HEX}, "kernels": [{"name": "Lean kernel", "result": "pass"}]}
            return {"verdict.json": json.dumps(v).encode(), "verdict.md": ("Score %d." % score).encode()}

        saved, F.read_artifact_members = F.read_artifact_members, members
        try:
            return self.run(["report", "--work", self.work()], GATE=json.dumps(gate))
        finally:
            F.read_artifact_members = saved

    def judge(self, number):
        """judge.yml from the gate to the report, with nothing in between."""
        code, text, gate = self.gate(number)
        return gate, self.report(gate)

    def mark(self):
        return self.run(["mark-stale", "--work", self.work()])

    def temp(self, name):
        """A new RUNNER_TEMP, as every job has its own."""
        tmp = os.path.join(self.tmp, "%s%d" % (name, self.runs))
        os.makedirs(tmp)
        return tmp

    def plan(self, merged):
        """The plan of record.yml for a push, and that of record-board.yml for each of its boards."""
        code, text, out = self.run(["plan-record"], GITHUB_SHA=merged, GITHUB_EVENT_NAME="push", BEFORE="",
                                   RUNNER_TEMP=self.temp("plan"))
        plans = []
        for b in json.loads(out.get("boards") or "[]"):
            one, more, got = self.run(["plan-board"], BOARD=b["board"], COMMIT=b["commit"], RUNNER_TEMP=self.temp("board"))
            code, text = code or one, text + more
            plans.append(dict(got, **b))
        return code, text, plans

    def metadata(self, merged, directory):
        """record.yml, first step of the publish job: the files of the directory and the metadata."""
        self.runs += 1
        git_dir = os.path.join(self.tmp, "src%d.git" % self.runs)
        F.fetch_commit_objects(REPO, merged, git_dir, "parent")
        dest = os.path.join(self.tmp, "sub%d" % self.runs)
        p = subprocess.run([sys.executable, "-I", CHECK_SOURCE, "--repo", git_dir, "--proof-dir", directory,
                            "--extract", merged, dest, "--metadata", "parent"], capture_output=True, text=True)
        meta = os.path.join(dest, "submission.json")
        if os.path.exists(meta):
            with open(meta, encoding="utf-8") as f:
                return p.returncode, p.stdout + p.stderr, f.read()
        return p.returncode, p.stdout + p.stderr, None


def show(r, numbers):
    for n in numbers:
        st = r.gh.status(r.head(n))
        print("    #%d (%s): %s" % (n, r.gh.pulls[n]["user"]["login"], "%s, %s" % st if st else "no status"))


def summary(text):
    return [line for line in text.splitlines() if line.startswith("current ")][0]


def record_case(r, case, number, board, judged_head):
    """(C) for a record that is merged now."""
    merged = r.squash(number)
    d = F.BOARDS[board]
    check(case, "the merged %s/ is the tree that was judged" % d, r.origin.tree(merged, d) == r.origin.tree(judged_head, d))
    parent = r.origin.rev(merged + "^")
    base = r.origin.git("merge-base", parent, judged_head)
    moved = [p for p in r.origin.git("diff-tree", "--name-only", "-r", base, parent).splitlines() if not p.startswith(d + "/")]
    print("  the first parent %s differs from the commit judged against, %s, in %d file(s) outside %s/: under %s"
          % (parent[:12], base[:12], len(moved), d, ", ".join(sorted({p.split("/")[0] + ("/" if "/" in p else "")
                                                                     for p in moved})) or "none"))
    code, text, plans = r.plan(merged)
    check(case, "record.yml plans a candidate of %s only, credited to pull request #%d" % (board, number),
          code == 0 and [(p["board"], p["mode"], p["metadata"], p["pull_request"]) for p in plans]
          == [(board, "candidate", "parent", str(number))], (code, plans, text[-400:]))
    code, text, meta = r.metadata(merged, d)
    login = r.gh.pulls[number]["user"]["login"]
    check(case, "its metadata is found relative to the first parent: %s" % r.meta[number],
          code == 0 and "metadata: %s" % r.meta[number] in text and meta is not None
          and json.loads(meta)["submitter"] == login.title()
          and json.loads(meta)["summary"] == "Rehearsal %d." % number, text[-300:])
    r.merged += 1
    check(case, "its entry number is %d: %d submissions were merged before it, the seed included" % (r.merged, r.merged),
          [p.get("entry") for p in plans] == [str(r.merged)], plans)
    r.publish(board, merged, r.score[board] - 1, entry=r.merged)
    return merged


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--keep", help="keep the repositories in this directory")
    a = ap.parse_args()
    tmp = a.keep or tempfile.mkdtemp(prefix="rehearsal-currency-")
    t0 = time.time()
    r = Rehearsal(tmp)
    desc = {b: "main changed %s/ after this branch was last updated: merge main and push" % d for b, d in F.BOARDS.items()}
    print("main is %s, a copy of this repository, and the current record of each board" % r.m0[:12])

    print("\n=== Four pull requests from main, each judged: #1 main, #2 axioms, #3 main, #4 main and axioms")
    for n, login, boards in ((1, "alice", ["main"]), (2, "xavier", ["axioms"]), (3, "bob", ["main"]),
                             (4, "dana", ["main", "axioms"])):
        r.open(n, login, boards)
        gate, _ = r.judge(n)
        check("0", "#%d: judged, success" % n, gate["kind"] == "go" and r.gh.status(r.head(n))[0] == "success",
              (gate["kind"], r.gh.status(r.head(n))))
    show(r, (1, 2, 3, 4))

    print("\n=== (1) the record of #2 (axioms) is merged, and the marker runs")
    judged1 = r.head(1)
    record_case(r, "1", 2, "axioms", r.head(2))
    before = len(r.gh.writes)
    code, text, out = r.mark()
    print("  marker: " + summary(text))
    check("1", "#1 (main only) is untouched by the marker", r.gh.touched(before, 1, judged1) == [])
    check("1", "#1 still has its success", r.gh.status(judged1)[0] == "success")
    tip = r.origin.rev("refs/heads/main")
    base = r.origin.git("merge-base", tip, judged1)
    check("1", "#1 is current: main has moved, but proof/ on main is the tree of its merge base",
          r.origin.tree(tip, "proof") == r.origin.tree(base, "proof") and base != tip)
    tree = r.origin.merged_tree(tip, judged1)
    check("1", "#1 is mergeable: no conflict, and the merge leaves proof/ as judged",
          tree is not None and r.origin.git("rev-parse", tree + ":proof") == r.origin.tree(judged1, "proof"))
    check("1", "#3 (main only) is untouched", r.gh.touched(before, 3, r.head(3)) == [])
    check("4", "#4 (main and axioms) is marked: axioms changed",
          r.gh.status(r.head(4)) == ("failure", desc["axioms"])
          and r.gh.comment(4).startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START)
          and "Score " in r.gh.comment(4), r.gh.status(r.head(4)))
    show(r, (1, 3, 4))

    print("\n=== Two more from the new main, judged: #5 axioms, #6 main and axioms")
    for n, login, boards in ((5, "yolanda", ["axioms"]), (6, "erin", ["main", "axioms"])):
        r.open(n, login, boards)
        gate, _ = r.judge(n)
        check("0", "#%d: judged, success" % n, gate["kind"] == "go" and r.gh.status(r.head(n))[0] == "success")

    print("\n=== (5) a maintenance commit changes judge/ and site/ only, and the marker runs anyway")
    m2 = r.origin.commit(r.origin.rev("refs/heads/main"), {"judge/README.md": None, "site/README.md": None}, "Maintenance")
    r.origin.git("update-ref", "refs/heads/main", m2)
    before = len(r.gh.writes)
    code, text, out = r.mark()
    print("  marker: " + summary(text))
    check("5", "nothing is written (#4 was marked before, the others are current)", code == 0 and r.gh.writes[before:] == [],
          r.gh.writes[before:])
    with open(os.path.join(TOP, ".github", "workflows", "stale.yml"), encoding="utf-8") as f:
        stale = f.read()
    check("5", "and stale.yml would not even start for it: it runs for the five proof directories only",
          re.findall(r"^      - '([^']+)'$", stale, re.M) == ["proof/**", "proof-axioms/**", "proof-tokens/**", "proof-cost/**", "proof-lines/**"])

    print("\n=== (2) the record of #1 (main) is merged, and the marker runs once")
    record_case(r, "2", 1, "main", judged1)
    before = len(r.gh.writes)
    code, text, out = r.mark()
    print("  marker: " + summary(text))
    check("2", "#3 (main) is marked stale in that one run", r.gh.status(r.head(3)) == ("failure", desc["main"]),
          r.gh.status(r.head(3)))
    body = r.gh.comment(3)
    check("2", "#3's comment begins with the note, which says what to do, and keeps the verdict below it",
          body.startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START)
          and "merge %smain%s into it, resolve the conflicts" % (F.TICK, F.TICK) in body
          and body.index(F.STALE_END) < body.index("Score "), body[:300])
    check("2", "#5 (axioms only) is left alone", r.gh.touched(before, 5, r.head(5)) == [] and r.gh.status(r.head(5))[0] == "success")
    check("4", "#6 (main and axioms) is marked: main changed", r.gh.status(r.head(6)) == ("failure", desc["main"]))
    check("4", "#4 now names both directories",
          r.gh.status(r.head(4)) == ("failure", "main changed proof/ and proof-axioms/ after this branch was last updated: "
                                                 "merge main and push"))
    show(r, (3, 4, 5, 6))

    print("\n=== (3) #7 and #8 on tokens: #7's judgment starts, #8 is merged, the marker runs, then #7's report")
    r.open(7, "gina", ["tokens"])
    r.open(8, "hank", ["tokens"])
    r.judge(8)
    code, text, gate7 = r.gate(7)
    check("3", "#7: the gate finds it current and sends it to the kernels (pending)",
          gate7["kind"] == "go" and r.gh.status(r.head(7))[0] == "pending")
    record_case(r, "3", 8, "tokens", r.head(8))
    r.mark()
    check("3", "the marker marks #7 while its kernels run", r.gh.status(r.head(7)) == ("failure", desc["tokens"]))
    code, text, _ = r.report(gate7)
    states = [s["state"] for s in r.gh.statuses[r.head(7)]]
    check("3", "#7's report gives failure, not success", r.gh.status(r.head(7))[0] == "failure" and "success" not in states, states)
    check("3", "and its comment shows the verdict for information only",
          "**For information only.**" in r.gh.comment(7) and r.gh.comment(7).startswith(F.COMMENT_MARKER + "\n\n" + F.STALE_START))
    print("    #7, its statuses in order: " + ", ".join(states))

    print("\n=== (7) the author of #3 merges main into the branch and pushes; the judge runs again")
    tip, old3 = r.origin.rev("refs/heads/main"), r.head(3)
    new3 = r.origin.git("commit-tree", r.origin.merged_tree(old3, tip), "-p", old3, "-p", tip, "-m", "Merge main")
    r.push_head(3, new3)
    gate, _ = r.judge(3)
    check("7", "#3 is judged again (go) and its status is success", gate["kind"] == "go" and r.gh.status(new3)[0] == "success",
          (gate["kind"], r.gh.status(new3)))
    check("7", "its comment has no note any more", F.STALE_START not in r.gh.comment(3) and "Score " in r.gh.comment(3))
    before = len(r.gh.writes)
    r.mark()
    check("7", "and the marker leaves it alone", r.gh.touched(before, 3, new3) == [])
    show(r, (3,))

    print("\n=== (8) ivan has three pull requests open at once (more than GitHub allows, to show both cases):")
    print("    #9 (main) and #11 (tokens) both add submissions/ivan.json, #10 (axioms) adds submissions/ivan.axioms.json")
    for n, boards, tag in ((9, ["main"], None), (10, ["axioms"], "axioms"), (11, ["tokens"], None)):
        r.open(n, "ivan", boards, tag=tag)
        gate, _ = r.judge(n)
        check("8", "#%d: judged, success (%s)" % (n, r.meta[n]), gate["kind"] == "go" and r.gh.status(r.head(n))[0] == "success",
              (gate["kind"], gate.get("details"), r.gh.status(r.head(n))))
    record_case(r, "8", 9, "main", r.head(9))
    before = len(r.gh.writes)
    r.mark()
    tip = r.origin.rev("refs/heads/main")
    check("8", "#11, which changes the file that the record of #9 changed, is in conflict with main",
          r.origin.merged_tree(tip, r.head(11)) is None)
    check("8", "#10, with a file of its own, has no conflict, is left alone by the marker and keeps its success",
          r.origin.merged_tree(tip, r.head(10)) is not None and r.gh.touched(before, 10, r.head(10)) == []
          and r.gh.status(r.head(10))[0] == "success")
    gate, _ = r.judge(10)
    check("8", "#10 judged again against the new main: success", gate["kind"] == "go" and r.gh.status(r.head(10))[0] == "success")
    record_case(r, "8", 10, "axioms", r.head(10))
    show(r, (10, 11))

    print("\n=== (6) the marker with zero and with 150 open pull requests")
    for p in r.gh.pulls.values():
        p["state"] = "closed"
    before = len(r.gh.writes)
    code, text, out = r.mark()
    check("6", "zero: exit 0, nothing written", code == 0 and r.gh.writes[before:] == [] and "0 open pull request(s)" in text)
    tip, expect, t1 = r.origin.rev("refs/heads/main"), set(), time.time()
    for i in range(150):
        n = 100 + i
        boards = (["main"], ["axioms"], ["tokens"], ["main", "tokens"], [])[i % 5]
        old = i % 2 == 0                # from the first main: stale if it changes a board (all three changed since)
        extra = {"proof/FLT/x\n::error::file $(id).lean": "-- hostile\n"} if i == 7 else None
        r.used = {d: 0 for d in F.BOARDS.values()}
        r.open(n, "user%d" % i, boards, base=r.m0 if old else tip, extra=extra)
        if old and boards:
            expect.add(n)
    r.gh.pulls[250] = dict(r.gh.pulls[249], number=250, head=dict(r.gh.pulls[249]["head"], sha="f" * 40))   # no head
    print("  made 151 pull requests in %.1f s; %d of them stale" % (time.time() - t1, len(expect)))
    before, calls, t1 = len(r.gh.writes), r.gh.calls, time.time()
    code, text, out = r.mark()
    took, used = time.time() - t1, r.gh.calls - calls
    print("  marker: %s; %.1f s, %d API calls" % (summary(text), took, used))
    marked = {n for n in range(100, 250) if r.gh.status(r.head(n)) and r.gh.status(r.head(n))[0] == "failure"}
    check("6", "exactly the stale ones are marked (%d), the others untouched" % len(expect),
          marked == expect and all(r.gh.touched(before, n, r.head(n)) == [] for n in range(100, 250) if n not in expect),
          sorted(marked ^ expect))
    check("6", "the pull request whose head is gone fails, the others go on, and the run says so (exit 1)",
          code == 1 and "#250: FAILED: its head could not be fetched" in text and "(#250)" in text, text[-300:])
    check("6", "the listing in two pages, then four calls per stale pull request and none for a current one",
          used == 2 + 4 * len(expect), used)
    leaked = [w for w in ("pwned", "::error::title", "::warning::ref", "rm -rf", "::error::file", "$(id)") if w in text]
    check("6", "titles, branch names and file names of the pull requests are nowhere in the log", not leaked, leaked)
    before, calls = len(r.gh.writes), r.gh.calls
    code, text, out = r.mark()
    check("6", "a second run writes nothing (%d API calls, all of them reads)" % (r.gh.calls - calls), r.gh.writes[before:] == [])

    if not a.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    print("\n%s (%.0f s)" % ("all cases behave as expected" if not FAILED else "NOT AS EXPECTED: " + "; ".join(FAILED),
                             time.time() - t0))
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
