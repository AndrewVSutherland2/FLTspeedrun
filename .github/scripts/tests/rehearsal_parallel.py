#!/usr/bin/env python3
"""
rehearsal_parallel.py -- record runs of different leaderboards that overlap, played through on local
copies with the real code: the plans of record.yml and record-board.yml (fltci.py plan-record and
plan-board), the publish job (fltci.py commit-objects, judge/check_source.py, fltci.py decide,
judge/make_record.py, fltci.py stage-record, site/build.py --check --strict, fltci.py publish), and the
page (fltci.py records --pending, site/build.py).  GitHub is the stand-in of rehearsal_currency.py,
with releases, workflow runs and jobs added.  Pull requests are judged with the real gate and report,
so that the statuses from which the page takes a score are the ones that the judge writes.

What GitHub does with the concurrency groups is played by class Actions: a job of the group
record-BOARD starts only when it is first in the queue of that group.  The build and the
kernels are not run.  A verdict is made up for each publish job, with a new export hash; the
source tokens are counted for real.

  python3 -I .github/scripts/tests/rehearsal_parallel.py [--keep DIR]

Cases, each on the state that the one before left:
  (1) a run of main and a run of tokens overlap, and the later merge is published first
  (2) the same with axioms and tokens, and the earlier merge is published first
  (3) a submission to main and axioms overlaps one to tokens, and, once its axioms is published
      while its main is still at work, the next one to axioms
  (4) submissions to a board that is ahead of its record.  The gate does not judge them, so they get
      onto main only with the owner's bypass.  Each board waits in its own queue; in one queue the runs go
      in the order of the commits; and if GitHub lets the later one in first, it is refused until the
      earlier one is published
  (5) a run fails, later submissions to other boards are published, and the run is started
      again by hand: the record gets the commit, the metadata, the record number and the entry that
      it would have had
  (6) a run fails for good and the directory is restored: its entry number stays unused, and the
      next submission to the board is published
  (7) one board of a submission is published and the other fails and is run again
  (8) a submission to axioms and cost, and one to cost while the first is at work
After each step the page is built, and the script checks for every board which submission it lists,
with which mark, entry and score, and that the current record is still the published one.  At the
end it checks the whole store.  Exit status 0 if every check passes.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rehearsal_currency as C  # noqa: E402
from rehearsal_currency import F, REPO, TOP, check  # noqa: E402
sys.path.insert(0, os.path.join(TOP, "site"))
import test_build as T  # noqa: E402  (records that the page accepts, and readers of the page)

NAMES = {b: c["name"] for b, c in F.BOARD_CONFIG.items()}
FIELDS = {"closure": 10, "expressions": 100, "levels": 2, "declBytes": 500, "levelBytes": 9}


def measured(score):
    return dict(FIELDS, exprBytes=score - 509, score=score)


def shown(board, score):
    """A score as the page shows it: the checking cost in billions, the others with all digits."""
    return format(round(score / 10 ** 9), ",") if board in F.COST_BOARDS else format(score, ",")


class GitHub(C.MiniGitHub):
    """The stand-in with releases that can be created, tags, files, workflow runs and their jobs."""

    def __init__(self, origin):
        super().__init__(origin)
        self.runs, self.jobs, self.files = [], {}, {}

    def __call__(self, args, stdin=None, retries=0):
        args = list(args)
        if args[:2] == ["release", "create"]:
            tag, target = args[2], args[args.index("--target") + 1]
            files = args[args.index("--notes-file") + 2:]
            if any(r["tag_name"] == tag for r in self.releases):
                raise F.Fail("a release with the tag %s exists" % tag)
            assets = []
            for path in files:
                self.next_id += 1
                with open(path, "rb") as f:
                    raw = f.read()
                assets.append({"id": self.next_id, "name": os.path.basename(path), "size": len(raw),
                               "digest": "sha256:" + hashlib.sha256(raw).hexdigest()})
                if path.endswith("record.json"):
                    self.assets[self.next_id], self.files[self.next_id] = json.loads(raw), raw
            self.next_id += 1
            self.releases.append({"id": self.next_id, "tag_name": tag, "draft": False, "prerelease": False,
                                  "immutable": True, "assets": assets, "target": target,
                                  "created_at": "2026-12-22T00:00:%02dZ" % (len(self.releases) % 60)})
            return b""
        asset = re.fullmatch(r"repos/%s/releases/assets/(\d+)" % re.escape(REPO), args[-1])
        if asset and int(asset.group(1)) in self.files:
            return self.files[int(asset.group(1))]                # as it was uploaded
        return super().__call__(args, stdin, retries)

    def answer(self, method, path, body):
        R = "repos/" + REPO
        m = re.fullmatch(re.escape(R) + r"/releases/tags/(\S+)", path)
        if m:
            return [r for r in self.releases if r["tag_name"] == m.group(1)][0]
        m = re.fullmatch(re.escape(R) + r"/git/ref/tags/(\S+)", path)
        if m:
            return {"object": {"sha": [r for r in self.releases if r["tag_name"] == m.group(1)][0]["target"]}}
        m = re.fullmatch(re.escape(R) + r"/git/blobs/([0-9a-f]{40})", path)
        if m:
            raw = subprocess.run(["git", "--git-dir", self.origin.path, "cat-file", "blob", m.group(1)], capture_output=True).stdout
            return {"encoding": "base64", "size": len(raw), "content": F.base64.b64encode(raw).decode()}
        m = re.fullmatch(re.escape(R) + r"/git/trees/([0-9a-f]{40})\?recursive=1", path)
        if m:
            entries = []
            for line in self.origin.git("ls-tree", "-r", "-l", m.group(1)).splitlines():
                meta, name = line.split("\t")
                mode, kind, oid, size = meta.split()
                entries.append({"path": name, "mode": mode, "type": kind, "sha": oid, "size": int(size)})
            return {"tree": entries, "truncated": False}
        m = re.fullmatch(re.escape(R) + r"/commits/([0-9a-f]{40})/statuses\?per_page=100", path)
        if m:
            return [dict(s, creator={"login": F.BOT_LOGIN}) for s in reversed(self.statuses.get(m.group(1), []))]
        if path == R + "/actions/workflows/record.yml/runs?per_page=100":
            return {"workflow_runs": self.runs[::-1]}
        m = re.fullmatch(re.escape(R) + r"/actions/runs/(\d+)/jobs\?per_page=100", path)
        if m:
            return {"jobs": [{"name": n, "status": s, "conclusion": c} for n, (s, c) in self.jobs[int(m.group(1))].items()]}
        return super().answer(method, path, body)


class Actions:
    """The record workflow as GitHub runs it: runs, their jobs, and the queues of the leaderboards."""

    def __init__(self, r):
        self.r, self.queues, self.count = r, {b: [] for b in F.BOARDS}, 0
        self.exports = 0

    # --- record.yml
    def begin(self, sha, event="push", **inputs):
        """A run starts: the plan, and then the page.  Returns the run; its boards are in the queues."""
        self.count += 1
        rid = 9000 + self.count
        title = "" if event == "push" else "Record run by hand: board %s, commit %s, publish %s" % (
            inputs.get("board", "all"), inputs.get("ref") or "head", inputs.get("publish", "true"))
        run = {"id": rid, "event": event, "head_sha": sha, "status": "in_progress", "display_title": title}
        self.r.gh.runs.append(run)
        self.r.gh.jobs[rid] = {}
        self.env = dict(GITHUB_SHA=sha, GITHUB_EVENT_NAME=event, BEFORE="", INPUT_REF=inputs.get("ref", ""),
                        INPUT_BOARD=inputs.get("board", ""), INPUT_PUBLISH=inputs.get("publish", "true"), INPUT_EXPECT="", INPUT_DATE="")
        code, text, out = self.r.run(["plan-record"], RUNNER_TEMP=self.r.temp("plan"), **self.env)
        self.r.gh.jobs[rid]["Plan"] = ("completed", "success" if code == 0 else "failure")
        state = {"run": run, "env": self.env, "boards": {b["board"]: b["commit"] for b in json.loads(out.get("boards") or "[]")},
                 "open": set(), "text": text, "code": code, "plans": {}}
        for b in state["boards"]:
            self.queues[b].append(state)
            state["open"].add(b)
        if not state["boards"]:
            run["status"] = "completed"
        return state

    # --- record-board.yml: first the plan, then, some time later, the rest
    def start(self, state, board, ahead_of_turn=False):
        """The run gets the leaderboard, if it is its turn, and plans.  None if it has to wait."""
        if self.queues[board][0] is not state:
            if not ahead_of_turn:
                return None
            self.queues[board].remove(state)
            self.queues[board].insert(0, state)
        code, text, out = self.r.run(["plan-board"], BOARD=board, COMMIT=state["boards"][board], RUNNER_TEMP=self.r.temp("board"),
                                     **dict(state["env"], INPUT_BOARD=board))
        self.r.gh.jobs[state["run"]["id"]]["Record (%s) / Plan" % board] = ("completed", "success" if code == 0 else "failure")
        state["plans"][board] = dict(out, code=code, text=text)
        if code != 0:
            self.leave(state, board, "skipped")
        elif out["mode"] == "none":
            self.leave(state, board, "skipped")
        return state["plans"][board]

    def leave(self, state, board, conclusion):
        self.r.gh.jobs[state["run"]["id"]]["Record (%s) / Verify and publish" % board] = ("completed", conclusion)
        self.queues[board].remove(state)
        state["open"].discard(board)
        if not state["open"]:
            state["run"]["status"] = "completed"

    def finish(self, state, board, ok=True):
        """The publish job, after a build: the real steps, with a verdict made up here.  With
        ok=False the kernels do not accept the proof.  Returns the record, or None."""
        plan, commit, r = state["plans"][board], state["boards"][board], self.r
        work = r.temp("publish")
        directory = plan["dir"]
        src = os.path.join(work, "src.git")
        F.fetch_commit_objects(REPO, commit, src, plan["metadata"])
        sub = os.path.join(work, "submission")
        source = os.path.join(work, "source.json")
        for argv in (["--repo", src, "--proof-dir", directory, "--extract", commit, sub, "--metadata", plan["metadata"]],
                     ["--repo", sub, "--proof-dir", directory, "--json", source]):
            p = subprocess.run([sys.executable, "-I", C.CHECK_SOURCE] + argv, capture_output=True, text=True)
            assert p.returncode == 0, p.stdout + p.stderr
        self.exports += 1
        sha = hashlib.sha256(b"export %d" % self.exports).hexdigest()
        F.write_json(os.path.join(work, "artifact", "artifact.json"), {"export_sha256": sha, "export_bytes": 5000})
        cur = r.score[board]
        ranked = int(plan["tokens"]) if board == "tokens" else cur - (10 ** 10 if board == "cost" else 1000)
        main = ranked if board == "main" else 400000
        total = ranked if board == "axioms" else main + 90000000
        F.write_json(os.path.join(work, "verdict", "verdict.json"), {
            "schema": 2, "board": board, "verdict": "record" if ok else "invalid", "valid": ok, "record": ok,
            "score": ranked, "instructions": ranked if board == "cost" else None, "main": measured(main), "total": measured(total), "base_table": {"pinned": True},
            "export": {"sha256": sha, "bytes": 5000}, "build": {"seconds": 60},
            "kernels": [{"name": "Lean kernel", "result": "pass", "seconds": 1.0}] if ok else []})
        with open(os.path.join(work, "export.ndjson.zst"), "wb") as f:
            f.write(b"export %d" % self.exports)
        env = dict(state["env"], BOARD=board, MODE=plan["mode"], PUBLISH=plan["publish"], NEXT=plan["next"], ENTRY=plan["entry"],
                   PROOF_SHA=commit, RUNNER_TEMP=work)
        code, text, out = r.run(["decide", "--work", work], **env)
        if code == 0 and out["action"] == "publish":
            argv = ["--board", board, "--verdict", os.path.join(work, "verdict", "verdict.json"), "--source-stats", source,
                    "--submission", os.path.join(sub, "submission.json"), "--record", plan["next"], "--entry", plan["entry"],
                    "--date", plan["date"], "--commit", commit, "--export-zst", os.path.join(work, "export.ndjson.zst"),
                    "--export-url", "https://github.com/AndrewVSutherland2/FLTspeedrun/releases/download/%s/export.ndjson.zst" % out["tag"],
                    "--out", os.path.join(work, "record.json")] + (["--pr", plan["pull_request"]] if plan["pull_request"] else [])
            p = subprocess.run([sys.executable, "-I", os.path.join(TOP, "judge", "make_record.py")] + argv, capture_output=True, text=True)
            assert p.returncode == 0, p.stdout + p.stderr
            code, text, _ = r.run(["stage-record", "--work", work], **env)
            assert code == 0, text
            p = subprocess.run([sys.executable, "-I", os.path.join(TOP, "site", "build.py"), "--records",
                                os.path.join(work, "records"), "--check", "--strict"], capture_output=True, text=True)
            assert p.returncode == 0, p.stdout + p.stderr
            code, text, _ = r.run(["publish", "--work", work], **env)
        state["last"] = text
        self.leave(state, board, "success" if code == 0 else "failure")
        shutil.rmtree(work)
        if code != 0:
            return None
        rec = [a for a in r.gh.assets.values() if a["board"] == board][-1]
        r.score[board] = F.ranked_score(rec, board)
        return rec


class Parallel(C.Rehearsal):
    def __init__(self, tmp):
        super().__init__(tmp)
        # The counts are real, but each tree of proof-tokens/ is counted once: the page is built often.
        counted, count = {}, F.token_report

        def once(git_dir, sha, board, work):
            tree = self.origin.tree(sha, F.BOARDS[board])
            if tree not in counted:
                counted[tree] = count(git_dir, sha, board, work)
            return dict(counted[tree])

        F.token_report = once
        # the store again, with records that the page accepts.  (The board lines has none here: the page
        # does not know its number yet.  Add it when site/ has it.)
        self.gh = F.gh = GitHub(self.origin)
        self.score = {"main": 50000000, "axioms": 100000000, "tokens": self.tokens(self.m0), "cost": 1602451006588}
        for board, score in self.score.items():
            rec = T.sample_record(board, 0, score if board == "main" else 400000, score if board == "axioms" else 90400000,
                                  "2026-12-14", tokens=score if board == "tokens" else 9000000, entry=0, commit=self.m0,
                                  instructions=score if board == "cost" else None)
            self.gh.next_id += 1
            self.gh.assets[self.gh.next_id] = rec
            self.gh.releases.append({"id": 100 + self.gh.next_id, "tag_name": F.record_tag(board, 0), "draft": False, "prerelease": False,
                                     "target": self.m0, "created_at": "2026-12-21T12:00:00Z",
                                     "assets": [{"id": self.gh.next_id, "name": "record.json", "size": len(json.dumps(rec))}]})
        self.actions = Actions(self)
        self.expect = {}                # commit -> (login, entry, {board: the score that the judge reported})
        self.used_tokens = set()
        self.submissions = 0

    def tokens(self, commit):
        """The source tokens of proof-tokens/ at a commit, counted by the real counter."""
        git_dir = os.path.join(self.tmp, "count-%s.git" % commit[:12])
        F.fetch_commit_objects(REPO, commit, git_dir, "none")
        n = F.token_report(git_dir, commit, "tokens", os.path.join(self.tmp, "count-%s" % commit[:12]))["tokens"]
        shutil.rmtree(git_dir)
        return n

    def merge(self, case, number, login, boards, bypass=False):
        """A pull request to these boards that the judge reports as a record, and its merge.  With bypass,
        one that the gate sets aside because a board is ahead of its record, merged all the same."""
        base = self.origin.rev("refs/heads/main")
        changes = {}
        if "tokens" in boards:                          # its count is real, so the change must be too
            path, text = self.shorter(base)
            changes[path] = text
        head = self.open(number, login, [b for b in boards if b != "tokens"], extra=changes)
        gate, _ = self.judge(number)
        state = self.gh.status(head)
        what = "#%d by %s to %s: " % (number, login, " and ".join(boards))
        if bypass:
            check(case, what + "set aside by the gate, and merged with the owner's bypass",
                  gate["kind"] == "not-current" and state[0] == "error", (gate["kind"], gate.get("details"), state))
        else:
            check(case, what + "judged, success", gate["kind"] == "go" and state[0] == "success",
                  (gate["kind"], gate.get("details"), state))
        merged = self.squash(number)
        self.submissions += 1
        # what the page can know: the count, or what the judge reported; nothing if it did not judge
        scores = {b: self.tokens(merged) if b == "tokens" else None if bypass else self.score[b] - 1 for b in boards}
        self.expect[merged] = (login, self.submissions, scores)
        return merged

    def shorter(self, base):
        """(path, text) of a file of proof-tokens/ with one token less: "rfl" for one "by simp" (nothing
        is compiled here).  Each file is taken once, so that no two pull requests are in conflict."""
        for path in self.lean["proof-tokens"]:
            if path not in self.used_tokens:
                text = self.origin.git("cat-file", "blob", "%s:%s" % (base, path)) + "\n"
                text, found = re.subn(r"\bby simp\b", "rfl", text, count=1)
                if found:
                    self.used_tokens.add(path)
                    return path, text
        raise SystemExit("no file of proof-tokens/ that can be made shorter is left")

    def page(self, case, when, **want):
        """Builds the page as page.yml does and compares what it says with 'want':
        {board: [(commit, mark), ...], newest first}; the other boards must list nothing."""
        out = self.temp("records")
        code, text, got = self.run(["records", "--pending", "--out", out], RUNNER_TEMP=self.temp("page"))
        assert code == 0, text
        site = os.path.join(out, "_site")
        p = subprocess.run([sys.executable, "-I", os.path.join(TOP, "site", "build.py"), "--records", out, "--out", site],
                           capture_output=True, text=True)
        assert p.returncode == 0, p.stdout + p.stderr
        with open(os.path.join(site, "index.html"), encoding="utf-8") as f:
            page = f.read()
        tiles = dict(zip(F.BOARDS, T.texts_in(page, "tile")))
        problems = []
        for board in self.score:
            records = [a for a in self.gh.assets.values() if a["board"] == board]
            now = F.ranked_score(records[-1], board)
            if not tiles[board].split(NAMES[board])[1].lstrip().split("  ")[0] or shown(board, now) not in tiles[board]:
                problems.append("%s: the tile does not show the record %d" % (board, now))
            section = page[page.index('<section class="panel slot-%d" id="%s"' % (list(F.BOARDS).index(board) + 1, board)):]
            section = section[:section.index("</section>")]
            rows = re.findall(r'<tbody class="(rec(?: pending)?)" id="([a-z]+-[0-9a-z]+)"', section)
            expected = [("rec pending", "%s-%d" % (board, self.expect[c][1])) for c, _ in want.get(board, [])]
            expected += [("rec", "%s-%d" % (board, r["entry"])) for r in reversed(records)]
            if rows != expected:
                problems.append("%s: the rows are %s, not %s" % (board, rows[:4], expected[:4]))
            for c, mark in want.get(board, []):
                login, entry, scores = self.expect[c]
                score = "could not be read" if scores[board] is None else shown(board, scores[board])
                words = (mark, "Entry %d" % entry, login.title()) + (() if scores[board] is None else (score,))
                if any(w not in tiles[board] for w in words):
                    problems.append("%s: the tile lacks one of %s" % (board, words))
                i = section.index('id="%s-%d"' % (board, entry))
                row = section[i:section.index("</tbody>", i)]
                if "releases/" in row or mark not in row or "Rehearsal" not in row or score not in row:
                    problems.append("%s: the row of entry %d is not as it should be" % (board, entry))
            if not want.get(board) and any(m in tiles[board] for m in ("being verified", "verification failed", "merged,")):
                problems.append("%s: the tile shows a submission" % board)
        what = "; ".join("%s: %s" % (b, ", ".join("entry %d %s" % (self.expect[c][1], m) for c, m in w)) for b, w in want.items())
        check(case, "page %s: %s" % (when, what or "records only"), not problems, problems)

    def published(self, case, state, board, n):
        """The run publishes the board: check the record against the submission."""
        rec = self.actions.finish(state, board)
        commit = state["boards"][board]
        login, entry, scores = self.expect[commit]
        got = rec and (rec["record"], rec["entry"], rec["source"]["commit"], rec["submitter"], rec["pr"])
        number = [n_ for n_, p in self.gh.pulls.items() if p.get("merge_commit_sha") == commit][0]
        check(case, "%s-%04d is published: entry %d, by %s, from the commit of #%d" % (board, n, entry, login, number),
              got == (n, entry, commit, login.title(), number), got or state["last"][-300:])


VERIFYING, FAILED_MARK = "being verified", "verification failed"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--keep", help="keep the repositories in this directory")
    a = ap.parse_args()
    tmp = a.keep or tempfile.mkdtemp(prefix="rehearsal-parallel-")
    t0 = time.time()
    r = Parallel(tmp)
    go = r.actions
    r.page("0", "before anything is merged")

    print("\n=== (1) main and tokens overlap; the later merge is published first")
    a1 = r.merge("1", 1, "alice", ["main"])
    run_a = go.begin(a1)
    check("1", "the run of #1 is responsible for main only", run_a["boards"] == {"main": a1})
    go.start(run_a, "main")
    r.page("1", "after the merge of #1", main=[(a1, VERIFYING)])
    b1 = r.merge("1", 2, "bob", ["tokens"])
    run_b = go.begin(b1)
    check("1", "the run of #2 is responsible for tokens only, although proof/ is ahead of its record too",
          run_b["boards"] == {"tokens": b1}, run_b["boards"])
    check("1", "it does not wait for the run of #1", go.start(run_b, "tokens")["mode"] == "candidate")
    r.page("1", "while both are at work", main=[(a1, VERIFYING)], tokens=[(b1, VERIFYING)])
    r.published("1", run_b, "tokens", 1)
    r.page("1", "after tokens, before main", main=[(a1, VERIFYING)])
    r.published("1", run_a, "main", 1)
    r.page("1", "at the end")

    print("\n=== (2) axioms and tokens overlap; the earlier merge is published first")
    a2 = r.merge("2", 3, "carol", ["axioms"])
    run_a = go.begin(a2)
    go.start(run_a, "axioms")
    b2 = r.merge("2", 4, "dave", ["tokens"])
    run_b = go.begin(b2)
    go.start(run_b, "tokens")
    r.page("2", "while both are at work", axioms=[(a2, VERIFYING)], tokens=[(b2, VERIFYING)])
    r.published("2", run_a, "axioms", 1)
    r.page("2", "after axioms", tokens=[(b2, VERIFYING)])
    r.published("2", run_b, "tokens", 2)
    r.page("2", "at the end")

    print("\n=== (3) a submission to main and axioms overlaps one to tokens and the next one to axioms")
    two = r.merge("3", 5, "erin", ["main", "axioms"])
    run_2 = go.begin(two)
    check("3", "the run of #5 is responsible for main and axioms", run_2["boards"] == {"main": two, "axioms": two})
    check("3", "both start at once", go.start(run_2, "main")["mode"] == go.start(run_2, "axioms")["mode"] == "candidate")
    three = r.merge("3", 6, "frank", ["tokens"])
    run_3 = go.begin(three)
    check("3", "tokens does not wait for them", go.start(run_3, "tokens")["mode"] == "candidate")
    r.page("3", "while three boards are at work", main=[(two, VERIFYING)], axioms=[(two, VERIFYING)], tokens=[(three, VERIFYING)])
    r.published("3", run_2, "axioms", 2)
    r.page("3", "after axioms", main=[(two, VERIFYING)], tokens=[(three, VERIFYING)])
    four = r.merge("3", 7, "grace", ["axioms"])
    run_4 = go.begin(four)
    check("3", "the next one to axioms does not wait for main of #5", run_4["boards"] == {"axioms": four}
          and go.start(run_4, "axioms")["mode"] == "candidate")
    r.published("3", run_4, "axioms", 3)
    r.published("3", run_3, "tokens", 3)
    r.page("3", "after everything but main of #5", main=[(two, VERIFYING)])
    r.published("3", run_2, "main", 2)
    r.page("3", "at the end")

    print("\n=== (4) boards that are ahead of their record, with the owner's bypass")
    one = r.merge("4", 21, "olga", ["main"])
    run_1 = go.begin(one)
    go.start(run_1, "main")
    two = r.merge("4", 22, "pat", ["main", "axioms"], bypass=True)
    run_2 = go.begin(two)
    check("4", "main of #22 waits for the run of #21", run_2["boards"] == {"main": two, "axioms": two} and go.start(run_2, "main") is None)
    check("4", "axioms of #22 does not", go.start(run_2, "axioms")["mode"] == "candidate")
    r.page("4", "while both are at work", main=[(two, VERIFYING), (one, VERIFYING)], axioms=[(two, VERIFYING)])
    r.published("4", run_2, "axioms", 4)
    r.published("4", run_1, "main", 3)
    go.start(run_2, "main")
    r.published("4", run_2, "main", 4)
    r.page("4", "after all three")
    first = r.merge("4", 8, "heidi", ["tokens"])
    run_1 = go.begin(first)
    second = r.merge("4", 9, "ivan", ["tokens"], bypass=True)
    run_2 = go.begin(second)
    check("4", "in the queue of tokens #9 waits for #8", go.start(run_2, "tokens") is None)
    plan = go.start(run_2, "tokens", ahead_of_turn=True)
    check("4", "let in first, #9 is refused: #8 has no record yet",
          plan["code"] == 1 and "NOT PUBLISHED: tokens: an earlier submission to this leaderboard, commit %s" % first[:12] in plan["text"],
          plan["text"][-300:])
    r.page("4", "after that", tokens=[(second, FAILED_MARK), (first, VERIFYING)])
    go.start(run_1, "tokens")
    r.published("4", run_1, "tokens", 4)
    run_2 = go.begin(second)                                   # "Re-run all jobs" of the run of #9
    go.start(run_2, "tokens")
    r.published("4", run_2, "tokens", 5)
    r.page("4", "at the end")

    print("\n=== (5) the run of main fails, and later submissions to other boards are published")
    lost = r.merge("5", 10, "judy", ["main"])
    run_1 = go.begin(lost)
    go.start(run_1, "main")
    check("5", "nothing is published for it", go.finish(run_1, "main", ok=False) is None and "NOT PUBLISHED" in run_1["last"], run_1["last"])
    r.page("5", "after the failure", main=[(lost, FAILED_MARK)])
    later = [r.merge("5", 11, "kim", ["tokens"]), r.merge("5", 12, "leo", ["axioms"])]
    for commit, board, n in zip(later, ("tokens", "axioms"), (6, 5)):
        run = go.begin(commit)
        check("5", "the run of a later commit leaves main alone", run["boards"] == {board: commit})
        go.start(run, board)
        r.published("5", run, board, n)
    r.page("5", "after two more records", main=[(lost, FAILED_MARK)])
    head = r.origin.rev("refs/heads/main")
    again = go.begin(head, "workflow_dispatch", board="main")
    check("5", "a run by hand for main, without a commit, finds the commit of #10", again["boards"] == {"main": lost}, again["boards"])
    r.page("5", "while it is at work", main=[(lost, VERIFYING)])
    go.start(again, "main")
    r.published("5", again, "main", 5)
    r.page("5", "at the end")

    print("\n=== (6) a run fails for good, and the directory is restored")
    bad = r.merge("6", 13, "mallory", ["axioms"])
    before = r.origin.rev(bad + "^")
    run = go.begin(bad)
    go.start(run, "axioms")
    go.finish(run, "axioms", ok=False)
    path = [p for p in r.origin.git("diff-tree", "--name-only", "-r", before, bad).splitlines() if p.startswith("proof-axioms/")][0]
    restore = r.origin.commit(bad, {path: r.origin.git("cat-file", "blob", "%s:%s" % (before, path)) + "\n"}, "Restore proof-axioms/")
    r.origin.git("update-ref", "refs/heads/main", restore)
    check("6", "proof-axioms/ is that of the record again", r.origin.tree(restore, "proof-axioms") == r.origin.tree(before, "proof-axioms"))
    run = go.begin(restore)
    check("6", "the run of the restoring commit finds nothing to do", go.start(run, "axioms")["mode"] == "none")
    r.page("6", "after it was restored")
    good = r.merge("6", 14, "nina", ["axioms"])
    run = go.begin(good)
    go.start(run, "axioms")
    r.published("6", run, "axioms", 6)
    r.page("6", "at the end")

    print("\n=== (7) one board of a submission is published, the other fails and is run again")
    both = r.merge("7", 15, "oscar", ["main", "tokens"])
    run = go.begin(both)
    go.start(run, "main")
    go.start(run, "tokens")
    go.finish(run, "main", ok=False)
    r.page("7", "after main failed", main=[(both, FAILED_MARK)], tokens=[(both, VERIFYING)])
    r.published("7", run, "tokens", 7)
    r.page("7", "after tokens is published", main=[(both, FAILED_MARK)])
    again = go.begin(r.origin.rev("refs/heads/main"), "workflow_dispatch", ref=both)
    check("7", "a run by hand for the commit stands for its two boards", again["boards"] == {"main": both, "tokens": both})
    check("7", "tokens has its record: it is only verified again", go.start(again, "tokens")["mode"] == "verify")
    go.leave(again, "tokens", "success")
    go.start(again, "main")
    r.published("7", again, "main", 6)
    r.page("7", "at the end")

    print("\n=== (8) a submission to axioms and cost, and one to cost while the first is at work")
    both = r.merge("8", 16, "peggy", ["axioms", "cost"])
    run_1 = go.begin(both)
    check("8", "only the board ranked by the checking cost gets the counter",
          [go.start(run_1, b)["counter"] for b in ("axioms", "cost")] == ["false", "true"])
    r.page("8", "while both boards are at work", axioms=[(both, VERIFYING)], cost=[(both, VERIFYING)])
    r.published("8", run_1, "cost", 1)
    r.page("8", "after cost", axioms=[(both, VERIFYING)])
    one = r.merge("8", 17, "quentin", ["cost"])
    run_2 = go.begin(one)
    check("8", "the next one to cost does not wait for axioms", go.start(run_2, "cost")["mode"] == "candidate")
    r.published("8", run_2, "cost", 2)
    r.published("8", run_1, "axioms", 7)
    r.page("8", "at the end")

    print("\n=== The whole store")
    entries = {}
    for board in r.score:
        records = [x for x in r.gh.assets.values() if x["board"] == board]
        scores = [F.ranked_score(x, board) for x in records]
        check("store", "%s: records 0 to %d without gaps, each score below the one before, entries in order"
              % (board, len(records) - 1), [x["record"] for x in records] == list(range(len(records)))
              and all(x > y for x, y in zip(scores, scores[1:])) and [x["entry"] for x in records] == sorted({x["entry"] for x in records}),
              (scores, [x["entry"] for x in records]))
        for x in records:
            entries.setdefault(x["entry"], set()).add(x["source"]["commit"])
    check("store", "no entry number stands for two commits", all(len(c) == 1 for c in entries.values()))
    order = [r.origin.git("rev-list", "--count", min(entries[e])) for e in sorted(entries)]
    check("store", "the entries follow the order of the merges", order == sorted(order, key=int))
    check("store", "the entry of the submission that failed for good is not used: %d" % r.expect[bad][1],
          sorted(set(range(r.submissions + 1)) - set(entries)) == [r.expect[bad][1]], sorted(entries))

    if not a.keep:
        shutil.rmtree(tmp, ignore_errors=True)
    print("\n%s (%.0f s)" % ("all cases behave as expected" if not C.FAILED else "NOT AS EXPECTED: " + "; ".join(C.FAILED),
                             time.time() - t0))
    return 1 if C.FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
