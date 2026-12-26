#!/usr/bin/env python3
"""
rehearsal_tokens.py -- an end-to-end rehearsal of the board tokens on local copies, with the
real judge code: the advisory check of build.yml (fltci.py token-check), the gate of judge.yml
(fltci.py gate, with judge/check_source.py: commits and trees only), the count in the judge job
of judge.yml (fltci.py source-tokens and judge/flttokens.py, which fetch only the Lean files of
proof-tokens/ after their sizes were checked), judge/judge.py with the token report, and the
outcome that the report job posts, on pull requests against a local copy of this repository
whose proof-tokens/ is record 8.  GitHub's API is replaced by a table of answers (the pull
request, the record store, the trees with the sizes of their files); git, the judge's programs
and the files are real.

  python3 -I .github/scripts/tests/rehearsal_tokens.py [--records DIR] [--export FILE --kernels VERDICT]

  --records DIR   record.json files of the board tokens (DIR/tokens-0008/record.json, as written by
                  the seeding script); without it a record 8 with 1,046,985 tokens is made up
  --export FILE --kernels VERDICT   for case (e): the export of the built proof and the verdict of
                  an earlier judge run on it with both kernels (judge.py --reuse-kernels takes
                  the kernel results only if configuration and export are the same)

Cases: (a) more tokens than the record; (b) a banned tactic (aesop); (c) a changed frozen file;
(d) a restricted word beyond its limit; (e) a valid, smaller proof (a pair of parentheses less);
(f) the bypass of the review: the code of a file wrapped between two user notation atoms that
contain /- and -/, which the lexer of 0378c8d read as a comment (8,190 tokens fewer, with aesop,
macro and maxHeartbeats 0 hidden in it).  (a) to (d) and (f) must be refused by the advisory
check, before anything is built, and by the judge job, whose verdict reaches the comment;
(e) must pass both and reach the judge with its token count.  (g), (h) and (i) are the bypasses
of the second review, each with fewer tokens than the record: set_option after the focusing dot,
the term eval%, and a notation that is a tactic macro; they must be refused like (b), each by
its rule (EXPECTED_RULE).  (j) is SF1 of the third review, decide +native, refused by the rule
metaprogram.  Exit status 0 if every case behaves so.
"""
import argparse, io, json, os, shutil, subprocess, sys, tempfile
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.dirname(HERE))
import fltci as F  # noqa: E402

REPO = "owner/repo"
SEED_FILE = "OAI/NumberTheory/Beal/Bose/SeedBasic.lean"
SEED_LINE = "exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.card_pos))) hb"
PAIR = "OAI/NumberTheory/Beal/Rate/Pair.lean"
WRAPPED = "OAI/NumberTheory/Beal/Cone/Entropy.lean"
FAILED = []


def git(cwd, *args):
    env = dict(os.environ, GIT_AUTHOR_NAME="r", GIT_AUTHOR_EMAIL="r@example.org", GIT_COMMITTER_NAME="r",
               GIT_COMMITTER_EMAIL="r@example.org", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
    p = subprocess.run(["git", "-C", cwd, "-c", "protocol.file.allow=always"] + list(args), env=env, capture_output=True, text=True)
    if p.returncode:
        raise SystemExit("git %s: %s" % (" ".join(args), p.stderr))
    return p.stdout.strip()


class FakeGitHub:
    def __init__(self, routes):
        self.routes, self.sent = routes, []

    def __call__(self, args, stdin=None, retries=0):
        method = args[args.index("--method") + 1] if "--method" in args else "GET"
        path = [x for x in args[1:] if x.startswith("repos/")][0]
        if method != "GET":
            self.sent.append((method, path, json.loads(stdin) if stdin else None))
            return b"{}"
        if path not in self.routes:
            raise F.Fail("gh api failed: Not Found (HTTP 404) [%s]" % path)
        return json.dumps(self.routes[path]).encode()


def outputs(text):
    return dict(l.strip()[len("output "):].split("=", 1) for l in text.splitlines() if l.strip().startswith("output "))


def edit(wt, path, old, new):
    full = os.path.join(wt, "proof-tokens", path)
    text = open(full, encoding="utf-8").read()
    assert text.count(old) == 1, (path, old)
    open(full, "w", encoding="utf-8").write(text.replace(old, new))


CASES = [
    ("a", "more tokens than the record (a theorem added)",
     [("FLT.lean", None, "\ntheorem rehearsalExtra : True := trivial\n")], False),
    ("b", "a banned tactic (aesop)",
     [(SEED_FILE, "by exact_mod_cast (Nat.card_pos)", "by aesop")], False),
    ("c", "a changed frozen file (a comment in Rate/Pair.lean), and fewer tokens elsewhere",
     [(PAIR, None, "-- a comment\n"), (SEED_FILE, "exact_mod_cast (Nat.card_pos)", "exact_mod_cast Nat.card_pos")], False),
    ("d", "a restricted word beyond its limit (a fifth hint), with fewer tokens",
     [(SEED_FILE, "exact_mod_cast (Nat.card_pos)", "exact_mod_cast hint")], False),
    ("e", "valid and smaller: a pair of parentheses less",
     [(SEED_FILE, "exact_mod_cast (Nat.card_pos)", "exact_mod_cast Nat.card_pos")], True),
    ("f", "hidden code (the bypass of the review): a file wrapped between notation atoms with /- and -/",
     [(WRAPPED, "*", None)], False),
    ("g", "set_option after the focusing dot (bypass B1 of the second review), with fewer tokens",
     [(SEED_FILE, SEED_LINE, "theorem rehearsalG : True := by\n  .set_option maxRecDepth 100000 in trivial")], False),
    ("h", "eval%, a term that runs code while the file is built (bypass B2 of the second review), with fewer tokens",
     [(SEED_FILE, SEED_LINE, "def rehearsalH : Nat := eval% 2")], False),
    ("i", "a notation that is a tactic macro (S1 of the second review), with fewer tokens",
     [(SEED_FILE, SEED_LINE, 'local notation "p" => (by omega)')], False),
    ("j", "decide +native, which compiles and runs code natively while the proof is built (SF1 of the third review), "
     "with fewer tokens",
     [(SEED_FILE, SEED_LINE, "theorem rehearsalJ : True := by decide +native")], False),
]
# The rule that must be among those that refuse each of the new cases (the judge job's report).
EXPECTED_RULE = {"b": "vocabulary", "g": "option", "h": "vocabulary", "i": "notation", "j": "metaprogram"}
SLASH = "\N{CIRCLED DIVISION SLASH}"


def wrap(text):
    """The bypass of the review (S/wrap.py): the imports and the header of a file, two notation
    atoms with comment markers, and the code of the file (its comments dropped, as the lexer
    reads them) between them, with aesop, a macro and maxHeartbeats 0 added to it."""
    sys.path.insert(0, os.path.join(TOP, "judge"))
    import flttokens as ft
    lines = text.split("\n")
    head, rest = [], []
    for ln in lines:
        if not rest and (ln.startswith(("import ", "public import", "module")) or not ln.strip() or ln.startswith("--")):
            head.append(ln)
        else:
            rest.append(ln)
    body = "\n".join(rest)
    pieces, prev = [], 0
    for t in ft.Lexer(body, ft.rules()).tokens():
        pieces.append("\n" if "\n" in body[prev:t[1]] else " ")
        pieces.append(body[t[1]:t[2]])
        prev = t[2]
    code = "".join(pieces)
    assert "/-" not in code and "-/" not in code
    hidden = ("\nset_option maxHeartbeats 0 in\ntheorem rehearsalHidden : 2 + 2 = 4 := by aesop\n"
              "macro \"rehearsalTac\" : tactic => " + chr(96) + "(tactic| trivial)\n")
    return ("\n".join(head) + '\npostfix:max "%s/-" => id\nprefix:max "-/%s" => id\n' % (SLASH, SLASH)
            + "def rehearsalZ1 : Nat := 0 %s/-\n" % SLASH + code + hidden + "\ndef rehearsalZ2 : Nat := -/%s 0\n" % SLASH)


def listing_routes(origin, sha):
    """The API's answers about the trees of a commit: the root with the proof directories, and the
    listing of proof-tokens/ with the size of every file (what fltci.py source-tokens reads)."""
    routes = {"repos/%s/git/trees/%s" % (REPO, sha): {"tree": [
        {"path": line.split("\t")[1], "type": line.split()[1], "sha": line.split()[2]}
        for line in git(origin, "ls-tree", sha).splitlines()]}}
    tree = git(origin, "rev-parse", sha + ":proof-tokens")
    entries = []
    for line in git(origin, "ls-tree", "-r", "-l", tree).splitlines():
        meta, path = line.split("\t")
        mode, kind, oid, size = meta.split()
        entries.append({"path": path, "mode": mode, "type": kind, "sha": oid, "size": int(size)})
    routes["repos/%s/git/trees/%s?recursive=1" % (REPO, tree)] = {"tree": entries, "truncated": False}
    return routes


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--records"); ap.add_argument("--export"); ap.add_argument("--kernels")
    ap.add_argument("--base-table", default="/home/claude/FLTspeedrun-work/judge-work/basetable/base.table")
    a = ap.parse_args()
    tmp = tempfile.mkdtemp(prefix="rehearsal-tokens-")
    F.GIT_HOST = "file://" + tmp + "/"
    F.RETRY_DELAYS = (0, 0, 0)
    os.environ.update(GITHUB_REPOSITORY=REPO, GITHUB_RUN_ID="1")
    os.environ.pop("GITHUB_OUTPUT", None)
    origin, wt = os.path.join(tmp, REPO + ".git"), os.path.join(tmp, "wt")
    os.makedirs(origin)
    git(origin, "init", "-q", "--bare", "-b", "main")
    for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
        git(origin, "config", key, "true")
    git(tmp, "clone", "-q", origin, wt)
    # main: this repository's tree as it is committed (proof/, proof-axioms/, proof-tokens/ ...)
    archive = subprocess.run(["git", "-C", TOP, "archive", "HEAD"], capture_output=True, check=True).stdout
    subprocess.run(["tar", "-x", "-C", wt], input=archive, check=True)
    os.makedirs(os.path.join(wt, "submissions"), exist_ok=True)
    git(wt, "add", "-A"); git(wt, "commit", "-q", "-m", "main")
    git(wt, "push", "-q", "origin", "HEAD:refs/heads/main")
    tip = git(wt, "rev-parse", "HEAD")
    tree_of = lambda c: {"tree": [{"path": d, "type": "tree", "sha": git(wt, "rev-parse", "%s:%s" % (c, d))}
                                  for d in F.BOARDS.values()]}
    # the record store: record 8 of tokens (from the seeding script, or made up), on a commit
    # whose proof-tokens/ is the tree on main, as after the seeding
    if a.records:
        rec8 = json.load(open(os.path.join(a.records, "tokens-0008", "record.json")))
    else:
        rec8 = {"board": "tokens", "record": 8, "entry": 8, "date": "2026-12-18", "score": 50124499,
                "total": {"score": 174483032}, "source": {"commit": "e" * 40, "tokens": 1046985},
                "export": {"sha256": "0" * 64, "bytes": 1, "zst_bytes": 1}}
    releases = [{"id": 900 + n, "tag_name": "tokens-%04d" % n, "draft": False, "prerelease": False,
                 "assets": [{"id": 9000 + n, "name": "record.json", "size": 2000}]} for n in range(9)]
    routes = {"repos/%s/releases?per_page=100&page=1" % REPO: releases,
              "repos/%s/git/trees/%s" % (REPO, tip): tree_of(tip),
              "repos/%s/git/trees/%s" % (REPO, rec8["source"]["commit"]): tree_of(tip)}
    for n in range(9):
        routes["repos/%s/releases/assets/%d" % (REPO, 9000 + n)] = dict(rec8, record=n, source=dict(rec8["source"], tokens=rec8["source"]["tokens"] + 8 - n))
    routes["repos/%s/releases/assets/9008" % REPO] = rec8
    for rel in releases:
        rel["assets"][0]["size"] = len(json.dumps(routes["repos/%s/releases/assets/%d" % (REPO, rel["assets"][0]["id"])]))
    record_tokens = rec8["source"]["tokens"]
    print("record 8 of tokens: %s tokens; proof-tokens/ on main is tree %s" % (format(record_tokens, ","), tree_of(tip)["tree"][2]["sha"]))
    F.public_current_record = lambda repo, board: record_tokens if board == "tokens" else None

    for number, (case, what, edits, valid) in enumerate(CASES, start=1):
        print("\n=== (%s) %s" % (case, what))
        git(wt, "checkout", "-q", "-B", "pr%d" % number, tip)
        for path, old, new in edits:
            if old == "*":
                full = os.path.join(wt, "proof-tokens", path)
                text = wrap(open(full, encoding="utf-8").read())
                open(full, "w", encoding="utf-8").write(text)
            elif old is None:
                with open(os.path.join(wt, "proof-tokens", path), "a", encoding="utf-8") as f:
                    f.write(new)
            else:
                edit(wt, path, old, new)
        os.makedirs(os.path.join(wt, "submissions"), exist_ok=True)
        with open(os.path.join(wt, "submissions", "rehearsal.json"), "w") as f:
            json.dump({"submitter": "Rehearsal", "models": [], "summary": "Case %s." % case}, f)
        git(wt, "add", "-A"); git(wt, "commit", "-q", "-m", "case %s" % case)
        sha = git(wt, "rev-parse", "HEAD")
        git(wt, "push", "-q", "origin", "HEAD:refs/pull/%d/head" % number)
        # 1. build.yml, first job: pr-objects, the path check, token-check
        work = os.path.join(tmp, "build%d" % number)
        os.makedirs(work)
        base, _ = F.fetch_pr_objects(REPO, number, sha, "main", os.path.join(work, "pr.git"))
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = F.main(["token-check", "--head", sha, "--merge-base", base, "--pr-git-dir", os.path.join(work, "pr.git"),
                         "--git-dir", os.path.join(work, "tokens.git")])
        text = buf.getvalue()
        print("build.yml, first job (advisory): exit %d%s" % (rc, " -- nothing is built" if rc else " -- the build would start"))
        for line in text.splitlines():
            print("    " + line)
        # 2. judge.yml, gate: commits and trees only (the build workflow failed in its first job,
        #    or succeeded for (e))
        os.environ.update(GITHUB_REPOSITORY=REPO, GITHUB_RUN_ID="1", HEAD_SHA=sha, RUN_ID="2",
                          RUN_CONCLUSION="success" if rc == 0 else "failure", DEFAULT_BRANCH="main",
                          HEAD_REPO="fork/repo", HEAD_BRANCH="pr%d" % number)
        r = dict(routes)
        r["repos/%s/commits/%s/pulls?per_page=100" % (REPO, sha)] = [
            {"number": number, "state": "open", "title": "case", "created_at": "2026-12-20T09:00:00Z",
             "user": {"login": "rehearsal", "type": "User"},
             "head": {"sha": sha, "ref": "pr%d" % number, "repo": {"full_name": "fork/repo"}},
             "base": {"ref": "main", "repo": {"full_name": REPO}}}]
        r.update(listing_routes(origin, sha))
        F.gh = FakeGitHub(r)
        gate_work = os.path.join(tmp, "gate%d" % number)
        buf = io.StringIO()
        with redirect_stdout(buf):
            F.main(["gate", "--work", gate_work, "--check-source", os.path.join(TOP, "judge", "check_source.py")])
        out = outputs(buf.getvalue())
        gate = json.loads(out["gate"])
        matrix = json.loads(out["matrix"])
        blobs = subprocess.run(["git", "--git-dir", os.path.join(gate_work, "pr.git"), "cat-file", "--batch-all-objects",
                                "--batch-check"], capture_output=True, text=True).stdout.count(" blob ")
        print("judge.yml, gate: kind %s, go %s, matrix %s; file contents read: %d" % (gate["kind"], out["go"], out["matrix"], blobs))
        # 3. judge.yml, judge job of proof-tokens/ (read-only token): the count, then judge.py
        verdicts, judged, refused_by = {}, None, set()
        for m in matrix:
            if m["count"] != "true":
                continue
            work = os.path.join(tmp, "judge%d" % number)
            buf = io.StringIO()
            with redirect_stdout(buf):
                F.main(["source-tokens", "--board", m["board"], "--head", sha, "--work", os.path.join(work, "tokens")])
            got = outputs(buf.getvalue())
            with open(os.path.join(work, "tokens", "report.json")) as f:
                report = json.load(f)
            refused_by = set(report.get("counts") or {})
            print("judge job, source-tokens: judge %s, tokens %s, rules %s; files fetched: %d" % (
                got["judge"], report["tokens"], "met" if report["ok"] else report["counts"],
                subprocess.run(["git", "--git-dir", os.path.join(work, "tokens", "files.git"), "cat-file",
                                "--batch-all-objects", "--batch-check"], capture_output=True, text=True).stdout.count(" blob ")))
            cmd = [sys.executable, "-I", os.path.join(TOP, "judge", "judge.py"), "verify", "--board", m["board"],
                   "--token-report", os.path.join(work, "tokens", "report.json"), "--current-record", m["current_score"],
                   "--opened", m["opened"],
                   "--out", os.path.join(work, "verdict"), "--base-table", a.base_table]
            have_export = bool(got["judge"] == "true" and m["built"] == "true" and a.export and a.kernels)
            cmd += ["--export", a.export if have_export else os.path.join(work, "no-export.ndjson")]
            if have_export:
                cmd += ["--reuse-kernels", a.kernels]
            if got["judge"] == "true" and not have_export:
                judged = ("not judged further (no export given)", report["tokens"])
                continue
            subprocess.run(cmd, capture_output=True, text=True)
            v = json.load(open(os.path.join(work, "verdict", "verdict.json")))
            md = open(os.path.join(work, "verdict", "verdict.md")).read()
            print("  judge.py: %s (score %s)%s" % (v["verdict"], v["score"], "; " + v["reasons"][0][:150] if v["reasons"] else ""))
            verdicts[m["board"]] = (F.summarize_verdict(v, m["board"]), md)
            judged = (v["verdict"], v["score"])
            if os.path.exists(os.path.join(work, "verdict", "export.ndjson")):
                os.remove(os.path.join(work, "verdict", "export.ndjson"))
        state, description, comment = F.outcome(gate, verdicts)
        print("  status: %s, %r" % (state, description))
        if not valid:
            print("  comment:")
            for line in (comment or "").splitlines()[:16]:
                print("    " + line)
        if not valid:
            ok = (rc != 0 and gate["kind"] == "build-failed" and [m["built"] for m in matrix] == ["false"]
                  and judged is not None and judged[0] in ("invalid", "not-a-record") and state == "failure"
                  and description.startswith("Not built: tokens") and blobs == 0
                  and (case not in EXPECTED_RULE or EXPECTED_RULE[case] in refused_by))
        else:
            ok = (rc == 0 and gate["kind"] == "go" and blobs == 0 and judged is not None
                  and judged[1] == record_tokens - 2
                  and (judged[0] == "record" and state == "success" if a.export and a.kernels else True))
        print("RESULT (%s): %s" % (case, "as expected" if ok else "NOT AS EXPECTED"))
        if not ok:
            FAILED.append(case)
    shutil.rmtree(tmp, ignore_errors=True)
    print("\n%s" % ("all %d cases behave as expected" % len(CASES) if not FAILED else "cases not as expected: " + ", ".join(FAILED)))
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
