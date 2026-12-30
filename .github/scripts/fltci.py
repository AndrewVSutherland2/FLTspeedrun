#!/usr/bin/env python3
"""GitHub-side glue for the FLTspeedrun workflows.

The judge proper lives in judge/ and knows nothing about GitHub.  This file is the
other half: it finds the pull request behind a build, fetches build artifacts as data,
reads the record stores (the BOARD-NNNN releases), and reports results.  It runs only
from a trusted checkout (the default branch, or the pushed commit of main).

Whatever a pull request or a build job supplies is treated as data: titles, branch
names, file names, artifact contents and JSON fields never become part of a command
line that a shell parses, a path that is written to, or code.  Every subprocess is
started with an argument list.

  gate            judge.yml: which pull request is this, what does it change, which boards are judged
  pr-objects      fetch commits and trees (no file contents) of a pull request; say what to build
  token-check     build.yml, for a pull request (advisory): refuse a directory of a board ranked by
                  source tokens that breaks the rules of that board or does not have fewer tokens
                  than its record, before anything is built
  source-tokens   judge.yml, judge job of a board ranked by source tokens (read-only token): check
                  the sizes of its files from tree metadata, fetch only their blobs, count and
                  check them; the count and the result decide the verdict
  line-check      build.yml, for a pull request (advisory): the same for a directory of a board ranked by
                  lines, in the job that builds it, before the build
  fetch-lines     judge.yml, judge job of a board ranked by lines (read-only token): fetch the files in
                  the same way, and the numbers of the current record
  source-lines    the next step of that job, without any token: count the lines of those files with
                  judge/lines/measure.py; the report decides the verdict
  commit-objects  fetch one commit with its files (and the commit that its metadata is found
                  against), without checking anything out
  fetch-artifact  download and unpack a build artifact under hard size limits
  base-table      download and verify the base table pinned in judge/config.json for the base of a board
  records         read the record store; optionally write every record.json, the checking costs and
                  the formatted lines to a directory, and with --pending the merged submissions
                  that are not published yet (page.yml)
  plan-record     record.yml: which boards this run is responsible for, and for each the commit
                  that is its submission
  plan-board      record-board.yml: decide what the run has to do for one board, once no other
                  run of that board is at work
  decide          record-board.yml: turn a verdict into publish / nothing to do / failure
  stage-record    record-board.yml: lay out all records, with the new one, for the site's check
  publish         record-board.yml: create the release of a new record
  report          judge.yml: post the comment and the commit status, after checking again that the
                  pull request is current
  mark-stale      stale.yml: after a push to the default branch, mark the open pull requests that
                  are no longer current (commits and trees only)
  cost-plan       cost.yml: the exports of published records whose checking cost is not counted yet
  cost-export     cost.yml, a job that counts: download one export from its release, as data
  cost-store      cost.yml: check the counts and add them to the file on the branch checking-cost
  formatted-plan  formatted.yml: the published records whose formatted lines are not counted yet
  formatted-store formatted.yml: check the counts and add them to another file on the same branch

There are five leaderboards ("boards"), read from judge/config.json.  Each has its own
directory, its own record store and its own numbering:
                        main   proof/          releases main-0000, main-0001, ...
                        axioms proof-axioms/   releases axioms-0000, axioms-0001, ...
                        tokens proof-tokens/   releases tokens-0000, tokens-0001, ...
                        cost   proof-cost/     releases cost-0000, cost-0001, ...
                        lines  proof-lines/    releases lines-0000, lines-0001, ...
main and axioms rank numbers of the export (canonical bytes).  cost ranks the instructions that
Lean's kernel executes to check the export, counted by the judge under the counter of judge/cost/
(the workflows install it for that board only).  tokens ranks the source tokens of its directory,
counted by judge/flttokens.py from git objects by this file (never by the build), and has source
rules of its own.  For a pull request the judge job of that board makes
the count and the check, with a read-only token; the gate, which holds the token that writes
statuses, reads commits and trees only.  lines ranks the lines of its directory, counted from git
objects as well, by the counter that judge/lines/measure.py runs in the sandbox: also in the judge
job, before the export is there.  This board has a base of its own (judge/cfg.py): another version of Lean
and of Mathlib, and so another base table.

A pull request is current for a board if the board's directory on the default branch is the
tree it had at the merge base of the pull request (RULES.md, section 7).  It can be merged only if
it is current for every board whose directory it changes: changes to other directories, to
submissions/ and to the judge do not matter.  The gate refuses to judge a pull request that is not
current, the report refuses success to one that is no longer current when the judge has finished,
and mark-stale sets the status of every open pull request to failure as soon as a push makes it
stale.  Only the report writes success, and only after checking the tip of the default branch.

Record runs of different boards work at the same time, so nothing about a record may depend on
which run ends first.  What a run is responsible for, and the entry number of a submission, are
therefore read from the history of the default branch (class History), and not from the releases
that happen to exist: see responsible commits in cmd_plan_record, and entry_for.

Needs Python 3.10+, git, zstd and the gh command (token in GH_TOKEN).  Standard library only.
"""
import argparse
import base64
import contextlib
import datetime
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
import zipfile

STATUS_CONTEXT = "FLTspeedrun judge"
MAX_STATUS = 140                 # characters of a status description that GitHub allows
COMMENT_MARKER = "<!-- fltspeedrun-judge -->"
# The note on a pull request that is not current, at the top of the judge's comment.
STALE_START, STALE_END = "<!-- fltspeedrun-stale -->", "<!-- /fltspeedrun-stale -->"
BOT_LOGIN = "github-actions[bot]"
EXPORT_ASSET = "export.ndjson.zst"
RECORD_ASSETS = ("record.json", EXPORT_ASSET, "verdict.json")
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
JUDGE_DIR = os.path.join(ROOT, "judge")
SITE_DIR = os.path.join(ROOT, "site")
FLTTOKENS = os.path.join(JUDGE_DIR, "flttokens.py")
MEASURE_LINES = os.path.join(JUDGE_DIR, "lines", "measure.py")

sys.path.insert(0, JUDGE_DIR)
try:
    import improvement                 # judge/improvement.py: the minimum improvement of a record
    from cfg import for_board          # judge/cfg.py: the configuration with the base of a board
finally:
    sys.path.remove(JUDGE_DIR)


def _board_config():
    with open(os.path.join(JUDGE_DIR, "config.json"), encoding="utf-8") as f:
        return json.load(f)["boards"]


# The boards, from judge/config.json: board -> its configuration.  The order is that of the
# file, and it is only an order: no board comes first in any other sense.
BOARD_CONFIG = _board_config()
BOARDS = {b: c["proof_dir"] for b, c in BOARD_CONFIG.items()}        # board -> its directory
BOARD_NAMES = {b: c["name"] for b, c in BOARD_CONFIG.items()}        # board -> its display name
# The boards ranked by the source tokens of their directory, with the rules of flttokens.py check.
TOKEN_BOARDS = [b for b, c in BOARD_CONFIG.items() if c["ranked"] == "tokens"]
# The boards ranked by the lines of their directory, which the counter of judge/lines counts.
LINE_BOARDS = [b for b, c in BOARD_CONFIG.items() if c["ranked"] == "lines"]
# On these the source alone says whether a directory can be a record, before anything is built.
SOURCE_BOARDS = [b for b in BOARD_CONFIG if b in TOKEN_BOARDS + LINE_BOARDS]
# The boards ranked by the checking cost, which the judge counts.  Two counts of one export are not equal
# (RULES.md, section 5.5), so the current record is confirmed by one that differs by at most this:
COST_BOARDS = [b for b, c in BOARD_CONFIG.items() if c["ranked"] == "instructions"]
COUNT_TOLERANCE = 5                            # thousandths
SUBMISSION_ARTIFACT = "submission-export"      # submission.yml uploads NAME-BOARD

SHA_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
REPO_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9-]{0,38}/[A-Za-z0-9._-]{1,100}$")
BRANCH_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._/-]{0,99}$")
RECORD_TAG_RE = re.compile(r"^(%s)-(\d{4})$" % "|".join(re.escape(b) for b in BOARDS))
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
TIME_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")        # a time as GitHub gives it
# Commit-message instructions that make GitHub skip push and pull_request workflows.
SKIP_RE = re.compile(r"\[(skip ci|ci skip|no ci|skip actions|actions skip)\]|skip-checks:\s*true", re.I)

MIB = 1 << 20
GIB = 1 << 30
# Limits on what a build job may hand over.  The export limit comes from judge/config.json.
MAX_ARTIFACT_ZIP = 1 * GIB           # the whole artifact as downloaded
MAX_ZIP_DIRECTORY = 64 * 1024        # its central directory (a few entries need far less)
MAX_JSON_MEMBER = 1 * MIB            # build.json, source.json, meta.json
MAX_ZSTD_WINDOW_MB = 256             # refuse frames that need a larger window to decompress
MAX_RECORD_JSON = 64 * 1024          # same limit as site/build.py
MAX_VERDICT_ZIP = 256 * MIB          # the judge's output directory (verdict, score, kernel logs)
ARTIFACT_MEMBERS = {                 # name -> (required, limit or None for the zip limit)
    "export.ndjson.zst": (True, None),
    "build.json": (True, MAX_JSON_MEMBER),
    "source.json": (False, MAX_JSON_MEMBER),
    "meta.json": (False, MAX_JSON_MEMBER),
}


class Fail(Exception):
    """A condition that stops the step.  The message is shown in the log."""


class Missing(Fail):
    """There is no such file."""


class Superseded(Fail):
    """The pull request is no longer at the commit that was built."""


def log(msg):
    print(msg, flush=True)


def log_untrusted(text, limit=200):
    """Print text that may contain attacker-chosen strings: no line can start a workflow
    command (those begin with '::' at the start of a line), and the amount is bounded."""
    lines = text.splitlines()
    for line in lines[:limit]:
        print("  | " + "".join(ch if ch.isprintable() else "?" for ch in line)[:300])
    if len(lines) > limit:
        print("  | ...")
    sys.stdout.flush()


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def env(name, default=None):
    v = os.environ.get(name, default)
    need(v is not None, "environment variable %s is not set" % name)
    return v


def repo_name():
    r = env("GITHUB_REPOSITORY")
    need(REPO_RE.match(r), "unexpected repository name")
    return r


def set_outputs(**kv):
    """Step outputs.  Only single-line values that this script computed or validated."""
    lines = []
    for k, v in kv.items():
        v = "" if v is None else str(v).lower() if isinstance(v, bool) else str(v)
        need("\n" not in v and "\r" not in v, "refusing to write a multi-line output")
        lines.append("%s=%s" % (k, v))
    path = os.environ.get("GITHUB_OUTPUT")
    if path:
        with open(path, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
    for line in lines:
        log("  output " + line)


def write_json(path, obj):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")


def read_json(path, limit=16 * MIB):
    need(os.path.getsize(path) <= limit, "%s is too large" % os.path.basename(path))
    with open(path, "rb") as f:
        return json.loads(f.read().decode("utf-8"))


# ---------------------------------------------------------------------------------------
# GitHub API, through the gh command

GH = os.environ.get("FLTCI_GH", "gh")
GIT_HOST = "https://github.com/"        # the tests point this at local repositories
RETRY_DELAYS = (5, 20, 60)
_PERMANENT = re.compile(r"HTTP (400|401|404|405|409|410|415|422)\b")


def gh(args, stdin=None, retries=len(RETRY_DELAYS)):
    """Run gh with the given arguments and return its standard output (bytes).
    Transient failures (network, 5xx, rate limits) are retried."""
    for attempt in range(retries + 1):
        p = subprocess.run([GH] + list(args), input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode == 0:
            return p.stdout
        err = p.stderr.decode("utf-8", "replace").strip()
        if attempt == retries or _PERMANENT.search(err):
            raise Fail("gh %s failed: %s" % (" ".join(args[:3]), err[-400:]))
        time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])


def api(path, method="GET", body=None, retries=len(RETRY_DELAYS)):
    args = ["api", "--method", method, path]
    data = None
    if body is not None:
        args += ["--input", "-"]
        data = json.dumps(body).encode("utf-8")
    out = gh(args, stdin=data, retries=retries)
    return json.loads(out.decode("utf-8")) if out.strip() else None


def api_pages(path, key=None, max_pages=30):
    """Every item of a paginated list endpoint."""
    items = []
    sep = "&" if "?" in path else "?"
    for page in range(1, max_pages + 1):
        got = api("%s%sper_page=100&page=%d" % (path, sep, page))
        chunk = got[key] if key else got
        items.extend(chunk)
        if len(chunk) < 100:
            return items
    raise Fail("too many pages from %s" % path)


def download(path_args, dest, limit):
    """Stream the body of a gh api call into dest, stopping (and failing) above limit bytes.
    Returns (size, sha256)."""
    with subprocess.Popen([GH, "api"] + list(path_args), stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        try:
            size, digest = copy_limited(p.stdout, dest, limit, "download")
        except BaseException:
            p.kill()
            raise
        err = p.stderr.read().decode("utf-8", "replace").strip()
        rc = p.wait()
    need(rc == 0, "download failed: %s" % err[-300:])
    return size, digest


def download_retry(path_args, dest, limit, tries=4):
    for attempt in range(tries):
        try:
            return download(path_args, dest, limit)
        except Fail as e:
            if attempt == tries - 1 or "is larger than" in str(e):
                raise
            log("download failed (%s); retrying" % e)
            time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])


# ---------------------------------------------------------------------------------------
# Pull requests

def find_pull_request(repo, head_sha, default_branch, head_repo="", head_branch=""):
    """The open pull request into the default branch whose head is exactly head_sha.

    workflow_run.pull_requests is empty for pull requests from forks, so the pull request
    is found through the API from the head commit of the build run.  head_repo and
    head_branch (attacker-chosen strings) are used only to choose between candidates and
    to form one URL-encoded query; the head SHA decides."""
    need(SHA_RE.match(head_sha), "head SHA is not a full commit id")

    def ok(p):
        return (p.get("state") == "open" and p["head"]["sha"] == head_sha
                and p["base"]["ref"] == default_branch
                and p["base"]["repo"]["full_name"].lower() == repo.lower())

    try:
        listed = api("repos/%s/commits/%s/pulls?per_page=100" % (repo, head_sha))
    except Fail as e:                      # 422: GitHub does not know the commit (any more)
        if "HTTP 422" not in str(e) and "HTTP 404" not in str(e):
            raise
        listed = []
    cands = [p for p in listed if ok(p)]
    if not cands and head_repo and head_branch:
        owner = head_repo.split("/")[0]
        q = urllib.parse.urlencode({"state": "open", "base": default_branch, "per_page": "100",
                                    "head": "%s:%s" % (owner, head_branch)})
        cands = [p for p in api("repos/%s/pulls?%s" % (repo, q)) if ok(p)]
    if not cands:
        return None

    def rank(p):
        hr = (p["head"].get("repo") or {}).get("full_name", "")
        return (not (hr.lower() == head_repo.lower() and p["head"]["ref"] == head_branch), p["number"])

    return sorted(cands, key=rank)[0]


def _git_env():
    e = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
    e.pop("GIT_DIR", None)
    e.pop("GIT_WORK_TREE", None)
    return e


def git(git_dir, *args, tries=1, extra_env=None, stdin=None):
    """git on a repository this script created.  Global and system configuration are ignored."""
    e = _git_env()
    e.update(extra_env or {})
    for attempt in range(tries):
        p = subprocess.run(["git", "--git-dir", git_dir] + list(args), input=stdin, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, env=e)
        if p.returncode == 0 or attempt == tries - 1:
            return p.returncode, p.stdout.decode("utf-8", "replace").strip(), p.stderr.decode("utf-8", "replace").strip()
        time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])


def fetch_pr_objects(repo, pr, head_sha, default_branch, git_dir):
    """Fetch the commits and trees of the default branch and of the pull request head into a
    fresh bare repository.  No file contents are downloaded and nothing is checked out.
    Returns (merge base, tip of the default branch).  Fails if the head is not head_sha."""
    need(isinstance(pr, int) and pr > 0, "bad pull request number")
    need(SHA_RE.match(head_sha), "head SHA is not a full commit id")
    need(BRANCH_RE.match(default_branch), "unexpected default branch name")
    need(not os.path.exists(git_dir), "%s already exists" % git_dir)
    os.makedirs(os.path.dirname(os.path.abspath(git_dir)), exist_ok=True)
    rc, _, err = git(git_dir, "init", "--quiet", "--bare")
    need(rc == 0, "git init failed: " + err)
    git(git_dir, "remote", "add", "origin", GIT_HOST + repo + ".git")
    rc, _, err = git(git_dir, "-c", "fetch.fsckObjects=true", "fetch", "--quiet", "--no-tags",
                     "--filter=blob:none", "origin",
                     "+refs/heads/%s:refs/judge/base" % default_branch,
                     "+refs/pull/%d/head:refs/judge/head" % pr, tries=4)
    need(rc == 0, "cannot fetch the pull request: " + err[-300:])
    rc, head, _ = git(git_dir, "rev-parse", "--verify", "--quiet", "refs/judge/head^{commit}")
    if rc != 0 or head != head_sha:
        raise Superseded("the head of pull request #%d is no longer %s" % (pr, head_sha[:12]))
    rc, tip, _ = git(git_dir, "rev-parse", "--verify", "--quiet", "refs/judge/base^{commit}")
    need(rc == 0 and SHA_RE.match(tip), "cannot resolve the default branch")
    # With exactly one merge base, "the head differs from it only in permitted paths" implies
    # "merging changes only permitted paths".  With several (possible only if the default
    # branch has merge commits) it does not, so that case is refused.
    rc, bases, _ = git(git_dir, "merge-base", "--all", "refs/judge/base", "refs/judge/head")
    bases = bases.split()
    need(rc == 0 and bases, "the pull request has no common ancestor with %s" % default_branch)
    need(len(bases) == 1 and SHA_RE.match(bases[0]),
         "the pull request has several merge bases with %s; rebase it" % default_branch)
    return bases[0], tip


def fetch_commit_objects(repo, sha, git_dir, metadata="parent"):
    """Fetch one commit with its trees and files into a fresh bare repository, from which
    judge/check_source.py --extract writes the permitted files.  Nothing is checked out, so
    no attribute, filter or hook of the fetched tree is ever applied.

    The metadata of a commit is the one file under submissions/ in which it differs from
    another commit, so that commit is fetched as well: the first parent ("parent": one more
    level of history) or the commit named by a full id (the merge base of a pull request).
    "none" fetches the commit alone.  check_source.py --extract takes the same value."""
    need(SHA_RE.match(sha), "not a full commit id")
    need(metadata in ("parent", "none") or SHA_RE.match(metadata), "metadata must be parent, none or a full commit id")
    need(not os.path.exists(git_dir), "%s already exists" % git_dir)
    os.makedirs(os.path.dirname(os.path.abspath(git_dir)), exist_ok=True)
    rc, _, err = git(git_dir, "init", "--quiet", "--bare")
    need(rc == 0, "git init failed: " + err)
    git(git_dir, "remote", "add", "origin", GIT_HOST + repo + ".git")
    wanted = [sha] if metadata in ("parent", "none") else [sha, metadata]
    rc, _, err = git(git_dir, "-c", "fetch.fsckObjects=true", "fetch", "--quiet", "--no-tags",
                     "--depth=%d" % (2 if metadata == "parent" else 1), "origin", *wanted, tries=4)
    need(rc == 0, "cannot fetch commit %s: %s" % (sha[:12], err[-300:]))
    for commit in wanted:
        rc, got, _ = git(git_dir, "rev-parse", "--verify", "--quiet", commit + "^{commit}")
        need(rc == 0 and got == commit, "commit %s was not fetched" % commit[:12])


def run_diff_check(git_dir, merge_base, head_sha, check_source, login=None):
    """judge/check_source.py --diff on the fetched objects.  Returns (ok, text shown to people).
    Its exit status is 0 for no violation and 1 for violations; anything else is a failure
    of the check itself, which is an error and never read as either.  login: the GitHub login
    of the author of the pull request, whose name the metadata file must have (an unusable
    login is a violation, reported as such)."""
    name = [] if login is None else ["--metadata-name=" + login]      # one argument, whatever it holds
    p = subprocess.run([sys.executable, "-I", check_source, "--repo", os.path.abspath(git_dir),
                        "--diff", merge_base, head_sha] + name,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    text = p.stdout.decode("utf-8", "replace")
    need(p.returncode in (0, 1), "check_source.py --diff failed (exit %d): %s" % (p.returncode, text[-300:]))
    return p.returncode == 0, text


# ---------------------------------------------------------------------------------------
# Boards

def record_tag(board, number):
    return "%s-%04d" % (board, number)


def tree_ids(git_dir, commit):
    """{board: git tree id of its directory at the commit, or None if there is no such directory}."""
    need(SHA_RE.match(commit), "not a full commit id")
    rc, listing, err = git(git_dir, "ls-tree", "-d", commit, "--", *BOARDS.values())
    need(rc == 0, "cannot list the tree of %s: %s" % (commit[:12], err[-200:]))
    found = {}
    for line in listing.splitlines():                     # "040000 tree <id>\t<path>"
        meta, _, path = line.partition("\t")
        fields = meta.split()
        if len(fields) == 3 and fields[1] == "tree" and SHA_RE.match(fields[2]):
            found[path] = fields[2]
    return {board: found.get(directory) for board, directory in BOARDS.items()}


def tree_ids_api(repo, commit):
    """The same through the API, for a commit of this repository."""
    need(SHA_RE.match(commit), "not a full commit id")
    listing = api("repos/%s/git/trees/%s" % (repo, commit)).get("tree", [])
    found = {e.get("path"): e.get("sha") for e in listing if e.get("type") == "tree"}
    return {board: found.get(directory) for board, directory in BOARDS.items()}


def build_limit(board):
    """The time limit of build and export for a board: its own (judge/config.json,
    build_export_seconds), or None for the general one."""
    return BOARD_CONFIG[board].get("build_export_seconds")


def assign_builds(boards, trees):
    """{board: the board whose build it uses}, for a pull request.  Directories with identical trees,
    the same base and the same time limit for the build are built once: the build does not depend on
    the directory's name, and the boards read their numbers from the same export.  (A board with a time
    limit or a base of its own, tokens and lines, has a build of its own.)  Every part of the pipeline derives this from
    the trees and the configuration alone."""
    first, out = {}, {}
    for board in BOARDS:
        if board in boards:
            out[board] = first.setdefault((trees[board], build_limit(board), BOARD_CONFIG[board].get("base")), board)
    return out


def build_matrix(assignment, prefix, metadata):
    """The builds a run has to make: one per distinct tree, base and time limit.  metadata: {board:
    where the build finds the metadata of the commit}, as fetch_commit_objects and
    check_source.py take it.  board: the board whose base and time limit the build has."""
    return [{"dir": BOARDS[b], "artifact": "%s-%s" % (prefix, b), "metadata": metadata[b], "board": b}
            for b in BOARDS if assignment.get(b) == b]


def compact(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True)


def pr_changes(repo, pr, head_sha, default_branch, git_dir):
    """Fetch the pull request's commits and trees and say which boards it changes.
    Returns (merge base, tip of the default branch, changed boards, trees at the head)."""
    base, tip = fetch_pr_objects(repo, pr, head_sha, default_branch, git_dir)
    before, after = tree_ids(git_dir, base), tree_ids(git_dir, head_sha)
    changed = [b for b in BOARDS if before[b] != after[b]]
    return base, tip, changed, after


# ---------------------------------------------------------------------------------------
# The history of the default branch: which commits are submissions, and what each of them changed

# The metadata file of a submission, by its path (judge/check_source.py checks names strictly
# when the submission is judged), and the shared file that commits from before submissions/ have.
SUBMISSION_FILE_RE = re.compile(r"submissions/[A-Za-z0-9][A-Za-z0-9_-]*(\.[A-Za-z0-9_-]{1,32})?\.json")
SHARED_METADATA = "submission.json"


class History:
    """The commits of the default branch from the first one to its tip, along first parents, with
    the trees of the proof directories.  Built from commits and trees only.

    The branch is only ever added to (its ruleset forbids anything else), so what this class says
    about a commit stays true, whatever is merged or published later.

      commits         oldest first
      position        {commit: its index in commits}
      changed(c)      the boards whose directory differs between c and its first parent
      metadata(c)     the path of the metadata file that names the submitter of c, or None
      is_submission   whether c is a submission: it changes a proof directory and has metadata.
                      A maintenance commit, or one that restores a directory and nothing else, is
                      not one.  (GitHub's Revert button also changes the metadata file back.  Such a
                      commit counts, and takes a number: SETUP.md, section 8.3.)
    """

    def __init__(self, git_dir, tip):
        self.git_dir = git_dir
        rc, out, err = git(git_dir, "rev-list", "--first-parent", "--parents", "--reverse", tip)
        need(rc == 0, "cannot list the history of the default branch: " + err[-200:])
        rows = [line.split() for line in out.splitlines()]
        self.setup([row[0] for row in rows], {row[0]: row[1] if len(row) > 1 else None for row in rows})

    def setup(self, commits, parent):
        self.commits, self.parent = commits, parent
        self.position = {c: i for i, c in enumerate(commits)}
        self.tip = commits[-1]
        self._roots, self._metadata = {}, {}

    def root(self, commit):
        """{name: object id} of the proof directories and of the shared metadata file at a commit."""
        if commit not in self._roots:
            rc, listing, err = git(self.git_dir, "ls-tree", commit, "--", SHARED_METADATA, *BOARDS.values())
            need(rc == 0, "cannot list the tree of %s: %s" % (commit[:12], err[-200:]))
            found = {}
            for line in listing.splitlines():
                meta, _, path = line.partition("\t")
                _, kind, oid = meta.split()
                if kind == ("blob" if path == SHARED_METADATA else "tree"):
                    found[path] = oid
            self._roots[commit] = found
        return self._roots[commit]

    def trees(self, commit):
        """{board: tree id of its directory, or None}, as tree_ids gives it."""
        root = self.root(commit)
        return {board: root.get(directory) for board, directory in BOARDS.items()}

    def changed(self, commit):
        after, parent = self.trees(commit), self.parent[commit]
        before = self.trees(parent) if parent else {}
        return [b for b in BOARDS if after[b] != before.get(b)]

    def metadata(self, commit):
        """The rule of judge/check_source.py (commit_metadata), as far as names and trees show it:
        the one file under submissions/ that the commit adds or changes relative to its first
        parent, and nothing else changes there; submission.json for a commit that has that file."""
        if commit not in self._metadata:
            found = None
            if SHARED_METADATA in self.root(commit):
                found = SHARED_METADATA
            elif self.parent[commit]:
                rc, out, err = git(self.git_dir, "diff-tree", "-r", "-z", "--no-renames", "--name-status",
                                   self.parent[commit], commit, "--", "submissions")
                need(rc == 0, "cannot compare %s with its parent: %s" % (commit[:12], err[-200:]))
                fields = [f for f in out.split("\0") if f]
                if len(fields) == 2 and fields[0] in ("A", "M") and SUBMISSION_FILE_RE.fullmatch(fields[1]):
                    found = fields[1]
            self._metadata[commit] = found
        return self._metadata[commit]

    def is_submission(self, commit):
        return bool(self.changed(commit)) and self.metadata(commit) is not None

    def last_change(self, board, at):
        """The commit that gave the directory of the board the contents it has at commit 'at', or
        None if the directory does not exist there."""
        if self.trees(at)[board] is None:
            return None
        for i in range(self.position[at], -1, -1):
            if board in self.changed(self.commits[i]):
                return self.commits[i]

    def unpublished(self, board, record, at=None):
        """The submissions to the board that the branch holds at commit 'at' (its tip) on top of a
        record of the board (its latest), oldest first.  None are left when the directory is that
        of the record: the walk back from 'at' ends at the first commit where it is.  So a
        submission that failed and whose directory was restored is not among them."""
        want, found = self.trees(record["commit"])[board], []
        for i in range(self.position[at or self.tip], -1, -1):
            commit = self.commits[i]
            if commit == record["commit"] or self.trees(commit)[board] == want:
                break
            if board in self.changed(commit) and self.is_submission(commit):
                found.append(commit)
        return found[::-1]


STALLED_SECONDS = 60


def fetch_history(repo, branch, git_dir, commit=None):
    """The History of the default branch, fetched into a fresh bare repository (commits and trees
    only, nothing checked out).  With 'commit', a commit that must be on it: GitHub may need a
    moment after a push until every server has it, so the fetch is then repeated a few times."""
    need(BRANCH_RE.match(branch), "unexpected default branch name")
    need(commit is None or SHA_RE.match(commit), "not a full commit id")
    need(not os.path.exists(git_dir), "%s already exists" % git_dir)
    os.makedirs(os.path.dirname(os.path.abspath(git_dir)), exist_ok=True)
    rc, _, err = git(git_dir, "init", "--quiet", "--bare")
    need(rc == 0, "git init failed: " + err)
    git(git_dir, "remote", "add", "origin", GIT_HOST + repo + ".git")
    for attempt in range(len(RETRY_DELAYS) + 1):
        # A connection that has gone quiet for a minute is given up and tried again.
        rc, _, err = git(git_dir, "-c", "http.lowSpeedLimit=1000", "-c", "http.lowSpeedTime=%d" % STALLED_SECONDS,
                         "-c", "fetch.fsckObjects=true", "fetch", "--quiet", "--no-tags",
                         "--filter=blob:none", "origin", "+refs/heads/%s:refs/judge/base" % branch, tries=4)
        need(rc == 0, "cannot fetch %s: %s" % (branch, err[-300:]))
        rc, tip, _ = git(git_dir, "rev-parse", "--verify", "--quiet", "refs/judge/base^{commit}")
        need(rc == 0 and SHA_RE.match(tip), "cannot resolve %s" % branch)
        history = History(git_dir, tip)
        if commit is None or commit in history.position:
            return history
        if attempt < len(RETRY_DELAYS):
            time.sleep(RETRY_DELAYS[attempt])
    raise Fail("%s is not a commit of %s" % (commit[:12], branch))


# ---------------------------------------------------------------------------------------
# Currency: has the default branch changed a directory of the pull request since its merge base?

def stale_boards(before, now, boards):
    """The boards among 'boards' whose directory is not the same tree in 'now' as in 'before'
    ({board: tree id or None}, as tree_ids gives them).  With the trees of the merge base of a pull
    request as 'before', the changed boards of the pull request as 'boards' and the trees of the tip
    of the default branch as 'now', these are the boards for which the pull request is not current."""
    return [b for b in BOARDS if b in boards and before.get(b) != now.get(b)]


def dir_names(boards, tick=False):
    """The directories of the boards, in the order of the boards: "proof/", "proof/ and proof-axioms/" ..."""
    names = [(TICK + BOARDS[b] + "/" + TICK) if tick else BOARDS[b] + "/" for b in BOARDS if b in boards]
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]


def stale_description(boards, branch):
    """The status description of a pull request that is not current (at most MAX_STATUS characters)."""
    return ("%s changed %s after this branch was last updated: merge %s and push"
            % (branch, dir_names(boards), branch))[:MAX_STATUS]


def stale_block(boards, branch, head_sha):
    """The note at the top of the judge's comment on a pull request that is not current.  Our own
    text only (directory names from the configuration, a branch name that BRANCH_RE accepted, a
    commit id), between two markers, so that mark-stale can find it and replace it."""
    need(BRANCH_RE.match(branch) and SHA_RE.match(head_sha), "bad branch or commit")
    one = len([b for b in BOARDS if b in boards]) == 1
    text = ("%s has changed %s since this branch was created or last updated, and this pull request changes %s "
            "too. It cannot be merged until its branch contains %s (RULES.md, section 7), and a verdict from "
            "before %s does not count. Records on other leaderboards and changes to other files do not matter."
            "\n\nTo bring the branch up to date, merge %s into it, resolve the conflicts if GitHub reports any, and "
            "push. The judge then runs again, against the current record. This note is about commit %s."
            % (TICK + branch + TICK, dir_names(boards, tick=True), "that directory" if one else "those directories",
               "that change" if one else "those changes", "the change" if one else "the changes",
               TICK + branch + TICK, head_sha))
    return "%s\n%s\n%s" % (STALE_START, heading("not current", text), STALE_END)


def with_stale_block(body, block):
    """The judge's comment (a body that begins with COMMENT_MARKER) with the note 'block' directly
    after the marker, in place of the note that is there.  A note is only ever at that place, and
    its own text holds no STALE_END, so the first STALE_END after it ends it: what follows (which
    may quote a submission) is never searched."""
    rest = body[len(COMMENT_MARKER):] if body.startswith(COMMENT_MARKER) else body
    if rest.startswith("\n\n" + STALE_START):
        end = rest.find(STALE_END)
        if end >= 0:
            rest = rest[end + len(STALE_END):]
    out = COMMENT_MARKER + "\n\n" + block + "\n\n" + rest.lstrip("\n")
    return out if len(out) <= MAX_COMMENT else out[:MAX_COMMENT - 20] + "\n\n(truncated)"


MAX_COMMENT = 65000                 # GitHub refuses comments longer than 65,536 characters


def branch_tip(repo, branch):
    """The commit at the tip of a branch of this repository, as the API reports it now."""
    need(BRANCH_RE.match(branch), "unexpected branch name")
    ref = api("repos/%s/git/ref/heads/%s" % (repo, urllib.parse.quote(branch, safe="/")))
    obj = ref.get("object") if isinstance(ref, dict) else None
    sha = obj.get("sha") if isinstance(obj, dict) else None
    need(isinstance(sha, str) and SHA_RE.match(sha) and obj.get("type") == "commit",
         "cannot read the tip of %s" % branch)
    return sha


def currency_now(repo, gate, branch):
    """(tip of the default branch now, the changed boards of the pull request that are not current
    with it), from the gate's findings and two calls of the API.  A gate of an earlier version of
    this file recorded neither the changed boards nor their trees at the merge base: they are then
    the boards it judged and the trees of the merge base as the API lists them."""
    base = gate.get("merge_base")
    need(isinstance(base, str) and SHA_RE.match(base), "the gate gave no merge base")
    changed = gate.get("changed")
    if changed is None:
        changed = list(gate.get("boards") or {})
    need(isinstance(changed, list) and all(b in BOARDS for b in changed), "the gate gave no changed boards")
    before = gate.get("base_trees")
    if before is None:
        before = tree_ids_api(repo, base)
    need(isinstance(before, dict), "the gate gave no trees")
    tip = branch_tip(repo, branch)
    return tip, stale_boards(before, tree_ids_api(repo, tip), changed)


def cmd_pr_objects(a):
    """build.yml, for a pull request: what has to be built.  (Whether the pull request may
    touch what it touches is decided by judge/check_source.py --diff, run next.)"""
    need(re.fullmatch(r"[a-z][a-z-]{0,40}", a.artifact), "bad artifact prefix")
    base, _, changed, trees = pr_changes(repo_name(), a.pr, a.head, a.default_branch, a.git_dir)
    gone = [BOARDS[b] for b in changed if trees[b] is None]
    need(not gone, "the pull request removes %s/" % "/ and ".join(gone))
    # The metadata of a pull request is the file under submissions/ that its head adds or
    # modifies relative to the merge base.
    builds = build_matrix(assign_builds(changed, trees), a.artifact, dict.fromkeys(BOARDS, base))
    log("changed: %s" % (", ".join(BOARDS[b] + "/" for b in changed) or "no proof directory"))
    set_outputs(merge_base=base, builds=compact(builds))


def cmd_commit_objects(a):
    fetch_commit_objects(repo_name(), a.sha, a.git_dir, a.metadata)


# ---------------------------------------------------------------------------------------
# Source tokens: the score and the rules of a board ranked by them, from git objects

def unit(board):
    return BOARD_CONFIG[board]["unit"]


def token_report(git_dir, sha, board, work):
    """judge/flttokens.py count and check on the directory of the board at commit sha, read from
    the git objects of a repository that holds the commit with its files (fetch_commit_objects).
    This is the score of the board: it is computed here, by trusted code, and never taken from a
    build.  Returns {"tokens", "ok", "violations", "counts", "problem"}; a tree that flttokens.py
    cannot read at all (over its limits, an unusual path: exit 2) has a "problem", which refuses it."""
    need(SHA_RE.match(sha), "not a full commit id")
    os.makedirs(work, exist_ok=True)
    got = {}
    for command in ("count", "check"):
        dest = os.path.join(work, "%s-%s.json" % (board, command))
        if os.path.exists(dest):
            os.unlink(dest)
        # An empty environment (flttokens.py finds git in the default path), and limits on memory
        # and processor time: a failure or a limit reached is an error of the check, never a verdict.
        try:
            p = subprocess.run([sys.executable, "-I", FLTTOKENS, command, "--repo", os.path.abspath(git_dir), "--rev", sha,
                                "--path", BOARDS[board], "--json", dest],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, env={}, preexec_fn=_tokens_limits,
                               timeout=TOKENS_SECONDS + 60)
        except subprocess.TimeoutExpired:
            raise Fail("flttokens.py %s did not finish within %d seconds" % (command, TOKENS_SECONDS + 60))
        if p.returncode == 2:
            problem = p.stderr.decode("utf-8", "replace").strip()[-300:] or "flttokens.py could not read the files"
            return {"tokens": None, "ok": False, "violations": [], "counts": {}, "problem": problem}
        need(p.returncode in (0, 1) and os.path.isfile(dest), "flttokens.py %s failed (exit %d)" % (command, p.returncode))
        got[command] = read_json(dest)
    tokens = got["count"].get("total")
    need(isinstance(tokens, int) and not isinstance(tokens, bool) and tokens >= 0, "flttokens.py gave no count")
    c = got["check"]
    return {"tokens": tokens, "ok": c.get("ok") is True, "violations": c.get("violations") or [],
            "counts": c.get("counts") or {}, "problem": None}


TOKENS_SECONDS = 600            # processor time for one run of flttokens.py
TOKENS_MEMORY = 4 * GIB         # its address space


def _tokens_limits():
    """Run in the child before flttokens.py starts: limits on memory and processor time."""
    resource.setrlimit(resource.RLIMIT_AS, (TOKENS_MEMORY, TOKENS_MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (TOKENS_SECONDS, TOKENS_SECONDS))


def source_limits():
    with open(os.path.join(JUDGE_DIR, "config.json"), encoding="utf-8") as f:
        return json.load(f)["source_limits"]


def fetch_board_files(repo, sha, board, git_dir):
    """Fetch the commit sha with its trees, and of the files only the Lean files of the board's
    directory, into a fresh bare repository, after their number and sizes were checked against
    the source limits of judge/config.json using tree metadata alone (the API's listing of that
    directory, with the size of every blob).  Returns None, or a problem with the files (a
    refusal: over the limits, not regular files); a failure to fetch is a Fail (an error)."""
    need(SHA_RE.match(sha), "not a full commit id")
    need(not os.path.exists(git_dir), "%s already exists" % git_dir)
    directory = BOARDS[board]
    tree = tree_ids_api(repo, sha)[board]
    if tree is None:
        return "the commit has no %s/" % directory
    listing = api("repos/%s/git/trees/%s?recursive=1" % (repo, tree))
    need(not listing.get("truncated"), "the listing of %s/ is truncated" % directory)
    lim = source_limits()
    lean, total = {}, 0
    for e in listing.get("tree", []):
        path, kind = e.get("path"), e.get("type")
        if not isinstance(path, str) or not path.endswith(".lean"):
            continue
        if kind != "blob" or e.get("mode") not in ("100644", "100755"):
            return "%s/%s is not a regular file" % (directory, path)
        size = e.get("size")
        need(isinstance(size, int) and size >= 0 and SHA_RE.match(e.get("sha") or ""), "the listing gives no size")
        if size > lim["max_file_bytes"]:
            return "%s/%s has %d bytes; the limit is %d" % (directory, path, size, lim["max_file_bytes"])
        total += size
        lean[path] = (e["sha"], size)
    if len(lean) > lim["max_files"]:
        return "%s/ has %d Lean files; the limit is %d" % (directory, len(lean), lim["max_files"])
    if total > lim["max_total_bytes"]:
        return "the Lean files of %s/ have %d bytes in total; the limit is %d" % (directory, total, lim["max_total_bytes"])
    os.makedirs(os.path.dirname(os.path.abspath(git_dir)), exist_ok=True)
    rc, _, err = git(git_dir, "init", "--quiet", "--bare")
    need(rc == 0, "git init failed: " + err)
    git(git_dir, "remote", "add", "origin", GIT_HOST + repo + ".git")
    rc, _, err = git(git_dir, "-c", "fetch.fsckObjects=true", "fetch", "--quiet", "--no-tags", "--depth=1",
                     "--filter=blob:none", "origin", sha, tries=4)
    need(rc == 0, "cannot fetch commit %s: %s" % (sha[:12], err[-300:]))
    # From here on no object is fetched on demand: a missing one is an error.
    git(git_dir, "config", "--unset-all", "remote.origin.promisor")
    git(git_dir, "config", "--unset-all", "extensions.partialclone")
    # the listing of the trees as fetched must be the API's
    rc, out, err = git(git_dir, "ls-tree", "-r", "-z", "--full-tree", sha + "^{commit}", "--", directory,
                       extra_env={"GIT_NO_LAZY_FETCH": "1"})
    need(rc == 0, "cannot list %s/: %s" % (directory, err[-200:]))
    got = {}
    for item in out.split("\0"):
        if item:
            meta, path = item.split("\t", 1)
            if path.endswith(".lean"):
                got[path[len(directory) + 1:]] = meta.split()[2]
    need(got == {p: oid for p, (oid, _) in lean.items()}, "the fetched trees of %s/ differ from the API's listing" % directory)
    blobs = "".join(sorted(set(oid + "\n" for oid, _ in lean.values()))).encode()
    if blobs:
        for attempt in range(4):
            p = subprocess.run(["git", "--git-dir", git_dir, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet",
                                "--no-tags", "--no-write-fetch-head", "--stdin", "origin"],
                               input=blobs, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=_git_env())
            if p.returncode == 0:
                break
            time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])
        need(p.returncode == 0, "cannot fetch the files of %s/: %s" % (directory, p.stderr.decode("utf-8", "replace")[-300:]))
    p = subprocess.run(["git", "--git-dir", git_dir, "cat-file", "--batch-check"], input=blobs,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=dict(_git_env(), GIT_NO_LAZY_FETCH="1"))
    sizes = {}
    for line in p.stdout.decode("ascii", "replace").splitlines():
        f = line.split()
        if len(f) == 3 and f[1] == "blob":
            sizes[f[0]] = int(f[2])
    need(all(sizes.get(oid) == size for oid, size in lean.values()),
         "the fetched files of %s/ are not those of the listing" % directory)
    return None


def cmd_source_tokens(a):
    """judge.yml, the judge job of a board ranked by source tokens (read-only token): the count
    and the rules of the board, from the Lean files of its directory at the head of the pull
    request, fetched only after their sizes were checked (fetch_board_files).  Writes
    WORK/report.json for judge.py --token-report and says whether the export must be judged."""
    repo = repo_name()
    need(a.board in TOKEN_BOARDS, "board %s is not ranked by source tokens" % a.board)
    need(SHA_RE.match(a.head), "bad commit id")
    os.makedirs(a.work, exist_ok=True)
    store = read_records(repo, a.board, last=1)
    need(store, "the board %s has no record yet: nothing to compare a submission with" % a.board)
    current = store[-1]["score"]
    git_dir = os.path.join(a.work, "files.git")
    problem = fetch_board_files(repo, a.head, a.board, git_dir)
    if problem:
        report = {"tokens": None, "ok": False, "violations": [], "counts": {}, "problem": problem}
    else:
        report = token_report(git_dir, a.head, a.board, os.path.join(a.work, "flttokens"))
    report.update(board=a.board, current_record=current, violations=report["violations"][:MAX_REPORTED])
    write_json(os.path.join(a.work, "report.json"), report)
    refusal = token_refusal(a.board, report, current)
    if refusal:
        log_untrusted(refusal[1], limit=60)
    else:
        log("%s: %s tokens, fewer than the record %s; the rules of the board are met."
            % (BOARDS[a.board] + "/", number(report["tokens"]), number(current)))
    set_outputs(judge=refusal is None, tokens=report["tokens"] or "")


MAX_REPORTED = 100              # violations kept in the report of source-tokens


def list_violations(report):
    """(number of all violations, the lines that say which) for a source that breaks the rules of its board."""
    counts = report["counts"]
    total = sum(counts.values())
    lines = ["The directory breaks the rules of the board (%d violation%s: %s). Each is listed as rule: "
             "file:line: word: what is wrong." % (total, "" if total == 1 else "s",
                                                  ", ".join("%s %d" % kv for kv in sorted(counts.items())))]
    shown = report["violations"][:40]
    for v in shown:
        lines.append("%s: %s:%s: %s: %s" % (v.get("rule"), v.get("file"), v.get("line"), v.get("word") or "-",
                                            v.get("message")))
    if total > len(shown):
        lines.append("... and %d more" % (total - len(shown)))
    return total, lines


def token_refusal(board, report, current):
    """(summary, details) if the directory of the board must be refused before it is built, else
    None.  current: the number of tokens of the current record of the board, or None if unknown.
    The summary is made of numbers and fixed words only; the details quote file names and words
    of the submission and are shown only as untrusted text.
    This check only saves work, so it leaves out the minimum improvement of RULES.md, section 7: a
    directory with a few tokens less is built, and judge.py finds that it is not a record."""
    d = BOARDS[board] + "/"
    name = BOARD_NAMES[board]
    if report["problem"]:
        return ("%s: the files of %s cannot be read" % (name, d),
                "The source tokens of %s could not be counted: %s" % (d, report["problem"]))
    n = report["tokens"]
    lines = ["Source tokens of %s: %s. Current record of the board: %s."
             % (d, number(n), number(current) if current is not None else "unknown")]
    if not report["ok"]:
        total, listed = list_violations(report)
        return ("%s: breaks the rules of the board (%d violation%s); %s tokens"
                % (name, total, "" if total == 1 else "s", number(n)), "\n".join(lines + listed))
    if current is not None and n >= current:
        lines.append("That is not strictly fewer than the current record, so it cannot be a record.")
        return "%s: %s tokens, not fewer than the record %s" % (name, number(n), number(current)), "\n".join(lines)
    return None


def write_board_files(git_dir, sha, board, dest):
    """Writes the Lean files of the directory of the board at commit sha, which fetch_board_files has
    fetched, into the new directory dest.  Returns None, or a problem: a file that a submission may not
    contain.  Only a path that check_source.py permits is ever used as a path to write to."""
    sys.path.insert(0, JUDGE_DIR)
    try:
        import check_source
    finally:
        sys.path.remove(JUDGE_DIR)
    cfg, directory = read_json(os.path.join(JUDGE_DIR, "config.json")), BOARDS[board]
    os.makedirs(dest)
    rc, out, err = git(git_dir, "ls-tree", "-r", "-z", "--full-tree", sha + "^{commit}", "--", directory,
                       extra_env={"GIT_NO_LAZY_FETCH": "1"})
    need(rc == 0, "cannot list %s/: %s" % (directory, err[-200:]))
    for item in out.split("\0"):
        meta, _, path = item.partition("\t")
        if not path.endswith(".lean"):
            continue
        rel = path[len(directory) + 1:]
        if check_source.module_of_path(rel, cfg) is None:
            return "%s/%s is not a file that a submission may contain (RULES.md, section 3)" % (directory, rel)
        p = subprocess.run(["git", "--git-dir", git_dir, "cat-file", "blob", meta.split()[2]], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, env=dict(_git_env(), GIT_NO_LAZY_FETCH="1"))
        need(p.returncode == 0, "cannot read a file of %s/: %s" % (directory, p.stderr.decode("utf-8", "replace")[-200:]))
        target = os.path.join(dest, *rel.split("/"))
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "xb") as f:
            f.write(p.stdout)
    return None


def line_report(proof, board, base, counter, work):
    """The report of judge/lines/measure.py on a proof directory.  This is the score of the board: it is
    counted from the source by a program of the judge, and never taken from a build.  The program gets no
    token.  The report has "error" if the counter failed or reached a limit.  Without a report something is
    missing on this machine, and that is a Fail."""
    os.makedirs(work, exist_ok=True)
    dest = os.path.join(work, "measured.json")
    keep = ("PATH", "HOME", "ELAN_HOME", "TMPDIR", "FLT_TOOLCHAIN_BUILD")
    p = subprocess.run([sys.executable, "-I", MEASURE_LINES, "--board", board, "--proof", proof, "--base", base,
                        "--counter", counter, "--out", dest], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env={k: v for k, v in os.environ.items() if k in keep})
    log_untrusted(p.stdout.decode("utf-8", "replace"), limit=40)
    need(p.returncode == 0 and os.path.isfile(dest), "the lines of %s/ could not be counted (exit %d)"
         % (BOARDS[board], p.returncode))
    return read_json(dest, 48 * MIB)                 # it has the names of all declarations (output_mb)


def tokens_must_not_rise(board):
    """Whether a record of this board must not have more tokens than the current one."""
    return BOARD_CONFIG[board]["tokens_must_not_rise"]


def line_refusal(board, report, current, current_tokens):
    """token_refusal for a board ranked by lines.  current_tokens: the tokens of the current record, where
    they must not rise; None if they may, or are unknown."""
    d, name = BOARDS[board] + "/", BOARD_NAMES[board]
    if report.get("error"):
        return "%s: no count" % name, "The lines of %s could not be counted: %s" % (d, report["error"])
    if report["problem"]:
        return "%s: %s cannot be counted" % (name, d), "The lines of %s could not be counted: %s" % (d, report["problem"])
    n, tokens = report["lines"], report["tokens"]
    known = lambda x: number(x) if x is not None else "unknown"
    lines = ["Lines of %s: %s. Current record of the board: %s." % (d, known(n), known(current))]
    if not report["ok"]:
        total, listed = list_violations(report)
        return ("%s: breaks the rules of the board (%d violation%s)" % (name, total, "" if total == 1 else "s"),
                "\n".join(lines + listed))
    if current is not None and n >= current:
        lines.append("That is not strictly fewer than the current record, so it cannot be a record.")
        return "%s: %s lines, not fewer than the record %s" % (name, number(n), number(current)), "\n".join(lines)
    if current_tokens is not None and tokens > current_tokens:
        lines.append("It has %s tokens, and the current record %s. A record of this board must have fewer lines and not more "
                     "tokens." % (number(tokens), number(current_tokens)))
        return ("%s: %s tokens, more than the %s of the record" % (name, number(tokens), number(current_tokens)),
                "\n".join(lines))
    return None


def cmd_fetch_lines(a):
    """judge.yml, the judge job of a board ranked by lines (read-only token), before the export is there: the
    Lean files of its directory at the head of the pull request, fetched as for source-tokens, and the numbers
    of the current record.  Writes WORK/files and WORK/fetched.json for source-lines, which has no token."""
    repo = repo_name()
    need(a.board in LINE_BOARDS, "board %s is not ranked by lines" % a.board)
    need(SHA_RE.match(a.head), "bad commit id")
    os.makedirs(a.work, exist_ok=True)
    store = read_records(repo, a.board, last=1)
    need(store, "the board %s has no record yet: nothing to compare a submission with" % a.board)
    current, current_tokens = store[-1]["score"], store[-1]["tokens"] if tokens_must_not_rise(a.board) else None
    git_dir, proof = os.path.join(a.work, "files.git"), os.path.join(a.work, "files")
    problem = fetch_board_files(repo, a.head, a.board, git_dir) or write_board_files(git_dir, a.head, a.board, proof)
    write_json(os.path.join(a.work, "fetched.json"), {"board": a.board, "problem": problem, "current": current, "current_tokens": current_tokens})
    log("%s/ at %s: %s" % (BOARDS[a.board], a.head[:12], "refused" if problem else "the Lean files are here"))


def cmd_source_lines(a):
    """The next step of that job, which has no token in its environment: the count and the rules of the board, from
    the files that fetch-lines wrote.  Writes WORK/report.json for judge.py --line-report and says whether
    the export must be judged."""
    need(a.board in LINE_BOARDS, "board %s is not ranked by lines" % a.board)
    need(not (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")), "this step must not have a token")
    fetched = read_json(os.path.join(a.work, "fetched.json"), MIB)
    need(fetched["board"] == a.board, "the files are those of another board")
    proof, problem, current, current_tokens = (os.path.join(a.work, "files"), fetched["problem"], fetched["current"], fetched["current_tokens"])
    if problem:
        report = {"board": a.board, "ok": False, "lines": None, "tokens": None, "violations": [], "counts": {}, "problem": problem,
                  "error": None}
    else:
        report = line_report(proof, a.board, a.base, a.counter, a.work)
    write_json(os.path.join(a.work, "report.json"), report)
    refusal = line_refusal(a.board, report, current, current_tokens)
    if refusal:
        log_untrusted(refusal[1], limit=60)
    else:
        log("%s: %s lines, fewer than the record %s; the rules of the board are met."
            % (BOARDS[a.board] + "/", number(report["lines"]), number(current)))
    set_outputs(judge=refusal is None, lines=report["lines"] or "",
                current_tokens="" if current_tokens is None else current_tokens)


def cmd_line_check(a):
    """build.yml, for a pull request, in the job that builds a directory of a board ranked by lines, before
    the build: refuse it if it breaks the rules of the board or does not have fewer lines than its record.
    Advisory, as token-check is: the judge job counts again, and its result is what counts."""
    repo = repo_name()
    need(a.board in LINE_BOARDS, "board %s is not ranked by lines" % a.board)
    report = line_report(a.proof, a.board, a.base, a.counter, a.work)
    if report.get("error"):
        log_untrusted("The lines could not be counted: %s" % report["error"])
        log("::warning::There is no count of the lines here. The build goes on, and the judge counts them again.")
        return
    record = public_record(repo, a.board) or {}
    current, tokens = ranked_score(record, a.board), (record.get("source") or {}).get("tokens")
    if current is None:
        log("::notice::The current record of board %s could not be read here; the judge compares the count with it." % a.board)
    refusal = line_refusal(a.board, report, current, tokens if tokens_must_not_rise(a.board) else None)
    if refusal:
        log_untrusted(refusal[1], limit=60)
    need(not refusal, "Not built: %s" % (refusal or ("",))[0])
    log("%s: %s lines, fewer than the record %s; the rules of the board are met."
        % (BOARDS[a.board] + "/", number(report["lines"]), number(current) if current is not None else "(unknown)"))


def public_current_record(repo, board):
    """The ranked number of the latest record of a board (public_record), or None."""
    d = public_record(repo, board)
    return ranked_score(d, board) if d else None


def public_record(repo, board):
    """The latest record of a board, read without a token (build.yml has
    none): the highest tag BOARD-NNNN from git ls-remote, and the record.json of its release from
    the public download URL.  None if it cannot be read: the check that uses it is advisory."""
    e = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")
    try:
        p = subprocess.run(["git", "ls-remote", "--tags", GIT_HOST + repo + ".git", "refs/tags/%s-*" % board],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=e, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return None
    numbers = []
    for line in p.stdout.decode("utf-8", "replace").splitlines():
        ref = line.partition("\t")[2]
        m = RECORD_TAG_RE.match(ref[len("refs/tags/"):]) if ref.startswith("refs/tags/") else None
        if m and m.group(1) == board:
            numbers.append(int(m.group(2)))
    if p.returncode != 0 or not numbers:
        return None
    n = max(numbers)
    dest = os.path.join(os.environ.get("RUNNER_TEMP") or "/tmp", "current-%s.json" % board)
    try:
        fetch_url("%s%s/releases/download/%s/record.json" % (GIT_HOST, repo, record_tag(board, n)), dest, MAX_RECORD_JSON)
        d = read_json(dest, MAX_RECORD_JSON)
    except (Fail, OSError, ValueError):
        return None
    score = ranked_score(d, board) if isinstance(d, dict) and d.get("record") == n and d.get("board") == board else None
    return d if isinstance(score, int) and not isinstance(score, bool) and score > 0 else None


def cmd_token_check(a):
    """build.yml, for a pull request, in the first job: refuse a changed directory of a board
    ranked by source tokens that breaks the rules of the board or does not have fewer tokens
    than its record, before anything is built.  Advisory: the gate of judge.yml, which runs from
    the default branch, makes the same check, and its result is what counts."""
    repo = repo_name()
    need(SHA_RE.match(a.head) and SHA_RE.match(a.merge_base), "bad commit id")
    before, after = tree_ids(a.pr_git_dir, a.merge_base), tree_ids(a.pr_git_dir, a.head)
    boards = [b for b in TOKEN_BOARDS if before[b] != after[b] and after[b] is not None]
    if not boards:
        log("No directory of a board ranked by source tokens is changed.")
        return
    fetch_commit_objects(repo, a.head, a.git_dir, "none")
    refused = []
    for board in boards:
        report = token_report(a.git_dir, a.head, board, os.path.join(os.path.dirname(os.path.abspath(a.git_dir)), "tokens"))
        current = public_current_record(repo, board)
        if current is None:
            log("::notice::The current record of board %s could not be read here; the judge compares the count with it."
                % board)
        refusal = token_refusal(board, report, current)
        if refusal:
            refused.append(refusal[0])
            log_untrusted(refusal[1], limit=60)
        else:
            log("%s: %s tokens, fewer than the record %s; the rules of the board are met."
                % (BOARDS[board] + "/", number(report["tokens"]), number(current) if current is not None else "(unknown)"))
    need(not refused, "Not built: " + "; ".join(refused))


def set_status(repo, sha, state, description):
    """The commit status that the ruleset of main requires.  It is set on one exact commit."""
    need(SHA_RE.match(sha), "bad commit id")
    run = "%s/%s/actions/runs/%s" % (os.environ.get("GITHUB_SERVER_URL", "https://github.com"), repo,
                                     env("GITHUB_RUN_ID"))
    api("repos/%s/statuses/%s" % (repo, sha), method="POST",
        body={"state": state, "context": STATUS_CONTEXT, "description": description[:MAX_STATUS], "target_url": run})
    log("status on %s: %s (%s)" % (sha[:12], state, description))


def cmd_gate(a):
    """Everything judge.yml decides before it spends time: all of it from the event, the
    API and fetched commits and trees; no file contents, nothing from an artifact, nothing
    executed.  (This job holds the token that writes statuses.  The source tokens of a board
    ranked by them are counted by its judge job, which has a read-only token.)"""
    repo = repo_name()
    head_sha = env("HEAD_SHA")
    conclusion = env("RUN_CONCLUSION")
    default_branch = env("DEFAULT_BRANCH")
    # When the pull request received the commit: the creation time of the build run (RULES.md,
    # section 7, uses it to order submissions; the comment shows it)
    submitted = os.environ.get("RUN_CREATED", "")
    gate = {"kind": "none", "head_sha": head_sha, "build_run": int(env("RUN_ID")), "details": "", "boards": {},
            "default_branch": default_branch, "submitted": submitted if TIME_RE.fullmatch(submitted) else ""}
    out = {"go": False, "pr": "", "matrix": "[]", "gate": ""}

    def finish(kind, details=""):
        gate.update(kind=kind, details=details[:4000])
        # judge jobs run for every changed board of a pull request that is judged, and after a
        # failed build for the boards ranked by the source, by tokens or lines (their count says
        # whether the build workflow refused them before building, and the comment gives it)
        out["go"] = kind in ("go", "build-failed") and bool(gate["boards"])
        out["gate"] = compact(gate)
        if out["go"]:
            # strings only: a matrix value goes through GitHub's expression engine
            out["matrix"] = compact([{"board": b, "dir": v["dir"], "artifact": v["artifact"],
                                      "current_score": str(v["current_score"]), "opened": gate["opened"],
                                      "count": str(b in TOKEN_BOARDS).lower(),
                                      "counter": str(b in COST_BOARDS).lower(),     # judge.yml installs it
                                      "lines": str(b in LINE_BOARDS).lower(),
                                      "built": str(kind == "go").lower()}
                                     for b, v in gate["boards"].items()])
        set_outputs(**out)
        log("gate: " + kind)

    pr = find_pull_request(repo, head_sha, default_branch,
                           os.environ.get("HEAD_REPO", ""), os.environ.get("HEAD_BRANCH", ""))
    if pr is None:
        log("No open pull request into %s has head %s: closed, merged, or updated since the build."
            % (default_branch, head_sha))
        return finish("none")
    number = pr["number"]
    gate["pr"] = number
    log("pull request #%d" % number)
    try:
        # 1. What does the pull request change?  (This also shows that the build ran the
        #    workflow of the default branch: a changed workflow file is a forbidden path.)
        git_dir = os.path.join(a.work, "pr.git")
        base, tip, changed, trees = pr_changes(repo, number, head_sha, default_branch, git_dir)
        gate.update(merge_base=base, base_tip=tip)
        # The metadata file of a submission is named after the GitHub login of the author of
        # the pull request, as the API reports it (not anything the pull request contains).
        login = (pr.get("user") or {}).get("login")
        login = login if isinstance(login, str) and "\0" not in login else ""     # "" is refused
        ok, text = run_diff_check(git_dir, base, head_sha, a.check_source, login)
        log_untrusted(text)
        out["pr"] = number
        if not ok:
            return finish("paths", text)
        if not changed:
            return finish("no-proof")
        gone = [BOARDS[b] for b in changed if trees[b] is None]
        if gone:
            return finish("paths", "the pull request removes %s/" % "/ and ".join(gone))

        # 2. Is it current?  For each board it changes, the board's directory on the default branch
        #    must still be the tree it had at the merge base (RULES.md, section 7).  Other
        #    directories, submissions/ and the judge do not matter.  A pull request that is not
        #    current is not judged: its author has to merge the default branch, which starts a new
        #    build.  This comes before the approval of the build, which is then not needed.
        before = tree_ids(git_dir, base)
        gate.update(changed=changed, base_trees={b: before[b] for b in changed})
        stale = stale_boards(before, tree_ids(git_dir, tip), changed)
        if stale:
            gate["stale"] = stale
            return finish("stale", dir_names(stale))

        # 3. How did the build end?
        if conclusion == "action_required":
            return finish("awaiting-approval")
        # The time at which the pull request was opened says whether the minimum improvement holds for
        # it (RULES.md, section 7).  It is the API's; without it there is no verdict, only an error.
        opened = pr.get("created_at")
        need(isinstance(opened, str) and TIME_RE.fullmatch(opened),
             "GitHub does not say when the pull request was opened")
        gate["opened"] = opened
        if conclusion != "success":
            # The build workflow refuses a directory of a board ranked by source tokens (or lines) that
            # breaks the rules of the board or does not have fewer tokens (lines) than its record,
            # before it builds anything.  The judge job of such a board counts again (without
            # an export) and its verdict goes into the comment.
            on_main = tree_ids_api(repo, tip)
            for board in [b for b in changed if b in SOURCE_BOARDS]:
                store = read_records(repo, board, last=1)
                if store and on_main[board] == tree_ids_api(repo, store[-1]["commit"])[board]:
                    gate["boards"][board] = {"dir": BOARDS[board], "artifact": "", "current_score": store[-1]["score"],
                                             "current_record": store[-1]["record"]}
            return finish("build-failed", conclusion)

        # 4. For each changed board: what is its record, and is the proof on the default branch
        #    that record?  If not, a record is being published (or its publication failed)
        #    and there is nothing sound to compare with.
        assignment = assign_builds(changed, trees)
        on_main = tree_ids_api(repo, tip)
        behind = []
        for board in changed:
            store = read_records(repo, board, last=1)
            need(store, "the board %s has no record yet: nothing to compare a submission with" % board)
            cur = store[-1]
            gate["boards"][board] = {
                "dir": BOARDS[board], "artifact": "%s-%s" % (SUBMISSION_ARTIFACT, assignment[board]),
                "current_score": cur["score"], "current_record": cur["record"]}
            if on_main[board] != tree_ids_api(repo, cur["commit"])[board]:
                behind.append(board)
        if behind:
            gate["boards"] = {}
            return finish("not-current", ", ".join(BOARDS[b] + "/" for b in behind))
        set_status(repo, head_sha, "pending",
                   "Checking the export: the score first, the kernels only if it would be a record")
        return finish("go")
    except Superseded as e:
        log(str(e))
        out["pr"] = ""
        gate["boards"] = {}
        return finish("none")
    except Fail as e:
        # Report the failure on the pull request (the report job still runs), then fail.
        out["pr"] = number
        gate["boards"] = {}
        finish("error", str(e))
        raise


# ---------------------------------------------------------------------------------------
# Build artifacts: untrusted data

def zip_directory_size(path):
    """An upper bound on the size of the central directory that a zip reader will load,
    taken from the end records without parsing the directory.  (A directory of millions
    of entries would otherwise be read into memory before any check could be made.)
    Readers differ in where they look for a zip64 end record, so every place counts."""
    size = os.path.getsize(path)
    with open(path, "rb") as f:
        tail_len = min(size, 65536 + 22 + 20 + 56)
        start = size - tail_len
        f.seek(start)
        tail = f.read(tail_len)
        i = tail.rfind(b"PK\x05\x06")
        need(i >= 0 and len(tail) - i >= 22, "artifact is not a zip file")
        sizes = [struct.unpack("<L", tail[i + 12:i + 16])[0]]
        j = i - 20                                         # zip64 end-of-directory locator
        if j >= 0 and tail[j:j + 4] == b"PK\x06\x07":
            (recorded,) = struct.unpack("<Q", tail[j + 8:j + 16])
            for pos in {recorded, start + j - 56}:         # where it says, and just before it
                if 0 <= pos <= size - 56:
                    f.seek(pos)
                    rec = f.read(56)
                    if rec[:4] == b"PK\x06\x06":
                        sizes.append(struct.unpack("<Q", rec[40:48])[0])
    return max(sizes)


def copy_limited(src, dest_path, limit, what):
    """Copy a stream to a file, failing as soon as more than limit bytes arrive.
    Declared sizes are never trusted; this count is the limit that matters."""
    h = hashlib.sha256()
    n = 0
    with open(dest_path, "wb") as out:
        while True:
            chunk = src.read(1 << 20)
            if not chunk:
                break
            n += len(chunk)
            if n > limit:
                raise Fail("%s is larger than %d bytes" % (what, limit))
            h.update(chunk)
            out.write(chunk)
    return n, h.hexdigest()


def unpack_artifact(zip_path, out_dir, zip_limit=MAX_ARTIFACT_ZIP):
    """Extract exactly the expected members, each to a fixed file name, each under its limit.
    Member names are compared with a fixed list and never used as paths."""
    need(os.path.getsize(zip_path) <= zip_limit, "artifact is too large")
    need(zip_directory_size(zip_path) <= MAX_ZIP_DIRECTORY, "artifact has too many entries")
    try:
        return _unpack_members(zip_path, out_dir, zip_limit)
    except Fail:
        raise
    except Exception as e:                 # zipfile.BadZipFile, zlib.error, EOFError, ...
        raise Fail("artifact is damaged (%s)" % type(e).__name__)


def _unpack_members(zip_path, out_dir, zip_limit):
    sizes = {}
    with zipfile.ZipFile(zip_path) as zf:
        infos = [i for i in zf.infolist() if not i.is_dir()]      # directories are never created
        names = [i.filename for i in infos]
        need(len(set(names)) == len(names), "artifact has duplicate entries")
        extra = sorted(set(names) - set(ARTIFACT_MEMBERS))
        need(not extra, "artifact has %d unexpected entries" % len(extra))
        for name, (required, _) in ARTIFACT_MEMBERS.items():
            need(name in names or not required, "artifact has no %s" % name)
        for info in infos:
            limit = ARTIFACT_MEMBERS[info.filename][1] or zip_limit
            mode = (info.external_attr >> 16) & 0o170000
            need(not info.is_dir() and mode in (0, 0o100000), "%s is not a regular file" % info.filename)
            need(info.flag_bits & 0x1 == 0, "%s is encrypted" % info.filename)
            need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "%s uses an unexpected compression method" % info.filename)
            need(info.file_size <= limit, "%s is larger than %d bytes" % (info.filename, limit))
            with zf.open(info) as src:
                sizes[info.filename] = copy_limited(src, os.path.join(out_dir, info.filename), limit, info.filename)[0]
    return sizes


def zstd_decompress(src_path, dest_path, limit, what="export"):
    """Decompress with a bounded window and a hard limit on the output.  Returns (size, sha256)."""
    cmd = ["zstd", "-d", "-c", "-q", "--memory=%dMB" % MAX_ZSTD_WINDOW_MB, "--", src_path]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        try:
            size, digest = copy_limited(p.stdout, dest_path, limit, what)
        except BaseException:
            p.kill()
            if os.path.exists(dest_path):
                os.unlink(dest_path)
            raise
        err = p.stderr.read().decode("utf-8", "replace").strip()
        rc = p.wait()
    if rc != 0:
        os.unlink(dest_path)
        raise Fail("%s is not valid zstd data: %s" % (what, err[-200:]))
    return size, digest


def cmd_fetch_artifact(a):
    repo = repo_name()
    os.makedirs(a.out, exist_ok=True)
    art = find_artifact(repo, a.run_id, a.name)
    need(art is not None, "run %d has no artifact named %s" % (a.run_id, a.name))
    need(art["size_in_bytes"] <= MAX_ARTIFACT_ZIP,
         "artifact is %d bytes; the limit is %d" % (art["size_in_bytes"], MAX_ARTIFACT_ZIP))
    zip_path = os.path.join(a.out, "artifact.zip")
    zip_size, zip_sha = download_retry(["repos/%s/actions/artifacts/%d/zip" % (repo, art["id"])],
                                       zip_path, MAX_ARTIFACT_ZIP)
    digest = art.get("digest") or ""
    need(not digest.startswith("sha256:") or digest == "sha256:" + zip_sha,
         "artifact does not match the digest GitHub recorded for it")
    sizes = unpack_artifact(zip_path, a.out)
    os.unlink(zip_path)
    for name in ("build.json", "source.json", "meta.json"):          # must at least be JSON objects
        if name in sizes:
            need(isinstance(read_json(os.path.join(a.out, name)), dict), "%s is not a JSON object" % name)
    zst = os.path.join(a.out, "export.ndjson.zst")
    cfg = read_json(a.config)
    need(a.board is None or a.board in cfg["boards"], "unknown board")
    max_export = int(for_board(cfg, a.board)["export"]["max_bytes"])
    size, sha = zstd_decompress(zst, os.path.join(a.out, "export.ndjson"), max_export)
    os.unlink(zst)
    write_json(os.path.join(a.out, "artifact.json"),
               {"artifact_id": art["id"], "zip_bytes": zip_size, "zst_bytes": sizes["export.ndjson.zst"],
                "export_bytes": size, "export_sha256": sha})
    log("export: %d bytes, sha256 %s" % (size, sha))
    set_outputs(export=os.path.join(os.path.abspath(a.out), "export.ndjson"), export_sha256=sha, export_bytes=size)


def find_artifact(repo, run_id, name):
    """The artifact of that name in a run, or None."""
    arts = [x for x in api_pages("repos/%s/actions/runs/%d/artifacts" % (repo, run_id), key="artifacts")
            if x["name"] == name and not x["expired"]]
    need(len(arts) <= 1, "run %d has %d artifacts named %s" % (run_id, len(arts), name))
    return arts[0] if arts else None


def read_artifact_members(repo, run_id, name, wanted, work):
    """{member: bytes} for the wanted members of an artifact, each at most its limit, or None
    if the run has no such artifact.  Nothing is written but the zip itself, which is removed.
    Used for the judge's own output; it is still read as data."""
    art = find_artifact(repo, run_id, name)
    if art is None:
        return None
    need(art["size_in_bytes"] <= MAX_VERDICT_ZIP, "artifact %s is too large" % name)
    os.makedirs(work, exist_ok=True)
    zip_path = os.path.join(work, name + ".zip")
    download_retry(["repos/%s/actions/artifacts/%d/zip" % (repo, art["id"])], zip_path, MAX_VERDICT_ZIP)
    try:
        need(zip_directory_size(zip_path) <= MIB, "artifact %s has too many entries" % name)
        found = {}
        with zipfile.ZipFile(zip_path) as zf:
            for info in zf.infolist():
                if info.filename in wanted and info.filename not in found and not info.is_dir():
                    need(info.file_size <= wanted[info.filename], "%s in %s is too large" % (info.filename, name))
                    with zf.open(info) as f:
                        found[info.filename] = f.read(wanted[info.filename] + 1)
                    need(len(found[info.filename]) <= wanted[info.filename], "%s is too large" % info.filename)
        return found
    except Fail:
        raise
    except Exception as e:
        raise Fail("artifact %s is damaged (%s)" % (name, type(e).__name__))
    finally:
        os.unlink(zip_path)


# ---------------------------------------------------------------------------------------
# The base table: trusted data, pinned by hash in judge/config.json

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def fetch_url(url, dest, limit, tries=4):
    """Download a public https URL with curl, retrying; at most limit bytes."""
    for attempt in range(tries):
        p = subprocess.run(["curl", "--silent", "--show-error", "--fail", "--location", "--proto", "=https",
                            "--max-time", "900", "--max-filesize", str(limit), "--output", dest, url],
                           stderr=subprocess.PIPE)
        if p.returncode == 0:
            break
        need(attempt < tries - 1, "cannot download %s: %s" % (url, p.stderr.decode("utf-8", "replace")[-300:]))
        time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])
    need(os.path.getsize(dest) <= limit, "the download is larger than %d bytes" % limit)


def cmd_base_table(a):
    cfg = read_json(a.config)
    need(a.board is None or a.board in cfg["boards"], "unknown board")
    cfg = for_board(cfg, a.board)["base_table"]
    url, want, want_zst = cfg["url"], cfg["sha256"], cfg.get("zst_sha256") or ""
    need(isinstance(url, str) and url.startswith("https://github.com/"), "base table URL is not on github.com")
    need(isinstance(want, str) and HEX64_RE.match(want),
         "judge/config.json does not pin the base table (base_table.sha256)")
    limit = int(cfg.get("bytes") or 0) or 2 * GIB
    tmp = a.out + ".download"
    fetch_url(url, tmp, limit)
    if url.endswith(".zst"):
        need(not want_zst or sha256_file(tmp) == want_zst, "the compressed base table does not match its pinned hash")
        _, got = zstd_decompress(tmp, a.out, limit, "base table")
        os.unlink(tmp)
    else:
        os.replace(tmp, a.out)
        got = sha256_file(a.out)
    need(got == want, "the base table does not match its pinned hash")
    log("base table: sha256 %s" % got)
    set_outputs(base_table=os.path.abspath(a.out))


# ---------------------------------------------------------------------------------------
# The record store: one release per record, tag BOARD-NNNN on the record's commit

def ranked_score(record, board):
    """The number a record is ranked by on its board ("ranked" in judge/config.json).  In
    record.json (judge/make_record.py) "score" is always the canonical bytes above the base,
    "total" holds the numbers from the axioms, "source"."tokens" the source tokens, and
    "cost"."instructions" and "lines"."lines", on the board ranked by it, the checking cost and
    the lines."""
    ranked = BOARD_CONFIG[board]["ranked"]
    if ranked == "result":
        return record.get("score")
    if ranked == "total":
        return (record.get("total") or {}).get("score")
    if ranked == "instructions":
        return (record.get("cost") or {}).get("instructions")
    if ranked == "lines":
        return (record.get("lines") or {}).get("lines")
    need(ranked == "tokens", "unknown ranking of board %s" % board)
    return (record.get("source") or {}).get("tokens")


def record_releases(repo, board):
    """[(number, release)] of the published record releases of one board, in order."""
    need(board in BOARDS, "unknown board")
    found = {}
    for rel in api_pages("repos/%s/releases" % repo):
        m = RECORD_TAG_RE.match(rel.get("tag_name") or "")
        if m and m.group(1) == board and not rel.get("draft") and not rel.get("prerelease"):
            need(int(m.group(2)) not in found, "two releases for %s" % rel["tag_name"])
            found[int(m.group(2))] = rel
    need(sorted(found) == list(range(len(found))),
         "the releases of board %s are not numbered 0000, 0001, ... without gaps" % board)
    return sorted(found.items())


_downloaded = {}                 # the record.json of releases read in this process: asset id -> bytes


def is_asset(raw, asset):
    """Whether these bytes are the asset of the release listing: its size, and its SHA-256 where the
    listing has one (GitHub computes it when the asset is uploaded)."""
    digest = asset.get("digest") or ""
    return asset.get("size") == len(raw) and (
        not digest.startswith("sha256:") or digest == "sha256:" + hashlib.sha256(raw).hexdigest())


def download_records(repo, releases):
    """Fetches the record.json of these releases from their public addresses, several at a time, and
    keeps them for read_record, which asks the API for any that are missing.  The API allows the
    workflow token 1,000 requests an hour in the whole repository.  A record run reads the whole store
    several times and the page once more, so with one request for each record a few runs at the
    same time would use that up.  A published release is immutable, so both ways give the same file,
    and each file is compared with the size and the SHA-256 of the release listing (is_asset)."""
    wanted = {}
    for rel in releases:
        for x in rel.get("assets", []):
            address = "%s%s/releases/download/%s/record.json" % (GIT_HOST, repo, rel["tag_name"])
            if x["name"] == "record.json" and x.get("browser_download_url") == address and x["id"] not in _downloaded:
                wanted[x["id"]] = (address, x)
    if not wanted:
        return
    with tempfile.TemporaryDirectory(prefix="records-", dir=os.environ.get("RUNNER_TEMP")) as tmp:
        args = ["curl", "--silent", "--show-error", "--fail", "--location", "--proto", "=https", "--retry", "2",
                "--max-time", "300", "--max-filesize", str(MAX_RECORD_JSON), "--parallel", "--parallel-max", "8"]
        for asset, (address, _) in wanted.items():
            args += ["--output", os.path.join(tmp, str(asset)), address]
        try:
            subprocess.run(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600)
        except (OSError, subprocess.TimeoutExpired):
            pass
        for asset, (_, listed) in wanted.items():
            path = os.path.join(tmp, str(asset))
            if os.path.isfile(path) and os.path.getsize(path) == listed.get("size") <= MAX_RECORD_JSON:
                with open(path, "rb") as f:
                    raw = f.read()
                if is_asset(raw, listed):
                    _downloaded[asset] = raw


def read_record(repo, board, number, rel, dest=None):
    """The record.json of one record release: the fields the workflows use; the file itself to dest."""
    tag = rel["tag_name"]
    assets = [x for x in rel.get("assets", []) if x["name"] == "record.json"]
    need(len(assets) == 1, "release %s has no record.json" % tag)
    need(assets[0]["size"] <= MAX_RECORD_JSON, "record.json of %s is too large" % tag)
    raw = _downloaded.get(assets[0]["id"])
    if raw is None:
        try:
            raw = gh(["api", "-H", "Accept: application/octet-stream",
                      "repos/%s/releases/assets/%d" % (repo, assets[0]["id"])])
        except Fail as e:
            raise Fail("release %s: record.json cannot be downloaded: %s" % (tag, str(e)[-200:]))
    need(is_asset(raw, assets[0]), "release %s: what was downloaded is not its record.json: the size or the SHA-256 "
         "differs from the release listing" % tag)
    try:
        d = json.loads(raw.decode("utf-8"))
    except ValueError as e:                  # UnicodeDecodeError and JSONDecodeError are ValueErrors
        raise Fail("release %s: record.json cannot be read: %s" % (tag, e))
    need(isinstance(d, dict) and isinstance(d.get("source", {}), dict) and isinstance(d.get("export", {}), dict)
         and all(isinstance(d.get(k) or {}, dict) for k in ("total", "cost", "lines")),
         "release %s: record.json does not have the form of a record" % tag)
    need(d.get("record") == number and d.get("board", board) == board, "record.json of %s names another record" % tag)
    score, commit, sha = ranked_score(d, board), d.get("source", {}).get("commit"), d.get("export", {}).get("sha256")
    need(isinstance(score, int) and not isinstance(score, bool) and score > 0, "bad score in %s" % tag)
    need(isinstance(commit, str) and SHA_RE.match(commit), "bad commit in %s" % tag)
    need(isinstance(sha, str) and HEX64_RE.match(sha), "bad export hash in %s" % tag)
    tokens = d["source"].get("tokens")
    need(tokens is None or (type(tokens) is int and tokens > 0), "bad tokens in %s" % tag)
    need(tokens is not None or not (board in LINE_BOARDS and tokens_must_not_rise(board)), "%s has no tokens" % tag)
    entry = d.get("entry")
    need(entry is None or (isinstance(entry, int) and not isinstance(entry, bool) and 0 <= entry < 10 ** 6),
         "bad entry in %s" % tag)
    need(entry is not None or (isinstance(d.get("date"), str) and DATE_RE.fullmatch(d["date"])),
         "bad date in %s" % tag)
    if dest:
        with open(dest, "wb") as f:
            f.write(raw)
    created = rel.get("created_at")
    return {"board": board, "record": number, "score": score, "commit": commit, "export_sha256": sha,
            "has_export": any(x["name"] == EXPORT_ASSET for x in rel["assets"]), "tokens": tokens,
            "dir": d["source"].get("dir"), "date": d.get("date"), "entry": entry,
            "created": created if isinstance(created, str) and TIME_RE.fullmatch(created) else None}


def derive_entries(records):
    """Gives each record without an entry number (those published before the field existed) the
    number that it would have had: the records of all boards that have none are grouped by their
    commit (one commit is one submission), the groups are ordered by their earliest date, then by
    the time at which the earliest of their releases was created (only if every such record has
    that time: the release listing has it, the files of the page have it from published.txt),
    then by their first record (the smallest record number, and of those the first board in the
    order of the boards), and numbered from 0.  For the records published so far this gives entry
    N to the commit of main-N and axioms-N (N = 0 to 19), and 20 to that of main-0020.  A record
    with an entry number keeps it.  site/build.py applies the same rule to the files it reads
    (derive_entries there); the two must agree.  'records' is a list of dicts with board, record,
    date, commit, entry and created; the entries are filled in, and the list is returned."""
    order = list(BOARDS)
    without = [r for r in records if r["entry"] is None]
    timed = all(r.get("created") for r in without)
    groups = {}
    for r in without:
        groups.setdefault(r["commit"], []).append(r)

    def key(group):
        return (min(r["date"] for r in group), min(r["created"] for r in group) if timed else "",
                min((r["record"], order.index(r["board"])) for r in group))
    for number, group in enumerate(sorted(groups.values(), key=key)):
        for r in group:
            r["entry"] = number
    return records


def all_records(repo):
    """{board: its records, oldest first} for every board, each record with its entry number
    (derive_entries for those published without one)."""
    out = {board: read_records(repo, board) for board in BOARDS}
    derive_entries([r for board in BOARDS for r in out[board]])
    return out


def entry_for(repo, commit, history, stores=None):
    """The entry number of a submission: of the commit of the default branch that made it.

    The invariant: entry numbers count the submissions in the order in which they were merged.
    If P is a submission merged before C, then entry(C) = entry(P) + the number of submissions
    after P up to and including C (History.is_submission), whether or not any of them has been
    published.  So the number of a submission is settled when it is merged.  It does not depend on
    which of several runs publishes first, all boards of one commit get the same number, and
    nothing that is published later changes it.  A submission that never becomes a record keeps
    its number, and no other submission gets it: there is then a gap.

    Here P is the nearest submission before C that has a published record.  (Without any, the
    count starts at the first submission of the branch, which has entry 0.)  Every published
    record is then checked against the result: the entries must be in the order of the commits,
    and no other commit may have this one.  A published record of C itself settles the matter.
    stores: what all_records gives, if the caller has it already."""
    need(SHA_RE.match(commit), "not a full commit id")
    published = {}
    for board, records in (stores or all_records(repo)).items():
        for r in records:
            published.setdefault(r["commit"], set()).add(r["entry"])
    need(len(published.get(commit, ())) <= 1,
         "the published records of commit %s have different entry numbers" % commit[:12])
    if commit in published:
        return min(published[commit])
    need(commit in history.position, "%s is not a commit of the default branch" % commit[:12])
    need(history.is_submission(commit),
         "commit %s is not a submission, so it has no entry number: a submission changes a proof directory and "
         "exactly one file under submissions/ relative to its first parent (SETUP.md, section 8.3)" % commit[:12])
    at = history.position[commit]
    entry, count = None, 1
    for c in reversed(history.commits[:at]):
        if history.is_submission(c):
            if c in published:
                entry = max(published[c]) + count
                break
            count += 1
    if entry is None:
        entry = count - 1
    for c, entries in published.items():
        need(entry not in entries, "entry %d is already that of commit %s" % (entry, c[:12]))
        # (A record of a board that was seeded from history can sit on a commit that is not a
        # submission: tokens-0008 is on the commit that introduced its board, and has entry 8, which
        # is that of the commit of main-0008.)
        if c in history.position and history.is_submission(c):
            need((history.position[c] < at) == (max(entries) < entry),
                 "the entry numbers do not follow the order of the commits: %d for %s, %d for %s"
                 % (entry, commit[:12], max(entries), c[:12]))
    return entry


def read_records(repo, board, last=None, out_dir=None):
    """The records of one board, oldest first; only the last few if 'last' is given.  With
    out_dir, each record.json is written there (the directory only if there is a record)."""
    rels = record_releases(repo, board)
    if last:
        rels = rels[-last:]
    if out_dir and rels:
        os.makedirs(out_dir, exist_ok=True)
    download_records(repo, [rel for _, rel in rels])
    return [read_record(repo, board, n, rel, os.path.join(out_dir, "%04d.json" % n) if out_dir else None)
            for n, rel in rels]


def sync_records(repo, out):
    """Every record.json, as OUT/BOARD/NNNN.json (what site/build.py reads), and OUT/published.txt
    with the time at which the release of each record was created (created_at of the release
    listing), one line "BOARD-NNNN TIME" per record: the page needs it to number the records
    published without an entry number as derive_entries does.  A board without a record gets no
    directory: the page leaves it out.  Returns {board: its records, oldest first}."""
    stores, times = {}, []
    if out:
        os.makedirs(out, exist_ok=True)
    for board in BOARDS:
        records = read_records(repo, board, out_dir=os.path.join(out, board) if out else None)
        stores[board] = records
        times += ["%s %s\n" % (record_tag(board, r["record"]), r["created"]) for r in records if r["created"]]
        log("%s: %d record(s)" % (board, len(records)))
    if out and times:
        with open(os.path.join(out, "published.txt"), "w", encoding="utf-8") as f:
            f.write("".join(times))
    return stores


def cmd_records(a):
    """page.yml.  "ready" says whether some board has a record.  The page shows every board
    that has one and leaves out a board that has none yet (one that was just added).
    OUT/instructions.json has the checking costs, OUT/formatted.json the formatted lines (save_counts).  With
    --pending, OUT/pending.json lists the merged submissions that are not published yet
    (pending_entries).  If that fails, or takes longer than PENDING_SECONDS, the page is built
    without them: it then shows the records."""
    repo = repo_name()
    stores = sync_records(repo, a.out)
    if a.out:
        save_counts(repo, a.out)
    counts = {board: len(records) for board, records in stores.items()}
    if a.pending and any(counts.values()):
        need(a.out, "--pending needs --out")
        work = tempfile.mkdtemp(prefix="pending-", dir=os.environ.get("RUNNER_TEMP"))
        try:
            derive_entries([r for board in BOARDS for r in stores[board]])
            with time_limit(PENDING_SECONDS, "looking for them"):
                pending = pending_entries(repo, env("DEFAULT_BRANCH"), stores, work)
            if pending:
                write_json(os.path.join(a.out, "pending.json"), {"pending": pending})
        except PENDING_ERRORS + (OutOfTime,) as e:
            log("::warning::The page is built without the submissions that are being verified: "
                + "".join(ch if ch.isprintable() else "?" for ch in str(e))[:300])
        finally:
            shutil.rmtree(work, ignore_errors=True)
    set_outputs(count=sum(counts.values()), ready=any(counts.values()), **counts)


def cmd_stage_record(a):
    """record-board.yml: put the record that is about to be published next to all published ones,
    so that site/build.py --check --strict can refuse it before it becomes an immutable release."""
    repo = repo_name()
    d = read_json(os.path.join(a.work, "decision.json"))
    board, number = d["board"], d["record"]
    need(board in BOARDS, "unknown board")
    out = os.path.join(a.work, "records")
    stores = sync_records(repo, out)
    need(len(stores[board]) == number, "the record store changed while this run was in progress")
    with open(os.path.join(a.work, "record.json"), "rb") as f:
        raw = f.read()
    need(len(raw) <= MAX_RECORD_JSON, "record.json is too large")
    os.makedirs(os.path.join(out, board), exist_ok=True)
    with open(os.path.join(out, board, "%04d.json" % number), "wb") as f:
        f.write(raw)
    # A board without any record has no directory, and the page leaves it out.


# ---------------------------------------------------------------------------------------
# The verdict of judge/judge.py

VERDICT_STATES = ("record", "not-a-record", "invalid", "error")


def summarize_verdict(v, board=None):
    """The facts the workflows take from verdict.json (schema: judge/judge.py).  Anything
    unexpected is an error: a verdict this function does not understand is never a pass.

      status   record        valid, strictly below the threshold given to the judge (and by the
                             minimum improvement, if it holds for the pull request), and
                             accepted by every kernel: the only state that can be published
               not-a-record  valid as far as it was checked, but not small enough
               invalid       a rule is violated, a kernel rejected it, or a limit was exceeded
               error         the judge could not complete; says nothing about the submission
      score    the number ranked on the board that was judged (None if not computed)
      sha256   SHA-256 of the export, as read by the scorer and by the kernels
      largest  the largest score that would be a record (None if there is no threshold)
    """
    need(isinstance(v, dict) and v.get("schema") == 2, "verdict.json is not a verdict of schema 2")
    need(v.get("board") in BOARDS and board in (None, v["board"]), "verdict.json is about another board")
    status = v.get("verdict")
    need(status in VERDICT_STATES, "verdict.json has an unknown verdict")
    is_record = status == "record"
    need(v.get("record") is is_record and v.get("valid") is is_record, "verdict.json contradicts itself")
    score = v.get("score")
    need(score is None or (isinstance(score, int) and not isinstance(score, bool) and score > 0),
         "verdict.json has a bad score")
    sha = (v.get("export") or {}).get("sha256")
    need(sha is None or (isinstance(sha, str) and HEX64_RE.match(sha)), "verdict.json has a bad export hash")
    if is_record:
        kernels = v.get("kernels")
        need(score is not None and sha is not None, "verdict.json claims a record without score or export hash")
        need(isinstance(kernels, list) and kernels and all(isinstance(k, dict) and k.get("result") == "pass"
                                                           for k in kernels),
             "verdict.json claims a record without every kernel passing")
        need(v["board"] not in COST_BOARDS or v.get("instructions") == score,
             "verdict.json claims a record without a count of the instructions")
        need(v["board"] not in LINE_BOARDS or v.get("lines") == score, "verdict.json claims a record without a count of the lines")
    largest = v.get("largest_record")
    need(largest is None or (type(largest) is int and largest >= 0), "verdict.json has a bad largest_record")
    return {"status": status, "score": score, "sha256": sha, "largest": largest}


def load_verdict(work, board):
    path = os.path.join(work, "verdict", "verdict.json")
    if not os.path.isfile(path):
        return None
    return summarize_verdict(read_json(path, MIB), board)


# ---------------------------------------------------------------------------------------
# record.yml and record-board.yml

def today_utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")


def real_date(text):
    try:
        datetime.date.fromisoformat(text)
        return True
    except ValueError:
        return False


def merged_pull(repo, commit, retries=len(RETRY_DELAYS)):
    """The merged pull request that put this commit on the default branch, as the API lists it, or None."""
    try:
        prs = api("repos/%s/commits/%s/pulls?per_page=100" % (repo, commit), retries=retries)
    except Fail:
        return None
    merged = [p for p in prs if p.get("merged_at")]
    exact = [p for p in merged if p.get("merge_commit_sha") == commit]
    pick = exact or merged
    return pick[0] if pick else None


def merged_pull_request(repo, commit):
    """Its number, or ''."""
    pull = merged_pull(repo, commit)
    return pull["number"] if pull else ""


def record_inputs():
    """What this run of record.yml was asked to do, checked: {"dispatch", "publish", "ref", "date",
    "board", "expect"}.  A push publishes, today, for every board that it changed.  The inputs of
    a run by hand are in INPUT_*."""
    out = {"dispatch": env("GITHUB_EVENT_NAME") == "workflow_dispatch", "publish": True, "ref": "",
           "date": today_utc(), "board": "", "expect": ""}
    if not out["dispatch"]:
        return out
    out["publish"] = os.environ.get("INPUT_PUBLISH", "") == "true"
    out["ref"] = os.environ.get("INPUT_REF", "").strip()
    need(out["ref"] == "" or SHA_RE.match(out["ref"]), "ref must be a full 40-digit commit id")
    d = os.environ.get("INPUT_DATE", "").strip()
    if d:
        need(DATE_RE.match(d) and real_date(d), "date must be a date, as YYYY-MM-DD")
        need(d <= today_utc(), "date is in the future")
        out["date"] = d
    board = os.environ.get("INPUT_BOARD", "").strip() or "all"
    need(board in ("all", "both") or board in BOARDS,
         "board must be all or one of: %s" % ", ".join(BOARDS))             # "both": the name before tokens
    out["board"] = "" if board in ("all", "both") else board
    out["expect"] = os.environ.get("INPUT_EXPECT", "").strip()
    need(re.fullmatch(r"\d{0,4}", out["expect"]), "expect-record must be a number")
    need(not out["expect"] or out["board"], "expect-record needs a single board")
    return out


def cmd_plan_record(a):
    """record.yml, first job: the boards this run is responsible for, and for each of them the
    commit that is its submission.  It is found in the history of the default branch alone, so it
    does not depend on what other runs have published or are about to publish.

      push       the boards whose directory changed in the commits that were pushed (one commit, for a
                 merged pull request).  A board that is merely ahead of its record, because the
                 run of an earlier commit is still at work or has failed, is left to that run.
      by hand    with ref, a commit of the default branch: the boards which that commit changed, or
                 the one that was named.  Without ref: every board, or the one that was named,
                 as it is on the default branch now.  In all cases the commit of a board is the last
                 one, up to there, that changed its directory: a missing record is published from
                 the commit that merged it, with the metadata of that commit, although
                 other submissions have been merged since.

    What has to be done for each board (nothing, verify its record again, or publish a new one) is
    decided by plan-board, when it is the turn of that board."""
    repo = repo_name()
    sha = env("GITHUB_SHA")
    default_branch = env("DEFAULT_BRANCH")
    need(SHA_RE.match(sha), "GITHUB_SHA is not a commit id")
    need(env("GITHUB_REF") == "refs/heads/" + default_branch,
         "this workflow publishes records and must be run on %s" % default_branch)
    asked = record_inputs()
    history = fetch_history(repo, default_branch, os.path.join(os.environ.get("RUNNER_TEMP") or "/tmp", "history.git"), sha)
    boards = {}
    if not asked["dispatch"]:
        end = history.position[sha]
        start = history.position.get(os.environ.get("BEFORE", ""), end - 1)        # the tip before the push
        for commit in history.commits[(start if start < end else end - 1) + 1:end + 1]:
            for board in history.changed(commit):
                boards[board] = commit                 # the last one, should a push have several
    else:
        at, want = asked["ref"] or sha, [asked["board"]] if asked["board"] else list(BOARDS)
        need(at in history.position and history.position[at] <= history.position[sha],
             "%s is not a commit of %s" % (at[:12], default_branch))
        if asked["ref"] and not asked["board"]:
            want = history.changed(at)
            need(want, "commit %s changes no proof directory: name the commit that merged the submission, or a board"
                 % at[:12])
        for board in want:
            commit = history.last_change(board, at)
            if commit is None:
                log("::notice::%s: the commit has no %s/ Nothing to do." % (board, BOARDS[board]))
                continue
            boards[board] = commit
    for board in BOARDS:
        if board in boards:
            log("%s: %s/ is from commit %s" % (board, BOARDS[board], boards[board]))
    if not boards:
        log("::notice::No proof directory changed. Nothing to do.")
    set_outputs(boards=compact([{"board": b, "commit": boards[b]} for b in BOARDS if b in boards]),
                publish=asked["publish"], page=asked["publish"] and bool(boards))


def cmd_plan_board(a):
    """record-board.yml, first job: what the run has to do for the board BOARD at the commit
    COMMIT (from plan-record).  No other run works on the board when this job runs, so the
    current record, the next number and the score to beat are settled here.

      none       nothing: the directory is that of the current record (a push), say
      verify     the current record is built and checked again (by hand); nothing is published
      candidate  the commit may become the next record"""
    repo, board, commit = repo_name(), env("BOARD"), env("COMMIT")
    need(board in BOARDS, "unknown board")
    need(SHA_RE.match(commit), "COMMIT is not a full commit id")
    asked = record_inputs()
    dispatch, publish, date, expect = (asked[k] for k in ("dispatch", "publish", "date", "expect"))
    directory = BOARDS[board] + "/"
    tmp = os.environ.get("RUNNER_TEMP") or "/tmp"
    history = fetch_history(repo, env("DEFAULT_BRANCH"), os.path.join(tmp, "history.git"), commit)

    def nothing(text):
        log("::notice::%s: %s" % (board, text))
        set_outputs(mode="none", builds="[]")

    store = read_records(repo, board, last=2)
    cur = store[-1] if store else None
    nxt = cur["record"] + 1 if cur else 0
    beat = cur                                           # the record whose numbers must be beaten
    tree = history.trees(commit)[board]
    if tree is None:
        return nothing("the commit has no %s Nothing to do." % directory)
    if cur is None:
        # Nothing is published automatically before the first record of a board exists.
        if not (dispatch and publish):
            return nothing("no record yet. Publish the first one with a manual run (publish: true).")
        mode = "candidate"
    else:
        need(cur["commit"] in history.position, "%s is not on a commit of the default branch" % record_tag(board, cur["record"]))
        cur_tree = history.trees(cur["commit"])[board]
        if cur_tree is None and not dispatch:
            # The latest record of the board was published from a commit that has no directory of
            # the board (records 0 to 7 of tokens come from proof/ of the main records): its
            # records are still being seeded.  A push never makes a candidate of such a board.
            return nothing("record %d was published from a commit without %s (the board is being seeded). "
                           "Nothing is published by a push; run record.yml by hand once the seeding is complete."
                           % (cur["record"], directory))
        if tree == cur_tree:
            # The directory is the current record.  A push changes nothing; a manual run verifies
            # it again, against the score it had to beat when it was published.
            if not dispatch:
                return nothing("%s is identical to record %d. Nothing to do." % (directory, cur["record"]))
            mode, publish = "verify", False
            beat = store[0] if len(store) == 2 else None
        elif history.position[commit] < history.position[cur["commit"]]:
            for r in read_records(repo, board):
                if r["commit"] == commit:
                    return nothing("commit %s is record %d. Nothing to do." % (commit[:12], r["record"]))
            raise Fail("%s: record %d is from a later commit than %s, so this commit cannot become a record any more"
                       % (board, cur["record"], commit[:12]))
        else:
            mode = "candidate"
            need(cur["date"] is None or str(cur["date"]) <= date,
                 "%s: date is earlier than the date of the current record" % board)
            # The records of a board are published in the order of the commits.  Publishing this
            # one first would make it impossible to publish an earlier submission at all.  (Runs
            # wait for each other in the order in which they come, but GitHub does not promise it.)
            earlier = history.unpublished(board, cur, commit)
            earlier = [c for c in earlier if c != commit]
            if earlier and publish:
                text = ("an earlier submission to this leaderboard, commit %s, is on the default branch and has no "
                        "record" % earlier[0][:12])
                need(asked["ref"], "NOT PUBLISHED: %s: %s. Publish that one first and then run this again. To give it up "
                     "for good, run record.yml with board=%s, publish=true and ref=%s (SETUP.md, section 8.3)"
                     % (board, text, board, commit))
                log("::warning::%s: %s. It is passed over, because this commit was named." % (board, text))
    need(not (expect and mode == "candidate") or int(expect) == nxt,
         "%s: this would be record %d, not %s" % (board, nxt, expect))
    # A record is credited from the metadata of its commit: the one file under submissions/
    # that the commit adds or modifies relative to its first parent.  Verifying the current
    # record again publishes nothing and needs none.
    metadata = "parent" if mode == "candidate" else "none"
    entry = entry_for(repo, commit, history) if mode == "candidate" else ""
    # A board ranked by source tokens: its score is counted here, from git objects, and handed
    # to the judge; nothing about it is taken from the build.  (Its rules are checked by
    # judge/check_source.py in the build job and again in the publish job.)
    tokens = ""
    if board in TOKEN_BOARDS:
        src = os.path.join(tmp, "tokens.git")
        fetch_commit_objects(repo, commit, src, "none")
        report = token_report(src, commit, board, os.path.join(tmp, "tokens"))
        need(report["tokens"], "%s: the source tokens of %s cannot be counted: %s"
             % (board, directory, "".join(ch if ch.isprintable() else "?" for ch in report["problem"] or "none")))
        tokens = report["tokens"]
        log("%s: %s tokens in %s%s" % (board, number(tokens), directory,
                                       "" if report["ok"] else " (it breaks the rules of the board: %s)"
                                       % ", ".join("%s %d" % kv for kv in sorted(report["counts"].items()))))
    # A board ranked by lines: the publish job counts them from git objects, before it has the export.
    # Where the tokens of a record must not rise, the judge is told those of the record to beat.
    threshold = beat["score"] if beat else "none"        # what judge.py takes as --current-record
    current_tokens = beat["tokens"] if beat and board in LINE_BOARDS and tokens_must_not_rise(board) else ""
    log("%s: %s (record %d, threshold %s)" % (board, mode, nxt, threshold))
    builds = build_matrix({board: board}, "record-export", {board: metadata})
    set_outputs(mode=mode, publish=publish, next=nxt, threshold=threshold, date=date, metadata=metadata, tokens=tokens,
                counter=board in COST_BOARDS, lines=board in LINE_BOARDS, current_tokens=current_tokens, entry=entry,
                pull_request=merged_pull_request(repo, commit), dir=BOARDS[board],
                artifact=builds[0]["artifact"], builds=compact(builds))


def cmd_decide(a):
    """What to do with the verdict of one board.  Exits with an error unless the outcome is one
    of: the current record verified again; nothing new; a new record."""
    repo = repo_name()
    board, mode, publish, nxt = env("BOARD"), env("MODE"), env("PUBLISH") == "true", int(env("NEXT"))
    need(board in BOARDS, "unknown board")
    entry = os.environ.get("ENTRY", "")
    need(entry == "" or re.fullmatch(r"\d{1,6}", entry), "ENTRY must be a number")
    proof_sha = env("PROOF_SHA")
    art = read_json(os.path.join(a.work, "artifact", "artifact.json"))
    v = load_verdict(a.work, board)
    need(v is not None, "the judge produced no verdict")
    need(v["sha256"] in (None, art["export_sha256"]), "the verdict is about a different export")
    need(v["status"] != "error", "the judge could not complete; run the workflow again")
    store = read_records(repo, board, last=1)
    cur = store[-1] if store else None
    need((cur["record"] + 1 if cur else 0) == nxt, "the record store changed while this run was in progress")
    log("%s: verdict %s, score %s" % (board, v["status"], v["score"]))

    if mode == "verify":
        need(v["status"] == "record", "RE-VERIFICATION FAILED: the judge no longer accepts the current record")
        tag, same = record_tag(board, cur["record"]), art["export_sha256"] == cur["export_sha256"]
        if board in COST_BOARDS:                 # two counts of one export are not equal
            need(same, "RE-VERIFICATION FAILED: the build no longer reproduces the export of %s" % tag)
            need(1000 * abs(v["score"] - cur["score"]) <= COUNT_TOLERANCE * cur["score"],
                 "RE-VERIFICATION FAILED: same export, but this run counted %d instructions, and %s has %d: they differ "
                 "by more than %s" % (v["score"], tag, cur["score"], improvement.minimum({"thousandths": COUNT_TOLERANCE})))
            log("::notice::%s verified again: same export, score %d (counted now: %d)." % (tag, cur["score"], v["score"]))
            return set_outputs(action="none")
        need(same and v["score"] == cur["score"],
             "RE-VERIFICATION FAILED: the build no longer reproduces the export of %s" % tag)
        log("::notice::%s verified again: same export, score %d." % (tag, cur["score"]))
        return set_outputs(action="none")
    # Here the directory differs from the tree of the current record (otherwise the mode would be
    # "verify" or the run would have had nothing to do).  If it nevertheless gives the same number
    # (a change of comments, say), nothing can be published, and the directory on the default
    # branch is no longer the record: the judge refuses every submission to this board until it
    # is restored.  That must not look like a success.  On a board ranked by numbers of the export
    # the same export means the same number, and on a board ranked by the checking cost the same proof,
    # whatever this count of it says.  On a board ranked by source tokens, or by lines, a smaller source
    # may well give the same export (a pair of parentheses less), so there the count decides.
    restore = ("Restore the directory to the tree of that record (SETUP.md, section 8.3); until then submissions "
               "to this leaderboard are refused")
    if board in SOURCE_BOARDS:
        need(not (cur and v["score"] is not None and v["score"] >= cur["score"]),
             "NOT PUBLISHED: %s on the default branch differs from %s but does not have fewer %s (%s, record %s). %s"
             % (BOARDS[board] + "/", record_tag(board, cur["record"]) if cur else "its record",
                "tokens" if board in TOKEN_BOARDS else "lines", v["score"], cur["score"] if cur else "", restore))
    else:
        need(not (cur and art["export_sha256"] == cur["export_sha256"]),
             "NOT PUBLISHED: %s on the default branch differs from %s but gives the same export. %s"
             % (BOARDS[board] + "/", record_tag(board, cur["record"]) if cur else "its record", restore))
    need(v["status"] == "record",
         "NOT PUBLISHED: %s on the default branch is not a record (verdict: %s)" % (BOARDS[board] + "/", v["status"]))
    # Strictly smaller is enough here.  The judge applied the minimum improvement (RULES.md, section 7)
    # before the merge: a pull request that improves the record by too little has a failing status and
    # cannot be merged.
    need(cur is None or v["score"] < cur["score"],
         "NOT PUBLISHED: score %d is not smaller than the current record %d" % (v["score"], cur["score"] if cur else 0))
    tag = record_tag(board, nxt)
    if not publish:
        log("::notice::Valid, score %d: would be %s. Run again with publish: true to publish it." % (v["score"], tag))
        return set_outputs(action="none")
    need(entry != "", "NOT PUBLISHED: the plan gave no entry number for this record")
    write_json(os.path.join(a.work, "decision.json"),
               {"board": board, "record": nxt, "tag": tag, "commit": proof_sha, "score": v["score"],
                "previous_score": cur["score"] if cur else None, "entry": int(entry),
                "export_sha256": art["export_sha256"], "export_bytes": art["export_bytes"]})
    set_outputs(action="publish", tag=tag,
                export_url="https://github.com/%s/releases/download/%s/export.ndjson.zst" % (repo, tag))


def cmd_publish(a):
    repo = repo_name()
    d = read_json(os.path.join(a.work, "decision.json"))
    board, tag, commit = d["board"], d["tag"], d["commit"]
    need(board in BOARDS and tag == record_tag(board, d["record"]), "bad decision")
    files = {"record.json": os.path.join(a.work, "record.json"),
             "export.ndjson.zst": os.path.join(a.work, "export.ndjson.zst"),
             "verdict.json": os.path.join(a.work, "verdict", "verdict.json")}
    for name, path in files.items():
        need(os.path.isfile(path), "%s is missing" % name)
    zst_bytes = os.path.getsize(files["export.ndjson.zst"])
    need(zst_bytes < 2 * GIB, "the compressed export is too large for a release asset")
    need(os.path.getsize(files["record.json"]) <= MAX_RECORD_JSON, "record.json is too large")

    # The record must say what this run established, whatever wrote it.
    rec = read_json(files["record.json"])
    need(rec.get("board") == board, "record.json: wrong board")
    need(rec.get("record") == d["record"] and ranked_score(rec, board) == d["score"],
         "record.json: wrong record or score")
    need(rec.get("source", {}).get("commit") == commit, "record.json: wrong commit")
    need(type(rec.get("entry")) is int and rec["entry"] == d.get("entry"), "record.json: wrong entry number")
    # The entry number again, from the history and the records as they are now.  Records of other
    # boards may have been published since the plan; they cannot change it (entry_for).
    history = fetch_history(repo, env("DEFAULT_BRANCH"), os.path.join(a.work, "history.git"), commit)
    need(entry_for(repo, commit, history) == d["entry"], "the entry number is not that of the commit")
    ex = rec.get("export", {})
    need(ex.get("sha256") == d["export_sha256"] and ex.get("bytes") == d["export_bytes"],
         "record.json: wrong export hash or size")
    need(ex.get("zst_bytes") == zst_bytes, "record.json: wrong compressed size")

    releases = api_pages("repos/%s/releases" % repo)
    need(not any(r["tag_name"] == tag and not r.get("draft") for r in releases), "%s already exists" % tag)
    need(len(record_releases(repo, board)) == d["record"], "the record store changed while this run was in progress")
    for r in releases:                                     # left over from a run that died while uploading
        if r["tag_name"] == tag and r.get("draft"):
            api("repos/%s/releases/%d" % (repo, r["id"]), method="DELETE")

    notes = os.path.join(a.work, "release-notes.md")
    prev = d.get("previous_score")
    with open(notes, "w", encoding="utf-8") as f:
        f.write("FLT speedrun, %s, record %d: **%s %s**%s.\n\n"
                "Proof: commit %s, directory %s. The assets are the leaderboard entry (record.json), "
                "the export that was scored and checked (export.ndjson.zst; SHA-256 of the "
                "uncompressed file: %s) and the judge's verdict (verdict.json).\n"
                % (BOARD_NAMES[board], d["record"], format(d["score"], ","), unit(board),
                   " (previous record: %s)" % format(prev, ",") if prev else "", commit, BOARDS[board] + "/",
                   d["export_sha256"]))
    # gh creates a draft, uploads the assets and then publishes: the order an immutable
    # release needs.  The tag is created by GitHub on the commit when the release is published.
    gh(["release", "create", tag, "--repo", repo, "--target", commit,
        "--title", "%s, record %d: %s %s" % (BOARD_NAMES[board], d["record"], format(d["score"], ","), unit(board)),
        "--notes-file", notes] + [files[n] for n in RECORD_ASSETS], retries=0)
    rel = api("repos/%s/releases/tags/%s" % (repo, tag))
    need(not rel.get("draft") and sorted(x["name"] for x in rel["assets"]) == sorted(RECORD_ASSETS),
         "the release was created but is incomplete; check it by hand")
    ref = api("repos/%s/git/ref/tags/%s" % (repo, tag))
    need(ref["object"]["sha"] == commit, "the tag does not point at the record's commit")
    if not rel.get("immutable"):
        log("::warning::%s is not an immutable release. Enable release immutability (SETUP.md, section 1)." % tag)
    log("::notice::Published %s: %d %s." % (tag, d["score"], unit(board)))
    set_outputs(published=True, tag=tag)


# ---------------------------------------------------------------------------------------
# page.yml: the merged submissions that have no record yet
#
# Everything here is worked out when the page is built, from the default branch, the releases and
# the runs of record.yml.  Nothing is stored, so there is nothing to clean up, and the page is
# right whichever run builds it.

MAX_PENDING = 3                     # shown for each board (the newest)
# What may go wrong while they are looked for: it is reported, and the page is built without.
PENDING_ERRORS = (Fail, OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError)
# How long that may take in all.  It needs about 20 seconds, and the job that builds the page may
# take 15 minutes, during which no other page can be deployed.
PENDING_SECONDS = 240


class OutOfTime(Exception):
    """time_limit.  Not one of PENDING_ERRORS, which pending_entries catches for one entry or one
    fact: when the time is up, all of it ends."""


@contextlib.contextmanager
def time_limit(seconds, what):
    """Ends what is done inside after so many seconds with OutOfTime.  A program that is running then
    (git, gh, the counter) is killed: subprocess.run does that when it is interrupted."""
    def expired(signum, frame):
        raise OutOfTime("%s took more than %s seconds" % (what, seconds))

    before = signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, before)
RUN_WORKFLOW = "record.yml"
# The names of jobs in record.yml and record-board.yml, as the API lists them ("caller / called").
PLAN_JOB = "Plan"
BOARD_PLAN_JOB = "Record (%s) / Plan"
BOARD_PUBLISH_JOB = "Record (%s) / Verify and publish"
# The title of a run by hand (run-name in record.yml): board, commit or "head", publish or not.
BY_HAND_RE = re.compile(r"Record run by hand: board (all|both|%s), commit (head|[0-9a-f]{40}), publish (true|false)"
                        % "|".join(re.escape(b) for b in BOARDS))
# The description of a status that says success (verdict_outcome): "Valid: main 90 (record 100); ...",
# or, if that is too long for GitHub, "Valid: main 90 < 100; ..."
_NUMBER = r"[1-9][0-9]{0,2}(?:,[0-9]{3})*"
_JUDGED = r"(%s) (%s) (?:\(record (%s)\)|< (%s))" % ("|".join(re.escape(b) for b in BOARDS), _NUMBER, _NUMBER, _NUMBER)
JUDGED_PART_RE = re.compile(_JUDGED)


def judged_scores(description):
    """{board: (score, the record it was compared with)} from the description of a success of our own
    status.  Anything that is not exactly of the form that verdict_outcome writes gives {}."""
    if not isinstance(description, str) or not description.startswith("Valid: "):
        return {}
    out = {}
    for part in description[len("Valid: "):].split("; "):
        m = JUDGED_PART_RE.fullmatch(part)
        if m is None or m.group(1) in out:
            return {}
        out[m.group(1)] = tuple(int(n.replace(",", "")) for n in (m.group(2), m.group(3) or m.group(4)))
    return out


def judged_score(repo, history, commit, board, pull):
    """The score that the judge reported for the board before the merge, or None.  It is read from
    the status "FLTspeedrun judge" on the head of the merged pull request: the newest one, which must
    be a success by github-actions[bot] that names exactly the boards that the commit changed.
    The head must have the directory that was merged.  Nothing that the contestant wrote is read."""
    head = ((pull or {}).get("head") or {}).get("sha")
    if not isinstance(head, str) or not SHA_RE.match(head):
        return None
    if tree_ids_api(repo, head)[board] != history.trees(commit)[board]:
        return None
    ours = [s for s in api("repos/%s/commits/%s/statuses?per_page=100" % (repo, head), retries=1)       # newest first
            if s.get("context") == STATUS_CONTEXT]
    if not ours or ours[0].get("state") != "success" or (ours[0].get("creator") or {}).get("login") != BOT_LOGIN:
        return None
    scores = judged_scores(ours[0].get("description"))
    if sorted(scores) != sorted(history.changed(commit)):
        return None
    score, record = scores[board]
    return score if score < record else None


def counted_tokens(repo, commit, board, work):
    """The source tokens of the directory of the board, counted as for the record, or None."""
    git_dir = os.path.join(work, "files.git")
    problem = fetch_board_files(repo, commit, board, git_dir)
    return None if problem else token_report(git_dir, commit, board, os.path.join(work, "flttokens"))["tokens"]


def submission_metadata(repo, history, commit):
    """(submitter, [models], summary) of a submission, through the checks that the text of a
    published record goes through (judge/make_record.py).  A Fail if anything is not as it must be."""
    path = history.metadata(commit)
    rc, out, _ = git(history.git_dir, "rev-parse", "--verify", "--quiet", "%s:%s" % (commit, path))
    need(rc == 0 and SHA_RE.match(out), "no metadata file")
    blob = api("repos/%s/git/blobs/%s" % (repo, out), retries=1)
    need(blob.get("encoding") == "base64" and type(blob.get("size")) is int and blob["size"] <= MAX_RECORD_JSON,
         "the metadata file cannot be read")
    d = json.loads(base64.b64decode(blob["content"]).decode("utf-8"))
    sys.path.insert(0, JUDGE_DIR)
    try:
        import make_record
    finally:
        sys.path.remove(JUDGE_DIR)
    try:
        need(isinstance(d, dict) and isinstance(d.get("models"), list) and len(d["models"]) <= make_record.MAX_MODELS,
             "the metadata file does not have the form of one")
        return (make_record.text(d.get("submitter"), "submitter", "submitter"),
                [make_record.text(m, "model", "models") for m in d["models"]],
                make_record.text(d.get("summary"), "summary", "summary"))
    except make_record.Refuse as e:
        raise Fail(str(e))


def record_runs(repo):
    """The latest runs of record.yml, newest first, or None if they cannot be read.  (Reading them
    needs no permission in a public repository, so the job that builds the page has none for it.)"""
    try:
        return api("repos/%s/actions/workflows/%s/runs?per_page=100" % (repo, RUN_WORKFLOW), retries=1)["workflow_runs"]
    except (Fail, KeyError, TypeError) as e:
        log("::notice::The runs of %s cannot be read: %s" % (RUN_WORKFLOW, str(e)[-200:]))
        return None


def run_concerns(run, history, board, commit):
    """Whether a run of record.yml is there to publish the commit on the board."""
    head = run.get("head_sha")
    if run.get("event") == "push":
        return head == commit
    m = BY_HAND_RE.fullmatch(run.get("display_title") or "")
    if m is None or m.group(3) != "true" or m.group(1) not in ("all", "both", board):
        return False
    at = head if m.group(2) == "head" else m.group(2)
    return at in history.position and history.last_change(board, at) == commit


def verification(repo, history, runs, board, commit):
    """How the verification of a merged submission stands on one board:

      verifying   a run is there to publish it and has not finished with this board
      failed      the runs that were there to publish it have ended, or have finished with this board,
                  and there is no record
      merged      no such run is known (it has not started yet, or the runs cannot be read)"""
    mine = [r for r in runs or [] if run_concerns(r, history, board, commit)]
    for run in mine:
        if run.get("status") == "completed":
            continue
        jobs = {j.get("name"): j for j in api("repos/%s/actions/runs/%d/jobs?per_page=100" % (repo, run["id"]),
                                               retries=1)["jobs"]}
        publish = jobs.get(BOARD_PUBLISH_JOB % board) or {}
        ended = publish.get("status") == "completed" and publish.get("conclusion") != "success"
        for name in (PLAN_JOB, BOARD_PLAN_JOB % board):
            j = jobs.get(name) or {}
            ended = ended or (j.get("status") == "completed" and j.get("conclusion") != "success")
        # (A job that waits is not listed yet.  If the publish job has just succeeded, the
        # release is there, and the page is built again in a moment.)
        if not ended:
            return "verifying"
    return "failed" if mine else "merged"


def pending_entries(repo, branch, stores, work):
    """The merged submissions that have no record yet, for site/build.py: for each board whose
    directory on the default branch is not that of its latest record, the submissions that
    changed it since (History.unpublished), oldest first.  Each has

      board, dir, commit, date (of the merge), state (see verification)
      entry                       its entry number, which is settled by the merge (entry_for)
      submitter, models, summary  from its metadata file
      pr                          the number of its pull request
      score                       the number that the board ranks, as the judge reported it before
                                  the merge (judged_score); on a board ranked by source tokens it is counted

    What cannot be established is null.  A score that is not below the current record is left out."""
    history = fetch_history(repo, branch, os.path.join(work, "history.git"))
    found = []
    for board in BOARDS:
        cur = stores[board][-1] if stores.get(board) else None
        if cur is None or cur["commit"] not in history.position or history.trees(cur["commit"])[board] is None:
            continue                                      # no record, or a board that is being seeded
        found += [(board, cur, commit) for commit in history.unpublished(board, cur)[-MAX_PENDING:]]
    if not found:
        return []
    runs, pulls, out = record_runs(repo), {}, []

    def attempt(what, fn, *args):
        try:
            return fn(*args)
        except PENDING_ERRORS as e:
            log("::notice::%s, commit %s: %s cannot be established: %s"
                % (board, commit[:12], what, "".join(ch if ch.isprintable() else "?" for ch in str(e))[-200:]))
            return None

    for k, (board, cur, commit) in enumerate(found):
        if commit not in pulls:
            pulls[commit] = merged_pull(repo, commit, retries=1)
        pull = pulls[commit]
        submitter, models, summary = attempt("the metadata", submission_metadata, repo, history, commit) or (None, None, None)
        if board in TOKEN_BOARDS:
            score = attempt("the score", counted_tokens, repo, commit, board, os.path.join(work, "count%d" % k))
        else:
            score = attempt("the score", judged_score, repo, history, commit, board, pull)
        rc, when, _ = git(history.git_dir, "log", "-1", "--format=%ct", commit)
        need(rc == 0 and when.isdigit(), "cannot read the date of %s" % commit[:12])
        out.append({"board": board, "commit": commit, "dir": BOARDS[board],
                    "date": datetime.datetime.fromtimestamp(int(when), datetime.timezone.utc).strftime("%Y-%m-%d"),
                    "state": attempt("its verification", verification, repo, history, runs, board, commit) or "merged",
                    "entry": attempt("the entry number", entry_for, repo, commit, history, stores),
                    "pr": pull["number"] if pull else None, "submitter": submitter, "models": models, "summary": summary,
                    "score": score if score is not None and score < cur["score"] else None})
        log("%s: commit %s is not published: %s" % (board, commit[:12], compact(
            {k: v for k, v in out[-1].items() if k in ("state", "entry", "pr", "score")})))
    return out


# ---------------------------------------------------------------------------------------
# cost.yml and page.yml: the checking cost of an export, which is the number of instructions that
# Lean's kernel executes to check it
#
# On the boards ranked by it (COST_BOARDS) the judge counts it, and it is in the record.  For the
# records of the other boards it is for information, and is counted after a record is published.  So
# it is not in the release: these counts are in one file on a branch of its own, by the SHA-256 of
# the export.  site/build.py defines the form of the file.  The jobs that count run a kernel on files
# that strangers wrote, so what they hand over is read as data: it is one number, or nothing.

COUNTS_BRANCH = "checking-cost"
COUNTS_FILE = "instructions.json"
COUNT_RANGE = (10 ** 9, 10 ** 15)   # what is plausible; records so far: 10^12 to 2 * 10^13
MAX_COUNT_JSON = 1024               # what one job hands over
MAX_COUNTED = 40                    # exports in one run (GitHub allows 256 jobs in a matrix)
COUNT_ARTIFACT = "count-%s"         # cost.yml uploads one for each export, named by its SHA-256


def fetch_counts(repo, name=COUNTS_FILE, retries=len(RETRY_DELAYS)):
    """(contents, blob id) of a file of counts, as its branch has it now."""
    try:
        d = api("repos/%s/contents/%s?ref=%s" % (repo, name, COUNTS_BRANCH), retries=retries)
    except Fail as e:
        if "HTTP 404" in str(e):
            raise Missing("there is no %s on the branch %s (SETUP.md, section %s)"
                          % (name, COUNTS_BRANCH, "8.10" if name == COUNTS_FILE else "8.12"))
        raise
    need(isinstance(d, dict) and d.get("encoding") == "base64" and SHA_RE.match(d.get("sha") or ""),
         "%s on the branch %s cannot be read" % (name, COUNTS_BRANCH))
    return base64.b64decode(d["content"]), d["sha"]


def save_counts(repo, out):
    """OUT/instructions.json and OUT/formatted.json, the counts for site/build.py, which checks them.
    Without one of them the page leaves out what it has, so a failure is reported and stops nothing.
    There is no formatted.json until a maintainer adds it, and that is not worth a warning."""
    for name, what in ((COUNTS_FILE, "the checking cost"), (FORMATTED_FILE, "the formatted lines")):
        try:
            raw, _ = fetch_counts(repo, name, retries=1)
            with open(os.path.join(out, name), "wb") as f:
                f.write(raw)
        except PENDING_ERRORS as e:
            quiet = name == FORMATTED_FILE and isinstance(e, Missing)
            log(("%s: " % what if quiet else "::warning::The page is built without %s: " % what)
                + "".join(ch if ch.isprintable() else "?" for ch in str(e))[:300])


def parse_counts(raw):
    """The file of counts as a dict.  The check is that of site/build.py (read_instructions), so
    that nothing is stored that the page would refuse.  Counts of another version of Lean than the
    judge's cannot be compared with new ones, so they are refused as well."""
    sys.path.insert(0, SITE_DIR)
    try:
        import build
    finally:
        sys.path.remove(SITE_DIR)
    with tempfile.TemporaryDirectory(prefix="counts-", dir=os.environ.get("RUNNER_TEMP")) as tmp:
        path = build.Path(tmp, COUNTS_FILE)
        path.write_bytes(raw)
        try:
            counts = build.read_instructions(path)
        except build.BuildError as e:
            raise Fail("on the branch %s: %s" % (COUNTS_BRANCH, e))
    lean = read_json(os.path.join(JUDGE_DIR, "config.json"))["judging"]["lean_version"]
    need(counts.lean == lean, "the counts are those of Lean %s, but the judge has Lean %s "
         "(SETUP.md, section 8.10)" % (counts.lean, lean))
    return json.loads(raw.decode("utf-8"))


def recorded_counts(repo):
    """{SHA-256 of an export: its count} from the record.json of the boards ranked by the count.  The
    page takes them from there, so they are not in the file as well."""
    return {r["export_sha256"]: r["score"] for board in COST_BOARDS for r in read_records(repo, board)}


def cmd_cost_plan(a):
    """cost.yml, first job: the exports of published records that have no count, neither in the file
    nor in a record, each with a release that has the file of the export.  (Records 0 to 8 of tokens
    have none, but main has the same exports.)  ONLY, from a run by hand, names one export.  It is
    counted even if it has a count, as a check: cost-store does not change a count that exists.
    Counts of two versions of Lean cannot be compared, and the kernel of one cannot read the exports of
    the other.  So the exports of a board whose base has another judging toolchain are left out."""
    repo, only = repo_name(), os.environ.get("ONLY", "").strip()
    need(only == "" or HEX64_RE.match(only),
         "only must be the SHA-256 of an export, 64 lowercase hexadecimal digits")
    counted = {**parse_counts(fetch_counts(repo)[0])["exports"], **recorded_counts(repo)}
    exports = {}
    config = read_json(os.path.join(JUDGE_DIR, "config.json"))
    for board in BOARDS:
        if for_board(config, board)["judging"]["toolchain"] != config["judging"]["toolchain"]:
            continue
        for r in read_records(repo, board):
            if r["has_export"]:
                exports.setdefault(r["export_sha256"], record_tag(board, r["record"]))
    need(only == "" or only in exports, "no release of a record has this export")
    todo = [{"sha": sha, "tag": tag} for sha, tag in exports.items()
            if (sha == only if only else sha not in counted)]
    log("%d export(s) of published records, %d to count" % (len(exports), len(todo)))
    for x in todo[:MAX_COUNTED]:
        log("  %s  %s" % (x["sha"], x["tag"]))
    if len(todo) > MAX_COUNTED:
        log("::notice::This run counts %d of them. Run the workflow again for the others."
            % MAX_COUNTED)
    set_outputs(exports=compact(todo[:MAX_COUNTED]))


def cmd_cost_export(a):
    """cost.yml, a job that counts: the export of one release, under the limits that the judge has
    for it, and only if it is the one that the plan named.  Releases are public: no token."""
    need(RECORD_TAG_RE.match(a.tag) and HEX64_RE.match(a.sha), "bad release tag or SHA-256")
    os.makedirs(a.out, exist_ok=True)
    zst = os.path.join(a.out, EXPORT_ASSET)
    fetch_url("%s%s/releases/download/%s/%s" % (GIT_HOST, repo_name(), a.tag, EXPORT_ASSET), zst,
              MAX_ARTIFACT_ZIP)
    size, sha = zstd_decompress(zst, os.path.join(a.out, "export.ndjson"),
                                int(read_json(a.config)["export"]["max_bytes"]))
    os.unlink(zst)
    need(sha == a.sha, "the export of %s does not have the SHA-256 of its record" % a.tag)
    log("export: %d bytes, sha256 %s" % (size, sha))


def handed_over(raw):
    """The number that a job hands over: {"instructions": N, "accepted": true}, and nothing else."""
    try:
        d = json.loads(raw.decode("utf-8"))
    except (ValueError, RecursionError):
        raise Fail("not valid JSON")
    need(isinstance(d, dict) and sorted(d) == ["accepted", "instructions"]
         and d["accepted"] is True, "not a count of an accepted export")
    n = d["instructions"]
    need(type(n) is int and COUNT_RANGE[0] <= n <= COUNT_RANGE[1], "not a plausible count")
    return n


def store_counts(repo, counts, message, name=COUNTS_FILE):
    """Adds the counts {SHA-256: number}, or {tag: count} for formatted.json, to the file on the
    branch, except where it has one already.  Says whether something was added.

    GitHub replaces the file only if it is still the one that was read ("sha"), and only if the
    branch did not move during the call: cost.yml and formatted.yml write to the same branch, each
    to its own file.  In both cases it answers HTTP 409.  Then the file is read again and the counts
    are added to what it says then, so nothing is lost.  The branch is never created here."""
    parse, key, dump = ((parse_counts, "exports", lambda d: (json.dumps(d, indent=1) + "\n").encode("utf-8"))
                        if name == COUNTS_FILE else (parse_formatted, "records", dump_formatted))
    tried = False
    for delay in RETRY_DELAYS + (None,):
        raw, blob = fetch_counts(repo, name)
        d = parse(raw)
        new = {k: n for k, n in counts.items() if k not in d[key]}
        if not new:
            return tried            # True: an attempt that seemed to fail did store them
        d[key] = dict(sorted({**d[key], **new}.items()))
        raw = dump(d)
        parse(raw)
        tried = True
        try:
            api("repos/%s/contents/%s" % (repo, name), method="PUT",
                body={"message": message, "branch": COUNTS_BRANCH, "sha": blob,
                      "content": base64.b64encode(raw).decode("ascii")})
            return True
        except Fail as e:
            if "HTTP 409" not in str(e) or delay is None:
                raise
            log("the branch %s has changed; reading it again" % COUNTS_BRANCH)
            time.sleep(delay)


def cmd_cost_store(a):
    """cost.yml, the job that may write: the counts of the exports that the plan named (EXPORTS),
    each from the artifact of its own job.  A job that failed left none.  An unusable one is an
    error, but only after the others are stored."""
    repo, run_id = repo_name(), int(env("GITHUB_RUN_ID"))
    counts, tags, bad = {}, [], []
    for x in json.loads(env("EXPORTS")):
        sha, tag = x["sha"], x["tag"]
        need(HEX64_RE.match(sha) and RECORD_TAG_RE.match(tag), "the plan is damaged")
        try:
            files = read_artifact_members(repo, run_id, COUNT_ARTIFACT % sha,
                                          {"result.json": MAX_COUNT_JSON}, a.work)
            if files is None:
                log("::warning::%s: no count, because its job did not finish" % tag)
                continue
            counts[sha] = handed_over(files.get("result.json", b""))
        except Fail as e:
            bad.append("%s: %s" % (tag, e))
            continue
        tags.append(tag)
        log("%s: %s instructions (%s)" % (tag, number(counts[sha]), sha))
    recorded = recorded_counts(repo)
    before = {**parse_counts(fetch_counts(repo)[0])["exports"], **recorded}
    for sha, n in counts.items():
        if sha in before:
            log("::notice::%s has the count %s already, which stays. This run counted %s."
                % (sha, number(before[sha]), number(n)))
    counts = {sha: n for sha, n in counts.items() if sha not in recorded}
    set_outputs(stored=store_counts(repo, counts, "Checking cost of " + ", ".join(tags)))
    need(not bad, "unusable counts: " + "; ".join(bad))


# formatted.yml and page.yml: the lines of a proof in the layout of the board "lines"
#
# The judge counts them for that board, and they are in its records.  For the records of the other
# boards they are for information, and are counted after a record is published, by the counter of
# judge/lines/open/.  The counts are in formatted.json, next to instructions.json, by the tag of the
# record.  The counter runs code of the proof, so a proof can make its own numbers wrong.  It cannot
# reach those of another record: each has a job of its own, and only the numbers for the tag that was
# planned for this job are taken from it.

FORMATTED_FILE = "formatted.json"
FORMATTED_COUNTER = "fltlines-open 1"          # NAME in judge/lines/open/measure.py
FORMATTED_BOARDS = [b for b in BOARDS if b not in LINE_BOARDS]
FORMATTED_LIMITS = {"lines": (1, 10 ** 7), "own": (0, 10 ** 5)}      # what is plausible
FORMATTED_ARTIFACT = "formatted-%s"            # formatted.yml uploads one for each record


def formatted_board(tag):
    """The board of the tag of a record whose lines the workflow counts, or None."""
    m = RECORD_TAG_RE.fullmatch(tag) if isinstance(tag, str) else None
    return m.group(1) if m and m.group(1) in FORMATTED_BOARDS else None


def is_formatted_count(x):
    """Whether x is {"lines": N, "own": K} with plausible numbers."""
    return isinstance(x, dict) and set(x) == set(FORMATTED_LIMITS) and all(
        type(x[k]) is int and low <= x[k] <= high for k, (low, high) in FORMATTED_LIMITS.items())


def parse_formatted(raw):
    """The file of the formatted lines as a dict.  Numbers of another version of Lean or of another
    counter cannot be compared with new ones, so such a file is refused."""
    def once(pairs):
        need(len(dict(pairs)) == len(pairs), "%s has a key twice" % FORMATTED_FILE)
        return dict(pairs)
    try:
        d = json.loads(raw.decode("utf-8"), object_pairs_hook=once)
    except (ValueError, RecursionError) as e:
        raise Fail("%s on the branch %s is not valid JSON: %s" % (FORMATTED_FILE, COUNTS_BRANCH, e))
    need(isinstance(d, dict) and set(d) == {"lean", "counter", "unit", "records"} and isinstance(d["records"], dict),
         "%s does not have the keys lean, counter, unit and records" % FORMATTED_FILE)
    lean = for_board(read_json(os.path.join(JUDGE_DIR, "config.json")), LINE_BOARDS[0])["build"]["lean_version"]
    want = {"lean": lean, "counter": FORMATTED_COUNTER, "unit": "lines"}
    need(all(d[k] == v for k, v in want.items()), "%s has other counts than those of %s with Lean %s "
         "(SETUP.md, section 8.12)" % (FORMATTED_FILE, FORMATTED_COUNTER, lean))
    for tag, x in d["records"].items():
        need(formatted_board(tag) and is_formatted_count(x), "%s: records.%s is not a count of a record" % (FORMATTED_FILE, tag))
    return d


def dump_formatted(d):
    """The text of the file: one line for each record, in the order of the tags."""
    head = ["{"] + [' "%s": %s,' % (k, json.dumps(d[k])) for k in ("lean", "counter", "unit")] + [' "records": {']
    lines = ['  "%s": {"lines": %d, "own": %d}' % (tag, x["lines"], x["own"]) for tag, x in sorted(d["records"].items())]
    return ("\n".join(head + [",\n".join(lines), " }", "}"]) + "\n").encode("utf-8")


def cmd_formatted_plan(a):
    """formatted.yml, first job: the records without a count, with the commit and the proof directory that
    each record names.  That is not always the directory of its board: records 0 to 7 of tokens have
    their files in proof/, and records 0 to 12 of cost in proof-axioms/.  Without the file nothing is
    counted.  ONLY, from a run by hand, names one record.  It is counted even if it has a count, as a
    check: formatted-store does not change a count that exists."""
    repo, only = repo_name(), os.environ.get("ONLY", "").strip()
    need(only == "" or formatted_board(only), "only must be the tag of a record, such as tokens-0043; those of %s are "
         "counted by the judge" % ", ".join(LINE_BOARDS))
    try:
        counted = parse_formatted(fetch_counts(repo, FORMATTED_FILE)[0])["records"]
    except Missing as e:
        log("::notice::Nothing is counted: %s." % e)
        set_outputs(records="[]")
        return
    records = [{"tag": record_tag(board, r["record"]), "commit": r["commit"], "dir": r["dir"]}
               for board in FORMATTED_BOARDS for r in read_records(repo, board)]
    for x in records:
        need(x["dir"] in BOARDS.values(), "record.json of %s names no proof directory" % x["tag"])
    todo = [x for x in records if (x["tag"] == only if only else x["tag"] not in counted)]
    need(todo or not only, "there is no record %s" % only)
    log("%d published record(s), %d to count" % (len(records), len(todo)))
    for x in todo[:MAX_COUNTED]:
        log("  %s  %s  %s/" % (x["tag"], x["commit"], x["dir"]))
    if len(todo) > MAX_COUNTED:
        log("::notice::This run counts %d of them. Run the workflow again for the others." % MAX_COUNTED)
    set_outputs(records=compact(todo[:MAX_COUNTED]))


def handed_over_lines(raw, tag):
    """What a job hands over, {"tag": TAG, "lines": N, "own": K}, for the tag that it had to count."""
    try:
        d = json.loads(raw.decode("utf-8"))
    except (ValueError, RecursionError):
        raise Fail("not valid JSON")
    need(isinstance(d, dict) and d.pop("tag", None) == tag, "not a count of this record")
    need(is_formatted_count(d), "not a plausible count")
    return d


def cmd_formatted_store(a):
    """formatted.yml, the job that may write: the counts of the records that the plan named (RECORDS), as in
    cost-store.  From the artifact of a job only the count of the record of this job is taken."""
    repo, run_id = repo_name(), int(env("GITHUB_RUN_ID"))
    counts, bad = {}, []
    for tag in [x["tag"] for x in json.loads(env("RECORDS"))]:
        need(formatted_board(tag), "the plan is damaged")
        try:
            files = read_artifact_members(repo, run_id, FORMATTED_ARTIFACT % tag, {"result.json": MAX_COUNT_JSON}, a.work)
            if files is None:
                log("::warning::%s: no count, because its job did not finish" % tag)
                continue
            counts[tag] = handed_over_lines(files.get("result.json", b""), tag)
        except Fail as e:
            bad.append("%s: %s" % (tag, e))
            continue
        log("%s: %s lines, %s own commands" % (tag, number(counts[tag]["lines"]), number(counts[tag]["own"])))
    before = parse_formatted(fetch_counts(repo, FORMATTED_FILE)[0])["records"]
    for tag in counts:
        if tag in before:
            log("::notice::%s has the count %s already, which stays. This run counted %s." % (tag, *(
                "%s lines and %s own commands" % (number(x["lines"]), number(x["own"])) for x in (before[tag], counts[tag]))))
    set_outputs(stored=store_counts(repo, counts, "Formatted lines of " + ", ".join(counts), FORMATTED_FILE))
    need(not bad, "unusable counts: " + "; ".join(bad))


# ---------------------------------------------------------------------------------------
# judge.yml: the comment and the commit status

ZERO_WIDTH_SPACE = chr(0x200B)
TICK = chr(96)


def plain_block(text, max_lines=40, max_cols=160):
    """Untrusted text as an indented code block: Markdown, HTML and mentions are inert there."""
    lines = text.splitlines()
    out = []
    for line in lines[:max_lines]:
        line = line.replace("\t", " ")[:max_cols]
        out.append("    " + "".join(ch if ch.isprintable() else "?" for ch in line))
    if len(lines) > max_lines:
        out.append("    ...")
    return "\n".join(out) if out else "    (no output)"


def tame(markdown, limit=25000):
    """The judge's own Markdown, with mentions neutralized and the length bounded."""
    text = "".join(ch for ch in markdown if ch in "\n\t" or ch.isprintable())
    text = re.sub(r"@(?=[A-Za-z0-9_])", "@" + ZERO_WIDTH_SPACE, text)
    return text if len(text) <= limit else text[:limit] + "\n\n(truncated)"


def number(n):
    return format(n, ",")


def heading(title, body):
    """In the form of the heading that judge.py gives its own report."""
    return "## FLTspeedrun judge: %s\n\n%s" % (title, body)


def dir_list(sep=", "):
    """The proof directories, each in backquotes, for the comments."""
    return sep.join(TICK + d + "/" + TICK for d in BOARDS.values())


def gain_too_small(board, info, verdict):
    """If the score is below the record of the board, but not by the minimum improvement (RULES.md,
    section 7): a few words for the status line that say what is missing.  Otherwise None."""
    score, largest, cur = verdict["score"], verdict.get("largest"), info["current_score"]
    if verdict["status"] != "not-a-record" or score is None or largest is None or not largest < score < cur:
        return None
    return ("%s only %s (%s) smaller, needs %s or less"
            % (board, number(cur - score), improvement.percent(cur - score, cur), number(largest)))


def in_short(board, info, verdict):
    """The words of board_outcome for the status line in fewer characters, for a line that is too long:
    without "record", and without the record where the score is not below it."""
    if verdict and verdict["status"] == "record":
        return "%s %s < %s" % (board, number(verdict["score"]), number(info["current_score"]))
    if verdict and verdict["status"] == "not-a-record":
        return "%s not a record" % board
    return board_outcome(board, info, verdict, "")[1]


def board_outcome(board, info, verdict, verdict_md):
    """(state, a few words for the status line, comment section) for one judged board."""
    label = "**%s** (%s%s/%s)" % (BOARD_NAMES[board], TICK, BOARDS[board], TICK)
    cur = number(info["current_score"])
    if verdict and verdict["status"] == "error" and board in LINE_BOARDS and verdict_md.strip():
        # The counter failed or reached a limit, which the author may be able to avoid: the report says where.
        return ("error", "%s: no verdict" % board, label + "\n\n" + heading(
            "no verdict", "The judge could not finish for this directory. If its report says that the counter of the lines reached a "
            "limit, or failed on a file, a change of that file may help. Otherwise a maintainer will run the judge again.")
            + "\n\n" + tame(verdict_md))
    if verdict is None or verdict["status"] == "error":
        return ("error", "%s: no verdict" % board,
                label + "\n\n" + heading("no verdict", "The judge could not finish for this directory. This says "
                                         "nothing about the submission; a maintainer will run the judge again."))
    status, score = verdict["status"], verdict["score"]
    section = label + "\n\n" + (tame(verdict_md) if verdict_md.strip() else heading(status, "(The judge wrote no report.)"))
    if status == "record":
        return "success", "%s %s (record %s)" % (board, number(score), cur), section
    if status == "not-a-record":
        return "failure", "%s not a record (%s)" % (board, cur), section
    return "failure", "%s not valid" % board, section


def outcome(gate, verdicts, stale=(), branch=None):
    """(status state, status description, comment text or None) for the commit that was judged.
    verdicts: {board: (summary, verdict.md)} for the boards whose judge reached a verdict.  stale:
    the changed boards that are not current with the default branch (branch) as the report found
    it when the judge had finished, or for the kind "stale" as the gate found it.  A pull request
    that is not current fails, whatever its verdicts, which the comment then shows for information."""
    if gate["kind"] == "stale":
        stale = gate.get("stale") or gate.get("changed") or list(BOARDS)
    if not stale:
        return verdict_outcome(gate, verdicts)
    branch = branch or gate.get("default_branch") or "main"
    text = stale_block(stale, branch, gate["head_sha"])
    if gate["kind"] in RECHECKED:
        judged = verdict_outcome(gate, verdicts)[2]
        if judged:
            text += ("\n\n**For information only.** What follows was found before %s changed %s, and it does "
                     "not count.\n\n%s" % (TICK + branch + TICK, dir_names(stale, tick=True), judged))
    return "failure", stale_description(stale, branch), text


# The kinds of gate after which the report checks again whether the pull request is current: those
# with a verdict or a build.  (The gate itself checked just before; after any other kind the status
# is not success anyway, and stale.yml marks the pull request if a push makes it stale.)
RECHECKED = ("go", "build-failed")


def verdict_outcome(gate, verdicts):
    """outcome() for a pull request that is current, or of which nothing more is known."""
    kind = gate["kind"]
    if kind == "paths":
        return ("failure", "Does not follow the rules for the files of a submission (RULES.md, section 3)",
                heading("not accepted",
                        ("A submission may change only Lean files under the proof directories (%s), and it "
                         "must add or update exactly one metadata file, ~submissions/YOUR-GITHUB-LOGIN.json~ or "
                         "~submissions/YOUR-GITHUB-LOGIN.TAG.json~, named after the GitHub login of the author of "
                         "the pull request (RULES.md, section 3). "
                         "The check reported:\n\n" % dir_list()).replace("~", TICK)
                        + plain_block(gate.get("details", ""))))
    if kind == "no-proof":
        return ("failure", "Changes no proof directory (%s)" % ", ".join(d + "/" for d in BOARDS.values()),
                heading("nothing to judge", "This pull request changes none of the proof directories %s."
                        % dir_list(" ")))
    if kind == "awaiting-approval":
        return ("pending", "Only permitted files are changed; waiting for a maintainer to approve the build", None)
    if kind == "build-failed":
        timed_out = gate.get("details") == "timed_out"
        failed = ("failure", "The build exceeded its time limit" if timed_out else "The build did not succeed",
                  heading("the build failed",
                          "The proof could not be built and exported%s. The build log (linked below) and the "
                          "logs artifacts of that run say why." % (" within the time limit" if timed_out else "")))
        # A board ranked by source tokens or by lines was counted again by its judge job.  If its count or its
        # rules refuse it, that is why nothing was built: the build workflow refuses such a pull
        # request before it builds anything.  (Not for a gain that is too small: see token_refusal.)
        refused = [board_outcome(b, gate["boards"][b], *verdicts[b]) for b in BOARDS
                   if b in verdicts and b in gate.get("boards", {}) and verdicts[b][0]["status"] in ("invalid", "not-a-record")
                   and not gain_too_small(b, gate["boards"][b], verdicts[b][0])]
        if not refused:
            return failed
        note = heading("not built",
                       "A directory of a leaderboard ranked by source tokens or by lines breaks the rules of that board, "
                       "or does not have fewer tokens (lines) than its record, so the build workflow refused the pull request before "
                       "it built anything (RULES.md). The judge counted it again:")
        return ("failure", "Not built: " + "; ".join(r[1] for r in refused),
                "\n\n---\n\n".join([note] + [r[2] for r in refused]))
    if kind == "not-current":
        return ("error", "The default branch is ahead of the latest record; a maintainer will run the judge again",
                heading("not judged yet",
                        "On the default branch, %s is not the latest published record of its board (a record "
                        "is being published, or its publication failed), so there is no record to compare "
                        "with. A maintainer will run the judge again."
                        % plain_inline(gate.get("details", "the proof"))))
    if kind == "go" and gate.get("boards"):
        judged = [b for b in BOARDS if b in gate["boards"]]
        results = [board_outcome(b, gate["boards"][b], *verdicts.get(b, (None, ""))) for b in judged]
        states = [r[0] for r in results]
        state = "failure" if "failure" in states else "error" if "error" in states else "success"
        lead = {"success": "Valid", "failure": "Not accepted", "error": "No verdict"}[state]
        line = "%s: %s" % (lead, "; ".join(r[1] for r in results))
        # The longest line that fits: several boards with long numbers need the short one.  The comment says all of it.
        # (All five with long numbers need one that leaves the records out.)
        short = [in_short(b, gate["boards"][b], verdicts.get(b, (None, ""))[0]) for b in judged]
        lines = [line, "%s: %s" % (lead, "; ".join(short)), "%s: %s" % (lead, "; ".join(s.split(" < ")[0] for s in short))]
        small = [b in verdicts and gain_too_small(b, gate["boards"][b], verdicts[b][0]) for b in judged]
        if any(small):
            more = "%s: %s" % (lead, "; ".join(s or r[1] for s, r in zip(small, results)))
            lines = [more + "; small gains can be collected", more] + lines
        line = next((x for x in lines if len(x) <= MAX_STATUS), lines[-1])
        return state, line, "\n\n---\n\n".join(r[2] for r in results)
    return ("error", "The judge could not finish; a maintainer will look at it",
            heading("no verdict", "The judge could not finish. This says nothing about the submission; "
                                  "a maintainer will look at it and run the judge again."))


def plain_inline(text, limit=80):
    """A short string of our own making (directory names), kept to harmless characters anyway."""
    return "".join(ch if (ch.isascii() and (ch.isalnum() or ch in " ,/-")) else "?" for ch in text[:limit])


def upsert_comment(repo, pr, body):
    mine = [c for c in api_pages("repos/%s/issues/%d/comments" % (repo, pr))
            if (c.get("user") or {}).get("login") == BOT_LOGIN and (c.get("body") or "").startswith(COMMENT_MARKER)]
    if mine:
        api("repos/%s/issues/comments/%d" % (repo, mine[-1]["id"]), method="PATCH", body={"body": body})
    else:
        api("repos/%s/issues/%d/comments" % (repo, pr), method="POST", body={"body": body}, retries=0)


def cmd_report(a):
    """One comment and one status for the pull request, from the gate's findings (passed as
    JSON by the gate job) and the verdicts that the judge jobs of this run uploaded."""
    repo = repo_name()
    gate = json.loads(env("GATE"))
    need(isinstance(gate, dict) and isinstance(gate.get("pr"), int), "no gate result")
    pr, head_sha = gate["pr"], gate["head_sha"]
    need(SHA_RE.match(head_sha), "bad head SHA")
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_id = int(env("GITHUB_RUN_ID"))
    judge_run = "%s/%s/actions/runs/%d" % (server, repo, run_id)
    build_run = "%s/%s/actions/runs/%d" % (server, repo, gate["build_run"])

    verdicts, problems = {}, []
    if gate["kind"] in ("go", "build-failed"):
        wanted = {"verdict.json": MIB, "verdict.md": MIB}
        for board in gate.get("boards", {}):
            try:
                need(board in BOARDS, "unknown board")
                files = read_artifact_members(repo, run_id, "verdict-" + board, wanted, a.work) or {}
                need("verdict.json" in files, "the judge job left no verdict")
                summary = summarize_verdict(json.loads(files["verdict.json"].decode("utf-8")), board)
                verdicts[board] = (summary, files.get("verdict.md", b"").decode("utf-8", "replace"))
            except (Fail, ValueError) as e:
                problems.append("%s: %s" % (board, e))
                log("%s: %s" % (board, e))
    # Is the pull request still current?  The judge jobs take half an hour or more, and the default
    # branch may have moved meanwhile (the gate checked it at the start).  Success is written only
    # after this check, and checked once more after it was written: a push before the second check
    # is seen here, and a later one starts stale.yml, which then marks the pull request after this.
    branch, stale, unchecked = None, [], None
    if gate["kind"] in RECHECKED:
        try:
            branch = default_branch_for(repo, gate)
            tip, stale = currency_now(repo, gate, branch)
            log("%s is at %s: %s" % (branch, tip, "not current for " + dir_names(stale) if stale else "current"))
        except Fail as e:
            unchecked = str(e)
    state, description, text = outcome(gate, verdicts, stale, branch)
    if unchecked and state == "success":
        state, description, text = unchecked_outcome(branch, text)
    # The status is bound to the commit that was judged, whatever the pull request is now.
    set_status(repo, head_sha, state, description)
    if state == "success":
        try:
            tip, stale = currency_now(repo, gate, branch)
        except Fail as e:
            unchecked = str(e)
        if stale or unchecked:
            log("%s moved while the status was written: %s" % (branch, "not current for " + dir_names(stale)
                                                                if stale else unchecked))
            state, description, text = outcome(gate, verdicts, stale, branch)
            if not stale:
                state, description, text = unchecked_outcome(branch, text)
            set_status(repo, head_sha, state, description)
    if unchecked:
        problems.append("the default branch could not be checked: %s" % unchecked)

    now = api("repos/%s/pulls/%d" % (repo, pr))
    if now["head"]["sha"] != head_sha or now["state"] != "open":
        log("The pull request has moved on from %s; leaving its comment alone." % head_sha[:12])
    elif text is not None:
        notes = []
        if SKIP_RE.search(now.get("title") or ""):
            notes.append("Maintainers: the title of this pull request contains an instruction that makes "
                         "GitHub skip workflows. Remove it from the merge commit message, or the record "
                         "will not be published.")
        when = gate.get("submitted") or ""
        when = ", submitted %s UTC" % when[:-1].replace("T", " ") if TIME_RE.fullmatch(when) else ""
        body = "\n\n".join(
            [COMMENT_MARKER, text,
             "Commit %s%s. [Build log](%s), [judge log](%s)." % (head_sha, when, build_run, judge_run)]
            + ["> " + n for n in notes] +
            ["<sub>Posted by the judge workflow of this repository; replaced when the pull request "
             "changes. The verdict is about the commit named above and no other.</sub>"])
        upsert_comment(repo, pr, body)
    if state == "error" and gate["kind"] != "not-current":
        raise Fail("no verdict: %s" % ("; ".join(problems) or gate.get("details") or "see the jobs of this run"))


def default_branch_for(repo, gate):
    """The default branch, from the event (DEFAULT_BRANCH), else from the gate, else from the API
    (a run that began before the report step was given DEFAULT_BRANCH)."""
    branch = os.environ.get("DEFAULT_BRANCH") or gate.get("default_branch") or api("repos/%s" % repo).get("default_branch")
    need(isinstance(branch, str) and BRANCH_RE.match(branch), "unexpected default branch name")
    return branch


def unchecked_outcome(branch, text):
    """A pull request whose verdicts are a pass, when the default branch could not be read: never
    success.  The verdicts stay in the comment."""
    name = TICK + branch + TICK if branch else "the default branch"
    return ("error", "Could not check whether the default branch changed the directories of this pull request",
            heading("no verdict", "The judge could not check whether %s changed a directory of this pull request "
                    "while it was judged. A maintainer will run the judge again." % name)
            + ("\n\n" + text if text else ""))


# ---------------------------------------------------------------------------------------
# stale.yml: mark the open pull requests that a push to the default branch made stale

def open_pull_requests(repo, branch):
    """[(number, head commit)] of the open pull requests into the branch, oldest first.  Only the
    number and the head commit of each are used: titles, branch names and everything else in the
    listing are attacker-chosen and never read."""
    found = {}
    for p in api_pages("repos/%s/pulls?state=open&base=%s" % (repo, urllib.parse.quote(branch, safe=""))):
        number, head = p.get("number"), (p.get("head") or {}).get("sha")
        base = p.get("base") or {}
        if (type(number) is int and number > 0 and isinstance(head, str) and SHA_RE.match(head)
                and p.get("state") == "open" and base.get("ref") == branch
                and ((base.get("repo") or {}).get("full_name") or "").lower() == repo.lower()):
            found[number] = head
        else:
            log("an entry of the listing is not an open pull request into %s with a commit id; skipped" % branch)
    return sorted(found.items())


def fetch_heads(repo, branch, numbers, git_dir):
    """Fetch the commits and trees (no file contents, nothing checked out) of the default branch
    and of the heads of the given pull requests into a fresh bare repository, with the same plumbing
    as fetch_pr_objects.  Returns (tip of the branch, {number: head commit as fetched}).  A pull
    request whose head cannot be fetched (closed meanwhile, say) is missing from the second; the
    others are fetched anyway."""
    need(BRANCH_RE.match(branch), "unexpected default branch name")
    need(not os.path.exists(git_dir), "%s already exists" % git_dir)
    os.makedirs(os.path.dirname(os.path.abspath(git_dir)), exist_ok=True)
    rc, _, err = git(git_dir, "init", "--quiet", "--bare")
    need(rc == 0, "git init failed: " + err)
    git(git_dir, "remote", "add", "origin", GIT_HOST + repo + ".git")
    base = "+refs/heads/%s:refs/judge/base" % branch
    specs = ["+refs/pull/%d/head:refs/judge/pull/%d" % (n, n) for n in numbers]

    def fetch(refspecs, tries):
        return git(git_dir, "-c", "fetch.fsckObjects=true", "fetch", "--quiet", "--no-tags", "--filter=blob:none",
                   "--stdin", "origin", tries=tries, stdin="".join(s + "\n" for s in refspecs).encode())

    rc, _, err = fetch([base] + specs, 4)
    if rc != 0:
        # One missing ref fails the whole fetch: then the branch, and each pull request on its own.
        log("fetching all heads at once failed; fetching them one at a time")
        rc, _, err = fetch([base], 4)
        need(rc == 0, "cannot fetch %s: %s" % (branch, err[-300:]))
        for n, spec in zip(numbers, specs):
            if fetch([spec], 2)[0] != 0:
                log("#%d: its head cannot be fetched" % n)
    rc, tip, _ = git(git_dir, "rev-parse", "--verify", "--quiet", "refs/judge/base^{commit}")
    need(rc == 0 and SHA_RE.match(tip), "cannot resolve %s" % branch)
    rc, listing, _ = git(git_dir, "for-each-ref", "--format=%(objecttype) %(objectname) %(refname)", "refs/judge/pull/")
    heads = {}
    for line in listing.splitlines():
        kind, sha, ref = (line.split(" ") + ["", "", ""])[:3]
        number = ref[len("refs/judge/pull/"):]
        if kind == "commit" and SHA_RE.match(sha) and number.isdigit():
            heads[int(number)] = sha
    return tip, heads


def stale_comment(repo, pr, block):
    """Put the note 'block' at the top of the judge's comment on the pull request, or add a comment
    with the judge's marker that holds it (the judge replaces it when it runs again).  Returns
    whether anything was written: nothing if the comment already has this note."""
    mine = [c for c in api_pages("repos/%s/issues/%d/comments" % (repo, pr))
            if (c.get("user") or {}).get("login") == BOT_LOGIN and (c.get("body") or "").startswith(COMMENT_MARKER)]
    if mine:
        body = mine[-1].get("body") or ""
        new = with_stale_block(body, block)
        if new == body:
            return False
        api("repos/%s/issues/comments/%d" % (repo, mine[-1]["id"]), method="PATCH", body={"body": new})
    else:
        api("repos/%s/issues/%d/comments" % (repo, pr), method="POST", retries=0,
            body={"body": "\n\n".join([COMMENT_MARKER, block, "<sub>Posted by the workflows of this repository. "
                                        "The judge replaces this comment when it runs again.</sub>"])})
    return True


def mark_stale(repo, pr, head, boards, branch):
    """The status failure, with the description of stale_description, on the head commit, and the
    note in the judge's comment, each only if it is not there yet.  Returns what was written."""
    description = stale_description(boards, branch)
    wrote = []
    combined = api("repos/%s/commits/%s/status" % (repo, head))
    ours = [s for s in (combined or {}).get("statuses") or [] if s.get("context") == STATUS_CONTEXT]
    if not (ours and ours[0].get("state") == "failure" and ours[0].get("description") == description):
        set_status(repo, head, "failure", description)
        wrote.append("status")
    if stale_comment(repo, pr, stale_block(boards, branch, head)):
        wrote.append("comment")
    return wrote


def cmd_mark_stale(a):
    """stale.yml, after a push to the default branch that changes a proof directory: for every open
    pull request into it, find the boards it changes and its merge base with the tip of the branch
    as it is now, from commits and trees only, and mark the pull request if it is not current for
    one of them (mark_stale).  Pull requests that are current are left alone.  A failure on one pull
    request is reported at the end and does not stop the others; running it again is harmless."""
    repo = repo_name()
    branch = env("DEFAULT_BRANCH")
    need(BRANCH_RE.match(branch), "unexpected default branch name")
    need(env("GITHUB_REF") == "refs/heads/" + branch, "this workflow must run on %s" % branch)
    pulls = open_pull_requests(repo, branch)
    log("%d open pull request(s) into %s" % (len(pulls), branch))
    counts = {"current": 0, "stale": 0, "marked": 0, "skipped": 0}
    failed = []
    if pulls:
        git_dir = os.path.join(a.work, "heads.git")
        tip, heads = fetch_heads(repo, branch, [n for n, _ in pulls], git_dir)
        now = tree_ids(git_dir, tip)
        log("%s is at %s" % (branch, tip))
        trees = {}

        def trees_of(commit):
            if commit not in trees:
                trees[commit] = tree_ids(git_dir, commit)
            return trees[commit]

        for number, head in pulls:
            try:
                if number not in heads:
                    raise Fail("its head could not be fetched")
                if heads[number] != head:
                    log("#%d: its head moved after the listing; the judgment of the new head checks it" % number)
                    counts["skipped"] += 1
                    continue
                rc, out, _ = git(git_dir, "merge-base", "--all", tip, head)
                bases = out.split()
                if rc != 0 or len(bases) != 1 or not SHA_RE.match(bases[0]):
                    log("#%d: no single merge base with %s; the judge refuses it as it is" % (number, branch))
                    counts["skipped"] += 1
                    continue
                before, after = trees_of(bases[0]), trees_of(head)
                stale = stale_boards(before, now, [b for b in BOARDS if before[b] != after[b]])
                if not stale:
                    counts["current"] += 1
                    continue
                counts["stale"] += 1
                wrote = mark_stale(repo, number, head, stale, branch)
                counts["marked"] += bool(wrote)
                log("#%d: not current for %s (head %s): %s" % (number, dir_names(stale), head[:12],
                                                               "wrote the " + " and the ".join(wrote) if wrote
                                                               else "already marked"))
            except Fail as e:
                failed.append(number)
                log("#%d: FAILED: %s" % (number, "".join(ch if ch.isprintable() else "?" for ch in str(e))[:300]))
                if re.search(r"rate limit|HTTP 429", str(e), re.I):
                    log("the API rate limit is reached: the remaining pull requests are left for the next run")
                    failed += [n for n, _ in pulls if n > number]
                    break
    log("current %(current)d, not current %(stale)d (newly marked %(marked)d), skipped %(skipped)d" % counts
        + ", failed %d" % len(failed))
    set_outputs(open=len(pulls), failed=len(failed), **counts)
    need(not failed, "%d pull request(s) could not be checked or marked (#%s); run this workflow again"
         % (len(failed), ", #".join(str(n) for n in failed[:20])))


# ---------------------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    here = os.path.dirname(os.path.abspath(__file__))
    judge = os.path.join(os.path.dirname(os.path.dirname(here)), "judge")

    p = sub.add_parser("gate")
    p.add_argument("--work", required=True)
    p.add_argument("--check-source", default=os.path.join(judge, "check_source.py"))
    p.set_defaults(fn=cmd_gate)

    p = sub.add_parser("pr-objects")
    p.add_argument("--pr", type=int, required=True)
    p.add_argument("--head", required=True)
    p.add_argument("--default-branch", required=True)
    p.add_argument("--git-dir", required=True)
    p.add_argument("--artifact", required=True, help="prefix of the artifact names")
    p.set_defaults(fn=cmd_pr_objects)

    p = sub.add_parser("token-check")
    p.add_argument("--head", required=True)
    p.add_argument("--merge-base", required=True)
    p.add_argument("--pr-git-dir", required=True, help="the repository of pr-objects (commits and trees)")
    p.add_argument("--git-dir", required=True, help="a new repository for the files of the head")
    p.set_defaults(fn=cmd_token_check)

    p = sub.add_parser("source-tokens")
    p.add_argument("--board", required=True)
    p.add_argument("--head", required=True)
    p.add_argument("--work", required=True)
    p.set_defaults(fn=cmd_source_tokens)

    p = sub.add_parser("fetch-lines")
    p.add_argument("--board", required=True); p.add_argument("--head", required=True); p.add_argument("--work", required=True)
    p.set_defaults(fn=cmd_fetch_lines)

    for name, fn in (("line-check", cmd_line_check), ("source-lines", cmd_source_lines)):
        p = sub.add_parser(name)
        p.add_argument("--board", required=True)
        if name == "line-check":
            p.add_argument("--proof", required=True, help="the proof directory, as check_source.py extracted it")
        p.add_argument("--base", required=True, help="made by judge/setup_base.sh for the board")
        p.add_argument("--counter", required=True, help="made by judge/lines/setup.sh")
        p.add_argument("--work", required=True)
        p.set_defaults(fn=fn)

    p = sub.add_parser("commit-objects")
    p.add_argument("--sha", required=True)
    p.add_argument("--git-dir", required=True)
    p.add_argument("--metadata", default="parent", help="parent, none, or the full id of a commit to fetch as well")
    p.set_defaults(fn=cmd_commit_objects)

    p = sub.add_parser("fetch-artifact")
    p.add_argument("--run-id", type=int, required=True)
    p.add_argument("--name", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--board", help="the board whose limit the export has (default: that of the base of the season)")
    p.add_argument("--config", default=os.path.join(judge, "config.json"))
    p.set_defaults(fn=cmd_fetch_artifact)

    p = sub.add_parser("base-table")
    p.add_argument("--out", required=True)
    p.add_argument("--board", help="the board whose base it is (default: the base of the season)")
    p.add_argument("--config", default=os.path.join(judge, "config.json"))
    p.set_defaults(fn=cmd_base_table)

    p = sub.add_parser("records")
    p.add_argument("--out")
    p.add_argument("--pending", action="store_true", help="also OUT/pending.json, the merged submissions without a record")
    p.set_defaults(fn=cmd_records)

    p = sub.add_parser("plan-record")
    p.set_defaults(fn=cmd_plan_record)

    p = sub.add_parser("plan-board")
    p.set_defaults(fn=cmd_plan_board)

    p = sub.add_parser("cost-plan")
    p.set_defaults(fn=cmd_cost_plan)

    p = sub.add_parser("formatted-plan")
    p.set_defaults(fn=cmd_formatted_plan)

    p = sub.add_parser("cost-export")
    p.add_argument("--tag", required=True, help="the release that has the export")
    p.add_argument("--sha", required=True, help="its SHA-256, uncompressed")
    p.add_argument("--out", required=True)
    p.add_argument("--config", default=os.path.join(judge, "config.json"))
    p.set_defaults(fn=cmd_cost_export)

    for name, fn in (("decide", cmd_decide), ("stage-record", cmd_stage_record), ("publish", cmd_publish),
                     ("report", cmd_report), ("mark-stale", cmd_mark_stale),
                     ("cost-store", cmd_cost_store), ("formatted-store", cmd_formatted_store)):
        p = sub.add_parser(name)
        p.add_argument("--work", required=True)
        p.set_defaults(fn=fn)

    a = ap.parse_args(argv)
    try:
        a.fn(a)
    except Fail as e:
        # One line, printable characters only: the message can quote untrusted text.
        print("::error::" + "".join(ch if ch.isprintable() else " " for ch in str(e))[:900], flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
