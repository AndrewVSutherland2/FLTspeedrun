# Repository setup (for the owner)

The workflows in this directory assume the settings below. None of them can be set from a
workflow, and the token used for automation cannot read or change Actions settings, so each
has to be set by hand in the GitHub web interface. Every item says where it is, what to
choose and, in one sentence, why.

There are five leaderboards, of equal standing, each with its own directory and its own
records (`judge/config.json`, `"boards"`, is the list every program reads):

| Board | Name on the page | Record proof | Records |
|---|---|---|---|
| `main` | Bytes above Mathlib | `proof/` | releases `main-0000`, `main-0001`, ... |
| `axioms` | Bytes from the axioms | `proof-axioms/` | releases `axioms-0000`, `axioms-0001`, ... |
| `tokens` | Source tokens | `proof-tokens/` | releases `tokens-0000`, `tokens-0001`, ... |
| `cost` | Checking cost | `proof-cost/` | releases `cost-0000`, `cost-0001`, ... |
| `lines` | Lines of code | `proof-lines/` | releases `lines-0000`, `lines-0001`, ... |

A pull request may change one or more of the five directories; each changed directory is judged on
its own board, and the status is green only if every one of them is a new record there. The board
`tokens` ranks the source tokens of its directory (`judge/flttokens.py`), has source rules of its
own and a build limit of 30 minutes; a directory that breaks those rules or does not have fewer
tokens than the record is refused before anything is built. The board `cost` ranks the number of
instructions that Lean's kernel executes to check the export. The judge counts them with the
programs in `judge/cost/`, and the minimum improvement of 0.5% holds there for every pull request.
The board `lines` ranks the lines of its directory, which the judge counts from the source with the
counter of `judge/lines/`. It has source rules and a base of its own, another version of Lean and of
Mathlib (`judge/bases/`), and the minimum improvement holds there for every pull request too.
Each record also carries an entry number, the number of the submission, which is the same on every
board on which one commit set a record. The page identifies records by their entry numbers, and the
release tags keep the record number of each board.

Order: sections 1 to 4 before the first push; then push `main`, create the base-table
release and the seed records (section 7); then the rulesets of section 5, which end direct
pushes to `main`; then the checks of section 9.

## 1. General

**Settings → General**

| Where | Value | Why |
|---|---|---|
| Default branch | `main` | The workflows, the ruleset and the Pages environment all name `main`. |
| Features → Discussions | on | The issue chooser sends questions there. |
| Features → Wikis | off | Nothing here uses a wiki, and a wiki is one more place anyone can write to. |
| Pull Requests → Allow squash merging | on, default commit message **Pull request title** | One commit per record keeps `main` linear, and the title is then the only contestant text in the commit message. |
| Pull Requests → Allow merge commits, Allow rebase merging | off | One merge method, one commit on `main` per submission, so that each directory it changes lands there as the tree that was judged (section 8.7). |
| Pull Requests → Always suggest updating pull request branches | **off** | A submission has to be updated only when a record changes a directory that it changes too, and the judge then says so (section 8.7). Updating starts a new build and judgment, so GitHub should not suggest it otherwise. |
| Pull Requests → Allow auto-merge | off | A person decides each merge after reading the judge's comment. |
| Pull Requests → Automatically delete head branches | on | Housekeeping for branches of this repository; forks are not affected. |
| Releases → Enable release immutability | on | A published record (its tag and its three assets) can then never be altered, by anyone. |

## 2. Actions

**Settings → Actions → General**

| Where | Value | Why |
|---|---|---|
| Actions permissions | **Allow AndrewVSutherland2, and select non-AndrewVSutherland2, actions and reusable workflows**; tick **Allow actions created by GitHub**; leave "Marketplace verified creators" unticked and the list empty | The workflows use four actions, all from the `actions` organization, and nothing else should ever run. |
| Actions permissions → Require actions to be pinned to a full-length commit SHA | on | A moved tag in an action repository can then not change what runs here. |
| Approval for running fork pull request workflows from contributors | **Require approval for all external contributors** | No build, and so no contestant code and no runner time, starts before a maintainer has looked at the pull request. |
| Workflow permissions | **Read repository contents and packages permissions** | A job gets write access only where a workflow file grants it explicitly. |
| Workflow permissions → Allow GitHub Actions to create and approve pull requests | off | No workflow opens or approves pull requests. |
| Check, workflow run, status, artifact and log retention | 90 days (the maximum for a public repository) | Verdict artifacts and logs stay available for three months; records themselves are releases and do not expire. |

**Settings → Actions → Policies**: create nothing. GitHub's default policy blocks the
`pull_request_target` event in public repositories; no workflow here uses it and none should.

**Settings → Actions → Runners**: add no self-hosted runner. Builds run contestant code and
belong on GitHub's throwaway machines.

**Settings → Secrets and variables → Actions**: keep it empty. The workflows need no secret,
and a secret is the first thing an attacker would look for.

## 3. Pages

| Where | Value | Why |
|---|---|---|
| Settings → Pages → Build and deployment → Source | **GitHub Actions** | `page.yml` builds the page from the record releases; there is no branch to publish from. |
| Settings → Environments → github-pages → Deployment branches and tags | **Selected branches and tags**, with the single branch rule `main` (GitHub creates the environment this way; check it) | Only a run on `main` can replace the public page. |

## 4. Security and moderation

| Where | Value | Why |
|---|---|---|
| Settings → Advanced Security → Private vulnerability reporting | **Enable** | The issue chooser asks for defects of the judge to be reported privately, and this is the form it links to. |
| Settings → Moderation options → Interaction limits → Pull request limits | at most **2** open pull requests per user without write access; tick **Count draft pull requests toward the limit** | Bounds the review and runner load one account can cause. |
| Settings → Moderation options → Interaction limits → Temporary interaction limits | off; turn on **Limit to prior contributors** during a flood | An emergency brake that needs no change to the workflows. |
| Settings → Collaborators | the owner only, unless a second maintainer is wanted | Write access is the power to dispatch workflows, create releases and set commit statuses; nobody needs it to submit. |

If a second maintainer account is given write access, add it to the first line of
`.github/CODEOWNERS`; it can then approve the owner's maintenance pull requests.

## 5. Rulesets

**Settings → Rules → Rulesets → New ruleset.** Create both after the initial pushes.

### 5.1 Branch ruleset `main`

| Field | Value | Why |
|---|---|---|
| Enforcement status | Active | |
| Bypass list | **Repository admin**, set to **For pull requests only** | Maintenance pull requests (judge, site, workflows) never get a judge status and are merged by the owner with an explicit bypass; a direct push stays impossible for everyone. |
| Target branches | Include default branch | |
| Restrict deletions | on | `main` holds every record's commit. |
| Block force pushes | on | Record tags and the leaderboard's links point at commits of `main`. |
| Require linear history | on | Matches squash merging. |
| Require a pull request before merging | on; required approvals **0**; tick **Require review from Code Owners**; allowed merge methods: **Squash** | Every change is a pull request, and one that touches anything but Lean files under `proof/`, `proof-axioms/`, `proof-tokens/` and `proof-cost/` and JSON files directly under `submissions/` cannot be merged without a code owner's explicit approval. |
| Require status checks to pass | on, with **Require branches to be up to date before merging** unticked (off), and with the check **`FLTspeedrun judge`** (type the name and press +, then choose the source **GitHub Actions** once the status has been reported for the first time) | Only a commit the judge accepted can be merged: every directory it changes is a new record of its leaderboard, and the pull request is current for each of them (section 8.7). GitHub's own requirement is off because it applies to the whole repository. With it, any merge sends every open submission on every leaderboard back to a new build and judgment of 30 to 45 minutes, although nothing that concerns it changed. The judge and `stale.yml` check the same thing for each leaderboard instead. The squash merge of a pull request that is current leaves each directory it changes exactly as it was judged, and `record.yml` builds and verifies the merged commit again before it publishes. |

Do not add any job of `FLTspeedrun submission` (such as "Build proof") or of
`FLTspeedrun CI` as a required check: see section 6.

Until the per-board rule was in place, **Require branches to be up to date before merging** was
ticked. It was switched off on 2026-12-23 (section 8.8), and it stays off.

### 5.2 Tag ruleset `records`

| Field | Value | Why |
|---|---|---|
| Enforcement status | Active | |
| Bypass list | empty | |
| Target tags | six patterns: `main-*`, `axioms-*`, `tokens-*`, `cost-*`, `lines-*` and `base-*` | The record stores of the five leaderboards and the base tables. |
| Restrict updates, Restrict deletions, Block force pushes | on | A record tag, once created, cannot be moved or removed. |
| Restrict creations | **off** | `record.yml` creates `main-NNNN`, `axioms-NNNN`, `tokens-NNNN`, `cost-NNNN` and `lines-NNNN` with the workflow token, and that token cannot be put on a bypass list. |

After saving, open both rulesets again and check them. `main` must list the status
`FLTspeedrun judge` explicitly, with GitHub Actions as its source. `records` must show six separate
inclusion patterns, one each for `main-*`, `axioms-*`, `tokens-*`, `cost-*`, `lines-*` and `base-*` (typed
into one field, separated by commas, they become a single pattern that matches nothing). The
`github-pages` environment must allow `main` and no other branch.

Tags can still be created only by someone with write access or by a workflow job that was
granted `contents: write`. The only such jobs are the publish jobs of `record-board.yml`, which
`record.yml` calls once for each leaderboard, and two jobs that store counts on the branch
`checking-cost`: that of `cost.yml` (the checking costs, section 8.10) and that of
`formatted.yml` (the formatted lines, section 8.12). These two run nothing from a submission.

## 6. What the required status proves, and what it does not

A required check is matched by its name. If the name were that of a job of
`submission.yml`, the check would be reported by a workflow whose definition is read from
the pull request itself: the pull request could replace the job by one that does nothing
and passes. That is why no job of that workflow may be required.

`FLTspeedrun judge` is different in kind. It is a commit status, created through the API
by `judge.yml`. That workflow is always read from `main`, never from the pull request, and
it alone holds `statuses: write`; a workflow started by a pull request from a fork gets a
read-only token whatever its file says, so it cannot create or change a status. The status
is set on the exact commit whose export was judged, so a later push to the pull request
starts without it.

With **Require branches to be up to date before merging** off, the commit that is merged is not the
commit that was judged: the squash merge combines it with the current `main`. So the status says
one more thing, that the pull request is current for every directory it changes, and that makes
each of those directories after the merge exactly the tree that was judged. The report job of
`judge.yml` reads the tip of `main` before it writes success and again after, and `stale.yml`
sets the status of an open pull request to failure as soon as a push to `main` changes one of its
directories. Only the report job ever writes success. If `stale.yml` does not run (an outage of
GitHub Actions), a pull request that is no longer current keeps its green status. Your merge tool
therefore checks this itself (section 8.7), and `record.yml` publishes nothing that is not a record.

One gap remains, and the other rules close it. Check runs and commit statuses share one
namespace, and a pull request can add a workflow with a job *named* `FLTspeedrun judge`.
GitHub requires both to pass when a check and a status have the same name, but if the real
judge never ran (the pull request also renamed or removed `submission.yml`), the fake check
would stand alone. Such a pull request necessarily changes `.github/workflows/`, so:

1. the ruleset demands a code owner's approval for it, computed by GitHub from the
   `CODEOWNERS` file of `main`, which the pull request cannot influence;
2. none of its jobs runs before a maintainer approves the run (section 2);
3. even a merged non-record publishes nothing: `record.yml` builds and verifies the merged
   commit again and fails instead.

So require the status, keep the code-owner rule, and never use the bypass for a
submission.

## 7. Before launch

1. **Base table.** `judge/config.json` pins the base table by URL and SHA-256. Create the
   release it names (`base-v1`) with the asset `base.table.zst`, as described in
   `judge/README.md`. (The base of the board `lines` has its own table, in the release `base-v2`:
   section 8.11.)
2. **Seed records.** Each seed is a commit of `main` whose `proof/` (or `proof-axioms/`)
   is that record, and which adds or changes the one file under `submissions/` that names
   its submitter. (The seeds of season 1 are older than that directory. Their commits have
   a single `submission.json` at the top instead, and the workflow still reads it from
   such a commit.) Publish them in order, board by board, with the same workflow that
   publishes every later record:

       gh workflow run record.yml -f board=main -f ref=FULL_SHA -f publish=true \
           -f expect-record=N -f date=YYYY-MM-DD -f label="SHORT NAME"

   and likewise with `board=axioms`, `board=tokens` or `board=cost`. With `board=all` (and no
   `expect-record`; `both`, its former name, is still accepted) one run handles every directory that
   the commit changes, each in a job of its own. The boards `tokens`, `cost` and `lines` were
   added later (sections 8.6, 8.9 and 8.11). The runs of one board queue and execute one
   at a time. A run refuses to publish unless the proof is valid, strictly smaller than the
   previous record of its board and from a later commit than that record, and unless `N` is the
   next number of the board. The page is built as soon as one leaderboard has a record, and
   leaves out those that have none.
3. **A limit of the workflow token.** GitHub lets the workflow token create a tag only on a
   commit whose files under `.github/workflows/` are identical to those of `main` (or
   absent). Therefore create the seed commits before the workflows are added to `main`, or
   do not change a workflow between creating the seed commits and publishing them; and
   do not merge a workflow change while a record run is in progress. If a run cannot create
   its release for this reason, publish by hand (section 8.4).

## 8. Running the contest

### 8.1 Approving a build

A pull request from a contestant shows "workflows awaiting approval". Approve only if the
pull request changes nothing but Lean files under `proof/`, `proof-axioms/`, `proof-tokens/`,
`proof-cost/` and `proof-lines/`, and one file `submissions/YOUR-GITHUB-LOGIN.json` or
`submissions/YOUR-GITHUB-LOGIN.TAG.json`, where `YOUR-GITHUB-LOGIN` is the GitHub login of the
author of the pull request and `TAG` is a name the author chose (RULES.md, section 3):

    gh pr diff NUMBER --name-only

A contestant who has submitted before updates a file of their own or adds one with a new tag.
The judge checks the name against the login of the author, in any letter case, so it refuses a
pull request that adds a file under another name or changes the file of somebody else.

(The judge also reports this, as the pending status "Only permitted files are changed", if
GitHub starts it for runs that await approval; see section 9, step 3.) If the judge reports
instead that the pull request is not current, there is nothing to approve: the author has to merge
`main` first, which starts a new build. A pull request that
changes `proof-tokens/` is checked against the rules of that board before anything is built:
if the comment already says "not accepted" with a list of violations or a token count that is
not below the record, there is nothing to approve. The lines of `proof-lines/` are counted by the job
that builds the directory, before the build, so nothing is known about them at this point.
The instructions of `proof-cost/` are counted only after the build, so nothing is known about them
at this point.

### 8.2 Merging a record

Merge when all of these hold:

- the comment by `github-actions[bot]` has a section for each directory the pull request changes,
  and each says the proof is valid and a new record of its leaderboard,
- the status `FLTspeedrun judge` is green on the last commit,
- the pull request is current for each of those directories (section 8.7, where the checks of
  your merge tool are listed),
- GitHub reports no conflict, asks for no code-owner review and offers the merge without a bypass,
- and it is the turn of this pull request (below).

Use the squash button, and remove any `[skip ci]`-style text from the commit message.

**The order** (RULES.md, section 7). For each leaderboard, look at the open pull requests that
change its directory. Among those that can be merged now, merge the one submitted first. The
judge's comment gives the time at which the pull request received the commit that was judged
("Commit ..., submitted ... UTC"). A pull request that changes several directories is merged only
when it is first for each of their leaderboards. Before merging, look for an earlier submission to
the same leaderboard that is waiting only for the judge: its build or its judgment is running, or
its comment says "not judged yet" because it was set aside while a record was being published (run
its judge again first, section 8.5). Wait for that verdict, but not longer than one hour after the
later pull request could have been merged. A pull request that is waiting for its author (not
valid, not a record, not current, in conflict) has no claim on the order. After each merge, the
next pull request of the same leaderboard is usually no longer current, and `stale.yml` marks it.

**The minimum improvement** (RULES.md, section 7). The judge applies it, so nothing has to be checked
by hand. Its two numbers, 0.5% and the time from which on it holds, are `minimum_improvement` in
`judge/config.json`. If the time changes, change it in RULES.md too: a test compares the two. The
board `cost` has a time of its own there (`boards.cost.minimum_improvement`), before its first day,
so on it the minimum holds for every pull request. For a pull request that was opened from that time
on and improves a record by too little, the status is a failure ("Not accepted: BOARD only ...
smaller, needs ... or less"). The record run after the merge asks only for a strictly smaller score.
The board `lines` has such a time of its own as well.

**Between merges.** Two things make the next merge wait.

- `stale.yml` needs about a minute to mark the pull requests that a merge has overtaken, and until
  then they still show a green judge status. If you merge by hand, wait about two minutes after
  any merge before you merge another submission to the same leaderboard.
- Record runs of one leaderboard go one at a time. So the next merge to a leaderboard waits until its
  running record has been published. Until then the judge sets aside a new submission to it in any
  case, because the directory on `main` is ahead of its latest record.

Record runs of different leaderboards go on at the same time. A submission to Source tokens can be
merged while a record of the others is being verified, and its record is then published first. A
submission to several leaderboards is merged when no record run is active for any of them. After the
merge each of its leaderboards is built, verified and published on its own.

A record on another leaderboard leaves a submission current, so it needs no update. Do not press
**Update branch** on it for that reason: an update starts a new build and judgment, and nothing
that concerns the submission has changed.

### 8.3 After the merge

The run **FLTspeedrun record** starts on `main`. It first deploys the page, which now lists the
submission as being verified on each board whose directory changed. It then publishes a record
(`main-NNNN`, `axioms-NNNN`, `tokens-NNNN`, `cost-NNNN`, `lines-NNNN`) for each of these boards, all with the same
entry number, and deploys the page again after each of them. The run **FLTspeedrun stale** starts as
well and, within about a minute, marks the open pull requests that the merge has made stale
(section 8.7). If no run starts (the commit message contained a skip instruction), start it:

    gh workflow run record.yml -f publish=true

The record is credited to the submitter named in the metadata of the commit that is built:
the one file under `submissions/` that this commit adds or changes relative to its parent.
The command above finds, for each board, the commit that last changed its directory. So it
publishes a missing record from the commit that merged the submission, even if `main` has moved on
and later submissions to other boards are published already. For a board that is up to date it only
verifies the current record again. To run it for one submission alone, name the board or the commit
that merged it:

    gh workflow run record.yml -f publish=true -f board=BOARD
    gh workflow run record.yml -f publish=true -f ref=FULL_SHA

With `ref` and no `board` the run handles the boards that this commit changed.

**Entry numbers.** The entry number of a submission is settled by the merge. It is the number of
the submission merged before it, plus one. A submission is a commit of `main` that changes a proof
directory and exactly one file under `submissions/`. The number does not depend on which run
publishes first, and running the workflow again later gives the same number. A submission that
never becomes a record leaves a gap.

Check the outcome for each leaderboard whose directory changed: its release exists, and the
proof directory at the record's tag is the one on `main`.

If the run fails for a board, `main` holds in that board's directory a proof that is not
a record. The judge compares each directory on `main` with the tree of its current record
and refuses every submission to a leaderboard while they differ, so repair it:

- If one board published and the other failed, keep the published one. Read the failed
  job. If the cause was the runner (a download, a package source), re-run the failed jobs
  of the same run (`gh run rerun RUN_ID --failed`, or the button in the Actions tab): the
  proof is not built again. GitHub allows this once the whole run has ended. Otherwise remove the
  cause and run the workflow again for that board
  (`gh workflow run record.yml -f board=BOARD -f publish=true`), which can be done at once. If it
  cannot be published, restore only that board's directory to the tree of its current record, with a
  pull request (owner's bypass). Leave the file under `submissions/` as it is: it is read
  only from the commit that adds or changes it. So do not use GitHub's **Revert** button. It
  changes that file back as well, and the commit would count as a submission and take an entry number.
- If you cancel a record run, run `gh workflow run pages.yml` afterwards. GitHub may skip the page
  that the run would have built at its end, and the page then goes on saying "being verified". The
  next build of the page, whatever starts it, says "verification failed" instead, until a new run
  is started for the submission or its directory is restored.
- If the run for the board `cost` stops with "NOT PUBLISHED: proof-cost/ ... is not a record
  (verdict: not-a-record)", the count after the merge was not below the record. The judge counted
  less before the merge, and two counts are not equal (section 8.10). So count again before you
  restore the directory: `gh workflow run record.yml -f board=cost -f publish=true`. Restore it if
  this count is not below the record either.
- If the run stops with "an earlier submission to this leaderboard ... has no record", two
  submissions to the board were merged one after the other and the first has not been published.
  Publish the first (its run is still at work, or has failed) and then run the second again. If the
  first cannot be published, give it up by naming the second:
  `gh workflow run record.yml -f board=BOARD -f publish=true -f ref=FULL_SHA`. After that the
  first can never become a record.
- If the run stops with "... is not a submission, so it has no entry number", the commit that last
  changed the directory changes no file under `submissions/`, or more than one. Restore the
  directory, or name the commit that merged the submission with `-f ref=FULL_SHA`.
- If every release of the run exists and only the deployment of the page failed, run
  `gh workflow run pages.yml`. Leave the proofs and the releases as they are.
- If a run was made by an earlier version of the workflows, do not re-run it. Run the workflow again
  by hand. The workflow token cannot create a tag on a commit whose files under
  `.github/workflows/` differ from those of `main` (section 7), so publish by hand if the release
  is refused (section 8.4).
- Never move or delete a record tag.

**What the page says meanwhile.** The page works out for itself which submissions are merged and not
published: those that changed a directory which differs from its latest record. It marks each of them
"being verified" while a run is there to publish it, and "verification failed", with the
remark that a maintainer is looking at it, when that run has ended without a record. The page is
built when a record run has planned, after each board, and when `site/` changes. So the mark
changes by itself when you run the workflow by hand, when the record is published, and when the
directory is restored. It does not change when you re-run only the failed jobs of a run, because the
job **Leaderboard after the merge** is then not run again: the page goes on saying "verification
failed" until these jobs have ended. Run `gh workflow run pages.yml` if you want it to say "being
verified" meanwhile. Nothing has to be cleaned up. The page is always built with `site/` as it is
on `main` at that time. The score that it shows is the one in the judge's status on
the pull request, or for `proof-tokens/` the count of the tokens. If it says "merged, not yet
verified" although a run is at work, the page could not read the list of the runs.

For the same reason, never change a file under `proof/`, `proof-axioms/`, `proof-tokens/` or
`proof-cost/` on `main` except by merging a submission that the judge reported as a record. A change
that leaves the ranked number as it was (a comment, a blank line) can publish nothing, and the
directory then differs from its record. The run fails, and submissions to that leaderboard are
refused until the directory is restored. If the commit changes no file under `submissions/`, the run
fails in the plan of the board ("... is not a submission, so it has no entry number"). If it changes
one, the proof is built first, and the run then fails with "NOT PUBLISHED: ... gives the same
export" (or, for
`proof-tokens/`, "... does not have fewer tokens"; there a smaller source with the same export is a
record).

Do not change files under `submissions/` on `main` by hand either. A commit that changes only such a
file publishes nothing, and no later record is credited to it. But one that changes a proof directory
as well is a submission, credited to that file and with an entry number of its own.

### 8.4 Publishing by hand

If verification succeeded but the release could not be created, the publish job has kept
everything in the artifact `record-verdict-BOARD` (BOARD is `main`, `axioms`, `tokens` or `cost`):

    gh run download RUN_ID -n record-verdict-BOARD -D out
    gh release create BOARD-NNNN --target COMMIT_SHA --title "NAME, record N: SCORE UNIT" \
        --notes "Published by hand from run RUN_ID." \
        out/record.json out/export.ndjson.zst out/verdict/verdict.json
    gh workflow run pages.yml

(NAME and UNIT as in the titles of the other releases of the board: "Bytes above Mathlib" and
"canonical bytes", "Bytes from the axioms" and "canonical bytes", "Source tokens" and "tokens",
"Checking cost" and "instructions".) The record file already carries its entry number; do not change
it.

### 8.5 Other routine actions

| Task | Command |
|---|---|
| Verify the current records of all boards again (rebuild, compare the export, run every kernel) | `gh workflow run record.yml` |
| Verify the current record of one board | `gh workflow run record.yml -f board=tokens` (or `main`, `axioms`, `cost`) |
| Rebuild the page (after creating or removing a release by hand, or when it is out of date) | `gh workflow run pages.yml` |
| Judge a pull request again (after a failure of the infrastructure) | re-run the failed **FLTspeedrun judge** run from the Actions tab |
| Judge a pull request again after the judge or the workflows have changed | `gh run list -w submission.yml -c HEAD_SHA`, then `gh run rerun RUN_ID` for its newest run (section 8.7, point 5) |
| Mark the stale pull requests again (after a run of **FLTspeedrun stale** that failed) | `gh workflow run stale.yml` |
| Count the checking costs that are missing (section 8.10) | `gh workflow run cost.yml` |
| Count the formatted lines that are missing (section 8.12) | `gh workflow run formatted.yml` |

Never delete a record release. The records of a leaderboard are numbered without gaps and
the workflows stop if a number is missing; a deleted immutable release also leaves its tag
name unusable for good. A record that has to be withdrawn needs a decision first.

Maintenance pull requests (anything under `judge/`, `site/`, `.github/`) run **FLTspeedrun
CI** and are merged by the owner with the ruleset bypass. When a pinned action publishes a
security fix, update its SHA in the workflows by such a pull request.

### 8.6 Introducing the board `tokens` (once)

The board `tokens` starts from history: its records 0 to 8 are records 0 to 8 of `main` (the
same proofs and exports, the same dates, submitters, models and summaries, entry numbers 0 to
8), and `proof-tokens/` starts as record 8. They are published by hand, once, in this order.

1. **Tag ruleset.** Add the pattern `tokens-*` to the ruleset `records` (section 5.2) and
   check that it shows four separate patterns. Do this first: the tags created below must be
   protected from the moment they exist.
2. **Merge the maintenance pull request** that adds the board (code, workflows, `CODEOWNERS`,
   documents, and `proof-tokens/` with the Lean files of `main-0008:proof` and the judge's
   Lake files), with the bypass. It changes `proof-tokens/`, so **FLTspeedrun record** runs:
   it finds no record of `tokens` and does nothing for it ("no record yet"), and nothing for
   the other boards, whose directories did not change. The page is rebuilt (`site/` changed)
   and shows the two boards that have records; a board without records is left out. Until
   step 4 the judge answers a pull request that changes `proof-tokens/` with "the board tokens
   has no record yet" (no verdict), and judges the other directories as before.
   Do not merge any submission between this step and step 5.
3. **Prepare the nine releases before the merge, and finish them with the merge commit.** Two
   scripts do this; they are kept outside the repository with the other launch material, and
   neither publishes anything. *Before* step 2, the preparation runs on the commit that will be
   merged (the head of the maintenance pull request; prepare it again if the branch changes):
   it reads the published records `main-0000` to `main-0008`, counts the tokens of each proof
   with `judge/flttokens.py`, runs `judge/judge.py verify --board tokens` with both kernels on
   each of the nine exports (local copies, checked against the SHA-256 of the main releases;
   about half an hour on 16 cores), and writes the records with `judge/make_record.py`, record
   8 as a draft. *Right after* step 2, the second script takes the full SHA of the merge commit,
   in about a minute: it checks that the commit is on `main`, that its `proof-tokens/` is the
   tree of `main-0008:proof` with the judge's Lake files and that its code is the code that was
   prepared, that no `tokens-*` release exists and that the ruleset protects `tokens-*`; it
   writes record 8 on the merge commit, checks the nine records with `site/build.py --check
   --strict` together with all published ones and with the record store reader of the
   workflows, and writes, in its output directory `DIR`, the nine `tokens-000N/record.json` and
   `verdict.json` and `commands.sh`: the nine `gh release create` commands, in the order
   `tokens-0000` to `tokens-0008`, followed by the rebuild of the page (step 4). Read the files
   and the commands.
4. **Publish**, only while no run of **FLTspeedrun record** is in progress or queued (Actions,
   that workflow), and with no submission merged until step 5 is done. Create all nine
   releases in one go, `sh DIR/commands.sh`, and then rebuild the page once,
   `gh workflow run pages.yml`. The releases carry `record.json` and `verdict.json` only. The
   export of each is the asset of the release `main-000N` of the same proof, to which
   `export.url` points. While only some of the nine exist, the latest record of `tokens` sits on
   a commit without `proof-tokens/`, and a run started by a push publishes nothing for
   `tokens` (it says that the board is being seeded), so a merge in that window cannot publish a
   wrong record, but the page would show a partial board until it is rebuilt.
5. **Check**: `gh release list` shows `tokens-0000` to `tokens-0008`, immutable; the tags
   `tokens-0000` to `tokens-0007` are on the commits of `main-0000` to `main-0007` (their proofs
   are in `proof/` there, which `source.dir` says) and `tokens-0008` is on the merge commit of
   step 2 (`proof-tokens/`); the page shows three boards. Then
   `gh workflow run record.yml -f board=tokens` verifies record 8 of `tokens` again on hosted
   runners: it must end with "verified again: same export, score 1046985", and its build time is
   the first measurement of the 30-minute limit on a runner.

### 8.7 Per-board currency and the marker

A pull request is *current* for a leaderboard if the leaderboard's directory on `main` is the same
tree as at the merge base of the pull request with `main`: nobody has changed that directory since
the branch was created or last updated. A pull request can be merged only if it is current for every
leaderboard whose directory it changes. Changes to other directories, to `submissions/`, to the
judge or to the page do not matter (RULES.md, section 7). This is sound because `record.yml`
rebuilds and verifies the merged commit before it publishes, and because the squash merge of a
current pull request leaves each directory it changes exactly as it was judged.

Three places check it, all from commits and trees, never from the contents of a file:

| Where | When | What it writes if the pull request is not current |
|---|---|---|
| the gate of `judge.yml` | when a judgment starts, before the approval of the build matters | nothing is judged, and the report writes the status failure, "main changed DIR/ after this branch was last updated: merge main and push", and a comment "not current" that says what to do |
| the report of `judge.yml` | when the judgment ends: it reads the tip of `main` through the API before it writes success and again after it | the same failure, and the same note at the top of the comment, with the verdict below it marked as for information only |
| `stale.yml` (**FLTspeedrun stale**) | after every push to `main` that changes `proof/`, `proof-axioms/`, `proof-tokens/`, `proof-cost/` or `proof-lines/`, and by hand (`gh workflow run stale.yml`) | for every open pull request into `main`: the same failure on its head commit and the note at the top of the judge's comment (or a comment that holds the note), each only if it is not there yet |

Only the report ever writes success, and it reads the tip of `main` itself, so a judgment that began
before a push cannot undo a mark. A pull request that is current is left alone. The marker writes
nothing that is already there, so it can be run again at any time. A failure on one pull request
(its head gone, an error of the API) is listed at the end of its run, which then fails, and does not
stop the others. If the API's rate limit is reached, the run stops and says so: run it again later.
It needs four calls of the API for each pull request that it marks, two for one that is already
marked and none for one that is current.

**What your merge tool checks.** GitHub no longer checks that a branch is up to date, so before it
merges pull request N with head commit H, the tool checks:

1. The status `FLTspeedrun judge` of H is `success` and was created by `github-actions[bot]`
   (a commit status, not a check run of the same name, section 6).
2. Main has not changed what was judged. Read the tip T of `main`, and the merge base M of H and T
   (exactly one). The changed directories are those whose tree differs between M and H. For each of
   them the tree at T must be the tree at M.
3. The squash merge is the judged tree. The three-way merge R of H into T (what GitHub's squash
   makes, `git merge-tree --write-tree T H`) has no conflict, each changed directory in R is its
   tree at H, and between T and R nothing else changes but exactly one file under `submissions/`,
   named after the author of the pull request and added or modified. (If that file on `main`
   already has the same contents, the squash commit has no metadata and `record.yml` cannot
   publish it: the author must change the file.)
4. The record is still the one the judge compared with. For each changed directory, the latest
   release of its leaderboard has the score that the status names as the record, and its commit has
   that directory as `main` has it.
5. The judge has not changed meanwhile: no commit of `main` after the success of step 1 changes
   `judge/`, `.github/scripts/`, `.github/workflows/build.yml`,
   `.github/workflows/record.yml` or `.github/workflows/record-board.yml`. Otherwise build and
   judge it again first: re-run its newest run of **FLTspeedrun submission** (all jobs). It builds with
   `judge/` and the scripts of `main` as they are now, and when it ends GitHub starts a new run of
   **FLTspeedrun judge**, with the workflow and the scripts of `main` as they are then. The time of
   submission stays the same. Do not re-run the run of **FLTspeedrun judge** for this: a re-run uses the commit of
   `main` at which that run was first started, and so the old workflow and the old scripts.
6. No record run is active for a leaderboard whose directory it changes. A run that has not said yet
   which leaderboards it handles (its job **Plan** has not ended) counts for all of them.
7. It is its turn (section 8.2): on each leaderboard whose directory it changes, no other pull
   request that passes steps 1 to 5 was submitted earlier, and no earlier one that is current waits
   only for the judge (its build or judgment is running or awaits your approval, or it was set aside
   while a record was published), unless N passed step 1 more than an hour ago.

### 8.8 Switching to the per-board rule (once)

This was done on 2026-12-23. **Require branches to be up to date before merging** is off in the
ruleset `main`: the API shows `strict_required_status_checks_policy` as false. The marker has
been seen working on real records. After a record on Source tokens was merged, an open pull request
to that leaderboard was marked "main changed proof-tokens/ after this branch was last updated:
merge main and push" within about a minute, and pull requests to the other leaderboards were left
alone. The setting stays off. The steps below are kept as a record of how the switch was made.

In this order:

1. **Merge the maintenance pull request** that adds `stale.yml` (with the bypass), while **Require
   branches to be up to date before merging** is still ticked in the ruleset `main`. Check that the
   Actions tab lists **FLTspeedrun stale** and that **FLTspeedrun CI** passes on `main`. Until step
   3 GitHub still asks every pull request to be up to date, which the judge's comment no longer
   mentions: merge as before.
2. **Watch the marker work on the next record.** When the record is merged, **FLTspeedrun record**
   and **FLTspeedrun stale** both start. The log of the latter ends with a line "current N, not
   current M (newly marked K), skipped S, failed 0". Check one pull request of each kind: one that
   changes the directory of the new record has the status failure "main changed DIR/ after this
   branch was last updated: merge main and push" and the note at the top of the judge's comment, and
   one that changes only other directories keeps its status and its comment. Then run
   `gh workflow run stale.yml` once more. Its log must say "newly marked 0".
3. **Switch the setting off**: untick **Require branches to be up to date before merging** in the
   ruleset `main` (section 5.1) and turn off **Always suggest updating pull request branches**
   (section 1). Open both again and check them. From now on your merge tool makes the checks of
   section 8.7.
4. **Tell the contestants** in Discussions that a record on one leaderboard no longer holds up
   submissions to the others, and that the order of RULES.md, section 7 applies.

### 8.9 Introducing the board `cost` (once)

This board starts from history too, in the same way as `tokens` (section 8.6). Its records 0 to 13
are fourteen records of `axioms`, listed in RULES.md, section 7: the same proofs and exports, with
the same dates, submitters, models, summaries and entry numbers. `proof-cost/` starts as record 13,
the proof of `axioms-0023`. The scores are new counts: the judge of this repository judges the
fourteen exports again, on the board `cost`.

First check that the history is complete. Every published export must have a count
(`instructions.json`, section 8.10; if one is missing, run `gh workflow run cost.yml`), and no record
that is newer than the table in RULES.md may have a count that is at least 0.5% below the last number
of the table. If one has, it belongs to the history. Check this again if a submission to another
board is merged before step 5. Then, in this order:

1. **Tag ruleset.** Add the pattern `cost-*` to the ruleset `records` (section 5.2) and check that
   it shows five separate patterns. The tags must be protected from the moment they exist.
2. **Prepare the fourteen releases.** As for `tokens`, a script outside the repository does this. It
   is called `seed_cost.py`, and it publishes nothing. `seed_cost.py prepare` runs the judge of the
   branch on each export (`judge/judge.py verify --board cost`, with the counter and both kernels),
   three at a time, in about two hours. Put the counts into the table of RULES.md, in the same pull
   request.
3. **Merge the maintenance pull request** that adds the board, with the bypass, while no record run
   is in progress. **FLTspeedrun record** starts, finds no record of `cost` and does nothing for it.
   The page still shows three boards. Until step 4 the judge answers a pull request that changes
   `proof-cost/` with "the board cost has no record yet", so no submission to it can be merged.
4. **Finish and publish.** `seed_cost.py final` takes the merge commit and writes `record.json` and
   `verdict.json` of each release. Records 0 to 12 are on the commits of their `axioms` records, and
   record 13 is on the merge commit. `export.url` points to the export of the `axioms` release. The
   exports were judged side by side, so the script now puts the published count of the predecessor
   into `current_record` and `largest_record` of each verdict, and changes nothing else in it. It
   checks the records together with all published ones and writes the commands that publish them.
   Read the files and the commands, and run these while no run of **FLTspeedrun record** is in
   progress or queued. They create `cost-0000` to `cost-0013` in this order and then build the page.
5. **Check.** `gh release list` shows the fourteen releases, immutable, and the page shows four
   boards. Then `gh workflow run record.yml -f board=cost` builds record 13 again on a hosted runner
   and counts it there. The run must end with "verified again: same export". It gives both counts,
   and they should differ by at most about 0.1%.

### 8.10 The checking cost

The number of instructions that Lean's kernel executes to check a proof is used in two ways.

- **On the board `cost` it is the score.** The judge counts it when it judges a pull request, and
  the record run counts it again after the merge. This second number is stored in `record.json` with
  the release and never changes.
- **On the other boards it is for information** (`site/README.md`). It is counted after a record is
  published, by `cost.yml`. Most of this section is about these counts.

There is nothing to do for a new record. When a run of **FLTspeedrun record** ends, whatever its
outcome, **FLTspeedrun cost** starts. It counts every published export that has no count, neither in
the file nor in a record of the board `cost`, adds the numbers to `instructions.json` on the branch
`checking-cost` and builds the page again. If it fails, the record is not affected: the table says
"not yet measured", and the next run, or `gh workflow run cost.yml`, tries again. The exports of the
board `lines` are left out: they are those of another version of Lean, whose kernel would give numbers
that cannot be compared.

**The counter.** The number is that of the user-space instructions executed by `lake comparator`
with all the processes it starts. It is counted by a program, DynamoRIO with the small client in
`judge/cost/`, and not by the processor. The program always shows the kernel the same processor
type, so it does not matter which processor the runner has. Under the counter the kernel takes 1.5 to
3 times as long as without it, depending on the machine; the slowest export so far took 2 hours and 9
minutes. The limit is 5.5 hours. The counts of a run are stored together, when the last of them has
ended. One that fails does not affect the others.

`judge/cost/setup.sh` downloads DynamoRIO from the page of its releases on GitHub and accepts only
the archive whose SHA-256 is written in the script. If that download disappears, a maintainer has to
provide the same archive elsewhere and change the address in the script.

**Two counts are not equal.** Lean itself does not do exactly the same in every run. For the proofs
published so far the counts differ by at most about 0.1%, and usually by much less. For a proof that
makes the kernel calculate a lot they can differ by more: small test proofs did by up to 0.6%. This
matters in two places.

- *After a merge* the new count may, in a rare case, not be below the record. Count again (section
  8.3).
- *When the current record is verified again* the count may differ from the published one by at most
  0.5% (`COUNT_TOLERANCE` in `fltci.py`). If it differs by more, the run fails with
  "RE-VERIFICATION FAILED: same export, but this run counted ...". Nothing is changed by that, and
  the record stays. Run it again. If most runs are outside, find the reason: the proof makes the
  kernel calculate a lot, or something is wrong with the counter.

**The branch.** `checking-cost` holds that file and a README, and shares no history with `main`. It
was created by hand, with the counts made until then, and the workflow never creates it. Without the
branch or the file nothing is counted, and the page is built without the column.

**A wrong count.** This is about the file. The count of a record of the board `cost` is in its
release and cannot be changed. If it is wrong because of a defect of the counter, RULES.md, section
9, applies. The workflow never changes a count that is there. To check one, run
`gh workflow run cost.yml -f only=SHA256` with the SHA-256 of the export (`export.sha256` in
`record.json`): the job **Store the counts** logs the stored number and the new one, and leaves the
file alone. To replace one, delete its line from the file, on GitHub
(`https://github.com/AndrewVSutherland2/FLTspeedrun/edit/checking-cost/instructions.json`; the last
line of the list has no comma) or in a clone, and commit to the branch `checking-cost`. Then run
`gh workflow run cost.yml`, which counts the export again. This is safe while the workflow runs.

**Another version of Lean, or another counter.** All counts must be made in the same way. The
workflow stops if the file names another version of Lean than `judge/config.json`. It does not
notice a change of the counter (another version of DynamoRIO in `setup.sh`, or another client). In
both cases change `lean` or `counter` in the file, empty `exports` (`{}`), and run the workflow
until every export has a count (at most 40 in one run).

For the board `cost` this would be a new start. Its scores can be compared only while Lean and the
counter stay the same, and the page is not built if two records of that board name different ones.
So do not change either while the board is open. A small correction of the client that does not
change the numbers is possible: count a few published exports before and after, and compare.

### 8.11 Introducing the board `lines` (once)

This board has its own base, Lean and Mathlib `v4.38.0-rc2`, which stays as it is for the season. Its
record 0 is record 8 of `tokens`, ported to that base. In this order:

1. **Tag ruleset.** Add the pattern `lines-*` to the ruleset `records` (section 5.2) and check that it
   shows six separate patterns. The tags must be protected from the moment they exist.
2. **Base table.** Create the release `base-v2` with the asset `base.table.zst` of the new base, as
   `base-v1` was created. `judge/README.md` says how the file is made (with
   `FLT_JUDGE_BOARD=lines`); its SHA-256 and that of the uncompressed table must be the ones in
   `judge/config.json` (`bases`, `base_table`). Download it once and check:
   `FLT_JUDGE_BOARD=lines judge/fetch_base_table.sh FILE`.
3. **Merge the pull request** that adds the board, with the bypass, while no record run is in progress
   (section 7, item 3). It holds everything: the judge, the workflows, the texts, the proof in `proof-lines/`
   and one file under `submissions/`, `AndrewVSutherland2.lines.json`, from which record 0 is credited. It must
   change no other file there. **FLTspeedrun record** starts, finds no record of `lines` and does nothing. Until
   step 4 the judge answers a pull request that changes `proof-lines/` with "the board lines has no record
   yet", so no submission to it can be merged. Open submissions to the other boards need a new
   verdict, because `judge/` and `.github/` have changed.
4. **Record 0** is published from the merge commit of that pull request, so do this before another change of a
   workflow is merged (section 7, item 3). Other merges do no harm:
   `gh workflow run record.yml -f board=lines -f ref=FULL_SHA -f publish=true -f expect-record=0`
   (with `date` and `label`). The run builds the proof, counts its lines and runs the three kernels.
5. **Check.** `gh release list` shows `lines-0000`, immutable, and the page shows five boards. Then
   `gh workflow run record.yml -f board=lines` must end with "verified again: same export".

**What may change while the board is open.** The base (`bases` in `judge/config.json`) stays as it is, and so does
the way of counting (`FltLines.lean`): the lines of a record are compared with those of the next one, so both
have to be counted in the same way. The lists of permitted commands, attributes and kinds of syntax
(`judge/lines/counter/rules.txt` and `kinds.txt`) may be extended if someone asks for something usual that is
missing, when that changes no count of an existing record. A list only decides whether a file is refused, so a new
line cannot change a count; still count the current record again (`python3 judge/lines/local.py proof-lines`)
before the merge. Do not add what defines syntax, runs code, turns names or text into data, or hides
text (RULES.md, section 3). Nothing is taken from the lists, except to close a hole.

**If the judge reaches no verdict on this board,** look at the comment and at the step "Count the lines"
of the judge job. A counter that fails, reaches a limit (2 minutes for one file, 20 for all, 14,000 MB),
or prints anything but the JSON object that `judge/lines/measure.py` describes is an error and never a
score. The comment names the file, because the author can often help it, for example by splitting the file.
If it says "not plausible", read the files of the pull request before you do anything else: either the limits
under `plausible` in `judge/config.json` are too narrow for an honest proof, or a file has found a way to
make the counter print what it likes (`judge/README.md`).

**If the judge says that the build prints a warning that the rules refuse,** an `open` in the named line has two
readings. The author has to write the full name of the namespace (`judge/README.md`).

**What to look at before merging a record of this board:** the line "Names" of the judge's report. It says
which declarations of the export are not in the source as the counter read it. A few that `to_additive`,
`mk_iff` or a similar attribute made are normal; others have to be explained (`judge/README.md`).

### 8.12 The formatted lines

On the board `lines` a proof is laid out by the judge before its lines are counted (RULES.md,
section 5.6). The page shows the same number for the records of the other boards, for information.
There is nothing to do for a new record: after each run of **FLTspeedrun record**, whatever its
outcome, **FLTspeedrun formatted lines** (`formatted.yml`) counts every published record of `main`,
`axioms`, `tokens` and `cost` that has no count, adds the numbers to `formatted.json` and builds the
page again. If a count fails, the record is not affected. The page says that it is not yet counted,
and the next run, or `gh workflow run formatted.yml`, tries again. One count takes a few minutes. A
record that can never be counted is tried again after every run of **FLTspeedrun record**, and the
run of this workflow fails each time. A count written into the file by hand ends this. The workflow
is separate from `cost.yml`, so that neither waits for the other.

**The file** is on the branch `checking-cost`, next to `instructions.json`, with one line for each
record: `"tokens-0043": {"lines": 58750, "own": 411}`. `own` is the number of commands of the proof
that define or change syntax or tactics, register code with Lean, or run code while the proof is
built (`judge/README.md`, `lines/open/`). A maintainer adds the file once by hand, with the counts
made until then. The workflow never creates it. Without it nothing is counted, no run fails, and the
page is built without the column. Records of the board `lines` are not in it: the judge counts them.

**The first time,** add the file to the branch before the pull request with `formatted.yml` is
merged. The merge builds the page, and the column is then there from the start. Before the merge the
file does nothing: the programs on `main` read only `instructions.json` from this branch.

**The number is not checked as a score is.** The counter of the judge refuses a proof that defines
syntax, and almost all proofs of the other boards do. So `judge/lines/open/` has a changed counter,
which executes these definitions. **They are code of the submission, and they run in the counter.**
They run in the sandbox, without network, with an empty environment, and in a job without a token
beyond the checkout. But a hostile proof can make its own number wrong, or use up the memory or the
disk of its runner, so that its count fails. It cannot reach the number of another record: each
record has a job and a runner of its own, and the job that stores the numbers takes from each job
only the count of the record that was planned for it. The number is for information and never
decides a record.

**A wrong count.** The workflow never changes a count that is there. To check one, run

    gh workflow run formatted.yml -f only=TAG

The job **Store the counts** logs the stored count and the new one, which must be equal. To replace
a count, delete its line from the file, on GitHub or in a clone (the last line of the list has no
comma), commit to the branch `checking-cost`, and run the workflow. If a proof makes its number
wrong on purpose, write the right one into the file by hand: then it stays.

**Entry 0** (`main-0000`, `axioms-0000`, `tokens-0000` and `cost-0000`, which are the same proof) is
the one proof that the workflow cannot count. This version of Lean reads one of its files,
`OAI/NumberTheory/Beal/Klein/Definitions.lean`, only after the line
`public import Mathlib.Tactic.Coe` is added to it. So its count is made by hand, on Linux with the
programs that the judge needs (`judge/README.md`), in a clone that has the tags:

    D=$HOME/entry0; mkdir "$D"
    git archive main-0000 proof | tar -x -C "$D"
    sed -i '3i public import Mathlib.Tactic.Coe' \
      "$D/proof/OAI/NumberTheory/Beal/Klein/Definitions.lean"
    FLT_JUDGE_BOARD=lines judge/setup_base.sh "$D/base"
    judge/lines/open/setup.sh "$D/counter"
    judge/lines/open/measure.py --tag main-0000 --proof "$D/proof" --base "$D/base" \
      --counter "$D/counter" --out "$D/result.json"

The last command prints the two numbers. The file has them for all four records. Do not delete these
four lines unless you have a new count for them.

**Another way of counting.** All counts must be made in the same way. If the counter or its version
of Lean changes, change `NAME` in `judge/lines/open/measure.py` and `FORMATTED_COUNTER` in
`fltci.py` and in `site/build.py` with it. While the file names another `counter` or `lean`, the
workflow stops and the page has no column. Then:

1. Count entry 0 by hand, as above.
2. In one commit to the branch `checking-cost`, change `counter` and `lean` in the file, write the
   new count of entry 0 for its four records, and delete all other records.
3. Run the workflow until every record has a count (at most 40 in one run).
4. The board `lines` shows entries 0 to 7 before its records, for comparison. Their counts are in
   `site/content.toml` and do not come from the file. Copy the new counts of `tokens-0000` to
   `tokens-0007` there, in a pull request.

Do step 4 also if you replace the count of one of these eight records.

**Two workflows, one branch.** `cost.yml` and `formatted.yml` can write at the same time, each to
its own file. GitHub refuses the second write if the branch has moved. The job then reads its file
again and tries again, up to three times. If it still fails, nothing is lost: the next run counts
these records again.

## 9. Checks after setup

Run these once, in order, before announcing the contest. Each names what must be seen.

1. Push `main`. *Expected:* the Actions tab lists eleven workflows and shows no "invalid
   workflow file" (in particular `record.yml`, `record-board.yml`, `page.yml`, `pages.yml`,
   `cost.yml` and `formatted.yml`, which use `queue: max`).
2. Publish the seeds (section 7). *Expected:* releases `main-0000`, ... and `axioms-0000`,
   ..., each marked Immutable, each tag on its commit; the page shows every leaderboard that has
   records (the boards `tokens`, `cost` and `lines` were added later, sections 8.6, 8.9 and 8.11).
3. From a second account, open a pull request from a fork that changes one file under
   `proof/` and adds `submissions/LOGIN.json`, named after the login of that account.
   *Expected:* no job starts; after approval one build runs; a comment by
   `github-actions[bot]` with one section (main) and the status `FLTspeedrun judge` appear
   on the head commit. Then change the same file under `proof-axioms/` too. *Expected:* a
   section for each board; green only if both are records. Then a pull request from the fork
   that changes `proof-tokens/` with `aesop` in one proof. *Expected:* the first job of the
   build fails within a minute ("Not built: Source tokens: breaks the rules of the board"), no
   build runs, and the comment lists the violation with its file, line and word.
4. From the fork, open a pull request that also edits `.github/workflows/submission.yml`.
   *Expected:* after approval, the comment says "not accepted", the status is red, and the
   merge box demands a code owner's review.
5. Try to delete the tags `main-0000`, `axioms-0000`, `tokens-0000`, `cost-0000` and `lines-0000` and
   to push to `main` directly. *Expected:* all refused.

## 10. Opening submissions

When the preview ends:

1. Remove the notice from `site/content.toml` (`notice` under `[site]`), from the top of the
   README and its "How to submit" section, and from the pull request template. Replace
   "draft rules" and "once submissions open" wherever they appear.
2. On the page, name the navigation item "Submit" again and restore the submission text of
   the `submit` section; keep a visible link for feedback. Restore the entry for a new record
   in `.github/ISSUE_TEMPLATE/config.yml`.
3. Check that the proof directories on `main` are the trees of the current records
   (`gh workflow run record.yml` verifies every board again).
4. Announce the opening. The seed scores quoted in the README stay as history; the
   leaderboard is the place for current numbers.
