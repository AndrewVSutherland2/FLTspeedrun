# Repository setup (for the owner)

The workflows in this directory assume the settings below. None of them can be set from a
workflow, and the token used for automation cannot read or change Actions settings, so each
has to be set by hand in the GitHub web interface. Every item says where it is, what to
choose and, in one sentence, why.

There are three leaderboards, of equal standing, each with its own directory and its own
records (`judge/config.json`, `"boards"`, is the list every program reads):

| Board | Name on the page | Record proof | Records |
|---|---|---|---|
| `main` | Bytes above Mathlib | `proof/` | releases `main-0000`, `main-0001`, ... |
| `axioms` | Bytes from the axioms | `proof-axioms/` | releases `axioms-0000`, `axioms-0001`, ... |
| `tokens` | Source tokens | `proof-tokens/` | releases `tokens-0000`, `tokens-0001`, ... |

A pull request may change one, two or all three directories; each changed directory is judged
on its own board, and the status is green only if every one of them is a new record there. The
board `tokens` ranks the source tokens of its directory (`judge/flttokens.py`), has source rules
of its own and a build limit of 30 minutes; a directory that breaks those rules or does not have
fewer tokens than the record is refused before anything is built. Each record also carries an
entry number, the number of the submission, which is the same on every board on which one
commit set a record. The page identifies records by their entry numbers, and the release tags
keep the record number of each board.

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
| Pull Requests → Allow merge commits, Allow rebase merging | off | One merge method, so that what lands on `main` is always the tree that was judged. |
| Pull Requests → Always suggest updating pull request branches | on | A submission must contain the current records before it can be merged (section 5). |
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
| Settings → Pages → Build and deployment → Source | **GitHub Actions** | `pages.yml` builds the page from the record releases; there is no branch to publish from. |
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
| Require a pull request before merging | on; required approvals **0**; tick **Require review from Code Owners**; allowed merge methods: **Squash** | Every change is a pull request, and one that touches anything but Lean files under `proof/`, `proof-axioms/` and `proof-tokens/` and JSON files directly under `submissions/` cannot be merged without a code owner's explicit approval. |
| Require status checks to pass | on; tick **Require branches to be up to date before merging**; add the check **`FLTspeedrun judge`** (type the name and press +; choose the source **GitHub Actions** once the status has been reported for the first time) | Only a commit the judge accepted can be merged (every directory it changes is a new record of its leaderboard), and because the branch must contain the current `main`, the tree that is merged is exactly the tree that was judged. |

Do not add any job of `FLTspeedrun submission` (such as "Build proof") or of
`FLTspeedrun CI` as a required check: see section 6.

### 5.2 Tag ruleset `records`

| Field | Value | Why |
|---|---|---|
| Enforcement status | Active | |
| Bypass list | empty | |
| Target tags | four patterns: `main-*`, `axioms-*`, `tokens-*` and `base-*` | The record stores of the three leaderboards and the base table. |
| Restrict updates, Restrict deletions, Block force pushes | on | A record tag, once created, cannot be moved or removed. |
| Restrict creations | **off** | `record.yml` creates `main-NNNN`, `axioms-NNNN` and `tokens-NNNN` with the workflow token, and that token cannot be put on a bypass list. |

After saving, open both rulesets again and check them. `main` must list the status
`FLTspeedrun judge` explicitly, with GitHub Actions as its source. `records` must show four
separate inclusion patterns, one each for `main-*`, `axioms-*`, `tokens-*` and `base-*` (typed
into one field, separated by commas, they become a single pattern that matches nothing). The
`github-pages` environment must allow `main` and no other branch.

Tags can still be created only by someone with write access or by a workflow job that was
granted `contents: write`; the only such jobs are the publish jobs of `record.yml`.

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
   `judge/README.md`.
2. **Seed records.** Each seed is a commit of `main` whose `proof/` (or `proof-axioms/`)
   is that record, and which adds or changes the one file under `submissions/` that names
   its submitter. (The seeds of season 1 are older than that directory. Their commits have
   a single `submission.json` at the top instead, and the workflow still reads it from
   such a commit.) Publish them in order, board by board, with the same workflow that
   publishes every later record:

       gh workflow run record.yml -f board=main -f ref=FULL_SHA -f publish=true \
           -f expect-record=N -f date=YYYY-MM-DD -f label="SHORT NAME"

   and likewise with `board=axioms` or `board=tokens`. With `board=all` (and no
   `expect-record`; `both`, its former name, is still accepted) one run handles every
   directory of the commit; directories that are identical and have the same time limit
   (`main` and `axioms`) are built once and judged for each board. The board `tokens` was
   seeded differently, by hand (section 8.6). Runs queue and execute one at a time. A run
   refuses to publish unless the proof is valid, strictly smaller than the previous
   record of its board and a descendant of that record's commit, and unless `N` is the
   next number of the board. The page is built once each leaderboard has a record.
3. **A limit of the workflow token.** GitHub lets the workflow token create a tag only on a
   commit whose files under `.github/workflows/` are identical to those of `main` (or
   absent). Therefore create the seed commits before the workflows are added to `main`, or
   do not change a workflow between creating the seed commits and publishing them; and
   do not merge a workflow change while a record run is in progress. If a run cannot create
   its release for this reason, publish by hand (section 8.4).

## 8. Running the contest

### 8.1 Approving a build

A pull request from a contestant shows "workflows awaiting approval". Approve only if the
pull request changes nothing but Lean files under `proof/`, `proof-axioms/` and
`proof-tokens/`, and one file `submissions/YOUR-GITHUB-LOGIN.json`, where `YOUR-GITHUB-LOGIN`
is the GitHub login of the author of the pull request:

    gh pr diff NUMBER --name-only

A contestant who has submitted before updates their own file. The judge checks the name
against the login of the author, in any letter case, so it refuses a pull request that adds
a file under another name or changes the file of somebody else.

(The judge also reports this, as the pending status "Only permitted files are changed", if
GitHub starts it for runs that await approval; see section 9, step 3.) A pull request that
changes `proof-tokens/` is checked against the rules of that board before anything is built:
if the comment already says "not accepted" with a list of violations or a token count that is
not below the record, there is nothing to approve.

### 8.2 Merging a record

Merge when all of these hold: the comment by `github-actions[bot]` has a section for each
directory the pull request changes, and each says the proof is valid and smaller than the
record of its leaderboard; the status `FLTspeedrun judge` is green on the last commit;
GitHub asks for no code-owner review and offers the merge without a bypass. Use the squash
button, and remove any `[skip ci]`-style text from the commit message.

### 8.3 After the merge

The run **FLTspeedrun record** starts on `main`, publishes a record (`main-NNNN`,
`axioms-NNNN`, `tokens-NNNN`) for each board whose directory changed, all with the same entry
number, and redeploys the page. If no run starts (the commit message contained a skip
instruction), start it:

    gh workflow run record.yml -f publish=true

The record is credited to the submitter named in the metadata of the commit that is built:
the one file under `submissions/` that this commit adds or changes relative to its parent.
The command above builds the head of `main`. If `main` has moved on since the submission
was merged, name the commit that merged it, here and in the commands below:

    gh workflow run record.yml -f publish=true -f ref=FULL_SHA

Check the outcome for each leaderboard whose directory changed: its release exists, and the
proof directory at the record's tag is the one on `main`.

If the run fails for a board, `main` holds in that board's directory a proof that is not
a record. The judge compares each directory on `main` with the tree of its current record
and refuses every submission to a leaderboard while they differ, so repair it:

- If one board published and the other failed, keep the published one. Read the failed
  job. If the cause was the runner (a download, a package source), re-run the failed jobs
  of the same run (`gh run rerun RUN_ID --failed`, or the button in the Actions tab): the
  proof is not built again. Otherwise remove the cause and run the workflow again for that
  board (`gh workflow run record.yml -f board=BOARD -f publish=true`). If it cannot be
  published, restore only that board's directory to the tree of its current record, with a
  pull request (owner's bypass). Leave the file under `submissions/` as it is: it is read
  only from the commit that adds or changes it.
- If the run stops with "NOT PUBLISHED: ... the commit has no metadata", the commit it built
  changes no file under `submissions/`, or more than one. It is then not the commit that
  merged the submission. Run the workflow again with `-f ref=FULL_SHA` naming that commit.
- If every release of the run exists and only the deployment of the page failed, run
  `gh workflow run pages.yml`. Leave the proofs and the releases as they are.
- Never move or delete a record tag.

For the same reason, never change a file under `proof/`, `proof-axioms/` or `proof-tokens/` on
`main` except by merging a submission that the judge reported as a record. A change that leaves
the ranked number as it was (a comment, a blank line) can publish nothing, and the directory
then differs from its record. The run fails with "NOT PUBLISHED: ... gives the same export"
(or, for `proof-tokens/`, "... does not have fewer tokens"; there a smaller source with the same
export is a record), and submissions to
that leaderboard are refused until the directory is restored.

Do not change files under `submissions/` on `main` by hand either. A commit of `main` that
changes one of them while a proof directory differs from its record would be published as a
record credited to that file.

### 8.4 Publishing by hand

If verification succeeded but the release could not be created, the publish job has kept
everything in the artifact `record-verdict-BOARD` (BOARD is `main`, `axioms` or `tokens`):

    gh run download RUN_ID -n record-verdict-BOARD -D out
    gh release create BOARD-NNNN --target COMMIT_SHA --title "NAME, record N: SCORE UNIT" \
        --notes "Published by hand from run RUN_ID." \
        out/record.json out/export.ndjson.zst out/verdict/verdict.json
    gh workflow run pages.yml

(NAME and UNIT as in the titles of the other releases of the board: "Bytes above Mathlib" and
"canonical bytes", "Bytes from the axioms" and "canonical bytes", "Source tokens" and "tokens".)
The record file already carries its entry number; do not change it.

### 8.5 Other routine actions

| Task | Command |
|---|---|
| Verify the current records of all boards again (rebuild, compare the export, run every kernel) | `gh workflow run record.yml` |
| Verify the current record of one board | `gh workflow run record.yml -f board=tokens` (or `main`, `axioms`) |
| Rebuild the page (after editing or removing a release by hand) | `gh workflow run pages.yml` |
| Judge a pull request again (after a failure of the infrastructure) | re-run the failed **FLTspeedrun judge** run from the Actions tab |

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

## 9. Checks after setup

Run these once, in order, before announcing the contest. Each names what must be seen.

1. Push `main`. *Expected:* the Actions tab lists six workflows and shows no "invalid
   workflow file" (in particular `record.yml`, which uses `queue: max`).
2. Publish the seeds (section 7). *Expected:* releases `main-0000`, ... and `axioms-0000`,
   ..., each marked Immutable, each tag on its commit; the page shows every leaderboard that has
   records (the board `tokens` was added later, section 8.6).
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
5. Try to delete the tags `main-0000`, `axioms-0000` and `tokens-0000` and to push to `main`
   directly.
   *Expected:* all refused.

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
