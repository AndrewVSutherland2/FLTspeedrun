# site/: the FLTspeedrun page

`build.py` turns the records in `records/` into the public page: one self-contained
`index.html` (styles, script, charts and data inline; no external requests of any kind) and a
machine-readable `records.json`. GitHub Pages serves the output directory.

    python3 site/build.py                         # records/ -> _site/
    python3 site/build.py --records DIR --out DIR
    python3 site/build.py --check --strict        # validate only; warnings are errors
    python3 site/test_build.py                    # tests

Python 3.11 or later, standard library only. The output is a pure function of the records directory,
of `content.toml`, `style.css` and `site.js`, and of two things in `judge/config.json`: the
directory of each leaderboard and the minimum improvement of a record (no
clock, locale, environment or network), so the same input gives byte-identical output.

| File | Role |
| --- | --- |
| `build.py` | validation, charts, tables, page assembly |
| `content.toml` | every piece of fixed prose, every label, the leaderboards and their wording, the repository URL, the frozen base |
| `style.css`, `site.js` | inlined into the page; the script adds the leaderboard toggle and the chart tooltips |
| `test_build.py`, `tests/` | tests, and the hostile records they build from |

Options: `--chart-x record|date` overrides `chart.x` in `content.toml`; `--notice TEXT` puts a
plain-text banner at the top of the page (used for sample builds); `--content FILE` selects
another content file (`style.css` and `site.js` are read from beside it); `--instructions FILE`
selects another file of checking costs than `instructions.json` in the records directory, and
`--formatted FILE` another file of lines after formatting than `formatted.json`.

## Leaderboards

The leaderboards are data. `[boards]` in `content.toml` lists them in `order`, and the
records directory has one subdirectory per leaderboard, named by its id:

    records/main/NNNN.json      ranked by canonical bytes above the frozen base ("score")
    records/axioms/NNNN.json    ranked by canonical bytes from the axioms ("total.score")
    records/tokens/NNNN.json    ranked by tokens of the source ("source.tokens")
    records/cost/NNNN.json      ranked by instructions of the check ("cost.instructions")
    records/lines/NNNN.json     ranked by lines of code in the judge's layout ("lines.lines")

The page shows every board of `boards.order` that has a directory, in that order, and leaves
out the others: four boards while `records/lines/` does not exist, five with it. A directory that is
not a board of `boards.order`, an empty board directory, or no board at all is an error, and so is
a `.json` file directly in `records/` other than `pending.json`, `instructions.json` and
`formatted.json`.
(`page.yml` builds once any board has a record, and
writes no directory for a board that has none.) `records/published.txt`, if present, gives the
time at which the release of each record was created, one line `BOARD-NNNN TIME` each
(`fltci.py records` writes it from the release listing); it is used only to number the records
published without an entry number (below). `records/pending.json`, `records/instructions.json` and
`records/formatted.json` are described below as well. Each board numbers its records from `0000`
without gaps, and each is checked for strict improvement on its own ranked number. Record 0 is the
baseline of its board, unless `content.toml` gives the board another one (below). A
record on one board need not be a record on another, but every record carries every measurement it
has: the page ranks a board by its own number and shows the others as informational columns.

**Entries.** The record number counts the records of one board, so the same submission can
have different numbers on different boards (record 19 of Bytes above Mathlib and record 9 of
Source tokens, say). The page therefore never shows it. It names every record by its entry
(`entry`, the number of the submission, the same on every board on which it set a record):
"Entry 19" in the tiles, the tables, the list of recent records, the chart labels, tooltips
and descriptions. Each table starts with two columns, Rank (1 for the current record, then
2, 3, ... down the history; none for a row that is not a record) and Entry. The record number remains
in the release tags (`main-0019`, `tokens-0009`) and so in the source and diff links built from
them. Two records of one board may not have the same entry.

**Submissions that are being verified.** `records/pending.json`, if present, lists the submissions
that are merged and have no record yet: `{"pending": [...]}`, for each board oldest first, each with
the keys `board`, `commit`, `dir`, `date` (of the merge), `state`, `entry`, `submitter`, `models`,
`summary`, `pr` and `score` (the ranked number, as the judge reported it before the merge). The last
six may be null. `fltci.py records --pending` writes it, from the default branch, the releases and
the runs of the record workflow, each time the page is built. `state` is `verifying` (a run is there
to publish it), `failed` (that run ended without a record) or `merged` (no run is known), and the
page says so in the words of `content.toml` (`pending_...`). Such a submission appears in two places
only: under a dashed line at the foot of the tile of its board, and as the first row of its table,
without a rank and without a link to a release. The number in the tile, the charts, the recent
records, the board that is selected first and `records.json` know only records. Its row has the id
that the row of its record will have (`#main-42`), so a link to it stays good. The text is
untrusted and goes through the same checks as that of a record. An error in the file stops
the build; `page.yml` then builds the page without it.

The records published before entry numbers existed have no `entry` field. `derive_entries`
gives them theirs, by the same rule as `derive_entries` in `.github/scripts/fltci.py` (the two
must agree): those records of all boards are grouped by commit (one commit is one submission),
the groups are ordered by their earliest date, then by the time at which their earliest release
was created (only if `published.txt` has it for every one of them), then by their first record
(the smallest record number, and of those the first board of `boards.order`), and numbered from
0. For the records published so far that gives entry N to the commit of `main-000N` and
`axioms-000N` (N up to 19) and entry 20 to `main-0020`. A record with the field keeps it.

Each `[boards.ID]` table gives the board's display name and one-line description, its unit
(long, as in "canonical bytes", and short, as written after a number), the measure it is ranked
by (`ranked`: one of the measures of `MEASURES` in `build.py`), its colour (`slot`, 1 to 8,
distinct), its number format (digit-group separator, the decimals of its percentages, and
`billions`, the short and the long word for billions, on a board whose numbers are too long to
read), the titles of its chart, the heading of its ranked column, the informational measures
(`also`: a column each, shown once some record of the board has the number), and up to four HTML
fragments: `intro` (above its chart), `notes` (below its table), `method` (added to "How the scores
work") and, if the board needs one, `submit` (added to "How to submit"). The id is the record tag
prefix, the directory name and the deep link (`#main`); it is never shown. Nothing in `build.py`
assumes how many boards there are or what their unit is.

**Proofs that are shown for comparison.** The baseline of every leaderboard is OpenAI's original
proof. On the first four it is record 0. It cannot be a record of `lines`, because it defines
tactics and notation of its own, and neither can the entries after it. So there the table
`[boards.lines.baseline]` in `content.toml` lists the proofs that the page shows before the records:

| Key | Value |
| --- | --- |
| `proofs` | a list of tables, oldest first, now for entries 0 to 7. `release` is the release tag of a record of another board (`tokens-0000` to `tokens-0007`), `lines` its lines and `own` the number of its commands that define or change syntax or tactics, or run code. The first proof is the baseline. The page takes from each release the entry, the date, the label, the submitter, the models, the summary, the facts about the files and the links |
| `about` | an HTML fragment, shown under the table: what the asterisk means there |

These counts are part of the content, like the texts: they were made once, for proofs that do not
change, so the baseline and the reductions do not depend on a file that the page gets from
elsewhere. If `formatted.json` (below) has another count for one of these releases, there is a
warning, and the whole page shows the count of `content.toml`. The main `README.md` says how the
proofs were counted and repeats the lines of the baseline, and `test_build.py` compares the two.
Entry 8 is not in the list, because record 0 is the same proof on the newer base.

Any board that is ranked by `lines.lines` may have such a table, and it is optional. The store is
read and checked without it. Then the page puts the proofs in front of the records, for display only
(`compared_with` and `Board.rows` in `build.py`). The reduction, the percentages, the charts and the
tooltips refer to the first of them, and the change of record 0 to the last, the row under it in the
table. What counts records or looks for one does not see them: the numbers of the releases, the
ranks, the number of records, the recent records, the current record and the score to beat. In the
table they have no rank, an asterisk at the number and no line about checks (those were made on
another base). Their tokens are missing, because those of the other board were counted by another
program. In the chart of the board they are hollow points. In `records.json` the first is under
`baselines` and the others under `comparisons`, not in the list of records.

A proof is left out if the store does not have its release, or if the same entry has a record on the
board itself. Without the first proof none is shown, and record 0 is the baseline. The lines must go
down from one proof to the next and stay above those of record 0, and the dates must not go back.
Anything else is a mistake in `content.toml` and stops the build, as elsewhere in that file.

**The next record.** Each tile gives the largest score that would be a new record
(`judge/improvement.py`, RULES.md, section 7). The rule holds for pull requests opened from a stated
time on. The page has no clock, so it shows that time in words, before and after it.
On a board that has had the rule from its start (`cost`, `lines`), the page says that it holds for
every pull request. On a board where a record may not have more source tokens than the one before it
(`tokens_must_not_rise` in `judge/config.json`: `lines`), the tile gives the largest number of
tokens as well.

**Boards with a base of their own.** `[base]` in `content.toml` is the base that the footer names.
The board `lines` has another one (`bases` in `judge/config.json`), and its `intro` fragment names
it. Its numbers of canonical bytes are measured on that base, so its table does not show them.

**Numbers in billions.** The scores of `cost` have 12 or 13 digits. The page shows them in billions
with four digits (297.5 billion and 1,312 billion, or 297.5 bn and 1,312 bn where space is short), so
that a step of 0.5% can be seen. The short form is not B, which could be read as bytes. The exact
number is under it in the table, and in the tooltips. The score to beat is given exactly, and in
billions it is rounded down, so that it never promises too much.

No board is shown first by name. The page lists the boards in `boards.order` everywhere, gives
each the same weight, and on a first visit selects the board whose record changed most
recently (latest date, then highest pull-request number, then the first in `boards.order`).

**Corrections.** The release of a record cannot be edited. If a name or a phrase in it is wrong,
`[corrections]` in `content.toml` says what the page and `records.json` show in its place.
`submitters` maps a submitter as published to the name to show, on every record, also on later
ones, and on submissions that are being verified. The name is also replaced in every summary that
mentions it as a whole word, but not in a link or a handle. `summaries` maps a release tag to a pair, the
phrase as published and the phrase to show. `models` maps a release tag to the list of AI models to
show. The release keeps the original text. A correction that matches nothing does nothing.

## The checking cost

The checking cost is the number of instructions executed when Lean's kernel checks the export of a
record. It is on the page in two ways.

- **It is the score of the board `cost`.** The judge counts it, and it is in the record (`cost`, see
  the schema below).
- **On the boards `main`, `axioms` and `tokens` it is the column "Checking cost", for information.**
  The table shows it in billions, with three significant digits below 1,000 billion and to the
  nearest billion above. The exact number is in the tooltip of the cell, in the tooltip of the
  board's chart and in `records.json` (`kernel_instructions`, absent if there is no count). It is
  not counted for the board `lines`, whose proofs are checked with another version of Lean.

If an export has a record on `cost`, all records with this export show the count of that record. For
all other exports the count comes from the file `instructions.json`. All counts on the page have to
be made in the same way. The build stops if two records of `cost` name different versions of Lean or
different counters. If `instructions.json` names others than the records do, the build leaves the
file out and says so.

What is counted: the user-space instructions executed by `lake comparator` of Lean v4.36.0, the
command with which the judge runs the Lean kernel (`run_lean` in `judge/run_kernels.py`), with all
the processes that it starts. So reading the proof export and comparing the statement count too. The
work of the operating system does not count, and the kernel con-ron is not measured.

How it is counted: by a program, not by the processor. The program is
[DynamoRIO](https://dynamorio.org) with the small client `judge/cost/icount_client.c`. It always
shows the kernel the same processor type, whatever the real one is, so the count does not depend on
the machine. (Without this, the C library and the library for large numbers would choose other
routines on another processor.) Two counts of the same proof are not equal, because Lean itself does
not always do exactly the same. For the proofs published so far they differ by at most about 0.1%,
and usually by much less. For a proof that makes the kernel calculate a lot they can differ by more
(`RULES.md`, section 5.5).

The 72 exports published until 26 December 2026 were also counted with the instruction counter of a
processor (AMD Ryzen AI Max+ 395). For 71 of them the two numbers differ by less than 0.3%. The
original proof, record 0, has 3.5% fewer instructions here. It makes the kernel copy and shift large
numbers, and the library for them (GMP) has shorter routines for the processor type that the program
shows than for that processor.

The counts of the other boards are not in the records, which are published before anything is
counted. They are in the file `instructions.json` on the branch `checking-cost`, by the SHA-256 of
the export, so records of several boards that share an export share its count:

    {"lean": "4.36.0", "counter": "DynamoRIO 11.3.0", "unit": "user-space instructions",
     "exports": {"SHA-256 of an export": 3511182520650, ...}}

No other key is allowed. `counter` names the program that counted, with its version. A count is an
integer from 1 to 2^53 - 1. `html.checking` in `content.toml`, shown under each table with the
column, names the version of Lean and the counter. A record without a count shows
`labels.not_measured`, a board without any count has no column, and a count for an export of no
record is ignored.

Nobody has to do anything for a new record. `.github/workflows/cost.yml` runs after each record run,
counts every published export that has no count and no record on `cost`, adds the numbers to the
file and has the page built again. `fltci.py records` puts a copy of the file next to the records
for `build.py`. If there is none, the page has no such column. Section 8.10 of `.github/SETUP.md`
says how to remove a wrong count.

**Counting an export yourself.** For your own proof, follow "Checking a proof for Checking cost" in
the main `README.md`. This is about the export of a published record. Anybody can count one on an
x86-64 Linux machine. It takes 1.5 to 3 times as long as `lake comparator` itself, depending on the
machine, so between some minutes and two hours or so for the records so far, and up to 10 GB of
memory. The commands are for Ubuntu 24.04, in a clone of this repository, with
[elan](https://github.com/leanprover/elan) installed. First the preparation:

    sudo apt-get install bubblewrap curl gcc libc6-dev zstd
    sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
    sudo install -d -o "$USER" /opt/softcount
    judge/cost/setup.sh /opt/softcount/tools

The second command lets bubblewrap, the sandbox in which lake runs the kernel, work without root. It
holds for the whole machine until the next start, so see what `judge/README.md` says about it
("Scoring a proof on your own machine"). `setup.sh DEST` downloads DynamoRIO, checks its SHA-256 and
compiles the client. `DEST` must not exist yet or be empty, and it must not be in `/home`, `/root`,
`/run`, `/tmp` or `/var`: the sandbox hides these from the kernel, and the counter has to run there.

Then, for one export (`DIR` is a directory for the files, `SHA256` is `export.sha256` of the record
in `records.json`, and `main-0035` is its release):

    export GITHUB_REPOSITORY=AndrewVSutherland2/FLTspeedrun
    python3 -I .github/scripts/fltci.py cost-export --tag main-0035 --sha SHA256 --out DIR
    lean=$(elan run --install leanprover/lean4:v4.36.0 lean --print-prefix)
    python3 -I judge/cost/count.py --tools /opt/softcount/tools --lean "$lean" \
        --challenge judge/challenge --export DIR/export.ndjson --out DIR/result.json

The first two commands get the export from its release and check it; `count.py` takes any other
export of a proof as well. It prints the count and writes it to `DIR/result.json`. If the kernel
does not accept the proof, or if the count is not complete, it says so and there is no such file.
Nothing is sent to GitHub.

## The lines after formatting

The tables of all boards but `lines` have the column "Formatted lines", for information: the lines
of the proof in the judge's own layout, counted as on `lines` (`RULES.md`, section 5.6). It stands
in place of the lines of the files as submitted, which do not measure the same thing. Those are
still in every record (`source.lines`, `source.code_lines`) and in `records.json`. The table of
`lines` does not have the column, because the number is the score there.

The counts are in the file `formatted.json` on the branch `checking-cost`, beside
`instructions.json`, and reach the page in the same way. They are listed by release tag:

    {"lean": "4.38.0-rc2", "counter": "fltlines-open 1", "unit": "lines",
     "records": {"tokens-0007": {"lines": 85939, "own": 74}, ...}}

No other key is allowed. `lines` is an integer from 1 and `own` an integer from 0, both up to
2^53 - 1. `own` is the number of commands of the proof that define or change syntax or tactics,
register code with Lean, or run code while the proof is built (`judge/README.md`).
`lean` and `counter` say what counted. They must be the version of Lean of the board `lines` in
`judge/config.json` and `FORMATTED_COUNTER` in `build.py`, which is `NAME` in
`judge/lines/open/measure.py`. Other counts cannot be compared with the scores there, so the page is
then built without the column, with a warning. It does not show the two values.

If `own` is not 0, the number has an asterisk. The tooltip of the number gives `own`, and a screen
reader hears `labels.own_words` in place of the asterisk. `html.formatted` in `content.toml`, shown
under each table with the column, explains both. A record without a count shows
`labels.not_counted`, a board without any count has no column, and a count for a release that is not
there, or for a record of `lines`, is ignored.

## The page

From the top: the masthead (the challenge, how to take part, the theorem), one tile per board
(current record, reduction from the baseline, date, submitter and models, and the largest score that
would be the next record; one column on a phone, two by two at middle widths, on a wide
screen four in a row, or three and two when there are five), the overview chart next to the list of
recent records, then the leaderboards under a toggle, then how the scores work, how to submit, the
background and the footer. The order of the sections is `page.sections`.

**The toggle.** The leaderboards section holds a tab list (`role="tablist"`, one
`<button role="tab">` per board with `aria-controls` and `aria-selected`) and one panel per
board (`<section id="BOARD">` with its heading, description, chart and table). The tab list is
`hidden` in the HTML and no panel is: without JavaScript every board is shown, one after the
other, and the tiles link to them. `site.js` shows the tab list, turns the panels into tab
panels and shows only the selected one. It selects, in this order, the board named by the
address (`#tokens`, or the row of an entry on it such as `#tokens-7`), the board chosen on the last visit
(`localStorage` key `fltspeedrun.board`; ignored where storage is unavailable), and the board
the build marked as selected. Clicking a tab, or the arrow keys, Home and End on a focused tab,
select a board and put its id in the address. Printing shows every board.

**Recent records.** The latest `leaderboard.recent` entries across all boards, newest first
(by date, then by entry): the records of different boards that have the same entry are one
item. Each item gives the entry, the date, submitter and models, one line for each board on
which the entry set a record with its step (percentage change from the row under it in the table of
that board, which is the previous record or a proof shown for comparison), and the summary.

## Record schema

Every key is required except `label`, `source.tokens`, `cost` and `lines`, and no other key is
allowed.

| Key | Type | Constraints |
| --- | --- | --- |
| `board` | string | the id of a board of `boards.order`; equals the name of the directory the file is in |
| `record` | integer | equals the `NNNN` of the file name |
| `entry` | integer, optional | the number of the submission, the same on every board on which one commit set a record (0 to 999,999), and different from the entry of every other record of the same board; absent in the records published before entry numbers existed, whose entry is then derived from the commits (`derive_entries` in `build.py`, see Entries; `entry` in `records.json` has it) |
| `label` | string, untrusted, optional | short name of the entry; shown up to 40 characters; may be absent or `null`, and is then left out of the page |
| `date` | string | `YYYY-MM-DD`, a real date, not earlier than the previous record's on the same board |
| `submitter` | string, untrusted | shown up to 80 characters |
| `models` | list of strings, untrusted | may be empty (shown as "none"); each shown up to 60 characters; up to 8 shown |
| `summary` | string, untrusted | one line on what changed; shown up to 300 characters |
| `score` | integer | canonical bytes above the frozen base; at least 1; equal to `declBytes + exprBytes + levelBytes` of `fields` |
| `fields` | object | the parts of `score`: `closure`, `expressions`, `levels`, `declBytes`, `exprBytes`, `levelBytes` (integers, 0 or more) |
| `total` | object | the same measurement from the axioms: the six keys of `fields` plus `score`, which equals the sum of its three byte counts and is at least the top-level `score` |
| `source` | object | `commit` (40 lowercase hex digits), `dir` (an entry of the list `site.proof_dirs` in `content.toml`: `"proof"`, `"proof-axioms"`, `"proof-tokens"`, `"proof-cost"` or `"proof-lines"`; records 0 to 7 of the board `tokens` say `"proof"` and records 0 to 12 of the board `cost` say `"proof-axioms"`, because their proofs are there at their tags), `modules`, `lines`, `code_lines` (at most `lines`), `bytes` (integers, 1 or more), and optionally `tokens` (integer, 1 or more, or `null`; required on a board ranked by it) |
| `cost` | object | `instructions` (integer, 1 or more), `lean` (the version of Lean whose kernel was counted, `"4.36.0"`) and `counter` (the program that counted, with its version, `"DynamoRIO 11.3.0"`); required on a board ranked by `cost.instructions`, where all records name the same `lean` and `counter`, and not allowed on the others |
| `lines` | object | `lines` (integer, 1 or more: the lines of code in the judge's layout, not those of the files, which are `source.lines` and `source.code_lines`) and `counter` (the program that counted, with its version, `"fltlines 1"`); required on a board ranked by `lines.lines`, and not allowed on the others. On that board `source.tokens` is the count of the same program |
| `export` | object | `sha256` (64 lowercase hex digits), `bytes`, `zst_bytes` (integers, 1 or more), `url` (string or `null`) |
| `verification` | object | `build_seconds` (number, 0 or more) and `kernels`: a list of 1 to 8 objects `{name, result, seconds}` with distinct names of letters, digits, spaces and `. _ + -`, and `result` equal to `"pass"` |
| `pr` | integer or `null` | pull request number |

The ranked number of a record is the measure named by its board's `ranked` (`score` on
`main`, `total.score` on `axioms`, `source.tokens` on `tokens`, `cost.instructions` on `cost`,
`lines.lines` on `lines`); it must be strictly smaller than that of the previous record of the same
board. All integers are at most 2^53 - 1; a record file is at most 64 KiB of UTF-8 JSON without
duplicate keys.

The page derives everything else: change from the previous record, percent of baseline, and
the links. The release tag of a record is its board and number, `main-0017` or `tokens-0004`.
Source and diff links are built from the tags and `source.dir`
(`REPO/tree/main-0017/proof`, `REPO/compare/main-0016...main-0017`) and the pull-request link
from `pr`, so a record cannot choose where they point. `source.commit` is checked but not
used by the page: the records of one submission are grouped by `entry`.
`export.url` is the only URL a record supplies; it is used only if it is an
`https://github.com/OWNER/REPO/...` link into this repository with a plain path (no query,
fragment, `..`, `%` escapes or unusual characters).

`records.json` repeats the validated records (text already sanitized, a rejected
`export.url` replaced by `null`) as `{"schema": 2, "repository": ..., "boards": {"main": [...],
"axioms": [...], ...}, "baselines": {...}, "comparisons": {...}}`. In `boards` there is one list per
board shown, and every record there has `entry`, with the fallback applied. Two keys are added where
the numbers have been counted: `kernel_instructions`, the checking cost, and `formatted`, an object
with `lines` and `own` as in `formatted.json`. The numbers of the files as submitted are
`source.lines` and `source.code_lines`.

In `baselines` there is one object for each board whose baseline is not a record (now `lines`). The
baseline of the others is record 0. In `comparisons` there is, for the same boards, the list of the
other proofs shown for comparison, oldest first, as objects of the same form. The keys of such an
object are `release`, the release with the same proof, and `entry`, `label` (if it has one),
`date`, `submitter`, `models`, `summary`, `source` and `lines`. Here `lines` has the keys `lines`
and `own`, and `source` has no `tokens`.

## What fails and what warns

Anything wrong with the structure is fatal: the build prints `error: BOARD/FILE: KEY: reason`,
exits with status 1 and writes nothing. That covers a missing, unknown or duplicate key, a
wrong type, a number out of range, a score that is not the sum of its parts, a total smaller
than the score, a record without the number its board is ranked by, a record that does not
improve on the previous record of its board, dates out of order, a gap in the numbering, a file
in the wrong directory or with the wrong name, a directory that is not a board, invalid JSON,
an oversized file, and a kernel result other than `pass`. A malformed `[boards]` table in
`content.toml` (unknown measure, repeated colour slot, a board missing from `order`, an
unknown key) is fatal too.

Some things are warnings. The first two concern only how contestant text is displayed, and the
page must stay buildable whatever a contestant typed. The others concern no record:

* a text field that had to be sanitized or shortened (control and format characters such as
  bidirectional overrides are removed, whitespace is collapsed, long runs of combining marks
  and over-long strings are cut);
* an `export.url` that is not a link into this repository (the link is left out);
* an `instructions.json` or a `formatted.json` that is malformed (the page is built without these
  counts, as it is if there is no such file);
* a count in `formatted.json` that is not the one in `content.toml`, for a proof that is shown for
  comparison (the page shows the latter).

With `--strict` the first two are fatal as well. The others are not, so that a mistake in a file of
counts cannot stop a new record. `cost.yml` stores no checking cost that `build.py` would refuse: it
checks the file with `read_instructions`, and `read_formatted` does the same for `formatted.json`.
The intended use: the workflow that *writes* a record runs `build.py --check --strict` on it (or
imports `clean_text` and `repo_link` from `build.py` to normalize the fields first), so no record
that warns is ever published; the workflow that *publishes* the page runs without `--strict`.

## How untrusted text is handled

`label`, `submitter`, `models` and `summary` come from contestants. They appear in the tables,
the tiles, the list of recent records and the chart tooltips.

* Every string is HTML-escaped where it is emitted. In `build.py` a plain `str` is always
  escaped on its way into the page; only the `Markup` type, which the module alone
  constructs, is emitted as it is.
* Record text only ever becomes text content: never an attribute value, a URL, a class or an
  id. `board` and `source.dir`, which do reach URLs and ids, must equal one of a few fixed
  strings (board ids are lowercase letters and digits, from `content.toml`).
* The one place record text meets a script is the tooltip data, a
  `<script type="application/json">` block serialized as ASCII JSON with `<`, `>` and `&`
  escaped. `site.js` reads it with `JSON.parse` and writes it with `textContent` only.
* The page carries a Content-Security-Policy (`default-src 'none'`, with the SHA-256 of the
  inline style and script as the only allowed sources). Markup that somehow got through
  could load nothing and run nothing. Because of the policy, `style.css` must be the only
  styling: no `style=` attributes in `content.toml`, and no inline event handlers.
* After assembling the page the build parses it again and fails unless every tag is balanced
  and every `id` is unique.
* Record text wraps anywhere (class `u`), so that it never widens the page. Names (submitter
  and models) wrap only between words: each word of up to `NAME_WORD_MAX` (40) characters is a
  span of its own (class `w`), which the tables keep on one line; a longer word wraps anywhere.
  A table wider than the window scrolls sideways inside its frame.

`test_build.py` builds from `tests/hostile/` (on all five boards: script and markup injection
in every text field, aimed also at the tiles, the tab list and the list of recent records,
placeholder injection, `javascript:` and `data:` URLs, a look-alike host, a `..` path,
20,000-character names, fifty models, control characters, stacked combining marks) and checks
the parsed result: only the expected elements and attributes, no event handlers, record-derived
links only into this repository, the script and style byte-identical to the files here, and the
hostile strings present as text.

## Editing the page

All wording is in `content.toml`. The values under `[html]` are HTML fragments, one per
section, emitted in the order of `page.sections` (`masthead` first and `footer` last are
outside `<main>`), and `checking` and `formatted`, which go under the tables. The `html` table of
each board holds that board's fragments. Everything else is plain text and is escaped. Fragments may
use these placeholders, where `BOARD` is the id of a board that is shown (a placeholder of a board
that has no records stops the build, so the page-wide fragments should not name a board's
placeholders):

| Placeholder | Value |
| --- | --- |
| `{{tiles}}`, `{{overview}}`, `{{recent}}`, `{{boards}}` | the tiles, the legend and overview chart, the list of recent records, the toggle with the panels |
| `{{board_methods}}`, `{{board_submits}}` | the `method` and the `submit` fragments of the boards shown |
| `{{board_directories}}` | a list of the boards shown with the directory of each, from `judge/config.json` |
| `{{BOARD_name}}`, `{{BOARD_unit}}` | the board's display name and unit |
| `{{BOARD_score}}` | the ranked number of the board's current record |
| `{{BOARD_entry}}`, `{{BOARD_entry_name}}` | its entry; "Entry 17" or, with a label, "Entry 17 (label)" |
| `{{BOARD_record_no}}` | its number on the board, as in its release tag (for links to the tag, not for display) |
| `{{BOARD_submitter}}`, `{{BOARD_models}}`, `{{BOARD_who}}` | who set it; `who` is both on one line |
| `{{BOARD_date_iso}}`, `{{BOARD_date_long}}` | its date |
| `{{BOARD_baseline_score}}`, `{{BOARD_baseline_submitter}}`, `{{BOARD_baseline_date_iso}}`, `{{BOARD_baseline_date_long}}` | the baseline of the board: record 0, or the first proof of `[boards.BOARD.baseline]` |
| `{{BOARD_reduction_pct}}`, `{{BOARD_record_count}}` | percent below the board's baseline; number of records |
| `{{repo_url}}`, `{{rules_url}}`, `{{readme_url}}`, `{{records_json}}` | links |
| `{{minimum_pct}}`, `{{minimum_from}}` | the minimum improvement of a record and the time from which on it holds, from `judge/config.json` |
| `{{minimum_boards}}` | a sentence for each board shown that has had the minimum from its start (`labels.minimum_always`), or nothing |
| `{{lean_version}}`, `{{lean_url}}`, `{{mathlib_rev}}`, `{{mathlib_url}}` | the frozen base, from `[base]` |
| `{{checking_lean}}`, `{{checking_counter}}` | in `checking` only: from the records of `cost`, or else from `instructions.json` |
| `{{checking_ranks}}` | in `checking` only: a sentence that names the board ranked by the checking cost, or nothing |

The ids `BOARD`, `BOARD-h`, `BOARD-N` (the row of entry N), `tab-BOARD` and `chart-...` are generated; a
fragment must not use them. An unknown placeholder, an unclosed tag or a repeated id stops the
build.

## The charts

Every chart is inline SVG drawn at build time, in two sizes (the narrow one is shown below
640 px) so that text stays legible on a phone. It is complete without JavaScript (each marker
has a native tooltip); the script adds a crosshair and tooltip on hover or touch, and
arrow-key stepping when a chart has keyboard focus. The tables are the text alternative, and
every chart has a title and a description.

**The overview** draws every board as a step line by record date, as a percentage of its own
baseline, so that boards with different units share one axis (no second axis). Each line is
carried on to the last day shown and ends in a direct label with its current percentage; a
legend above names the boards, each with its current percentage. Its tooltip lists, at each date,
the record that stood on every board.

**A board's chart.** `chart.x = "record"` (the default) spaces the records evenly in the order
they were set, labels them by entry, and shows their dates in a second row underneath, grouped by day, then by month,
then by year as the history grows. Every record stays visible and reachable however unevenly
records arrive. A proof shown for comparison has a hollow marker. `chart.x = "date"` draws a step
line against time, which shows how long each record stood but compresses any burst of records into a
vertical cliff. The vertical axis starts at zero in both, so that height is proportional to size.

**Colour.** Each board has one colour, its `slot` in the categorical palette of `style.css`
(eight hues in a fixed order, light and dark steps of the same hues), used for its tile, tab,
key and lines everywhere; it never depends on which boards are shown. Slots 1 to 3 (blue,
orange, aqua) pass the palette validator's lightness, chroma, colour-vision and normal-vision
checks on all pairs in both schemes. Slot 4 (yellow) passes them next to slot 3, but not against
slot 2: orange and yellow are hard to tell apart, above all for readers with a colour-vision
deficiency. Slots 5 to 8 are no better: each of them is too close to one of the first three. Slot 5
(pink) is the best of them for readers with normal colour vision, and close to aqua (slot 3) for
readers with a red-green deficiency. So no line is identified by its colour alone. In the overview
the legend gives the percentage at which each line ends, and the label at the end of the line has
the same number. In the light scheme orange, aqua, yellow and pink are below 3:1 against white,
which is why every line carries a direct label and every value is in a table. Text never takes a
board's colour: identity comes from the short line key beside it.

## Known limits

The whole history of every board is on one page, about 2.5 kB of HTML per record; nothing is
paginated. Markers shrink once records are closer than 10 px apart and the date row drops
labels that would collide.
