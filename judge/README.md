# The judge

This directory contains everything that decides whether a submission is valid and what it
scores. The rules are in [`RULES.md`](../RULES.md); this file explains how they are
implemented and how to run the same checks yourself.

## The trust model in one paragraph

Building a Lean project runs arbitrary code (tactics, macros, `initialize` blocks), and a
build can write anything into its own output. So nothing a build produces is trusted,
with one exception that is treated purely as data: a **proof export**, the list of every
declaration the theorem depends on, written by
[lean4export](https://github.com/leanprover/lean4export). The contestant's source is built
and exported inside a sandbox. Every check and the scores in canonical bytes are then computed
from the export by code that never runs or loads anything else the build produced; the score
of the board `tokens` is computed from the source itself, read from git objects, and the score of
the board `cost` is the number of instructions that Lean's kernel executes to check the export. A
build that cheats can only produce a different export, which is judged on its own merits: the
statement is compared with a frozen copy, the axioms are listed, and two independent
kernels re-check every declaration.

```
 pull request ──► check_source.py     data only: paths, sizes, imports, the metadata file
        │         flttokens.py        proof-tokens/ only: the source tokens (its score) and the
        │                             rules of that board, from git objects, before any build
        │         lines/measure.py    proof-lines/ only: the lines (its score), by a counter in the
        │                             sandbox, from git objects, before the export is there
        ▼
 build_export.sh  (sandbox: no network, read-only base, time and memory limits)
        │   lake build +FLT, then lean4export
        ▼
   export.ndjson  ─────────────── the only thing that crosses this line ───────────────
        │
        ▼
 judge.py verify
        ├─ fltscore.py     statement, base identity, axioms, forbidden constants, both scores
        ├─ cost/count.py   proof-cost/ only: the instructions of lake comparator (its score)
        ├─ (stop here if the score does not beat the record by enough)
        └─ run_kernels.sh  lake comparator (Lean kernel) · con-ron (proof-lines/: · con-leche)
        ▼
   verdict.json, verdict.md ──► make_record.py ──► records/BOARD/NNNN.json
```

## The five boards

There are five leaderboards, of equal standing. Each has its own proof directory, its own records
and its own numbering (release tags `main-NNNN`, `axioms-NNNN`, `tokens-NNNN`, `cost-NNNN`, `lines-NNNN`), and
`config.json` (`"boards"`) is the one place that lists them; every program and workflow reads
them from there.

| Board | Name on the page | Proof directory | What is ranked | Where the number comes from |
|---|---|---|---|---|
| `main` | Bytes above Mathlib | `proof/` | canonical bytes of the declarations that are not in the frozen base | `result` of the scorer's report |
| `axioms` | Bytes from the axioms | `proof-axioms/` | canonical bytes of every declaration the theorem depends on, base declarations included; only the three permitted axioms and `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` are free | `total` of the scorer's report |
| `tokens` | Source tokens | `proof-tokens/` | tokens of the Lean files of the directory | `flttokens.py count`, from the source |
| `cost` | Checking cost | `proof-cost/` | instructions that `lake comparator` executes to read and check the export | `cost/count.py`, from the export |
| `lines` | Lines of code | `proof-lines/` | lines of the Lean files of the directory as the judge lays them out | `lines/measure.py`, from the source |

The validity checks of the export are identical on all five boards, and both numbers in
canonical bytes are always computed and reported. On `main` and `axioms` the board says which
of them is compared with the current record. On `tokens` neither is: the score is the number
of source tokens, which the workflows count from git objects with `flttokens.py`, by trusted
code and never from anything the build produced, and hand to `judge.py verify --tokens`. The
board `tokens` also has rules of its own for the source (`flttokens.py check`, below), and its
build and export must finish within 30 minutes instead of 90 (`build_export_seconds` of the
board). A directory that breaks those rules, or does not have fewer tokens than the record, is
refused before anything is built. Records 0 to 8 of the board are records 0 to 8 of `main`
(the same proofs, the same exports) and are exempt from its rules.

On `cost` the score is the number of user-space instructions that Lean's kernel, with all the
processes of `lake comparator`, executes to check the export. `judge.py` counts them after the
scorer has accepted the export and before it compares the score with the record. It then runs both
kernels as on the other boards, without the counter. The count has its own time limit of 60 minutes
(`judging.count_seconds`), or 80 in the record run (`judging.record_count_seconds`). The board has
no rules of its own for the source, and its limits for the build are those of `main`. Its minimum
improvement holds for every pull request (`minimum_improvement` of the board, which replaces the
general `from`). Two counts of one export are not equal (see `cost/` below). So the record run after
the merge publishes its own count, and a record that is verified again is confirmed if the export is
the same and the count is within 0.5% of the published one. Records 0 to 12 of the board are records
of `axioms` (the same proofs, the same exports), and record 13 is the proof of `axioms-0023`.

On `lines` the score is the number of lines, which a counter finds in the source (see `lines/` below).
As on `tokens` it is computed by trusted code from git objects and never taken from a build, a
directory that breaks the rules of the board or does not have fewer lines than the record gets its
verdict without an export, and the build job of a pull request makes the same check before it builds.
The minimum improvement holds for every pull request, and a record must not have more source tokens
than the record before it (`tokens_must_not_rise`). These tokens are the counter's, by Lean's own
reading, and not those of `flttokens.py`, whose tables belong to the other base; the verdict and the record have
them. The board has limits of its own: 100,000,000 canonical bytes above the base (`max_bytes_above_base`; more
is `invalid`), and 30 minutes for build and export and for each kernel (`build_export_seconds`,
`kernel_seconds`; 50 each in the record run).

**Bases.** A base is a version of Lean, the packages of a manifest, and what the judge has made from
them. Four boards share the frozen base of the season, which the sections `project_dir`, `modules`,
`build`, `export`, `judging`, `base_table` and `challenge` at the top of `config.json` describe. The
board `lines` names another one (`"base": "v4.38.0-rc2"`): the table `bases` has the same seven sections
for it, and its files are in `bases/v4.38.0-rc2/`. `cfg.py` (`for_board`) is the one place that puts the
two together. A section that is missing there is an error and is never taken from the other base. Every
program that works for a board has the option `--board`, and the shell scripts read the variable
`FLT_JUDGE_BOARD`; without it they work with the base of the season. On the base `v4.38.0-rc2`:

- the lakefile sets `meta.restrict = true`, so Lean refuses commands that would run code of the proof;
- the exporter is `leanexport` of the toolchain (`"export": {"exporter": ...}`), not the pinned
  lean4export, and exports have the format 3.2.0;
- all kernels are from the same version of Lean as the build, and con-leche is a third required one.

## Reproduce the seed scores

You can rescore a published record without building anything. From the root of the repository, on
Linux with Python 3.11 or later, `curl` and `zstd`, this fetches the base table and the export of
record 17 and scores it. It takes about a minute, 4 GiB of memory and 1.2 GiB of temporary disk
space. Both leaderboards have the same proof as record 17, so the one export gives both scores.

```sh
(
  set -eu
  work=$(mktemp -d)
  echo "Working in $work"
  judge/fetch_base_table.sh "$work/base.table"
  curl -fLsS -o "$work/export.ndjson.zst" \
    https://github.com/AndrewVSutherland2/FLTspeedrun/releases/download/main-0017/export.ndjson.zst
  zstd -dq "$work/export.ndjson.zst" -o "$work/export.ndjson"
  python3 -I judge/fltscore.py score "$work/export.ndjson" \
    --base-table "$work/base.table" --json "$work/score.json"
)
```

The report should say `"accepted": true`, with `result.score` equal to **33,920,067** (bytes
above Mathlib) and `total.score` equal to **158,727,714** (bytes from the axioms). The score of
the board `tokens` needs no export: `python3 -I judge/flttokens.py count --repo . --rev
tokens-0008` counts the source of its record 8 (**1,046,985** tokens), and
`python3 -I judge/flttokens.py check --repo . --rev tokens-0008` checks its rules. The score of the
board `cost` needs an export and a counter: the
[main README](../README.md#checking-a-proof-for-checking-cost) has the commands. Compare the SHA-256
of the export in the report with the one in the
[release of the record](https://github.com/AndrewVSutherland2/FLTspeedrun/releases/tag/main-0017).
The scorer checks the statement, the identity of the base declarations and the axioms, and
computes the scores; it does not check the proof. For that, run the kernels as described next.

## Scoring a proof on your own machine

To build a proof from source and run the kernels you need Linux (x86-64),
[elan](https://github.com/leanprover/elan), git, Python 3.11 or later, `curl`, `zstd` and
[bubblewrap](https://github.com/containers/bubblewrap). Allow 20 GB of free disk space for a fresh
installation and 8 GB of memory (16 GB if you want to check record 0).

Check the sandbox first:

```sh
python3 -I judge/sandbox.py --self-test
```

If the test fails, your system probably does not let bubblewrap create user namespaces; Ubuntu
24.04 restricts this through AppArmor. Either add an AppArmor profile that allows it for `bwrap`,
or run the judge in a virtual machine kept for the purpose. The workflows of this repository
switch the restriction off for the whole machine
(`sysctl kernel.apparmor_restrict_unprivileged_userns=0`), which is reasonable on a runner that is
thrown away afterwards and not on a machine you care about.

Prepare the base and the exporter once, from the root of the repository:

```sh
judge/setup_base.sh "$HOME/flt/base"               # packages and Mathlib's build cache, 8 GB
judge/build_lean4export.sh                         # the pinned exporter, into ~/.cache/fltspeedrun
judge/fetch_base_table.sh "$HOME/flt/base.table"   # the published base table, 94 MB
```

The board `lines` has a base of its own, which takes 8 GB too, and a counter instead of the exporter
(its version of Lean comes with one):

```sh
export FLT_JUDGE_BOARD=lines
judge/setup_base.sh "$HOME/flt/base-lines"
judge/fetch_base_table.sh "$HOME/flt/base-lines.table"
judge/lines/setup.sh "$HOME/flt/line-counter"
unset FLT_JUDGE_BOARD
```

For the board `cost`, install the instruction counter too. This needs `gcc` with the headers of the
C library (packages `gcc` and `libc6-dev`). It goes into the directory of the Lean version that the
judge uses, which is one of the few places that the sandbox of `lake comparator` does not hide:

```sh
lean=$(elan run --install leanprover/lean4:v4.36.0 lean --print-prefix)
judge/cost/setup.sh "$lean/counter"
```

Then, for one leaderboard, set `board` to `main`, `axioms`, `tokens`, `cost` or `lines`:

```sh
(
  set -eu
  board=CHOOSE                                    # main, axioms, tokens, cost or lines
  metadata=submissions/YOUR-GITHUB-LOGIN.json     # your metadata file (RULES.md, section 3)
  base=$HOME/flt/base
  options=()
  case "$board" in
    main) proof=proof ;;
    axioms) proof=proof-axioms ;;
    tokens) proof=proof-tokens ;;
    cost) proof=proof-cost
      options=(--counter "$(elan run leanprover/lean4:v4.36.0 lean --print-prefix)/counter") ;;
    lines) proof=proof-lines; base=$HOME/flt/base-lines ;;
    *) echo "board must be main, axioms, tokens, cost or lines"; exit 1 ;;
  esac
  out=$(mktemp -d "$HOME/flt/$board.XXXXXX")
  echo "Results in $out"
  python3 -I judge/check_source.py --repo . --local --proof-dir "$proof" \
    --metadata "$metadata"                                 # the source rules (for tokens, its own too)
  tokens=$(python3 -I judge/flttokens.py count --dir "$proof" | sed -n 's/^tokens: \([0-9]*\) .*/\1/p')
  if [ "$board" = lines ]; then                            # the lines and the rules of the source
    python3 -I judge/lines/measure.py --board lines --proof "$proof" --base "$base" \
      --counter "$HOME/flt/line-counter" --out "$out/lines.json"
    options=(--line-report "$out/lines.json")
  else
    options+=(--tokens "$tokens")
  fi
  judge/build_export.sh --board "$board" --proof "$proof" --base "$base" \
    --out "$out"                                           # build and export, the board's time limit
  python3 -I judge/judge.py verify --board "$board" "${options[@]}" \
    --export "$out/export.ndjson" --base-table "$base.table" --build-json "$out/build.json" \
    --current-record none --out "$out/judge"               # scores and kernels
)
```

The token count is the score of the board `tokens`; on the other boards `judge.py` only records it.
On the board `cost` the judge runs Lean's kernel twice, the first time under the counter, which
takes 1.5 to 3 times as long, depending on the machine.

With `--current-record none` there is no record to compare with, so the judge runs all kernels,
and the verdict `record` only means that the proof passed every check. To see whether it beats
the published record, give the current record of your leaderboard instead of `none`, and add
`--opened "$(date -u +%Y-%m-%dT%H:%M:%SZ)"` for a pull request that you open now, or the time at
which yours was opened. The judge then stops before the kernels unless the score is small enough
for a new record (RULES.md, section 7). The current records are the last entries of the lists in
[records.json](https://andrewvsutherland2.github.io/FLTspeedrun/records.json):

| Leaderboard | Directory | Number to pass | At record 17 of `main` and `axioms`, record 8 of `tokens` |
|---|---|---|---:|
| `main` | `proof/` | `score` of the last entry of `boards.main` | `33920067` |
| `axioms` | `proof-axioms/` | `total.score` of the last entry of `boards.axioms` | `158727714` |
| `tokens` | `proof-tokens/` | `source.tokens` of the last entry of `boards.tokens` | `1046985` |
| `cost` | `proof-cost/` | `cost.instructions` of the last entry of `boards.cost` | see the table in RULES.md, section 7 |
| `lines` | `proof-lines/` | `lines.lines` of the last entry of `boards.lines`, and its `source.tokens` with `--current-tokens` | `81800` and `1048631` (record 0) |

On the board `tokens`, `flttokens.py check --dir proof-tokens` (which `check_source.py
--proof-dir proof-tokens` also runs) tells you within seconds whether the judge would refuse
the directory before building it. On the board `lines`, `python3 judge/lines/local.py proof-lines` does
so in about two minutes, and needs only elan and Mathlib's build cache.

If you have already built the proof with `lake build` and only want the numbers,
`judge/export_local.sh proof out.ndjson` exports without a sandbox (it runs the exporter
on your own compiled files) and `fltscore.py score` gives the same result. The scorer needs
about a minute and 4 GB for the current record. `FLT_JUDGE_HOME` changes where the
exporter is kept; `FLT_TOOLCHAIN_BUILD` and `FLT_TOOLCHAIN_JUDGING` name toolchain
directories if you do not use elan.

## The components

Everything is Python (standard library only) or POSIX shell. `config.json` holds every
pin and limit.

| File | What it does |
|---|---|
| `config.json` | toolchains, package revisions, the exporter's commit, theorem and statement, permitted axioms, forbidden constants, the boards, the minimum improvement of a record and the time from which on it applies (a board may have its own), source limits, time and memory limits, the name of the instruction counter, SHA-256 of the base table and of the challenge export |
| `project/` | the judge-owned `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; a proof directory carries identical copies and every build uses these |
| `bases/` | the same files, the list of the modules and the challenge export of each other base |
| `check_source.py` | the source rules of RULES.md section 3, on a checked-out tree, on a git diff (`--diff BASE HEAD`) or writing a tree and the metadata file from git objects (`--extract`); on a tree also the source tokens, and for `proof-tokens/` the rules of that board |
| `flttokens.py` | the score of the board `tokens` (`count`) and its source rules (`check`), from the text of the Lean files, of a directory or of a commit read with git plumbing |
| `tokens/` | the data of those rules: the symbol table and the vocabulary of the base, the words that record 8 uses, banned words and names, the frozen files, the options, the restricted words; the scripts that regenerate them |
| `cost/` | the score of the board `cost`: `setup.sh` installs the instruction counter, `count.py` counts, `icount_client.c` is the part of the counter that was written for this contest |
| `lines/` | the score of the board `lines`: `setup.sh` builds and installs the counter, `measure.py` runs it in the sandbox and writes the report for `judge.py`, `counter/` is the counter with the rules of the board, `names.py` compares the names of the source with those of the export, `local.py` counts on the machine of a contestant; `open/` is a changed counter for the proofs of the other boards, for information, which the judge never uses |
| `setup_base.sh` | prepares the frozen base once |
| `build_lean4export.sh` | builds the pinned exporter (and the `exportall` driver used for the base table) |
| `build_export.sh` (`.py`) | sandboxed build and export; writes `export.ndjson` and `build.json` |
| `sandbox.py` | bubblewrap sandbox with a time limit, a memory limit and resource accounting |
| `fltscore.py` | the checks of RULES.md 4.1 to 4.3 and both scores, from the export alone |
| `run_kernels.sh` (`.py`) | the required kernels, one at a time (and the optional ones on request), or with `--counter` the count of the instructions; writes `kernels.json` |
| `judge.py` | the orchestrator: scorer, count of the instructions (`cost` only), record comparison, kernels; writes `verdict.json` and `verdict.md` |
| `make_record.py` | turns a verdict into the record file read by the site generator |
| `improvement.py` | the minimum improvement of a record: the rule of each board, and the largest score that would be the next one, in whole numbers |
| `fetch_base_table.sh`, `export_local.sh`, `cfg.py`, `lib.sh`, `textclean.py` | helpers |
| `base/` | the definition of the base and what is needed to regenerate its table |
| `challenge/` | the statement as a Lean file, its frozen export, the comparator configuration |
| `tests/` | unit tests (no Lean needed) and the end-to-end test |

### `check_source.py`

`--repo DIR --proof-dir NAME [--metadata FILE|none]` checks a tree (NAME is the directory of a
board: `proof`, `proof-axioms`, `proof-tokens` or `proof-cost`; there is no default): only
`.lean` files whose paths are permitted module names (`FLT`, `FLT.*`, `OAI.*`, `Endgame`,
`Height`, `Factor`), no symbolic links, UTF-8, Unix line endings, final newline, at most
100 characters (Unicode code points) per line, at most 2,000 files, 1,048,576 bytes per
file and 16,777,216 bytes in total, the three judge-owned files byte-identical to
`project/`, every file reachable from `FLT.lean` through imports, every import a module of
the proof or of the base (`base/modules.txt`), and the metadata file with exactly the
three fields and plain text within the length limits. In a working copy, name your
metadata file with `--metadata submissions/YOUR-GITHUB-LOGIN.json`. Without the option
the file is `DIR/submission.json`, the name under which `--extract` writes it, and
`--metadata none` checks the proof directory alone. Import headers are read the way Lake
reads them (`module`, `prelude`, `public`, `meta`, `import all`, comments). It prints and
writes (`--json`) the statistics: modules, lines, non-blank lines, code lines (a line
with a non-blank character outside comments; nested block comments, doc comments, strings
that span lines, character literals and raw strings are understood; interpolated strings
are read as plain strings), bytes and the longest line.

On a tree it also counts the source tokens of the directory (`stats.tokens`, by
`flttokens.py`), for every board, and for a board whose configuration says
`"source_rules": "flttokens"` (the board `tokens`) it applies the rules of `flttokens.py
check`: each violation is an error that names the directory, the file, the line and the word,
and the report has `token_rules` (`ok`, `counts` by rule). The rules of the board `lines` need Lean's
parser, so its counter applies them (below). The project files and the modules that may be imported are
those of the base of the board.

`--diff BASE HEAD` reads two commits with git plumbing and accepts only changes to Lean
modules under the proof directories (`proof/`, `proof-axioms/`, `proof-tokens/`, `proof-cost/`,
`proof-lines/`) and one added or modified metadata file `submissions/LOGIN.json` or `submissions/LOGIN.TAG.json` (the
rule for the name is RULES.md, section 3, and `metadata_login` is the one place that checks it). It
refuses a deletion or a rename under `submissions/`, a second file there, a name that does not fit
the rule, two names that differ only in case, and any change to the former `submission.json` at the
top of the repository. It reports which boards changed and which file is the metadata. With
`--metadata-name LOGIN` the LOGIN of that file must be the login given, in any letter case. The
gate of a pull request passes the GitHub login of its author, as the API reports it, so a
contestant adds or updates `submissions/YOUR-GITHUB-LOGIN.json` or
`submissions/YOUR-GITHUB-LOGIN.TAG.json` and cannot change the file of somebody else. A login
that does not fit the rule for the name (a bot account, for example) is refused.

`--extract REV DEST [--metadata BASE|parent|none]` writes the proof directory of a commit
from git objects, without a checkout, and the metadata of the commit as
`DEST/submission.json`. The metadata is the one file under `submissions/` that the commit
adds or modifies relative to the commit `BASE` (for a pull request, its merge base) or
relative to its first parent (`parent`, the default, for a commit of `main`). The file is
checked under its own name and written under the fixed one, so its name is never used as
a path. A commit that still has a `submission.json` at the top of its tree predates
`submissions/`, and `parent` takes that file as it is. `none` writes no metadata.

Exit status 0, 1 (violations) or 2.

### `flttokens.py`

`count SOURCE` gives the score of the board `tokens`, `check SOURCE` its rules. SOURCE is
`--dir DIR` or `--repo GITDIR --rev REV [--path DIR]` (the `.lean` blobs below DIR of commit
REV, read with git plumbing; DIR defaults to `proof-tokens`). `tokens FILE` prints the tokens
of one file, `words SOURCE --list FILE` counts the words of a list. Output: `tokens: N in M
files (...)` and `flttokens check: ok` or one line per violation (`rule: file:line: word:
message`); `--json OUT` writes the report. Exit status 0, 1 (violations), 2 (the files exceed
a limit of the tool, 5,000 files, 4 MiB per file and 64 MiB in total, or are not regular files: a
refusal), 3 (the tool could not do its work: git failed, bad arguments, an internal error, which
says nothing about the submission). Time is linear in the length of the input, and memory does
not grow with the number of violations: 60 MiB of input take about 100 seconds and 180 MB.

The lexer is fixed and does not use Lean's parser, so nothing a submission declares changes
how it is counted; the top of the file states it rule by rule. Every name is one token, however
long; comments count nothing; string and numeric literals count their length in characters
divided by four, rounded up; every other token counts one. The rules, with their data in
`tokens/`:

| Rule | What is refused | Data |
|---|---|---|
| `lexical` | a file that is not UTF-8 or does not lex (an unterminated comment, string, quoted name) | |
| `vocabulary` | a word of the base (every atom of every syntax category that contains a letter or begins with `#`, and every registered attribute) that record 8 does not use outside the frozen files, wherever Lean can read it as a token: at the start of a name, after a dot that is not part of a name (`.simp`, `(h).le`), after a field index (`h.1.mono`); an atom that begins like a name (`eval%`, `Type*`) where it is at least as long as the name there; a symbol of the lexer. Not in a frozen file | `base_words.txt`, `allowed_words.txt` |
| `restricted` | one of the 40 allowed words that record 8 uses only as names, never in their role (by Lean's own reading of record 8), among the keywords of tactic mode, conv, grind, attributes and commands (`hint`, `bound`, `trace`, `init`, ...), used more often in all files together, frozen files included, than in record 8, counted at the places of rule `vocabulary` | `restricted_words.txt` |
| `metaprogram` | the backquote (quoted names, syntax quotations) and the few other entries of `banned_words.txt` that are not words of the vocabulary (among them the configuration fields `native` and `config`, through which `decide` evaluates natively, and `oracle` and `preprocessors`, through which `linarith` runs code given as a value), or a name of Lean's implementation and the metaprogramming API (`Lean`, `Qq`, `Mathlib`, `MetaM`, `IO`, ...), except in a frozen file. The words that define syntax or run code (`syntax`, `macro`, `elab`, `#eval`, `eval%`, `initialize`, `implemented_by` ...) are refused by rule `vocabulary` | `banned_words.txt`, `banned_names.txt` |
| `frozen` | a file at one of eight paths that is not byte for byte as in record 8 (the tactics `rates` and `diag_bound`, the positivity extension of `Rate.lean`, and the five files whose definitions those tactics evaluate: `Rate/Ladder.lean`, `Rate/Pair.lean`, `Rate/Upper.lean`, `Diagonal/BoundCore.lean`, `Diagonal/Scale.lean`). It may be deleted | `frozen_files.txt` |
| `option` | `set_option`, at any place of rule `vocabulary` (command, term, tactic, conv, after a dot, after `open ... in`), that does not end its name or is not followed by an option of the list, written as one name, and a value it permits (`maxHeartbeats` up to 1,600,000, `maxRecDepth` up to 5,000, `exponentiation.threshold` up to 6,000, `autoImplicit false`) | `options.txt` |
| `layout` | a comment or a string literal that does not begin at the start of the file or after white space, the pair `--` or `/-` in code where no comment begins, a doc comment that begins with another comment | |
| `literal` | a raw string, a character literal, a single quote that Lean could take for the start of one, a string literal with a brace | |
| `notation` | a notation command with anything but names, numerals, `: ( ) := + - ,` and atoms of the list before its `=>`, or with another atom; `by` or the assumption brackets between its keyword and the next word that begins a command (`theorem`, `lemma`, `def`, `example`, `abbrev`, `namespace`, `section`, `end`, `variable`, `universe`, `structure`, `inductive`, `mutual`, `attribute`, a notation command, and `instance` or `class` outside the brackets `@[ ]` of attributes; without guillemets, directly after white space) or the end of the file | `allowed_atoms.txt` |
| `reading` | a place where Lean, with some atoms of the base or of the list in scope, can read a word or symbol that a rule looks at (a word of the vocabulary that record 8 does not use, a restricted word, a banned name, `set_option`, a notation command, `by`) as a token of its own while the lexer reads it as part of a longer token, after a dot too | `base_tokens.txt`, `allowed_atoms.txt` |

The last four rules do not apply inside a frozen file. Together they make Lean and the lexer
agree on what is a comment, a string and code, in any context. The argument is in the
section below.

### How Lean and the lexer agree

Lean reads a file token by token. After each token it skips white space and comments, and its
token table decides how symbols are split. A submission could add atoms to that table with a
notation command, and the reading of a symbol then changes. The argument rests on facts about
every atom that the table can hold in a file of `proof-tokens/`: the atoms of the frozen base with
every scoped notation, dumped by `tokens/DumpSyntax.lean` into `tokens/base_atoms.txt` with the
namespaces that declare them, and the 37 atoms of `tokens/allowed_atoms.txt` (rule `notation`).
`tokens/audit_atoms.py` checks these facts and lists the atoms of each kind:

1. No atom contains white space, a double quote or a guillemet.
2. No atom contains `-/`. The only atoms that contain `--` or `/-` are `/--` and `/-!`, which
   begin with `/-`.
3. Every atom with a backquote begins with it and is banned (a word of the vocabulary that record
   8 does not use, or an entry of `banned_words.txt`).
4. No allowed atom contains a single quote, a backquote, a backslash or a brace.

Take the first place where the two readings differ, so that both agree on everything before it.
If the lexer begins a comment there, the character before it is white space (rule `layout`), and
no atom contains white space, so Lean is between two tokens and skips the comment too. A doc
comment ends at the same place for both, because Lean, after `/--`, skips only white space before
the text (rule `layout`). If Lean begins a comment there, the text has `--` or `/-` in code, which
rule `layout` allows only where the lexer begins a comment. A double quote is in no atom and in
no name, so both begin a string at every double quote in code, and with no brace in the string
both end it at the same place. A raw string needs `r` or `#` directly before a double quote, which
rule `layout` refuses. A character literal needs a single quote followed by one character and a
single quote, or by a backslash, which rule `literal` refuses. A quoted name needs a backquote,
which is banned. A guillemet is in no atom, so both read the same name component up to the next
closing guillemet. So comments and strings agree everywhere, and every token that Lean reads as
code is code for the lexer.

The words that the rules look at could still be split differently: an atom that ends with a name
character, such as `ℝ≥0` or the arrow of order homomorphisms followed by `o`, can make Lean begin a
token in the middle of what the lexer reads as one name or symbol. Rule `reading` follows every
way in which Lean's tokenizer can split the code (an identifier as long as possible, or any atom
of the table that matches and is at least as long, a numeral or only its digits), starting
wherever the lexer begins a token, and refuses a file where such a split begins a word that a rule
looks at where the lexer begins none. It explores after every dot that Lean reads as a token,
the field after a closing bracket included. `tokens/compare_reading.py`, with
`tokens/LeanReading.lean` and `tokens/lean_reading.sh`, compares Lean's own reading of a directory
with the lexer's, for the organizers (not in CI): comments, strings and code, and where words
begin (every identifier that Lean reads where the lexer begins a token begins at a place of rule
`vocabulary` and ends where the rule says, and every word-like atom of the base that Lean reads
there is one the rules see). On record 8 it finds no difference outside the frozen files.

**When the text after a dot is a token of its own.** Lean's tokenizer continues an identifier
over a dot only when the dot directly follows a component of that identifier and is followed by
a name start or a guillemet. Everywhere else a dot is a token, and what follows it is read as a
new token: the focusing dot of tactic and conv blocks (`.set_option`, `.native_decide`), the dot
of an anonymous constructor (`.inl`), the field after a closing bracket, a literal or the middle
dot (`(f x).le`), and the field after a field index (`h.1.mono`, where Lean reads `h`, `.1` and
`.mono`, while the lexer reads one name). After an atom that ends with a letter (`ΣK.x`) the dot is
also a token, which rule `reading` covers. The word rules apply at all of these places: a field
after a bracket is a raw identifier for Lean's parser, never a keyword, but the rules do not
depend on the parser, so a restricted word there counts too.

`tokens/make_lists.sh BASE REPO BUILD8` regenerates `base_tokens.txt`, `base_atoms.txt` and
`base_words.txt` (from the base with `DumpSyntax.lean`: all modules of `base/modules.txt` at once,
and the other 22 importable modules, the main modules of the toolchain's executables and
Mathlib's cache tool, each on its own), `allowed_words.txt` (`tokens/make_vocabulary.py`),
`restricted_words.txt` (`tokens/make_restricted.py`, from Lean's reading of record 8, built in
BUILD8) and `allowed_atoms.txt` (`tokens/make_atoms.py`), all from record 8. The other files are
written by hand and change only with the rules.

### `lines/measure.py --board lines --proof DIR --base DIR --counter DIR --out REPORT.json`

Runs the counter on a fresh copy of the permitted files, in the sandbox described below, with the
limits of `line_counter` in the configuration of the board. The counter counts the lines and the tokens
and applies the rules of the source. In the build job it does this before the build, and a violation
stops the job; the count in the judge job is the one that decides. The counter is one command. It prints one
JSON object with exactly the keys `score`, `tokens`, `violations` and `names`, and the head of the
program says what it finds in the sandbox. The report has `ok`, `lines`,
`tokens`, `violations`, `counts` (by rule), `code_lines` (the lines of code as they were written, by
`check_source.py`, for information), `names`, `problem` (the files are not permitted: `invalid`) and
`error`: the counter failed, printed anything else, reached a limit, or gave numbers that cannot be true.
Then there is no number and the verdict is `error`. With violations there is no number either. Without a
base, a toolchain or a counter there is no report (exit status 2).

**The counter reads hostile files,** and a program as large as Lean's parser may have a hole through which
a file runs code. The counter must not let that happen. In a first version of it a reviewer once managed it
(`lines/test/ex/h2d_forge`). If it happened again, the code would be alone in the sandbox: no
network, an empty environment, the files and the counter read-only, and a new `/tmp` as the only place to
write. The step of the workflow has no token at all; the step before it fetches the files. Such code could
still forge the answer. So `measure.py` writes the report itself, outside the sandbox, after it compared
the numbers with `plausible` in the configuration: at least 1,000 lines and 10,000 tokens, tokens within
10% of the count of `flttokens.py`, which only reads text (on record 0 the two differ by 0.06%), and
at most 40 tokens for each line (13 on record 0). Other numbers are an `error`, for a person to look at.
This limits a forged count and does not exclude one.

**The counter** is `lines/count_entry.py` with `lines/counter/`, as its author made it. `lines/setup.sh DIR` builds it
from there with the pinned toolchain, in a few seconds:

- `counter/FltLines.lean` parses a file, after the files that it imports, checks every command, attribute,
  option and piece of syntax against the two lists, and lays the syntax tree out with Lean's
  formatter, without comments, with names of one length and one tactic per line. The head of the file says
  what keeps the code of a submission from running in it.
- `counter/rules.txt`: the commands and attributes that are permitted, the options with their largest value, and
  the classes that may not be derived. `counter/kinds.txt`: the other kinds of syntax that are permitted.
  What is not on a list is refused, so nothing has to be forbidden by name. `.github/SETUP.md`, section 8.11,
  says how the lists may change while the board is open.
- `count_entry.py` runs that program for each file, four at a time and each with 2 minutes, takes the
  result of each from a new file, and adds the numbers up. Anything unexpected is a failure, never a zero.

`lines/count.py` is the command that `measure.py` runs. It translates the answer of `count_entry.py` into the
JSON object above, so the files of the counter can be replaced without a change of the judge. If they are,
change `line_counter.name` too: the verdict and the record have this name. The parts of `FltLines.lean`
marked `(judge)` are not its author's. They write the names for `names` and do not touch the count; without
them `count.py` fails, so they cannot be forgotten.

**Tests of the counter.** `lines/test/ex/` has 30 examples, most of them attempts to hide text from the counter or to run code in
it; `tests/e2e.py` counts them all in the sandbox. `tests/test_lines.py` runs `lines/test/fake.py`: 32 counters that
lie. After a change of `FltLines.lean` run the two others as well, in a clone where
`lake exe cache get` was run in `proof-lines/` (about 3 minutes): `lines/test/layers.py` takes the protections
out one by one and shows that each alone keeps code from running, and `lines/test/run_ex.sh` compares the counter with
the build on each example.

    python3 judge/lines/local.py --env python3 judge/lines/test/layers.py
    python3 judge/lines/local.py --env bash judge/lines/test/run_ex.sh

**For contestants:** `python3 judge/lines/local.py` counts `proof-lines/` on their own machine with the same
counter, without the sandbox. `--text DIR` writes the files as the judge lays them out, and
`--build-log FILE` looks for the warning below in the output of `lake build`.

**A warning that refuses a proof.** If `open N` could mean two namespaces, Lean opens one of them and prints the
warning `linter.ambiguousOpen`. The counter refuses such an `open` where it sees it, but only the build knows the
namespaces of generated names. Therefore `build_export.py` writes these warnings, with file and line, to `build.json`
(`refused_warnings`, for the linters that the board names), and `judge.py` answers `invalid` if there is one. If
`build.json` does not say, the verdict is `error`. The list can refuse a proof and never helps one.

**Do the counter and the build read the same declarations?** Both use Lean's parser, but in two runs
of their own. `lines/names.py` looks for every declaration of the export that is not in the base in the
list of names that the counter saw (`names` in `verdict.json`, and a line in `verdict.md`). It knows the
names that Lean derives from others. The result is information and changes no verdict, because
attributes such as `to_additive` and `mk_iff` can make names that are nowhere in the source: on record 0
it does not find 4 of 17,480. A long list means that somebody has to look.
Nothing here relies on `meta.restrict` alone: the rules of the source refuse such commands themselves.

### `lines/open/`

Counts the lines of the proofs of the other boards in the same layout. The page shows these numbers,
for information; no verdict and no record depends on them. `.github/workflows/formatted.yml` runs it
after a record is published (`.github/SETUP.md`, section 8.12).

    judge/lines/open/setup.sh COUNTER
    judge/lines/open/measure.py --tag TAG --proof DIR --base BASE --counter COUNTER --out RESULT.json

The counter of the judge refuses a proof that defines syntax, and almost all proofs of the other
boards do. `setup.sh` builds a copy of it with the changes of `open.patch` (about 130 new lines),
under another name, `fltlines-open 1`. The files of the judge's counter are not changed, and the
parts that lay a proof out and count its lines are the same code, except for one line. That is why
it is a patch and not a second program: the patch shows every difference. It must fit exactly, or
`setup.sh` fails. The differences are:

- **It executes the commands that define syntax,** such as `notation`, `infix`, `macro`, `syntax`
  and `elab`. Without that the rest of the file could not be read. Declarations and all other
  commands are still only read.
- It goes on after what the board `lines` refuses. Only a file that cannot be read or laid out has
  no count.
- A string literal that has a line break, or that the formatter would break into lines, is laid out
  as `""`. It then counts one line for every started 100 bytes that it has in the source, with its
  quotation marks. In the judge's layout a line of data in a string would count three times, so the
  board `lines` refuses such a string. Everything else in the command counts as on that board.
- One line of the score is corrected for tokens such as `,*`, which are needed only to define
  syntax.
- It counts the proof's own commands (`own`). See below.

**`own` is the number of commands that define or change syntax or tactics, register code with Lean,
or run code while the proof is built.** The page shows an asterisk if it is not 0. Such commands
are:

- `notation`, `infix` and its like, `syntax`, `macro`, `macro_rules`, `elab`, `elab_rules`,
  `simproc` and others of this kind;
- `run_cmd`, `#eval`, `initialize`, `register_option` and others, and a declaration with `run_tac`,
  `by_elab` or `eval%` in it;
- a declaration or an `attribute` command with an attribute by which Lean runs the code of a
  definition: `macro`, `tactic`, `term_elab`, `delab`, `app_unexpander`, `simproc`, `norm_num`,
  `positivity`, `init`, `implemented_by` and others.

The full lists are in `open.patch`. They were chosen from all commands and attributes of the base
that `counter/rules.txt` does not permit. Left out is what only records a fact about a declaration,
such as the attributes for sets of `simp` lemmas, what only prints something, and what only uses
code of the base, such as `compile_inductive%`. A proof can have a command or attribute of its own
only with one of the commands above. Every command behind `in` and inside `mutual` is looked at, and
each counts once. Uses of a proof's own syntax do not count.

For a proof that the judge permits the two numbers are those of the judge and 0: 81,800 and 0 for
record 0 of `lines`.

**Code of the proof runs in this counter.** An `elab` command can contain code that runs while the
command is executed, with all the rights of the counter. It is in the same sandbox as the judge's
counter: no network, an empty environment, everything read-only except a new `/tmp`, and limits on
time, processes, the memory of the processes and the size of a file. These limits do not cover
everything: the memory of files that exist only in memory (`memfd`) is not counted, and the number
of files in `/tmp` has no limit. So a proof can use up the memory or the disk of its machine. In the
workflow each record has a runner of its own, and only the count of this record then fails.
`measure.py` reads the answer outside the sandbox and accepts two whole numbers in a range. So
hostile code can give a wrong number for its own proof, or none. Count one proof in one run, on a
machine that has nothing to hide, and do not take the number for more than it is.

`tests/test_open_lines.py` tests the patch and the programs with stand-ins for the counter.
`tests/real_open_counter.py` tests the counter with small proofs, some of them hostile.

### `build_export.sh --proof DIR --base DIR --out DIR [--board NAME]`

Copies only the permitted `.lean` files of DIR into a fresh workspace, adds the judge's
own Lake files, and runs `lake build +FLT` and then lean4export inside the sandbox:

- new user, PID, network, IPC and UTS namespaces: no network;
- an empty read-only root with only `/usr/bin`, `/usr/lib`, `/usr/lib64` of the host, the
  toolchain at `/judge/toolchain` and the base packages (both read-only), the workspace at
  `/work` (the only writable place besides a scratch `/tmp`); no home directory, no
  `/etc`, no other part of the machine;
- an empty environment;
- a time limit for build and export together: 90 minutes (`limits.build_export_seconds`), or
  the board's own with `--board NAME` (`build_export_seconds` of the board: 30 minutes for
  `tokens` and `lines`). With `--record`, which only the record run uses to rebuild a merged submission, it is
  `record_build_export_seconds` in the same places: 150 minutes, or 50 for `tokens` and `lines`;
- 14,000 MB of anonymous memory summed over the process tree (sampled once a
  second), 4 GiB per written file.

The export is made for the theorem and the list of built-in constants that Comparator
uses (`export.targets_before` and `targets_after` in `config.json`). The paths inside the
sandbox are the same on every machine, and the export of the current record has been
reproduced byte for byte by an independent build outside the sandbox. (On a base whose toolchain has an
exporter, that one runs, and `--exporter` is refused.) `build.json`
records `ok`, `stage` (`setup`, `stage`, `build`, `export`, `probe`, `done`), `reason`,
wall and CPU seconds and peak memory of both steps, the export's SHA-256, size and line
count, and the versions of the tools. Exit status 0; 1 if the proof did not build or
export within the limits; 2 if the machine lacks the sandbox, the base or the exporter.
`--jobs N` sets `LEAN_NUM_THREADS`.

### `fltscore.py score EXPORT --base-table TABLE --json OUT`

Reads the export once, line by line. A line is accepted only if it is byte for byte what
lean4export prints for its content (Lean's `Json.compress`: sorted keys, no spaces, one
spelling of every number and string), indices must be consecutive, and every reference
must point backwards. The format is the one that the configuration names for the base of the board
(`--board`, before the command), 3.1.0 or 3.2.0, and an export in the other one is refused. Format
3.2.0 adds byte array literals, which cost 5 bytes and one for each byte, and moves the flags of an
inductive type from its members to the block; the canonical bytes of a declaration are the same in both.
Then:

1. **Base or new.** Every declaration gets a SHA-256 Merkle hash (below). It is a *base
   declaration* if the base table has its name with the same kind and hash, and *new* if
   the table does not have its name. A name of the table with another hash is a violation.
   Because every constant must be declared before the first declaration that could use it,
   a matching hash means that everything below the declaration is the base's too.
2. **Statement** (4.1): `fermatLastTheorem` is a new theorem without universe parameters
   whose type is the constant `FermatLastTheorem`, and that constant is a base declaration.
3. **Declarations** (4.2): no new axiom, no new quotient declaration, nothing unsafe or
   partial.
4. **Axioms** (4.3): the file contains no axiom besides `propext`, `Classical.choice`,
   `Quot.sound`; none of `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.reduceBool`,
   `Lean.reduceNat`, `Lean.trustCompiler` is declared or referred to. (In Lean 4.34 each
   `native_decide` becomes an axiom of its own, which is refused as a new axiom.)
5. **No padding**: every new declaration is needed by the theorem.
6. **Scores** (5): `result` for board `main` and `total` for board `axioms`, each with
   `closure`, `expressions`, `levels`, `declBytes`, `exprBytes`, `levelBytes`, `score`.
   The total is obtained by adding the remaining declarations of the dependency closure
   to the node tables of the main board, in the same run.

The scorer does not type-check anything; that is the kernels' job, on the same bytes
(the report carries the SHA-256 of what was read). Limits, all failing closed: lines of
at most 16 MiB, at most 150 million expressions, 20 million names, 100,000 decimal digits
per natural-number literal, 64 universe parameters per declaration, 20 minutes, 12,000 MB
of address space. Hash tables are keyed by byte strings (hashed by CPython with a keyed
hash) or by bounded integers, so no input can make them degenerate; the scorer refuses to
run with hash randomization switched off. Exit status 0 accepted, 1 a rule is violated,
2 malformed or over a limit, 3 internal error. `--max-score N` and `--max-total N` stop
the computation once the corresponding number exceeds N. `fltscore.py probe EXPORT` only
hashes an export and looks for the theorem.

**The hash.** SHA-256 over the kernel-relevant structure; children by their hashes,
constants and universe parameters by name. `N`, `L`, `E` are the hashes of a name, a
level, an expression; numbers in declarations are 4 bytes, big-endian.

```
N(anonymous) = H("N" 00)        N(p.s) = H("N" 01 N(p) utf8(s))     N(p.i) = H("N" 02 N(p) decimal(i))
L(zero) = H("L" 00)   L(succ a) = H("L" 01 L(a))   L(max a b) = H("L" 02 L(a) L(b))   L(imax a b) = H("L" 03 L(a) L(b))
L(param n) = H("L" 04 N(n))
E(bvar i) = H("E" 00 decimal(i))   E(sort u) = H("E" 01 L(u))      E(const n us) = H("E" 02 N(n) L(u1)...L(uk))
E(app f a) = H("E" 03 E(f) E(a))   E(lam t b) = H("E" 04 E(t) E(b))   E(pi t b) = H("E" 05 E(t) E(b))
E(let t v b) = H("E" 06 E(t) E(v) E(b))                            E(proj S i x) = H("E" 07 N(S) E(x) decimal(i))
E(nat n) = H("E" 08 decimal(n))    E(str s) = H("E" 09 utf8(s))
names(l) = count, then N of each name
axiom   H("D" 00 N(name) names(levelParams) E(type) isUnsafe)
def     H("D" 01 N(name) names(levelParams) E(type) E(value) hints safety names(all))    hints: 00 | 01 | 02 height
thm     H("D" 02 N(name) names(levelParams) E(type) E(value) names(all))
opaque  H("D" 03 N(name) names(levelParams) E(type) E(value) isUnsafe names(all))
quot    H("D" 04 N(name) names(levelParams) E(type) kind)
block   H("D" 05 #types #ctors #recs T1.. C1.. R1..)     every member of an inductive block carries this hash
  T = H("I" 00 N(name) names(levelParams) E(type) numParams numIndices names(all) names(ctors) numNested isRec isReflexive isUnsafe)
  C = H("I" 01 N(name) names(levelParams) E(type) N(induct) cidx numParams numFields isUnsafe)
  R = H("I" 02 N(name) names(levelParams) E(type) names(all) numParams numIndices numMotives numMinors k isUnsafe
        #rules (N(ctor) nfields E(rhs))...)
```

Binder names and binder annotations are not hashed: lean4export merges expressions that
differ only in them, so which spelling an export contains depends on what was exported
before. Metadata nodes and `let` nodes with the non-dependence flag set do not occur in
exports of the pinned exporter and are refused.

**The base table** is a text file: three header lines, then
`<hash> TAB <kind> TAB <name>` sorted by name, where a name is its components joined by
dots and a component that is empty, all digits, or contains a dot, guillemets, a
backslash, a space or a control character is written between `«»`. Its SHA-256 is pinned
in `config.json` and checked on every run.

### `run_kernels.sh --export FILE --out DIR`

Runs the required kernels, in this order, each with 90 minutes (30 on the board `lines`, and 50 with
`--record`) and 14,000 MB, all from the toolchain of Lean
v4.36.0 (the proof's own version, 4.34.1, has no checker that reads exports), or on the board `lines`
from v4.38.0-rc2:

| Kernel | Command | Threads | Verdict |
|---|---|---:|---|
| Lean kernel | `lake comparator --challenge-from-export challenge/challenge.ndjson --solution-from-export FILE`: statement comparison, axiom walk, replay in Lean's kernel | 1 | exit 0 and the closing line "Your solution is okay!"; 1 is a rejection |
| con-ron | `con-ron --jobs=4 FILE` | 4 | exit 0; 1 is a rejection; 2 (declined) and 3 (gave up, for example out of its own fuel) are no verdict |
| con-leche (`lines` only) | `con-leche --jobs=4 FILE` | 4 | as con-ron |

These are the required kernels (`judging.kernels` in `config.json`, for each base). con-ron is the
Rust port of con-leche, a kernel written in Lean with a machine-checked proof that it
accepts no proof of `False`; it shares no code with Lean's kernel and does not depend on
Lean's compiler or runtime. It has a fuel limit of its own for long computations,
independent of the time limit.

On the other boards, two more kernels of the same bundle are **optional extras** (`judging.optional_kernels`):
`run_kernels.sh --also con-leche,nanoda` or
`judge.py verify --optional-kernels con-leche,nanoda` runs them after the required
kernels and reports their results separately (`optional` in `kernels.json`,
`optional_kernels` in `verdict.json`). They never change a verdict.

- **con-leche** (`con-leche --jobs=4 FILE`, same exit statuses as con-ron) is not required
  because it is too slow on the baseline: with 4 workers it needs well over an hour for
  OpenAI's original proof, against 15 minutes for con-ron. On the other seed records it
  takes 80 to 180 seconds.
- **nanoda** (`nanoda_bin` with a configuration that permits the three axioms, makes any
  other axiom an error and enables the Nat and String extensions, 4 threads) is not
  required because the bundled version has a fixed stack per worker and aborts on some
  large, heavily shared proof terms, the launch record among them. Exit 0 is a pass; 1, 2
  and 101 are reported as a rejection (nanoda has no status that means only "rejected").

`kernels.json` gives for each kernel `result`: `pass`, `fail` (the kernel rejected the
export), `timeout`, `error` (no verdict for another reason: out of memory, a crash, a
declined input; `detail` says which) or `not-run`, with wall and CPU seconds and peak
memory. Only `pass` is a pass. Without `--keep-going` the run stops at the first kernel
that does not pass. Exit status 0 all passed, 1 not all, 2 the kernels could not be run.

`--counter TOOLS` runs no kernel in this way. Instead it runs `cost/count.py` once, with the counter
in TOOLS, a limit of 60 minutes (`judging.count_seconds`) and 14,000 MB. With `--record`, for the
record run after the merge, the limit is 80 minutes (`judging.record_count_seconds`), because hosted
runners differ in speed and an accepted proof should not fail on a slower one. `kernels.json` then
has `count`, with the same fields as a kernel, and `instructions`, the number, or null if there is
none. The `result` of `count` is `pass`, `timeout`, `memory`, or `error` for everything else: the
kernel did not accept the export, or the counter failed.

### `cost/`

`setup.sh DEST` installs the counter into the directory DEST, which must not exist yet or be empty.
It downloads DynamoRIO 11.3.0 (430 MB, pinned by SHA-256), keeps the 30 MB that are needed, compiles
`icount_client.c` and tries it on a small program. It needs no root rights. After a failure DEST is
not there, so the script can simply be repeated.

`count.py --tools DEST --lean TOOLCHAIN --challenge judge/challenge --export FILE --out RESULT` runs
`lake comparator` of that toolchain on FILE under the counter and writes
`{"instructions": N, "accepted": true}`. FILE must not be compressed. If the kernel does not accept
the export, or if the count of some process is missing, there is a message and no RESULT.
`lake comparator` runs the kernel in a sandbox where `/home`, `/root`, `/run`, `/tmp` and `/var` are
empty, apart from the toolchain and the export. So DEST has to be in another place, such as `/opt`
(the workflows), or inside the directory of the toolchain (on your own machine).

The counter is a program, so it needs no hardware counter and works in a virtual machine. DynamoRIO
runs a program from copies of its blocks of code, and `icount_client.c` adds one instruction to each
copy, which adds the length of the block to a counter. The client also changes the answers of the
instruction `cpuid`. The C library and GMP, the library with which Lean calculates with large
numbers, choose their code by these answers, so they choose the same code on every machine. The
comments of `icount_client.c` give the details, among them why one feature of the processor is
hidden that would let one instruction copy half a megabyte.

What to expect: the count takes 1.5 to 3 times as long as the kernel alone, depending on the
machine, and it does not need much more memory. Two counts of one export are not equal, because Lean
itself does not do exactly the same in every run. For the exports published so far they differ by at
most about 0.1%, and usually by much less. A proof that makes the kernel calculate a lot can vary
more: small test proofs did by up to 0.6%. A hardware counter (`perf stat -e instructions:u`) gives
a number within 0.3% on 71 of 72 exports of published records. The exception is OpenAI's original
proof, where the count is 3.5% lower because GMP uses other code on that machine.

### `judge.py verify --board NAME --export FILE --base-table TABLE --current-record N [--opened TIME] [--tokens T] [--counter TOOLS] [--record] --out DIR`

FILE may be zstd-compressed (`.zst`); it is decompressed with a cap on the output size.
`N` is the score to beat on the board, or `none`; the board must be named. `TIME` is the time at
which the pull request was opened, as the GitHub API gives it (`created_at`). If it is not before
`minimum_improvement.from` of `config.json` (of the board, if it has its own: `cost` does), a score
is small enough for a record if it is at most `floor((1000 - t) * N / 1000)`, where `t` is
`minimum_improvement.thousandths` (RULES.md, section 7). If it is before, or if the option is not
given, a score is small enough if it is strictly below N. A `TIME` that cannot be read is an error,
and there is no verdict. The workflows give the option for a pull request, and not in the record run
after its merge, because the rule was applied before.

On the board `tokens` the score is `T`, the source tokens of the proof as `flttokens.py count` gives them,
which the caller computes from the source (the workflows: from git objects); if `T` is not
small enough the verdict is `not-a-record` at once, without reading the export, and
otherwise the export goes through exactly the checks and kernels of the other boards, its
canonical bytes reported for information. On the other boards `T` is optional and only
recorded.

On the board `cost` the option `--counter TOOLS` is needed: the directory that `cost/setup.sh` made.
Without it the verdict is `error`. After the scorer has accepted the export, the judge counts the
instructions (`run_kernels.py --counter`). The count goes on to its end even if it passes N, so the
verdict always gives the number. If it reaches its limit of time or memory, the verdict is `invalid`
and says so. The record run gives `--record`, which only makes this time limit longer. If there is
no number for another reason, the judge runs the kernels: if one of them does not accept the export
the verdict is `invalid`, and if both do it is `error`, because then the counter has failed. It is
never `record` without a count.

On the board `lines` the option `--line-report FILE` is needed: the report of `lines/measure.py`.
Without it the verdict is `error`. If the report has violations or a problem the verdict is `invalid`,
if it has an error the verdict is `error`, and if there are not fewer lines than N, or more tokens than
the T of `--current-tokens T` (those of the current record), it is `not-a-record`: all without reading
the export.

`--reuse-kernels VERDICT` takes the kernel results from an earlier `verdict.json` of this judge
instead of running the kernels again, provided that verdict was made with the same `config.json` for
an export with the same SHA-256 and has a result for every required kernel; this is meant for
judging one export on several boards. Otherwise the option is ignored. A count of instructions is
never taken over. Steps: the scorer; on `cost` the count; if the board's score
is not small enough the verdict is `not-a-record` and no kernel runs; otherwise the
kernels. Exit status 0 for `record`, 1 for `not-a-record` and `invalid`, 2 for `error`
(the judge could not complete, which says nothing about the submission).

`verdict.json`:

| Key | Meaning |
|---|---|
| `schema` | 2 |
| `board` | `main`, `axioms`, `tokens`, `cost` or `lines` |
| `verdict` | `record` (valid, and small enough for a record or N is `none`), `not-a-record`, `invalid`, `error` |
| `valid` | true only if every check of RULES.md section 4 passed, the kernels included |
| `record` | true only for the verdict `record` |
| `current_record` | N or null |
| `largest_record` | the largest score that would be a record, or null if N is `none` |
| `score` | the number ranked on this board (`main.score`, `total.score`, the source tokens or the instructions), or null |
| `instructions` | the instructions counted on the board `cost`; null if there is no count, and on the other boards |
| `count` | the run that counted them, with the same fields as a kernel; present only on the board `cost`, once the count was tried |
| `tokens` | the source tokens given with `--tokens`; present only if given; on the board `lines` those of the line report |
| `refused_warnings` | on the board `lines` alone: the warnings of the build that the board refuses, or null if `--build-json` was not given |
| `lines`, `code_lines`, `current_tokens` | on the board `lines` alone: the number of lines, which is the score; the lines of code as they were written (information); the tokens of the current record, which a record must not exceed |
| `names` | on the board `lines` alone, once the export was read: `checked` declarations of the export, `unexplained` among them, the first of these as `examples`, and the numbers of instances without a name in the export (`instances`) and in the source (`instances_seen`); information |
| `main`, `total` | the seven fields of the two boards, or null |
| `reasons` | why the submission is not valid or not a record; may quote names from the export |
| `checks` | `export`: `pass`, `fail`, `error`, `not-run`; `kernels`: `pass`, `fail`, `error`, `not-run`; on the board `cost` also `count`, with the same values |
| `kernels` | the required kernels: list of `{id, name, threads, result, detail, seconds, cpu_seconds, peak_memory_mb, max_process_rss_mb}` |
| `optional_kernels` | the same for optional kernels, present only if some were run; not binding |
| `kernels_reused_from` | present only with `--reuse-kernels`: `board` and `started` of the verdict whose kernel results were taken over |
| `export` | `sha256`, `bytes`, `lines` and, for a compressed input, `zst_bytes`, `zst_sha256` |
| `base_table` | `sha256`, `entries`, `pinned` |
| `build` | timings copied from `--build-json` (informational), or null |
| `tools` | SHA-256 of `config.json`, versions of Python, the scorer, the toolchains, nanoda and, if it counted, the counter |
| `seconds`, `score_peak_memory_mb`, `started`, `finished` | time and memory of the run (`seconds.count` is the count) |

`verdict.md` is a short report for a pull-request comment. Strings that can come from a
submission (names quoted in reasons, kernel messages) are reduced to letters, digits and
a few punctuation marks before they are written into it. It gives the score and its difference
from the current record, as a number and in percent: with three decimals, or with two significant
digits for a change below 0.01 percent, so that a change of a few tokens does not read as zero.
If the score is below the record, but not by the minimum improvement, the report says so and gives
the largest score that would have been a record. The percentage is then rounded down, so that it
never reads as the minimum.

### `make_record.py`

`--board B --verdict FILE --source-stats FILE --submission FILE --record N --entry E --date D --commit SHA [--label T] [--pr N] [--export-url URL] [--export-zst FILE | --zst-bytes N] [--source-dir DIR] --out FILE`
(`--submission` is the metadata file of the commit, as `check_source.py --extract` wrote it)
writes the record with the keys `board`, `record`, `entry`, `label` (if given), `date`,
`submitter`, `models`, `summary`, `score` and `fields` (canonical bytes above the base),
`total` (from the axioms: an object with `score` and the six fields), `source` (`commit`,
`dir`, `modules`, `lines`, `code_lines`, `bytes`, and `tokens` when the source statistics
have the count), `export`, `verification`, `pr`, and on the board `cost` alone `cost`
(`instructions`, the version of `lean` whose kernel was counted, and the `counter`), and on the board `lines` alone
`lines` (`lines` and the `counter`), where `source.tokens` is the count of that counter. The ranked
number is `score` on `main`, `total.score` on `axioms`, `source.tokens` on `tokens`, where the
verdict's score must equal the count of the source statistics, `cost.instructions` on `cost` and `lines.lines` on `lines`. It
refuses a verdict that is not a record, a kernel that did not pass, an unpinned base table, a
mismatch of boards, or a missing or non-integer entry number. `--source-dir DIR` is for the
organizers only, for the history of a new board: records 0 to 7 of `tokens`, whose proofs are in
`proof/` at the commits of `main-0000` to `main-0007`, and records 0 to 12 of `cost`, whose proofs
are in `proof-axioms/` at the commits of records of `axioms`.

**Entry numbers.** Record numbers differ from board to board; the entry number `E` identifies
the submission. A commit of `main` that sets records on several boards has one entry number on
all of them. Entry numbers count the submissions in the order in which they were merged. A
submission is a commit of `main` that changes a proof directory and exactly one file under
`submissions/` relative to its first parent. If P is a submission merged before C, the entry of C is
that of P plus the number of submissions after P up to C, whether or not they have been published. So
the number is settled by the merge. It does not depend on which of several record runs publishes
first, and a submission that never becomes a record leaves a gap. The plan job of
`record-board.yml` computes it for each board (`fltci.py`, `entry_for`), from the nearest earlier
submission that has a record. The publish job computes it again, and refuses to publish if it is
different, if another commit has it, or if the entries of the published records are not in the order
of their commits. Every record up to `main-0029` and `tokens-0016` has the number that this rule
gives. Records published before entry numbers existed
(`main` 0 to 20 and `axioms` 0 to 19 so far) have no `entry`; theirs is derived from the commits:
those records of all boards are grouped by commit, the groups ordered by their earliest date,
then by the time at which their earliest release was created (`created_at` of the release
listing), then by their first record (smallest record number, then the order of the boards), and
numbered from 0. That gives entry N to the commit of `main-000N` and `axioms-000N` (N up to 19)
and 20 to `main-0020`, and keeps two submissions apart even if each sets a record on one board
only. The rule is applied in two places only, which must agree: the record store reader of
`fltci.py` (`derive_entries`, `all_records`) and `site/build.py` (`derive_entries`, after it has
read every board; `entry` in `records.json` has the result). `fltci.py records` writes the
creation times next to the record files (`published.txt`, one line `BOARD-NNNN TIME` per record),
so that the page orders by them too. Records 0 to 8 of `tokens` have entries 0 to 8,
written explicitly, and records 0 to 13 of `cost` have the entries of the records of `axioms` with
the same proofs. Two records of one board never have the same entry (`site/build.py` refuses
it). The page identifies every record by its entry, shared by the records that one submission
sets on different boards, and the release tags keep the record number of each board.

The schema of a record is the one of `site/README.md`; a record of the board `tokens` is a
record like the others, with `source.tokens` set, and one of the board `cost` has the key `cost` in
addition. Records 0 to 8 of `tokens` point `export.url` at the export of the release `main-000N` of
the same proof (same SHA-256), and records 0 to 13 of `cost` at that of a record of `axioms`: these
exports are not published twice.

## Regenerating the frozen data

```sh
judge/setup_base.sh BASE && judge/build_lean4export.sh
judge/base/make_base_table.sh BASE OUT          # 15 GB of memory, 10 minutes; see base/README.md
judge/challenge/make_challenge_export.sh BASE   # rewrites challenge/challenge.ndjson
```

Both are deterministic: the table and the challenge export come out with the SHA-256
recorded in `config.json`. With `FLT_JUDGE_BOARD=lines` they make those of the base of that board.

## Tests

```sh
judge/tests/run_unit_tests.sh                    # no Lean needed, two minutes
python3 -I judge/tests/real_counter.py TOOLS     # the instruction counter that cost/setup.sh installed
python3 -I judge/tests/real_open_counter.py JUDGED OPEN   # that of lines/open/; needs Lean
python3 -I judge/tests/e2e.py --base BASE --table TABLE --work WORK [--proof proof --board main --slow]
```

(`--board cost` needs `--counter TOOLS` as well, and `--board lines` the counter of `lines/`, `--skip-part1`
and the base of that board.)

The unit tests cover the scoring rules on hand-built exports, what the hash covers, about seventy
malformed or dishonest exports, the input shapes that defeat naive scorers (colliding hashes, deep
chains, shared terms), the limits, the source rules, the five boards and their bases (`test_bases.py`), the count of the instructions
and what happens when it fails (`test_count.py`), the count of the lines with stand-ins for the counter
(`test_lines.py`, and `test_open_lines.py` for the counter in `lines/open/`), the lexer and the
rules of the board `tokens`
(`test_flttokens.py`, with record 8 pinned at 1,046,985 tokens while `proof-tokens/` of the checkout
is record 8, and the inputs of `tests/reading/` that hid code from the lexer before the rules on
reading), the Markdown report with hostile strings and the record writer. `real_counter.py` counts
small C programs with the real counter: a copy of a large piece of memory must not count as almost
nothing, and the work of other processes and threads must be counted, or there is no count. The
end-to-end test builds small adversarial proofs (`tests/trees/`) and says at which stage each must
be stopped; see the top of `tests/e2e.py`.

## What the judge does not do

- It does not decide what a record is worth beyond the numbers it reports, and it does not merge.
- It does not decide when a pull request can be merged. The workflows in `.github/` do that around
  it: their status is green only if the pull request is also current for every directory it changes
  (RULES.md, section 7), and `stale.yml` turns it red when a new record changes one of them.
- The sandbox is not part of the argument for a verdict. It protects the machine that
  builds. A build that escapes it can still only hand over an export.
- A kernel-special name introduced after Lean 4.34.1 is not protected by the base table.
  See the notes on open issues.
