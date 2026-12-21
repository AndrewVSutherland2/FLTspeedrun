# Rules

These are the rules of season 1 of the FLT speedrun. The [README](README.md) explains the contest
and the reasons behind the score; this file is the precise statement.

## 1. The task

A submission is a Lean 4 project that proves

```lean
theorem fermatLastTheorem : FermatLastTheorem
```

where `FermatLastTheorem` is the constant of that name in the frozen base. The theorem must be
named `fermatLastTheorem` in the root namespace, must have no universe parameters, and its type
must be exactly that constant. It must be available after `import FLT`.

There are two leaderboards, which differ only in what is counted (section 5):

| Leaderboard | Counts | Record proof |
|---|---|---|
| **Main** | what the proof adds on top of the frozen base | [`proof/`](proof) |
| **From the axioms** | the whole proof, including what it uses from the base | [`proof-axioms/`](proof-axioms) |

Everything in these rules applies to both. Where the rules say `proof/`, the same holds for
`proof-axioms/`.

## 2. The frozen base

The base is Lean `v4.34.1` together with Mathlib at commit
`d13f23b723b8a846827a245b89c10fc7d3f11612` and the revisions of Mathlib's dependencies recorded in
[`proof/lake-manifest.json`](proof/lake-manifest.json). A *base declaration* is a declaration of
the environment obtained by importing every library module that ships with that toolchain and
with those packages; the modules are listed in
[`judge/base/modules.txt`](judge/base/modules.txt).

The judge publishes a table giving a digest of every base declaration. That table, not any file in
a submission, decides what belongs to the base. A declaration in a submitted proof is a base
declaration only if it is identical, together with everything it depends on, to the base
declaration of the same name. Every other declaration is *new*, and a new declaration may not have
the name of a base declaration.

A submission may import modules of the base and its own modules, and nothing else. The files
`proof/lakefile.toml`, `proof/lake-manifest.json` and `proof/lean-toolchain` belong to the judge
and may not be changed.

## 3. What a submission may contain

A submission is a pull request against the `main` branch of this repository. It may add, change
or delete Lean source files under `proof/`, under `proof-axioms/`, or both, and it must add or
change exactly one metadata file, `submissions/YOUR-GITHUB-LOGIN.json`. It may not touch any
other file. Each of the two directories that the pull request changes is a complete proof and is
judged separately, against the record of its own leaderboard.

Each directory that is changed must contain a valid proof that strictly improves the record of its
leaderboard. If a pull request changes both directories, both must do so, or the pull request does
not pass. The two entries share the one metadata file.

**Source files.**

- Every file is a Lean module with the extension `.lean`. Its path below `proof/` consists of
  components made of ASCII letters, digits and underscores, each starting with a letter.
- The entry point is `proof/FLT.lean`. Every other module is `FLT.…` or `OAI.…`, or one of the
  single modules `Endgame`, `Height` and `Factor` inherited from earlier records.
- Every file must be needed: it must be `proof/FLT.lean` or be imported, directly or indirectly,
  by it.
- Files are UTF-8 text with Unix line endings and a final newline. No line may be longer than 100
  characters (Unicode code points).
- At most 2,000 files, at most 1 MB (1,048,576 bytes) per file and at most 16 MB in total.
- Only regular files: no symbolic links, and no two paths that differ only in the case of letters.

Record 0 of each leaderboard consists of OpenAI's Lean files exactly as published and a three-line
entry file. It predates these rules, and it alone is exempt from the limits on line length and on
the size of a file.

**The metadata file.** A record is credited to the submitter named in the metadata file of its
submission.

- The file is `submissions/YOUR-GITHUB-LOGIN.json`. Its name is the GitHub login (user name) of
  the account that opens the pull request. Letter case does not matter, as GitHub ignores it in
  logins.
- Your first submission adds this file. If you have submitted before, change your own file
  instead. A pull request may not touch any other file under `submissions/`, such as the file of
  another contestant, and it may not delete or rename a file there.
- The name must also fit the rule for these files: 1 to 64 ASCII letters, digits, dots,
  underscores and hyphens, the first a letter or a digit. Every GitHub user name does. A pull
  request from an account whose login does not, such as a bot, cannot be a submission.
- No two files under `submissions/` may differ only in the case of letters.
- What counts is the difference between the head of the pull request and the commit of `main`
  from which it branched, or which it merged last. Merging `main` into the branch of a pull
  request therefore changes nothing here.
- Earlier records kept this information in a single file `submission.json` at the top of the
  repository. That file no longer exists, and a pull request may not add it.

The file has exactly these fields:

```json
{
  "submitter": "Name to show on the leaderboard",
  "models": ["AI model used, if any", "another model"],
  "summary": "One sentence saying what changed."
}
```

It is a regular UTF-8 file of at most 65,536 bytes in which each of the three keys appears
exactly once. `submitter` has at most 80 characters (Unicode code points) and `summary` at most
300. `models` has at most 8 entries of at most 60 characters each; use `[]` if no AI model was
used.

Each string must be non-empty plain text: single ordinary spaces between words, no leading or
trailing space, no control or formatting characters. The judge rejects any string that
[`clean_text`](judge/textclean.py) would change, so the leaderboard shows the strings exactly as
they were submitted.

**License.** Submissions are released under the Apache License 2.0, like the rest of this
repository. Keep the copyright and attribution notices already present in the files you modify.

## 4. Validity

The judge builds the submission from source and exports the theorem `fermatLastTheorem` with
everything it depends on. All checks below are made on that export and on nothing else.

1. **Statement.** The export contains a theorem `fermatLastTheorem` with no universe parameters
   whose type is the constant `FermatLastTheorem`, and that constant is a base declaration in the
   sense of section 2.
2. **Declarations.** Every new declaration is a theorem, a definition, an opaque definition with a
   body, or an inductive type with its constructors and recursors. New axioms and new quotient
   declarations are not allowed, and no new declaration may be marked unsafe or partial. The
   export may not contain a new declaration that the theorem does not depend on.
3. **Axioms.** The export contains no axioms other than `propext`, `Classical.choice` and
   `Quot.sound`, so these are the only axioms on which the theorem can depend, through base and
   new declarations alike. Nothing in the export may refer to `Lean.ofReduceBool`,
   `Lean.ofReduceNat`, `Lean.reduceBool`, `Lean.reduceNat` or `Lean.trustCompiler`, so
   `native_decide` and anything else that trusts the compiler is excluded.
4. **Kernels.** The export is accepted by the Lean kernel and by the independent kernel con-ron,
   within the limits of section 6.

## 5. The score

The score of a valid submission is its size in **canonical bytes**, computed from the export as
follows.

1. **Charged declarations.** Start from `fermatLastTheorem`. Follow every constant that occurs in
   the type or the body of a declaration already reached. An inductive type brings its whole
   mutual block with all constructors; a constructor or recursor brings its block. Stop at base
   declarations. The new declarations reached in this way are charged.
2. **Normal form.** In the type and body of each charged declaration, drop metadata annotations,
   the names and binder annotations of bound variables, and the non-dependence flag of `let`.
   Bound variables are de Bruijn indices. A universe parameter is replaced by its position in the
   parameter list of the declaration that owns it. Constants are identified by name, so two
   declarations with the same type and body remain different constants.
3. **Sharing.** Collect all expressions and all universe levels of the charged declarations into
   two sets, identifying nodes that are structurally equal after step 2. Each distinct node is
   counted once for the whole submission, however many declarations use it.
4. **Cost.** Add up the cost of every distinct node and of every charged declaration:

| Item | Canonical bytes |
|---|---:|
| Universe level zero | 1 |
| Universe level successor; universe parameter | 5 |
| Universe level `max` or `imax` | 9 |
| Bound variable; sort | 5 |
| Constant applied to *k* universe levels | 9 + 4*k* |
| Application; lambda; dependent function type | 9 |
| `let`; structure projection | 13 |
| Natural-number literal *n* | 5 + the number of bytes of *n* in base 256 (at least 1) |
| String literal | 5 + its length in UTF-8 bytes |
| Theorem; opaque definition | 13 |
| Definition | 18 |
| Inductive type | 8, plus 13 once for each mutual block |
| Constructor | 4 |
| Recursor | 0 |

**Main leaderboard.** The score is the total just described.

**From the axioms.** The score is computed in the same way, except that step 1 does not stop at
base declarations: every declaration the theorem depends on is charged, including those of the
base. Only the axioms `propext`, `Classical.choice` and `Quot.sound` and the quotient primitives
`Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are free. The validity conditions of section 4 are
the same for both leaderboards; in particular a declaration with the name of a base declaration
must still be identical to it.

The reference implementation is in [`judge/`](judge). If this description and the reference
implementation disagree, the organizers decide which is in error and say so publicly.

Nothing else is measured. In particular the score does not depend on source text, on names, on
the order of declarations or on how the proof was produced.

## 6. Limits on checking

A small proof term can ask the kernel for a large computation, so the work of checking is bounded.
All of the following run on a standard GitHub-hosted Linux runner (4 virtual CPUs, 16 GB of
memory), and each must finish within its limit:

| Step | Limit |
|---|---:|
| Build from source and export, with no network access | 90 minutes |
| Checks of sections 4.1 to 4.3 and scoring | 20 minutes |
| Lean kernel (Lean `v4.36.0`), statement and axiom check by `lake comparator` | 90 minutes |
| con-ron (as bundled with Lean `v4.36.0`) | 90 minutes |

Further limits:

- **Export.** The export may be at most 4 GiB (4,294,967,296 bytes) uncompressed. The
  [workflows](.github/scripts/fltci.py) also limit the artifact that carries it from the build to
  the judge, compressed, to 1 GiB.
- **Memory.** The build, the export and each kernel may use at most 14,000 MiB, measured as the
  anonymous and shared memory resident in all their processes together. The scorer has an
  address-space limit of 12,000 MiB.
- **Structure of the export.** The limits listed under `limits.scorer` in
  [`judge/config.json`](judge/config.json) bound the lines, names, universe levels,
  expressions, declarations, numeric literals and universe parameters of an export. For example, a
  line may have at most 16 MiB and a declaration at most 64 universe parameters.

A step that exceeds a limit fails, and the submission is not accepted. con-ron also has a limit of
its own on long computations; a proof that it refuses for that reason is not accepted either. The
judge's run is final: a submission that passes only some of the time is not accepted.

Other independent kernels (con-leche and nanoda, as bundled with Lean `v4.36.0`) may be run as
well and their results reported with a record. They do not decide whether a submission is valid:
neither of them can check every seed record within these limits.

## 7. Records

- A submission becomes a record on a leaderboard if it is valid and its score on that leaderboard
  is **strictly smaller** than the current record there at the moment it is merged. Only records
  appear on the leaderboards. Each record is shown with its score on both.
- If two pull requests would both beat the record, the one merged first becomes the record, and
  the other must then beat the new record.
- The judge's report on a pull request describes the proof before the merge. After the merge the
  judge builds the merged commit again, and the score of that build is the one that is published,
  provided the proof passes every check and still beats the record.
- A record builds on the proof that is in its directory at the time, or replaces it entirely.
  Either way the whole proof must be present in the pull request.
- A participant may have at most two pull requests open at a time; GitHub enforces this for
  accounts without write access to the repository.
- To enter a proof on both leaderboards, submit it in both directories. To enter only one, change
  only its directory and your metadata file. The score on the other leaderboard is still shown,
  for information.

## 8. Methods

Any method may be used to find and write a proof: by hand, with AI systems, with custom tactics,
with metaprograms that transform proof terms before the kernel sees them, with proof by kernel
computation or reflection. Only the limits of section 6 and the rest of these rules apply.

## 9. Integrity

A proof that relies on a defect in Lean, in one of the checkers, in the base or in the judge is not
valid, whatever the judge reports. The organizers may remove a record that turns out to rely on
such a defect, and may correct the judge or these rules when an error is found; any such change is
announced in this repository. If a complete proof of the theorem is found to be already present in
the base, the season ends.

## 10. Conduct

Submissions are public. Do not submit material you have no right to release under the license of
this repository. Submissions that attempt to attack the judge, its infrastructure or other
participants are rejected, and their authors may be excluded.
