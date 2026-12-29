# Rules

These are the rules of season 1 of the FLT speedrun. The [README](README.md) explains the contest
and the reasons behind each score. This file is the precise statement.

## 1. The task

A submission is a Lean 4 project that proves

```lean
theorem fermatLastTheorem : FermatLastTheorem
```

where `FermatLastTheorem` is the constant of that name in the frozen base. The theorem must be
named `fermatLastTheorem` in the root namespace, must have no universe parameters, and its type
must be exactly that constant. It must be available after `import FLT`.

There are five leaderboards. Each has its own directory, which holds its current record proof,
and its own score (section 5). They are listed in this order wherever a list needs an order, and
the order does not rank them.

| Leaderboard | Directory | Score | Record tags |
|---|---|---|---|
| **Bytes above Mathlib** | [`proof/`](proof) | canonical bytes of the declarations that the proof adds on top of the frozen base | `main-NNNN` |
| **Bytes from the axioms** | [`proof-axioms/`](proof-axioms) | canonical bytes of the whole proof, down to the axioms | `axioms-NNNN` |
| **Source tokens** | [`proof-tokens/`](proof-tokens) | tokens in the Lean source of the proof | `tokens-NNNN` |
| **Checking cost** | [`proof-cost/`](proof-cost) | instructions that a processor executes when Lean reads and checks the whole proof | `cost-NNNN` |
| **Lines of code** | [`proof-lines/`](proof-lines) | lines of code in the Lean source, after the judge has laid out the files itself | `lines-NNNN` |

The prefix of a record tag (`main`, `axioms`, `tokens`, `cost` or `lines`) is a short technical name
of its leaderboard. Everything in these rules applies to all five leaderboards, except where a rule
names a leaderboard or its directory. Source tokens has further rules on the text of its proof
(section 3) and a shorter time limit (section 6). On Checking cost the judge takes one more step,
the count of the instructions, which has a limit of its own (section 6), and the minimum improvement
of a record applies to every pull request (section 7). Lines of code differs in these points:

- It has a frozen base of its own, with a newer Lean and a newer Mathlib (section 2).
- It has further rules on the text of its proof, which exclude metaprogramming and new notation
  (section 3).
- A third kernel must accept the proof (section 4), and the time limits are shorter (section 6).
- The minimum improvement applies to every pull request, and a record may not have more source
  tokens than the one before it (section 7).

## 2. The frozen base

A base is one version of Lean together with one version of Mathlib. Every leaderboard has a fixed
one. The first four share a base, and Lines of code has its own, because its rules need the option
`meta.restrict` (section 3), which the older Lean does not have.

| Leaderboards | Lean | Mathlib commit | Modules of the base |
|---|---|---|---|
| Bytes above Mathlib, Bytes from the axioms, Source tokens, Checking cost | `v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` | [`judge/base/modules.txt`](judge/base/modules.txt) |
| Lines of code | `v4.38.0-rc2` | `3b556f815b813d7d43e156c4ffc2c07abb413ce0` (tag `v4.38.0-rc2`) | [`judge/bases/v4.38.0-rc2/modules.txt`](judge/bases/v4.38.0-rc2/modules.txt) |

The revisions of Mathlib's dependencies are those recorded in the file `lake-manifest.json` of the
directory, such as [`proof/lake-manifest.json`](proof/lake-manifest.json) and
[`proof-lines/lake-manifest.json`](proof-lines/lake-manifest.json). Wherever these rules speak of
the base, they mean the base of the leaderboard in question. A *base declaration* is a declaration
of the environment obtained by importing every library module that ships with that toolchain and
with those packages.

For each base the judge publishes a table giving a digest of every base declaration. That table, not
any file in a submission, decides what belongs to the base. A declaration in a submitted proof is a
base declaration only if it is identical, together with everything it depends on, to the base
declaration of the same name. Every other declaration is *new*, and a new declaration may not have
the name of a base declaration.

A submission may import modules of the base and its own modules, and nothing else. In each of the
five directories the files `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` belong to
the judge and may not be changed.

## 3. What a submission may contain

A submission is a pull request against the `main` branch of this repository. It may add, change
or delete Lean source files in one or more of the five directories `proof/`, `proof-axioms/`,
`proof-tokens/`, `proof-cost/` and `proof-lines/`, and it must add or change exactly one metadata
file, `submissions/YOUR-GITHUB-LOGIN.json` or `submissions/YOUR-GITHUB-LOGIN.TAG.json` (see below).
It may not touch any other file. Each directory that the pull request changes is a complete proof
and is judged separately, against the record of its own leaderboard.

Each directory that is changed must contain a valid proof that improves the record of its
leaderboard by enough to become the new record (section 7). If a pull request changes more than one
directory, each of them must do so, or the pull request does not pass. The entries share the one
metadata file.

**Source files.** These rules apply in each of the five directories, written `DIR/` here.

- Every file is a Lean module with the extension `.lean`. Its path below `DIR/` consists of
  components made of ASCII letters, digits and underscores, each starting with a letter.
- The entry point is `DIR/FLT.lean`. Every other module is `FLT.…` or `OAI.…`, or one of the
  single modules `Endgame`, `Height` and `Factor` inherited from earlier records.
- Every file must be needed: it must be `DIR/FLT.lean` or be imported, directly or indirectly,
  by it.
- Files are UTF-8 text with Unix line endings and a final newline. No line may be longer than 100
  characters (Unicode code points).
- At most 2,000 files, at most 1 MB (1,048,576 bytes) per file and at most 16 MB in total.
- Only regular files: no symbolic links, and no two paths that differ only in the case of letters.

On the first four leaderboards record 0 consists of OpenAI's Lean files exactly as published and a
three-line entry file. It predates these rules, and it alone is exempt from the limits on line
length and on the size of a file. Record 0 of Lines of code is a later proof (section 7) and follows
all the rules.

**Further rules for `proof-tokens/`.** A submission to Source tokens must also satisfy the
following rules. They are checked on the text of every `.lean` file of `proof-tokens/`, by
`judge/flttokens.py check` with the data files in [`judge/tokens/`](judge/tokens), before anything
is built. A word *occurs* in a file if the lexer of section 5.4 reads it there as a token. Text
inside comments and string literals is not read as words, so these rules do not look at it. Rule
7 makes sure that Lean reads the same text as comments and strings, whatever notation is in
scope.

1. **Lexical.** Every file is valid UTF-8 and the lexer reads it without error. In particular no
   comment, string, raw string, quoted name component or interpolated string is left open, and no
   character literal is malformed.
2. **Vocabulary.** The words of the frozen base are listed in
   [`judge/tokens/base_words.txt`](judge/tokens/base_words.txt): every atom of its syntax that
   contains a letter or begins with a number sign, in every syntax category (terms, commands,
   tactics, `conv`, attributes, levels and all the others, scoped syntax included), and the name
   of every registered attribute. The ones that record 8 of Source tokens uses outside the frozen
   files are listed in [`judge/tokens/allowed_words.txt`](judge/tokens/allowed_words.txt). No
   other word of the first list may occur outside the frozen files, whatever its role in the
   file, so such a word cannot be the name of a variable either. For example `grind`,
   `simp_all` and `decide` may be used, because record 8 uses them, and `aesop`, `polyrith`,
   `exact?`, `native_decide`, `eval%`, `#eval`, `run_tac`, `infix` and `example` may not.
   A word occurs wherever Lean can begin an identifier: at the start of a name, after a dot that
   is not part of a name (`.simp` is the focusing dot followed by `simp`, and so is the dot of a
   field such as `(h x).bound`), and after a field index inside a name (`h.1.mono` is `h`, the
   field index `1` and `mono`). A word of the base that begins like a name and goes on with
   other characters, such as `eval%` or `Type*`, occurs wherever it is at least as long as the
   name that begins at the same place, because Lean then reads it as one token.
3. **Words used only as names.** Some allowed words are keywords that record 8 uses only as names,
   never in their role, for example `hint`, `bound` and `trace`. The 40 of them that are
   keywords of tactic mode, `conv`, `grind`, attributes or commands are listed in
   [`judge/tokens/restricted_words.txt`](judge/tokens/restricted_words.txt), each with the number
   of times it occurs in record 8, frozen files included. None of them may occur more often than
   that, counted over all files of `proof-tokens/` together, wherever rule 2 finds a word.
4. **No new syntax, tactics or metaprograms.** A submission may not define new syntax or tactics
   and may not run code while it is built.
   - Rule 2 refuses the commands, terms, tactics and attributes of the base that do so, because
     record 8 uses none of them outside the frozen files: `syntax`, `macro`, `elab`,
     `run_tac`, `initialize`, every command that starts with a number sign, `eval%`, `do`,
     `implemented_by`, every syntax quotation, and the words after which Lean reads code inside
     the braces of a string (`s!`, `m!`, `throwError` and the others).
   - No word of [`judge/tokens/banned_words.txt`](judge/tokens/banned_words.txt) may occur. The
     list holds the backquote and the few other things of that kind that are not words of the
     base. A quoted name such as `` `foo `` counts as an occurrence of the backquote. The list
     also holds four names of configuration fields. With `native` or `config`, `decide`
     compiles the `Decidable` instance of the goal and runs it natively while the proof is
     built, as in `decide +native` or `decide (config := ⟨false, true, true, false⟩)`. With
     `oracle` or `preprocessors`, `linarith` and `nlinarith` run code that the file gives as a
     value to construct the proof.
   - No name may equal an entry of
     [`judge/tokens/banned_names.txt`](judge/tokens/banned_names.txt), or begin with an entry
     followed by a dot. The list holds the namespaces, monads and types through which Lean's
     metaprogramming interface is reached, such as `Lean`, `Qq`, `Aesop`, `Mathlib`, `Meta`,
     `Elab`, `Tactic`, `MetaM`, `Syntax`, `Expr` and `IO`. A name is compared with the guillemets
     of its components removed and without a leading `_root_`. A module name directly after
     `import` is exempt. So `open Lean` is refused, because `Lean` is a banned name, while
     `import Mathlib.Tactic.Ring` is allowed.
   - Notation is permitted with `notation`, also with `local` or `scoped`, but only with the
     atoms that the notation commands of record 8 declare (rule 7). A notation abbreviates a term
     and may not contain a tactic block: neither `by` nor the assumption brackets `‹ ›` may
     occur from the word `notation` to the next word that begins a command (`theorem`,
     `lemma`, `def`, `example`, `abbrev`, `namespace`, `section`, `end`, `variable`,
     `universe`, `structure`, `inductive`, `mutual`, `attribute`, a notation command, and
     `instance` or `class` outside the brackets `@[ ]` of attributes), written after a space
     or a line break, or to the end of the file. The other notation commands (`infix`,
     `infixl`, `infixr`, `prefix` and `postfix`) are not used by record 8, so rule 2 refuses
     them.

   This rule does not apply inside a frozen file (rule 5).
5. **Frozen files.** The original proof's own tactics `rates` and `diag_bound` may be used, and so
   may its extension of `positivity` for `Rate.r` and `Rate.n`. The eight files that define them
   or whose definitions they evaluate are frozen:

   - `OAI/NumberTheory/Beal/Rate.lean`
   - `OAI/NumberTheory/Beal/Rate/Ladder.lean`
   - `OAI/NumberTheory/Beal/Rate/Pair.lean`
   - `OAI/NumberTheory/Beal/Rate/Tactic.lean`
   - `OAI/NumberTheory/Beal/Rate/Upper.lean`
   - `OAI/NumberTheory/Transcendence/Tensor/Diagonal/Bound.lean`
   - `OAI/NumberTheory/Transcendence/Tensor/Diagonal/BoundCore.lean`
   - `OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean`

   The paths are below `proof-tokens/`, and
   [`judge/tokens/frozen_files.txt`](judge/tokens/frozen_files.txt) gives the git blob id of each
   file. A file at one of these paths must be byte for byte as in record 8 of Source tokens, which
   means that it has exactly that blob id. A submission may delete a frozen file. The tokens of a
   frozen file count like all others. Rules 2, 4 and 7 do not apply inside a frozen file, and
   rules 1, 3 and 6 do.
6. **Options.** An option may be set only by `set_option` followed by an option and a value
   permitted by [`judge/tokens/options.txt`](judge/tokens/options.txt): `maxHeartbeats` at most
   1,600,000, `maxRecDepth` at most 5,000 and `exponentiation.threshold` at most 6,000, each
   written as a decimal numeral of at least 1, and `autoImplicit false`. No other option may be
   set. This holds wherever `set_option` occurs: as a command, in a term, in a tactic or `conv`
   block, after a dot (`.set_option` is the focusing dot followed by `set_option`) and after
   `open ... in`. The option is one name, so `_root_` or a dot in front of it is refused.
7. **Comments, strings and notation.** Lean and the lexer must agree on what is a comment, what
   is a string and what is code, whatever notation is in scope, so that no code can hide from
   these rules.
   - A comment begins at the start of the file or directly after a space or a line break, and
     so does a string literal. The pairs `--` and `/-` may occur outside comments and strings
     only where a comment begins. A doc comment (`/--` or `/-!`) may not begin with another
     comment, because Lean would read that one as a comment of its own.
   - Raw string literals and character literals are not permitted. Outside comments and strings
     no single quote may be followed by a backslash, or by one character and another single
     quote, because Lean could read that as a character literal. A string literal may not
     contain a brace, so no string is read as code.
   - A notation command (`notation`, `infix`, `infixl`, `infixr`, `prefix` or `postfix`) may
     have only names, numerals, string literals and the symbols `:` `(` `)` `:=` `+` `-` `,`
     before its `=>`. Each string literal must be one atom of
     [`judge/tokens/allowed_atoms.txt`](judge/tokens/allowed_atoms.txt), without a backslash.
     These are the 37 atoms that the notation commands of record 8 declare. So Lean's token table
     in a file of a submission holds only atoms of the frozen base, listed in
     [`judge/tokens/base_atoms.txt`](judge/tokens/base_atoms.txt), and these 37.
   - Some atoms end with a letter, for example the arrow of order homomorphisms followed by `o`.
     Lean may then read a word directly after such an atom as a token of its own, where the lexer
     reads part of a longer name or symbol. Wherever Lean could do so, with any of these atoms in
     scope, the word may not be one that these rules look at: a word of the base that record 8
     does not use, a restricted word, a banned name, `set_option`, a notation command or `by`.
     The same holds after a dot that Lean reads as a token of its own. A space before the word is
     always enough.

Records 0 to 8 of Source tokens predate these rules (section 7). They are exempt from rules 2 to 7
and from the time limit of section 6 that applies to Source tokens, in the same way as record 0 is
exempt from the limit on line length. Record 8 satisfies all of them.

**Further rules for `proof-lines/`.** In short: a submission to Lines of code is ordinary Lean,
written with the tactics and the notation that Lean and Mathlib already have. It may define
functions, structures, classes, instances and lemmas. It may not define tactics, syntax or notation,
and none of its code runs while it is built. Layout, comments and the length of names do not affect
the score, so there is no reason to give them up.

The exact rules are the following. Lean itself enforces rule 1 when the proof is built. Rules 2 to 8
are checked on every `.lean` file of `proof-lines/` by the programs in
[`judge/lines/`](judge/lines), which do not need a build.

1. **No metaprogramming.** The file `proof-lines/lakefile.toml`, which belongs to the judge, sets
   Lean's option `meta.restrict` to `true`. Lean then refuses every declaration that would run as
   code during the build.
   - So a submission cannot define macros, syntax, notation, elaborators, simprocs or extensions of
     tactics such as `positivity` and `norm_num`. It cannot use `initialize`, `#eval` or `run_tac`,
     and it cannot prove anything by running compiled code, as `native_decide`, `decide +native` and
     `bv_decide` do.
   - An argument with a tactic as its default value, `(h : P := by tac)`, does not work in a
     declaration of the submission. Some lemmas of Mathlib have default arguments that fail for the
     same reason, for example those with `by finiteness`. Give the argument explicitly there.
2. **Words.** No word of [`judge/lines/forbidden_words.txt`](judge/lines/forbidden_words.txt) may
   occur outside comments and strings. These are the commands that define syntax, run code or
   register it, such as `macro`, `notation`, `infix`, `simproc` and `initialize`, and the commands
   that begin with a number sign, such as `#eval` and `#check`. The role of the word does not
   matter, so a variable cannot be called `prefix` or `syntax` either. As a part of a longer dotted
   name, as in `List.prefix`, such a word is permitted.
3. **Commands and attributes.** Only the commands and attributes listed in
   [`rules.txt`](judge/lines/counter/rules.txt) may be used. They are the ordinary ones of Mathlib.
   `deriving` may not be used for the classes that this file lists as `noderive`, such as `Repr` and
   `ToExpr`.
4. **Options.** `set_option` may set only the following options, also inside a term or a tactic
   block: `maxHeartbeats` from 1 to 1,600,000, `synthInstance.maxHeartbeats` from 1 to 400,000,
   `maxRecDepth` from 1 to 5,000, `exponentiation.threshold` from 1 to 6,000, `autoImplicit` and
   `relaxedAutoImplicit` to `false`, and the options that begin with `linter.`, `pp.` or `backward.`
   to `true` or `false`, except `linter.all` and `linter.ambiguousOpen`.
5. **Kinds of syntax.** Every term, tactic and command, at any depth, must be of a kind that is
   listed in [`kinds.txt`](judge/lines/counter/kinds.txt). The list has the kinds that ordinary
   files of Mathlib use, together with the other notations and proof tactics of Mathlib. Not on it
   are
   - what turns names or source text into data, or can hide text: the backquote, `decl_name%`,
     `raw⟦ ⟧`, `q( )`, `json%`, interpolated strings, `panic!`, `assert!` and `dbg_trace`;
   - `unsafe`, `axiom` and `sorry`;
   - the tactics that search and print a proposal: `exact?`, `apply?`, `rw?`, `hint` and `polyrith`.
6. **Comments and strings.** The judge and Lean must agree on what is a comment and what is a
   string. So a comment sign (`--`, `/-`, `/--` or `/-!`) must stand at the start of the file or
   directly after white space, and a doc comment may not begin with another comment sign. A string
   literal must stand after white space or directly after one of `(` `[` `{` `⟨` `,`. Character
   literals are not permitted.
7. **Names.** A name has at most 100 characters. A name in guillemets, `«…»`, may not contain white
   space, a quotation mark, an apostrophe, a hyphen or a slash. A command `open N` is refused if `N`
   can mean more than one namespace at that place, or none, and so is a proof whose build prints
   Lean's warning `linter.ambiguousOpen`. Write `open _root_.N` or the full name then.
8. **Every file can be counted.** Lean's parser must read the whole file without an error, and
   Lean's formatter must be able to lay it out (section 5.6).

The lists of rules 3 and 5 are meant to contain everything that ordinary mathematics in Lean needs.
If a usual command, attribute, notation or tactic of Mathlib is missing, ask for it in
[Discussions](https://github.com/AndrewVSutherland2/FLTspeedrun/discussions).

**The metadata file.** A record is credited to the submitter named in the metadata file of its
submission.

- The file is `submissions/YOUR-GITHUB-LOGIN.json` or `submissions/YOUR-GITHUB-LOGIN.TAG.json`.
  `YOUR-GITHUB-LOGIN` is the GitHub login (user name) of the account that opens the pull request.
  Letter case does not matter, as GitHub ignores it in logins.
- `TAG` is a name of your choice: 1 to 32 ASCII letters, digits, underscores and hyphens, so it
  has no dot. It may not be `json`. For example, the user `ldct` may name the file
  `submissions/ldct.json` or `submissions/ldct.2.json`.
- Your first submission adds such a file. A later one changes a file of yours or adds another with
  a new tag. A pull request adds or changes exactly one file under `submissions/`, and that file
  must be yours. It may not touch any other file there, such as the file of another contestant,
  and it may not delete or rename a file there.
- If you have two pull requests open at the same time, give each its own file. Two pull requests
  that change the same file conflict as soon as one of them is merged. The other must then merge
  `main`, and the judge runs again.
- The login must consist of ASCII letters, digits, underscores and hyphens, the first a letter or a
  digit, and the name of the file without `.json` has at most 64 characters. Every GitHub user
  name fits, and leaves room for a tag of at least 24 characters. A pull request from an account
  whose login does not fit, such as a bot, cannot be a submission.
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
300. `models` has at most 8 entries of at most 60 characters each. Use `[]` if no AI model was
used.

Each string must be non-empty plain text: single ordinary spaces between words, no leading or
trailing space, no control or formatting characters. The judge rejects any string that
[`clean_text`](judge/textclean.py) would change, so the leaderboard shows the strings exactly as
they were submitted.

**License.** Submissions are released under the Apache License 2.0, like the rest of this
repository. Keep the copyright and attribution notices already present in the files you modify.

## 4. Validity

The conditions for a valid proof are the same on all five leaderboards, except that Lines of code
asks for a third kernel. The judge builds the submission from source and exports the theorem
`fermatLastTheorem` with everything it depends on. All checks below are made on that export and on
nothing else.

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
   within the limits of section 6. On Lines of code it must also be accepted by a third kernel,
   con-leche.

## 5. The scores

Each leaderboard has its own score, a whole number, and on each of them smaller is better. Bytes
above Mathlib and Bytes from the axioms measure the export in canonical bytes (sections 5.1 to
5.3). Source tokens measures the text of the Lean files (section 5.4).
Checking cost measures the work of checking the export (section 5.5). Lines of code counts the lines
of the Lean files after the judge has laid them out (section 5.6).

### 5.1 Canonical bytes

The canonical bytes of a valid submission are computed from the export as follows.

1. **Charged declarations.** Start from `fermatLastTheorem`. Follow every constant that occurs in
   the type or the body of a declaration already reached. An inductive type brings its whole
   mutual block with all constructors, and a constructor or recursor brings its block. Which of the
   declarations reached are charged depends on the leaderboard (sections 5.2 and 5.3).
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
| Universe level successor, universe parameter | 5 |
| Universe level `max` or `imax` | 9 |
| Bound variable, sort | 5 |
| Constant applied to *k* universe levels | 9 + 4*k* |
| Application, lambda, dependent function type | 9 |
| `let`, structure projection | 13 |
| Natural-number literal *n* | 5 + the number of bytes of *n* in base 256 (at least 1) |
| String literal | 5 + its length in UTF-8 bytes |
| Theorem, opaque definition | 13 |
| Definition | 18 |
| Inductive type | 8, plus 13 once for each mutual block |
| Constructor | 4 |
| Recursor | 0 |

Nothing else is measured in canonical bytes. In particular they do not depend on source text, on
names, on the order of declarations or on how the proof was produced.

### 5.2 Bytes above Mathlib

In step 1 of section 5.1 the search stops at base declarations, which are not charged. The new
declarations reached are charged, and the score is their total in canonical bytes.

### 5.3 Bytes from the axioms

In step 1 of section 5.1 the search does not stop at base declarations: every declaration the
theorem depends on is charged, including those of the base. Only the axioms `propext`, `Classical.choice` and `Quot.sound` and
the quotient primitives `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are free. The score is the
total in canonical bytes. The validity conditions of section 4 are the same as on the other
leaderboards. In particular a declaration with the name of a base declaration must still be
identical to it.

### 5.4 Source tokens

The score is the number of tokens in all `.lean` files under `proof-tokens/`, counted by the
lexer of [`judge/flttokens.py`](judge/flttokens.py). The lexer is fixed and does not use Lean's
parser, so nothing that a submission declares changes how its text is counted. The score depends
on the text alone, not on the export.

The lexer reads each file from the start. At each position the first of the following rules that
applies gives the next token.

1. Spaces, tabs, carriage returns and line feeds separate tokens and count nothing.
2. Two hyphens start a comment that ends at the end of the line. A slash followed by a hyphen
   starts a block comment, which may be nested and ends at the matching hyphen followed by a
   slash. As in Lean, the character after the opening slash and hyphen is skipped before the
   search for the end begins. Doc comments and module comments are block comments. Comments
   count nothing.
3. A double quote starts a string literal, which ends at the next double quote that is not
   escaped. A backslash escapes the character after it. If the token before the string is a word
   that ends with an exclamation mark (such as `s!` or `m!`) or is one of `throwError`,
   `throwErrorAt` and `dbg_trace`, the string is interpolated: an opening brace starts a term,
   which is read by these same rules up to the matching closing brace, and each piece of the
   string between a quote or brace and the next brace or quote is a string token of its own.
4. A single quote that is not followed by a second single quote starts a character literal: one
   character or one escape, then a single quote. If the closing quote is missing, the single
   quote is a symbol by rule 10 and the file has a lexical error.
5. A decimal digit starts a numeric literal. It is either `0b`, `0o` or `0x` followed by digits of
   that base and underscores, or decimal digits and underscores followed, unless two dots follow,
   by an optional fractional part (a dot and digits, or a dot alone) and an optional exponent (`e`
   or `E`, an optional sign, digits).
6. A backquote followed by a name is a quoted name, one token.
7. The letter `r` followed by any number of number signs and a double quote starts a raw string,
   which ends at the first double quote followed by the same number of number signs.
8. A name is one token, however long. A name consists of components separated by single dots. A
   component is a name start followed by name characters, or any text between guillemets, or,
   after the first component, a run of decimal digits. The name starts and name characters are
   exactly those of Lean 4.34.1. Name starts are the ASCII letters, the underscore and Lean's
   letter-like characters (Greek letters other than lambda, Pi and Sigma, the letterlike symbols
   block, the mathematical script, double-struck and Fraktur letters, and the Latin letters of the
   Latin-1 supplement and Latin Extended-A). Name characters are in addition the ASCII digits,
   the apostrophe, the exclamation mark, the question mark and the subscripts.
9. A dot directly followed by a name is one token together with that name.
10. Any other character starts a symbol. The symbol is the longest entry of the symbol table that
    starts there, or otherwise that single character. The symbol table consists of the tokens of
    two or more characters of the frozen base's token table, with all scoped notation activated,
    whose first character does not start a name, a number, a string or a quoted name component.
    It is published as [`judge/tokens/base_tokens.txt`](judge/tokens/base_tokens.txt). Inside an
    interpolated term a brace is always a symbol of its own.

A string literal (raw strings included), a piece of an interpolated string and a numeric literal
count as many tokens as their length in characters, delimiters included, divided by four and
rounded up. Every other token counts as one. The score is the sum over all tokens of all files.

On text that Lean accepts, the lexer differs from Lean's own reading in a few deliberate ways. A
name with numeric components such as `h.1.2`, and a dot followed by a name such as `.inl` or the
`.le` of `(f x).le`, are one token, where Lean reads dots, names and field indices separately.
Tokens of Lean's table that begin with a name character, such as `Type*`, are not used, so they
are read as a name followed by symbols. The symbol table is one global table, while Lean's table
depends on the imports and open namespaces of each file. Any word ending with an exclamation mark
before a string makes the string interpolated. Outside the frozen files rule 7 of section 3
forbids braces in strings, so there every string is a plain string for Lean and for the lexer.
Subscript digits after notation such as that of Euclidean vectors are symbols, where Lean reads a
numeral. On text that Lean refuses, such as an
isolated carriage return or an invalid escape, the lexer still gives a definite reading, and
section 3, rule 1, refuses the files where it matters.

### 5.5 Checking cost

The score is the number of instructions that a processor executes when Lean `v4.36.0` reads the
export and checks it.

1. **What is run.** The command `lake comparator` of Lean `v4.36.0`, on the judge's own statement of
   the theorem (the files in [`judge/challenge/`](judge/challenge)) and the export of the
   submission. It reads the whole export, compares the statement of the theorem, follows the
   declarations to list the axioms, and has Lean's kernel check every declaration again. This is the
   first of the two kernel checks of section 4, rule 4. The export holds every declaration that the
   theorem depends on, so the parts of Mathlib and of Lean's core library that a proof uses count as
   well.
2. **What is counted.** Every user-space instruction of this command and of all the processes that
   it starts, from their start to their end. So the score is the work of the whole command, and not
   only that of the kernel. An instruction counts each time it is executed. It counts one, whatever
   it does.
3. **What is not counted.** The work of the operating system, the build and the export of the proof,
   the scorer of the judge, and con-ron.
4. **How it is counted.** By a program and not by the processor: DynamoRIO 11.3.0, a public tool
   that runs other programs under its control, with the small client
   [`judge/cost/icount_client.c`](judge/cost/icount_client.c), started by
   [`judge/cost/count.py`](judge/cost/count.py). Some libraries choose their code by the type of the
   processor. The counter therefore always shows them the same type: an AMD EPYC 7763 without the
   features that other common servers lack. So the count does not depend on the machine.
5. **Repeated counts.** Two counts of the same export are not equal, because Lean itself does not do
   exactly the same in every run. For the proofs published so far they differ by at most about 0.1%,
   and usually by much less. For a proof that makes the kernel calculate a lot they can differ by
   more: with small test proofs it was up to 0.6%. So aim at an improvement of more than exactly 0.5%
   (section 7). The judge counts once whenever it judges a pull request, and that count decides. The
   instructions are counted once more after the merge, and that number is the published score.

The version of Lean and the counter stay the same, so that all scores of this leaderboard can be
compared. The source of a proof on Checking cost has to follow the rules for all five directories
(section 3) and no others.

### 5.6 Lines of code

The score is the number of lines of code in the Lean files of `proof-lines/` after the judge has
laid them out itself. So it does not matter how the submitted files are broken into lines, how long
their names are, and how many comments they have. The submitted files stay as they are: the judge's
layout is used for the count only.

The count is made by [`FltLines.lean`](judge/lines/counter/FltLines.lean), with the parser and the
formatter of Lean `v4.38.0-rc2`. It treats every `.lean` file as follows.

1. **Reading.** Lean's parser reads the file, with the notation of the modules that it imports.
   Comments, doc comments and the layout of the file are dropped, and `lemma` is read as `theorem`.
2. **Names.** Every name is replaced by one of 4 letters. A dotted name such as `Foo.bar.baz` is one
   name, so it also gets 4 letters in all.
3. **Layout.** Every tactic of a tactic block and every step of a `do` block begins a new line. The
   rest is laid out by Lean's formatter, for lines of 100 characters. Syntax for which Lean has no
   layout rule fills lines of that length.
4. **Counting.** Every line that is not blank counts one. To this is added
   - for a line longer than 100 characters, one for every further 100 characters or part of them,
     where string literals are measured in bytes of UTF-8;
   - one for every `;` or `<;>` inside a line;
   - one for every `by` after the first one in a line.
5. **Not counted.** The header of the file (`module` and the imports) and the commands `namespace`,
   `section`, `end` and `open` count nothing. All other commands count, such as `variable`,
   `set_option` and `attribute`, and so does `open … in` in front of a declaration.

For example, the theorem

```lean
theorem foo (a b : ℕ) (h : a = b) (k : a = 3) : b = 3 ∧ a = 3 := by constructor <;> omega
```

counts 3 lines. The judge writes the tactic on a second line, and the `<;>` inside that line counts
one more.

**Tokens on Lines of code.** The same program also counts source tokens, which decide whether a
proof can become a record (section 7). A name is one token, whatever its length and however many
dots it has. A string or a numeral counts one token for every 4 characters or part of them.
Everything else that Lean reads as a token counts one. Comments do not count, and the header and the
commands of point 5 do. This is a count of its own. It differs from that of section 5.4, on the
proof with which the leaderboard starts by 0.06%, and it is not compared with scores on Source
tokens.

### 5.7 Reference implementations

The reference implementations are in [`judge/`](judge): `fltscore.py` for canonical bytes,
`flttokens.py` with the data files of `judge/tokens/` for source tokens and the further rules of
section 3 for `proof-tokens/`, the programs in `judge/cost/` for the checking cost, and those in
`judge/lines/` for the lines of code and the further rules of section 3 for `proof-lines/`. If this
description and a reference implementation disagree, the organizers decide which is in error and say
so publicly.

## 6. Limits on checking

A small proof term can ask the kernel for a large computation, so the work of checking is bounded.
All of the following run on a standard GitHub-hosted Linux runner (4 virtual CPUs, 16 GB of
memory), and each must finish within its limit:

| Step | Bytes above Mathlib, Bytes from the axioms | Source tokens | Checking cost | Lines of code |
|---|---:|---:|---:|---:|
| Count of the lines and of their tokens (section 5.6) | none | none | none | 20 minutes |
| Build from source and export, with no network access | 90 minutes | 30 minutes | 90 minutes | 30 minutes |
| Checks of sections 4.1 to 4.3 and scoring in canonical bytes | 20 minutes | 20 minutes | 20 minutes | 20 minutes |
| Count of the instructions (section 5.5) | none | none | 60 minutes | none |
| Lean kernel, statement and axiom check by `lake comparator` | 90 minutes | 90 minutes | 90 minutes | 30 minutes |
| con-ron | 90 minutes | 90 minutes | 90 minutes | 30 minutes |
| con-leche | none | none | none | 30 minutes |

The kernels are those that come with Lean `v4.36.0`, and on Lines of code those that come with Lean
`v4.38.0-rc2`.

The limits for the build and for the counts hold while your pull request is judged. After the merge
the proof is built and its instructions are counted once more, to publish the record. That build may
take 150 minutes, or 50 minutes on Source tokens, and that count 80 minutes, because hosted runners
differ in speed and an accepted proof should not fail on a slower one. For the same reason the build
and each kernel may take 50 minutes on Lines of code after the merge, and the count of the lines 30
minutes. A submission does not get more time from this.

On Checking cost the judge runs Lean's kernel twice, first under the counter, for the score, and
then without it, as on the other leaderboards. Under the counter the kernel needs 1.5 to 3 times as
long, depending on the machine. For record 13, the first record that others had to beat, the count
takes about 10 minutes on the judge's runner, so 60 minutes are usually enough for about five times
its cost. The count goes on to its end even when it has passed the current record, so the judge can
always report the number. A submission whose count reaches the limit of time or memory is not
accepted. If the counter itself fails, there is no verdict, and the judge has to run again.

On Lines of code the count of a single file may take at most 2 minutes, or 3 minutes after the
merge. If the counter fails or reaches a limit, there is no verdict, and the submission is not
accepted until a run of the judge gives a count. The proof may have at most 100,000,000 canonical
bytes above Mathlib (section 5.2, with the base of Lines of code); the first record has 50,219,517.
This and the shorter times bound the work that short lines can ask for.

On Source tokens the limits also take the place of a ban on strong tactics. Tactics that record
8 uses, such as `grind`, are not banned by name. Their effort is limited instead: the
build and export must finish within 30 minutes, and the options that bound the effort of a single
proof may not be raised above `maxHeartbeats` 1,600,000 and `maxRecDepth` 5,000 (section 3,
rule 6).

So the ways of asking an allowed tactic for more effort are permitted. These are the
combinators `<;>`, `first`, `try`, `repeat'`, `iterate`, `all_goals` and `focus`, terms
after `using`, a discharger `(disch := ...)` made of allowed tactics, `simp only`, the flags
`+arith`, `+contextual` and `+kernel`, configuration values that use only allowed words, such
as `(splitHypotheses := false)`, and the allowed automation itself, for example `simp`,
`simp_all`, `simp_rw`, `grind`, `omega`, `decide`, `norm_num`, `linarith`, `nlinarith`,
`positivity`, `gcongr`, `fun_prop`, `ring`, `ring_nf`, `field_simp` and `tauto`. A
restricted word such as `focus` counts against its limit (section 3, rule 3). Native evaluation
is not permitted. So `decide +native` is refused, and so is every use of the words `native` and
`config`, and of `oracle` and `preprocessors`, through which `linarith` would run code given as
a value (section 3, rule 4). All of this is bounded by the limit of 30 minutes on the build.

Further limits, the same on all five leaderboards:

- **Export.** The export may be at most 4 GiB (4,294,967,296 bytes) uncompressed. The
  [workflows](.github/scripts/fltci.py) also limit the artifact that carries it from the build to
  the judge, compressed, to 1 GiB.
- **Memory.** The build, the export, the count of the instructions and each kernel may use at most
  14,000 MiB, measured as the anonymous and shared memory resident in all their processes together.
  The same holds for the count of the lines.
  The scorer has an address-space limit of 12,000 MiB.
- **Structure of the export.** The limits listed under `limits.scorer` in
  [`judge/config.json`](judge/config.json) bound the lines, names, universe levels,
  expressions, declarations, numeric literals and universe parameters of an export. For example, a
  line may have at most 16 MiB and a declaration at most 64 universe parameters.

A step that exceeds a limit fails, and the submission is not accepted. con-ron also has a limit of
its own on long computations, and a proof that it refuses for that reason is not accepted either.
The judge's run is final: a submission that passes only some of the time is not accepted.

On the first four leaderboards other independent kernels (con-leche and nanoda, as bundled with Lean
`v4.36.0`) may be run as well and their results reported with a record. They do not decide there
whether a submission is valid: neither of them can check every seed record within these limits.

## 7. Records

- A submission becomes a record on a leaderboard if it is valid and its score on that leaderboard
  is **at least 0.5% smaller** than the current record there at the moment it is merged. In whole
  numbers: a score `new` is small enough to replace the record `old` if `1000 * new <= 995 * old`.
  This applies to every pull request opened at or after **2026-12-28 00:00 UTC**, by the time that
  GitHub gives for its creation, whoever holds the record. For a pull request opened before that
  time, however long it stays open, the score only has to be **strictly smaller** than the current
  record. Checking cost and Lines of code are the exceptions: there the minimum of 0.5% applies to
  every pull request, whenever it was opened. Both have had the minimum from their start, Checking
  cost because two counts of the same proof are not equal (section 5.5), so a very small difference
  would mean nothing.
  Records that were set before stay as they are. The reason for the minimum is that a tiny
  improvement on a record that somebody else has just set should not be enough to take the top
  spot. Small gains can be collected and submitted together.
- On Lines of code there is one more condition: a record may not have more source tokens than the
  current record, both counted as in section 5.6. The same number is allowed. Without this condition
  a proof could have fewer lines only because more is packed into each of them.
- Andrew Sutherland, who organizes the contest, also takes part. Submissions by the organizer that
  are opened from the same time on will improve the record by at least 5%. This is a commitment of
  the organizer; the judge applies the same 0.5% to everyone.
- Only records count on the leaderboards. A submission that has been merged and is still being
  verified is listed there too, and marked as such (see below). A record is also shown, for
  information, with the other measurements of the same proof that the judge has made, such as its
  scores on the other leaderboards.
  The checking cost of a record of another leaderboard is counted after the record is published,
  unless the same proof is a record of Checking cost too. It is not counted for records of Lines of
  code, whose proofs are checked with another version of Lean. The canonical bytes of these records
  are measured on their own base, so they are not compared with the scores of other leaderboards.
- If two pull requests would both become the record, the one merged first does, and the other is
  then compared with the new record.
- A pull request can be merged only while it is *current* for every leaderboard whose directory it
  changes: that directory on `main` must be as it was at the commit of `main` from which the pull
  request branched, or which it merged last. A record on another leaderboard, or a change to any
  other file, does not affect this. When a new record changes a directory that an open pull
  request also changes, the judge marks that pull request as not current. Its author then has to
  merge `main` into the branch and push, and the judge runs again, against the new record.
- When several submissions to one leaderboard can be merged at the same time, the one submitted
  first is merged first. A submission counts as submitted at the time its pull request received
  the commit that is judged, and the judge's comment gives that time. A submission that cannot be
  merged has no claim on the order: one that is not valid, is not a record, is not current or is
  in conflict with `main`, and one that is waiting for its author. If an earlier submission to the
  same leaderboard is waiting only for a verdict of the judge, because its judge is still running
  or because it was set aside while a record of that leaderboard was being published, a later one
  is not merged before that verdict. The later one waits at most one hour, counted from the time it
  could have been merged.
- The judge's report on a pull request describes the proof before the merge. After the merge the
  judge builds the merged commit again, and the score of that build is the one that is published,
  provided the proof passes every check and its score is still strictly smaller than the record, on
  Lines of code also with no more tokens.
  (The minimum improvement is checked before the merge only.) On Checking cost the instructions are
  counted again, so the published score differs a little from the one in the report on the pull
  request (section 5.5). Until the record is published the leaderboard page lists
  the merged submission as being verified, with the score that the judge reported before the merge.
  It becomes a record only when it is published. A merged submission that fails this verification
  does not become a record, is listed as not verified until the directory holds a record again, and
  its entry number is not used for another submission.
- A record builds on the proof that is in its directory at the time, or replaces it entirely.
  Either way the whole proof must be present in the pull request.
- A participant may have at most two pull requests open at a time. GitHub enforces this for
  accounts without write access to the repository.
- To enter the same proof on several leaderboards, put it in the directory of each of them. To
  enter only one, change only its directory and your metadata file. A proof from another directory
  usually has to be adapted before it can enter Lines of code, because of the newer base and the
  further rules of section 3.
- Every record has an entry number, shared by the records that one submission sets on different
  leaderboards, and the leaderboard page identifies records by it. Entry numbers follow the order in
  which submissions are merged. A record also has a number on its own leaderboard, counted from 0,
  which names its release tag, such as `main-0018` or `tokens-0008`.

**The first records of Source tokens.** Source tokens was added after the two leaderboards of
canonical bytes. Its records 0 to 8 are records 0 to 8 of Bytes above Mathlib, with the same entry
numbers 0 to 8: the same proofs, counted in the `proof/` directory of the tags `main-0000` to
`main-0008`. They were set before the leaderboard existed and are exempt as stated in section 3.
After record 8 the source of the proofs on Bytes above Mathlib grew: records 9 to 18 of that
leaderboard all have more tokens than record 8. Record 8 is the proof with which `proof-tokens/`
starts.

| Record | Tokens |
|---:|---:|
| 0 | 2,121,001 |
| 1 | 1,514,035 |
| 2 | 1,310,488 |
| 3 | 1,261,761 |
| 4 | 1,250,145 |
| 5 | 1,243,795 |
| 6 | 1,160,729 |
| 7 | 1,083,440 |
| 8 | 1,046,985 |

**The first records of Checking cost.** Checking cost was added after the other leaderboards. For
every record that they had published up to 26 December 2026 (entry 70), the instructions were
counted on a machine of the organizer, with the counter described in section 5.5. Then the proofs
were taken in the order of their entry numbers. A proof became a record of Checking cost if its
count was at least 0.5% smaller than the smallest count before it, which is the rule that holds for
every submission. This gave records 0 to 13. Their exports were judged afterwards, on the same
machine and with the same programs as every submission. The table gives the counts of that judgment,
and they follow the same rule.

All of these records are records of Bytes from the axioms as well. They keep the entry number, the
submitter, the models, the date and the summary of that record, and their releases point to its
export. Record 13 is the proof with which `proof-cost/` starts. The proofs of records 0 to 12 are in
the directory `proof-axioms/` of their commits.

| Record | Instructions | The same proof as | Entry | Submitter |
|---:|---:|---|---:|---|
| 0 | 4,530,685,414,044 | `axioms-0000` | 0 | OpenAI |
| 1 | 1,997,665,819,672 | `axioms-0001` | 1 | Andrew Sutherland |
| 2 | 1,971,484,082,267 | `axioms-0002` | 2 | Andrew Sutherland |
| 3 | 1,956,856,122,838 | `axioms-0003` | 3 | Andrew Sutherland |
| 4 | 1,924,718,842,518 | `axioms-0006` | 6 | Andrew Sutherland |
| 5 | 1,903,539,987,762 | `axioms-0007` | 7 | Andrew Sutherland |
| 6 | 1,882,810,248,548 | `axioms-0011` | 11 | Andrew Sutherland |
| 7 | 1,853,697,707,984 | `axioms-0013` | 13 | Andrew Sutherland |
| 8 | 1,812,925,063,243 | `axioms-0014` | 14 | Andrew Sutherland |
| 9 | 1,774,273,426,785 | `axioms-0016` | 16 | Andrew Sutherland |
| 10 | 1,749,005,330,768 | `axioms-0019` | 19 | weiwensangsang |
| 11 | 1,685,051,413,286 | `axioms-0020` | 21 | xuanji |
| 12 | 1,602,721,236,548 | `axioms-0022` | 25 | xuanji |
| 13 | 1,311,508,951,585 | `axioms-0023` | 26 | xuanji |

**The first record of Lines of code.** Lines of code was added after the other leaderboards. Its
record 0 is the proof of record 8 of Source tokens (entry 8), by Andrew Sutherland, carried over to
the base of Lines of code. For the newer Lean and Mathlib some steps of the proof were changed. The
rules of section 3 made it necessary to write out 67 local notations, and to replace the two tactics
of the original proof, `rates` and `diag_bound`, by theorems whose conditions Lean checks by a
calculation. Nothing was shortened. Record 0 has 81,800 lines and 1,048,631 tokens, both counted as
in section 5.6. Its files, as they are written, have 74,983 lines of code. It satisfies all rules of
section 3, and it is the proof with which `proof-lines/` starts.

Later proofs on the other leaderboards are not carried over. Anyone may adapt one of them and submit
the result, under the rules for all submissions.

## 8. Methods

Any method may be used to find and write a proof: by hand, with AI systems, or with programs of
any kind. On Bytes above Mathlib, Bytes from the axioms and Checking cost the proof itself may also
use any means, among them custom tactics, metaprograms that transform proof terms before the kernel
sees them, and proof by kernel computation or reflection. On Checking cost the instructions of such
a computation count. A proof on Source tokens may use only what section 3 permits: the tactics on
the allowed list, the frozen tactics of the original proof, and no new syntax, tactics or
metaprograms. A proof on Lines of code may use all commands, notations and tactics of Mathlib that
are on the lists of section 3, and no new syntax, notation, tactics or metaprograms. Proof by kernel
computation is permitted there too, with functions that are defined in the proof. On every
leaderboard only the limits of section 6 and the rest of these rules apply.

## 9. Integrity

A proof that relies on a defect in Lean, in one of the checkers, in the base or in the judge is not
valid, whatever the judge reports. The lexer of section 5.4 is part of the judge, so this includes
a proof whose text the lexer reads differently from Lean in a way that hides words from the rules
of section 3. The organizers may remove a record that turns out to rely on such a defect, and may
correct the judge or these rules when an error is found. Any such change is announced in this
repository. If a complete proof of the theorem is found to be already present in the base, the
season ends.

The rules of Source tokens in section 3 are enforced by a mechanical check, `judge/flttokens.py
check`. A submission that the check accepts although it contains what those rules forbid in
words is not a record. Examples are a tactic outside the vocabulary, code that runs while the
proof is built, and text that Lean and the lexer read differently. When such a case is found,
the check is corrected and the record is withdrawn. Whether a case is of that kind is decided by
running the corrected check on the submission.

The counter of section 5.5 is part of the judge too. A proof whose count is small because work is
hidden from the counter is not a record. Examples are work in a process or a thread that is not
counted, work that is moved into the operating system, and anything that changes the number itself.
To use Lean's kernel as it is meant to be used is not a defect, whatever that saves. For example,
the kernel calculates with large natural numbers by fast machine code, and a proof may rely on this.

The counter of section 5.6 and the checks of the further rules for `proof-lines/` are part of the
judge as well. A submission is not a record if the counter reads its text differently from Lean, if
it hides text from the count, or if it contains what those rules forbid although the checks accept
it. When such a case is found, the counter is corrected and the record is withdrawn. A dense style
is not such a case. Whoever finds shorter Lean for the same steps within the rules may use it.

## 10. Conduct

Submissions are public. Do not submit material you have no right to release under the license of
this repository. Submissions that attempt to attack the judge, its infrastructure or other
participants are rejected, and their authors may be excluded. If a submission builds on another
contestant's open pull request, please say so in its summary.
