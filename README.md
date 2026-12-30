# FLTspeedrun

**How short can a Lean proof of Fermat's Last Theorem be? Can it fit in the margin?**

The first complete Lean proof of Fermat's Last Theorem, published by Anthropic in September 2026,
has [13,499,329 lines](https://math.mit.edu/~drew/flt/). (Anthropic later
[reported](https://claude.dev/blog/safely-scaling-multi-agent-teams-with-fable-5-2/) a second
proof one-seventh that length, but has not released it.) The proof that OpenAI released in
December 2026 has [176,218 lines](https://math.mit.edu/~drew/beal/), about 1/77 as many. Those
are counts of source lines. This contest asks how much smaller a proof can be made, measured in
five ways, each with its own leaderboard: the proof terms that the Lean kernel checks, counted above
Mathlib or down to the axioms, the tokens of the Lean source, the work of checking the proof, and
the lines of code after automatic formatting.
This repository contains the current record proofs, the judge that checks and scores submissions,
and the data behind the [leaderboards](https://andrewvsutherland2.github.io/FLTspeedrun/).

- **The challenge.** Prove `theorem fermatLastTheorem : FermatLastTheorem` in Lean 4 on top of a
  frozen copy of Mathlib.
- **The leaderboards.** On each of them smaller is better. *Bytes above Mathlib* counts the
  canonical bytes that a proof adds to the frozen base. *Bytes from the axioms* counts the
  canonical bytes of the whole proof, following its dependencies through Mathlib and Lean's core
  library down to the axioms. *Source tokens* counts the tokens of the Lean source, with comments
  free and every name one token, and allows only the tactics of the original proof.
  *Checking cost* counts the instructions that a processor executes when Lean checks the whole
  proof. *Lines of code* counts the lines after the judge has laid out the files itself, and allows
  no metaprogramming.
- **The seed records.** Record 0, OpenAI's proof, scores 70,058,945 bytes above Mathlib,
  204,674,856 bytes from the axioms and 2,121,001 source tokens, and checking it takes 4,531 billion
  instructions. Record 17 of the two leaderboards of canonical bytes scores 33,920,067 and
  158,727,714 bytes. Record 8 of Source tokens has 1,046,985 tokens. Record 13 of Checking cost
  takes 1,312 billion instructions. Record 0 of Lines of code, which is record 8 of Source tokens
  carried over to a newer Lean, has 81,800 lines. OpenAI's proof is the baseline there too, but not
  a record ([see below](#lines-of-code)).
- **To enter.** Open a pull request that makes the proof in [`proof/`](proof),
  [`proof-axioms/`](proof-axioms), [`proof-tokens/`](proof-tokens), [`proof-cost/`](proof-cost) or
  [`proof-lines/`](proof-lines) at least 0.5% smaller on its leaderboard. See [How to
  submit](#how-to-submit). You can [reproduce the scores](judge/README.md#reproduce-the-seed-scores)
  on your own machine first.

People working by hand, with AI systems, or with both are welcome. Any method of finding a proof
is allowed, as long as the proof meets the rules of its leaderboard.

## The challenge

A submission must provide

```lean
theorem fermatLastTheorem : FermatLastTheorem
```

where `FermatLastTheorem` is
[Mathlib's statement](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FLT/Basic.lean#L51-L64):

```lean
def FermatLastTheoremWith (R : Type*) [Semiring R] (n : ℕ) : Prop :=
  ∀ a b c : R, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n

def FermatLastTheoremFor (n : ℕ) : Prop := FermatLastTheoremWith ℕ n

def FermatLastTheorem : Prop := ∀ n ≥ 3, FermatLastTheoremFor n
```

The base is frozen for the whole season: **Lean 4.34.1** and **Mathlib at commit
[`d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)**
(the tag `v4.34.1`), which are the versions OpenAI's proof was written for. Everything in the base
is free to use. At this commit Mathlib proves the theorem for exponents 3 and 4 and reduces it to
odd prime exponents and to coprime triples. It contains no proof of `FermatLastTheorem` itself.
The only axioms allowed are Lean's three standard ones: `propext`, `Classical.choice` and
`Quot.sound`.

Lines of code has a frozen base of its own: **Lean 4.38.0-rc2** and **Mathlib at the tag
[`v4.38.0-rc2`](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0)**.
Its rules need an option that older versions of Lean do not have (see below). The statement and the
axioms are the same, and this Mathlib contains no proof of `FermatLastTheorem` either.

## The leaderboards

There are five leaderboards. Each has its own directory, which holds its current record proof,
and a pull request may enter any of them. They are listed here in a fixed order, which does not
rank them.

**Bytes above Mathlib** ([`proof/`](proof)) counts, in canonical bytes, the declarations that a
proof adds on top of the frozen Lean and Mathlib. Mathlib is free here, in the way that the
published literature is free to cite in a paper, and the contest is about the argument that has to
be added to it.

**Bytes from the axioms** ([`proof-axioms/`](proof-axioms)) charges for everything. It applies
the same accounting to every declaration the theorem depends on, including those of Mathlib and of
Lean's core library. Only Lean's three axioms and its built-in quotient type are free. Here it pays
to depend on less of Mathlib, or to replace a proof in Mathlib by a smaller one of your own. At
launch the records of the two leaderboards of canonical bytes were the same proof: 33,920,067 bytes
above Mathlib and 158,727,714 bytes from the axioms, so about four fifths of the whole proof is
Mathlib and core.

**Source tokens** ([`proof-tokens/`](proof-tokens)) counts the tokens of the Lean source of a
proof. Comments are free, a name is one token however long it is, and a long numeral or string
costs one token for every four characters. The proof may use only the tactics that the original
proof uses, may not define new syntax, tactics or metaprograms, and must build within 30 minutes.
Whether it is a valid proof is checked exactly as on the other leaderboards.

**Checking cost** ([`proof-cost/`](proof-cost)) measures the work of checking a proof, not its size.
Lean reads the exported proof, together with everything that it uses from Mathlib and from Lean's
core library, and its kernel checks every declaration again. The score is the number of instructions
that a processor executes for this. Any tactics may be used, and the build does not count.

**Lines of code** ([`proof-lines/`](proof-lines)) counts the lines of the Lean source. The judge
lays out every file itself before it counts: comments are free, every name counts as 4 letters, each
tactic gets a line of its own, and Lean's formatter breaks the rest at 100 characters. So the line
breaks and the names in the submitted files do not matter. The proof may use the tactics and the
notation of Lean and Mathlib, but it may not define new ones, and none of its code runs while it is
built. It must build within 30 minutes, and a record may not have more source tokens than the one
before it.

**Why a third leaderboard.** Canonical bytes measure the proof that the kernel checks, so
automation that produces large proof terms costs bytes. The original proof calls `ring` 686 times,
`omega` 1,273 times and `linarith` 989 times. Record 18 of Bytes above Mathlib, set on 21 December
2026, calls them 8, 30 and 36 times. Since record 8 its source has grown by 4 percent, counted
in tokens, while its canonical bytes fell by 34 percent. Members of the Lean community pointed
out that this pushes proofs away from the tactics that make them readable.
Source tokens rewards the opposite: short arguments and standard tactics, with no penalty for
descriptive names.

**Why a fourth leaderboard.** A short proof term can make the kernel calculate for a long time, and
canonical bytes do not charge for that. The records show it: record 32 of Bytes from the axioms, set
on 25 December 2026, is 70% smaller than record 23, set three days before, but to check it Lean
executes 13,735 billion instructions instead of 1,312 billion. On Checking cost such a step is
expensive, and a longer proof that is easy to check can win.

**Why a fifth leaderboard.** Lines of code is the measure of length that most people know, and
members of the Lean community asked for it, counted after automatic formatting and without
metaprogramming. To count the submitted lines as they are would reward several tactics on a line and
names of one letter, which is why the judge uses its own layout. Lean 4.38 has a new option,
`meta.restrict`, that rules out metaprograms, and this leaderboard is built with it.

## Background

**Wiles.** Fermat's claim of about 1637 was proved by Andrew Wiles, who announced a proof in June
1993 and completed it, with Richard Taylor, in 1994. The two papers appeared in 1995
([Wiles](https://doi.org/10.2307/2118559), *Annals of Mathematics* 141, 443-551;
[Taylor and Wiles](https://doi.org/10.2307/2118560), 553-572). The proof shows that semistable
elliptic curves over the rationals are modular, which by earlier work of Frey, Serre and Ribet
implies the theorem.

**The Imperial College project.** In 2023 Kevin Buzzard was awarded a five-year EPSRC grant to
formalize a proof of Fermat's Last Theorem in Lean. The
[project](https://github.com/ImperialCollegeLondon/FLT) opened in
[April 2024](https://leanprover-community.github.io/blog/posts/FLT-announcement/). It follows a
modern variant of the Wiles and Taylor-Wiles argument planned with Richard Taylor, and its first
goal is to reduce the theorem to results known by the end of the 1980s. The project is ongoing; its
aims include contributions to Mathlib and a formal account of the modern proof that people can
read.

**Anthropic.** On 4 September 2026 Anthropic
[announced](https://www.anthropic.com/research/formalizing-fermats-last-theorem) "the first
complete computer-checked proof of Fermat's Last Theorem", written by Claude over 11 days and
following the exposition of Wiles's proof by Darmon, Diamond and Taylor. The
[repository](https://github.com/anthropics/fermats-last-theorem) has 60,475 modules and 13,499,329
lines of Lean. An independent verification is recorded at
<https://math.mit.edu/~drew/flt/>. (In November 2026 Anthropic
[reported](https://claude.dev/blog/safely-scaling-multi-agent-teams-with-fable-5-2/) that a second
run by a team of agents "wrote a proof one-seventh the length of the original"; that proof has not
been released.)

**OpenAI.** On 14 December 2026 OpenAI added to its
[`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676)
repository a
[Lean proof of Beal's conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md)
produced by "an unnamed internal OpenAI model", which
OpenAI describes as "giving a new proof of Fermat's Last Theorem". Fermat's Last Theorem is deduced
from Beal's conjecture in a 40-line module. The theorem and everything it depends on outside
Mathlib come to 925 modules and 176,218 lines. OpenAI's notes say that the proofs "use height
inequalities from arithmetic tensor geometry" and that "the Lean proof of Beal's conjecture differs
from the proof in the first paper"; for exponents 3 and 4 the Lean proof uses the proofs already in
Mathlib. An independent verification is recorded at <https://math.mit.edu/~drew/beal/>.

**This contest.** A proof that fits in 176,218 lines invites the question of how short a Lean proof
of Fermat's Last Theorem can be. The two leaderboards of canonical bytes begin with the same 18
seed records. Record 0 is OpenAI's proof: its 925 Lean files unchanged, plus a three-line
[entry file](https://github.com/AndrewVSutherland2/FLTspeedrun/blob/main-0000/proof/FLT.lean),
926 modules and 176,221 lines in all. Records 1 to 17 were produced between 17 and 20 December
2026 by GPT 6.3 Astra working with Andrew Sutherland: first by removing the parts of the argument
needed only for Beal's conjecture, then by simplifying individual arguments, and finally by
simplifying the proof terms themselves. Over those records the score above Mathlib fell by 51.58%
and the score from the axioms by 22.45%. Source tokens, added later, begins with the first nine of
these records, 0 to 8, over which the number of tokens fell by 50.64%.
Checking cost, added after them, begins with fourteen proofs that had been records of Bytes from
the axioms, chosen as if the leaderboard had existed from the first day. Lines of code, the last to
be added, begins with a single record, the proof of record 8 of Source tokens, carried over to a
newer version of Lean ([RULES.md, section 7](RULES.md#7-records)). OpenAI's proof is its baseline as
well, but it is not a record there ([see below](#lines-of-code)).

## How the scores work

### Canonical bytes

Lean source is turned by the elaborator into *declarations* (definitions and theorems), each of
which is a term of Lean's type theory. These terms are what the kernel checks, and they are what
canonical bytes measure. The source text is not measured in canonical bytes: comments, layout,
names and the division into files do not affect them. Tactics are not charged either, but two
tactics that prove the same goal can produce different terms, and so different scores.

Take the theorem `fermatLastTheorem` and every declaration it depends on, directly or indirectly,
that is not part of the frozen base. Write out the types and bodies of these declarations as one
directed acyclic graph in which each distinct subterm appears exactly once, however often it is
used. Before doing so, discard what the kernel does not look at (the names of bound variables,
binder annotations, metadata) and refer to bound variables by de Bruijn index, so that terms
differing only in such details become equal. The size of this graph in bytes, when every node is
stored in a fixed-width format with one byte for its tag and four bytes for each pointer, index or
count, is the score on Bytes above Mathlib:

| Node | Bytes |
|---|---:|
| Universe level: zero | 1 |
| Universe level: successor, or a level parameter | 5 |
| Universe level: `max` or `imax` | 9 |
| Bound variable, or sort | 5 |
| Constant with *k* universe arguments | 9 + 4*k* |
| Application, lambda, or dependent function type | 9 |
| `let`, or structure projection | 13 |
| Natural-number or string literal | 5 + length of the literal in bytes |
| Theorem or opaque declaration | 13 |
| Definition | 18 |
| Inductive block | 13 + 8 per inductive type + 4 per constructor |

Recursors are generated by the kernel from their inductive types and cost nothing beyond the
block. Record 17 of Bytes above Mathlib, the record at launch, consists of 8,933 declarations
whose types and bodies contain 3,741,541 distinct expression nodes and 57 distinct universe
levels, for a total of 33,920,067 bytes.

Bytes from the axioms builds the same graph from every declaration the theorem depends on,
including those of Mathlib and of Lean's core library, and only Lean's three axioms and its
built-in quotient type are left out.

### Canonical bytes in practice

- **The base is free on Bytes above Mathlib, and references to it are not.** A reference to a
  constant of the base costs 9 bytes, plus 4 for each universe argument, once for each distinct
  instantiation. Its type and its proof cost nothing. The applications and arguments around it
  have their own costs.
- **Everything you add is charged once.** Let `n` be a bound variable, and suppose nothing below
  has been counted yet. Then `Nat.succ n` costs 23 bytes: 9 for the constant, 5 for the variable
  and 9 for the application. A second identical occurrence adds nothing, and
  `Nat.succ (Nat.succ n)` adds only the 9 bytes of the outer application. Repetition that differs
  in any detail the kernel sees is charged again.
- **Data is charged by its length.** A numeral or string costs its length in bytes, so a large
  lookup table is not free.
- **Computation is free in bytes but limited in time.** The kernel may do a great deal of work
  checking a small term. The rules bound that work by a time limit on the reference machine.
  On [Checking cost](#checking-cost) this work is the score.
- **Only the final term counts.** A custom tactic, a metaprogram that rewrites proof terms before
  they reach the kernel, or a program that searches for shorter terms adds nothing to the score
  itself. On both leaderboards of canonical bytes all of these are allowed.

### Source tokens

Source tokens does not look at proof terms. It reads the Lean files in
[`proof-tokens/`](proof-tokens) with a fixed lexer, [`judge/flttokens.py`](judge/flttokens.py),
which does not use Lean's parser, so nothing that a submission declares can change how its text
is counted.

- Comments and doc comments are free, and so are spaces and line breaks.
- Every name is one token, whatever its length: `h`, `hab` and `Nat.succ_le_of_lt` cost the same.
  A name with a numeric projection, such as `h.1`, and a dot followed by a name, such as `.inl`,
  are also one token each.
- A numeral or a string literal costs one token for every four characters, delimiters included,
  rounded up: `1` and `1000` cost one token, `12345678` costs two.
- Every other token, such as a keyword, a tactic or a symbol, costs one. Symbols are read from a
  fixed table of the multi-character symbols of the frozen base, so `:=` and `<;>` are one token
  each.

For example, the line

```lean
theorem foo (h : a ≤ b) : a < b + 1 := by omega
```

has 18 tokens: the keywords `theorem` and `by`, the tactic `omega`, the six names `foo`, `h`,
`a`, `b`, `a` and `b`, the eight symbols `(`, `:`, `≤`, `)`, `:`, `<`, `+` and `:=`, and the
numeral `1`. Renaming `h` to `h_le` changes nothing, and neither does a comment. The command
`python3 judge/flttokens.py tokens FILE` prints this list for any file, with the cost of each
token.

The proof may use only the words of Lean's syntax that record 8 uses: the tactics, commands,
term keywords and attributes of the frozen base that occur in its files outside the frozen ones,
listed in [`judge/tokens/allowed_words.txt`](judge/tokens/allowed_words.txt). Every other word of
the base, such as `aesop`, `polyrith`, `exact?`, `eval%` or `#eval`, is refused wherever Lean
could read it as a token outside comments and strings, even as the name of a variable and after
a dot, so `.native_decide` is refused as well. Some allowed words occur in record 8 only as names,
never in their role, such as `hint`, `bound` and `trace`. The 40 of them listed in
[`judge/tokens/restricted_words.txt`](judge/tokens/restricted_words.txt) may occur at most as
often as in record 8. Commands that define syntax or run code while the proof is built, such as
`syntax`, `macro`, `elab` and `#eval`, are among the refused words, and names that reach the
metaprogramming interface, such as `Lean` and `Meta`, are refused too. Notation stays allowed with
`notation` and the atoms that record 8 declares, listed in
[`judge/tokens/allowed_atoms.txt`](judge/tokens/allowed_atoms.txt), but a notation may not contain
a tactic block (`by`). Options may be set only as `options.txt` permits, wherever `set_option`
stands. So that no code can hide from these rules, a comment or a string literal must begin at the
start of a line or after a space, character literals, raw strings and braces in strings are not
permitted, and a doc comment may not begin with another comment. The original proof's own tactics
`rates` and `diag_bound` may be used. The eight files that define them or whose definitions they
evaluate are frozen, byte for byte as in record 8, and their tokens count.

Strong tactics that record 8 uses, such as `grind`, are not banned by name. Their effort is
limited instead: the build and export must finish within 30 minutes, where the leaderboards of
canonical bytes allow 90, and `maxHeartbeats` and `maxRecDepth` may not be set above 1,600,000 and
5,000. Within these limits the combinators such as `first` and `<;>`, `using`, a discharger made of
allowed tactics, the flags `+arith`, `+contextual` and `+kernel` and configuration values made
of allowed words may be used freely. Native evaluation may not: `decide +native` is refused, and
so is every use of the words `native` and `config`. The exact rules are in [RULES.md](RULES.md),
sections 3, 5.4 and 6.

### Checking cost

Checking cost counts the instructions that are executed when Lean checks the export of a proof. The
command is `lake comparator` of Lean 4.36.0. It reads the export, compares the statement of the
theorem, lists the axioms and has Lean's kernel check every declaration, and all of its instructions
count, those of the programs that it starts included. The work of the operating system does not
count, and neither do the build and the second kernel, con-ron.

- **Everything that the proof uses is checked.** The export holds the parts of Mathlib and of Lean's
  core library that the proof depends on, so to depend on less of them saves work, as on Bytes from
  the axioms.
- **Reading counts too.** The export is a text file, of 200 MB to 1.3 GB for the records so far, and
  Lean has to read all of it before it can check anything.
- **Calculation in the kernel is not free.** A proof by reflection, or a step that Lean checks by
  unfolding many definitions, can have a short term and a high cost.
- **The number does not depend on the machine.** It is counted by a program and not by the
  processor, and Lean always sees the same type of processor. Two counts of the same proof are still
  not equal, because Lean itself does not do exactly the same in every run. For the proofs published
  so far they differ by at most about 0.1%, and usually by much less. For a proof that makes the
  kernel calculate a lot they can differ by more.

The programs that count are in [`judge/cost/`](judge/cost). You can
[run them yourself](#checking-a-proof-for-checking-cost). The exact definition is in
[RULES.md, section 5.5](RULES.md#55-checking-cost).

### Lines of code

The judge reads every file with Lean's parser and writes it out again in a layout of its own, only
for the count. The lines are broken by Lean's formatter `Lean.Fmt`
([leanprover/lean4#15218](https://github.com/leanprover/lean4/pull/15218)), in the version of Lean
v4.38.0-rc2. The judge goes beyond it mainly in three points: it replaces every name by one of 4
letters, it gives each tactic a line of its own, and it fills lines of 100 characters where the
formatter has no rule for a piece of syntax. [RULES.md, section 5.6](RULES.md#56-lines-of-code) has
the exact rules. For example, this theorem counts 3 lines:

```lean
theorem foo (a b : ℕ) (h : a = b) (k : a = 3) : b = 3 ∧ a = 3 := by constructor <;> omega
```

- **One tactic per line.** The judge puts `constructor <;> omega` on a second line. The `<;>` inside
  that line counts one more, and so would a `;`, or a second `by` in the same line.
- **Comments and names are free.** Comments and doc comments are dropped. Every name counts as 4
  letters, so descriptive names cost nothing. Imports, `namespace`, `section`, `end` and `open` are
  not counted either.
- **Long lines count more than once.** A line that stays longer than 100 characters, such as a long
  string, counts one for every 100 characters.
- **No metaprograms and no new notation.** Lean's option `meta.restrict` refuses them, and the judge
  also has lists of the commands, attributes and kinds of syntax that may be used. They contain what
  ordinary files of Mathlib use. If something is missing, ask for it.
- **Tokens may not grow.** A record needs at least 0.5% fewer lines than the current one, and not
  more source tokens.

The count cannot tell a clear style from a dense one. Several steps packed into one term take fewer
lines than the same steps as tactics, and one call of a strong tactic takes fewer lines than an
argument that explains itself. The condition on tokens and the minimum of 0.5% limit what packing
alone can gain, but they do not exclude it.

The leaderboard page measures the progress from OpenAI's original proof, as on the other
leaderboards. This proof defines tactics and notation of its own, so it could not enter Lines of
code and is not a record there. It was counted for comparison, in the same layout and by the same
counting rules, and has 156,149 lines and 2,120,182 tokens. The judge's counter refuses a file that
defines syntax, so this count was made with a version of the counter that also reads the syntax
which a file defines. One import was added to one file,
`OAI/NumberTheory/Beal/Klein/Definitions.lean`, so that Lean 4.38 can read it. A string with line
breaks in it counts one line for every started 100 bytes, and not the lines into which the formatter
would split it. For record 0 this version gives 81,800 lines, as the judge's counter does. One
generated file of OpenAI's proof, `Mordell/Certificate.lean`, with 936 very long numbers, makes up
20,262 of its lines (13%). Record 0 does not have this file.

The records of the other leaderboards are counted in the same way after they are published, and
their tables show the result as *formatted lines*. An asterisk there means that the proof defines
notation, tactics or other metaprograms of its own. Lines of code does not allow them, so the number
cannot be compared exactly with a score there. For the latest records of Source tokens, their own
notation accounts for about 1 to 3% of the lines. On Lines of code the page shows entries 1 to 7 as
well, for comparison and without a rank. Entry 8 is not among them, because record 0 is the same
proof, carried over to the newer versions of Lean and Mathlib.

The programs that count are in [`judge/lines/`](judge/lines). You can
[run them yourself](#checking-a-proof-for-lines-of-code). The exact definition is in
[RULES.md, section 5.6](RULES.md#56-lines-of-code), and the exact rules are in
[section 3](RULES.md#3-what-a-submission-may-contain).

### Why the submitted lines are not a score

The number of lines in the submitted files rewards layout. Before this contest settled on canonical
bytes, one sequence of edits reduced the proof from 89,227 lines to 79,430 while the proof the
kernel checks grew by 1.2 million bytes. The leaderboards therefore rank by canonical bytes, by
tokens, by instructions or by lines in the judge's own layout, which the layout of the files does
not change. The tables of the other leaderboards show the lines in that layout too, for information.
The number of lines as submitted, with and without blank lines and comments, is not on the page, but
it is in [`records.json`](https://andrewvsutherland2.github.io/FLTspeedrun/records.json). To keep
it meaningful, no line of a submission may exceed 100 characters.

None of the scores measures mathematical insight, and a shorter proof is not necessarily a better
one. Each leaderboard measures one precise thing. Bytes above Mathlib measures how much must be
added to Mathlib for the Lean kernel to accept Fermat's Last Theorem. Bytes from the axioms
measures the whole proof, starting from the axioms. Source tokens measures how much Lean source a
proof needs when it uses only the tactics of the original proof.
Checking cost measures how much work it takes to check the whole proof. Lines of code measures how
much Lean a person would see on the page, in one fixed layout.

## How to submit

1. Fork this repository. Change the directory of each leaderboard you enter: [`proof/`](proof)
   for Bytes above Mathlib, [`proof-axioms/`](proof-axioms) for Bytes from the axioms,
   [`proof-tokens/`](proof-tokens) for Source tokens, [`proof-cost/`](proof-cost) for Checking
   cost and [`proof-lines/`](proof-lines) for Lines of code. Each of them is a complete proof whose
   entry point `FLT.lean` must make `fermatLastTheorem` available.
2. Add a file `submissions/YOUR-GITHUB-LOGIN.json`, named after your GitHub user name, with your
   name as you want it shown, the AI models you used (`[]` if none) and one sentence saying what
   you changed. If you have submitted before, change your own file, or add one named
   `submissions/YOUR-GITHUB-LOGIN.TAG.json` with a tag of your choice: two pull requests open at
   the same time should each have their own file.
   [RULES.md, section 3](RULES.md#3-what-a-submission-may-contain) shows the format.
3. Check and score your proof locally, and compare the score with the current record of each
   leaderboard you are entering. For the two leaderboards of canonical bytes, follow
   [Scoring a proof on your own machine](judge/README.md#scoring-a-proof-on-your-own-machine).
   For Source tokens, run the two commands of
   [Checking a proof for Source tokens](#checking-a-proof-for-source-tokens).
   For Checking cost, follow
   [Checking a proof for Checking cost](#checking-a-proof-for-checking-cost).
   For Lines of code, follow
   [Checking a proof for Lines of code](#checking-a-proof-for-lines-of-code).
4. Open a pull request against `main`. It may change only Lean files under `proof/`,
   `proof-axioms/`, `proof-tokens/`, `proof-cost/` and `proof-lines/`, and your own file under
   `submissions/`.

**Every directory you change must beat the record of its own leaderboard by at least 0.5%.** For
example, if your proof is 1% smaller above Mathlib but only 0.1% smaller from the axioms, change
only `proof/`: too small an improvement on any leaderboard you enter stops the whole pull request.
The [leaderboard page](https://andrewvsutherland2.github.io/FLTspeedrun/) gives the largest score
that would be the next record. Small gains can be collected and submitted together.
[RULES.md, section 7](RULES.md#7-records) has the exact rule, the time from which on it applies, and
what holds for pull requests opened before that.

Every contestant has their own file under `submissions/`, so pull requests by different
contestants conflict only if they change the same lines of Lean. When another submission is
merged before yours, it matters only if it changed a directory that your pull request changes
too. A record on another leaderboard, or a change to the judge or the page, leaves your submission
as it was judged, and it can still be merged. If a new record changed one of your directories, the
judge marks your pull request as not current and says so in its comment. Merge `main` into your
branch, resolve the conflicts if GitHub reports any, and push. The judge then runs again, against
the new record. When several submissions to one leaderboard are ready to be merged, the one
submitted first is merged first ([RULES.md, section 7](RULES.md#7-records)).

An account without write access to this repository can have at most two pull requests open here at
a time. GitHub refuses a third with a message about permissions that does not mention the limit.

The judge builds your proof, scores it and checks it, and reports the result on the pull request.
A submission to Source tokens that breaks one of the rules of that leaderboard, or does not have
fewer tokens than its record, is refused within a minute of the start of the judge's run, before
anything is built. One that has fewer tokens, but not 0.5% fewer, is built first and then refused.
A submission to Lines of code that breaks one of its rules, does not have fewer lines than the
record, or has more tokens, is refused after the count, which also comes before the build.
A maintainer reviews the judge's report before merging. The record to beat is the one in force when
the pull request is merged. Only records are listed, and for the time after its merge a submission
that is still being verified. The full rules are in [RULES.md](RULES.md).

Questions and feedback are welcome in
[Discussions](https://github.com/AndrewVSutherland2/FLTspeedrun/discussions).

## How submissions are checked

Building a Lean project runs arbitrary code, so the judge does not trust the build. It trusts only
a *proof export*: a file listing every declaration the theorem depends on, in the format read by
independent implementations of the Lean kernel. For Source tokens and Lines of code it also reads
the Lean source, as text that is never run.

1. **Intake.** The pull request may touch only the permitted files, which must meet the size and
   format limits in the rules.
2. **Tokens and lines.** For `proof-tokens/` the judge checks the further rules of Source tokens and
   counts the tokens, with `judge/flttokens.py`. A directory that breaks a rule, or does not have
   fewer tokens than the record, is refused in the first minute of the build, before anything is
   built, and the judge reports its count and the record. For `proof-lines/` it checks the further
   rules of Lines of code and counts the lines and their tokens, with the programs in
   `judge/lines/`, and refuses in the same way.
3. **Build and export.** The proof is built from source in a sandbox with no network access, and
   `fermatLastTheorem` is exported with
   [lean4export](https://github.com/leanprover/lean4export), for Lines of code with the version of
   it that comes with Lean 4.38. This must finish within 90 minutes, or 30 minutes for Source tokens
   and Lines of code.
4. **Statement, base and axioms.** From the export alone the judge checks that the theorem has
   exactly the type `FermatLastTheorem`, that every declaration with the name of a base
   declaration is identical to it, and that no axioms other than the three standard ones occur.
5. **Score.** The canonical bytes are computed from the same export. For Checking cost the judge
   then counts the instructions of the check by the Lean kernel, which takes about half a second for
   every billion. On every leaderboard but Source tokens a submission that does not beat the
   current record by enough stops here. For Source tokens and Lines of code the canonical bytes are
   reported for information.
6. **Kernels.** The export is checked by the Lean kernel, through
   [`lake comparator`](https://github.com/leanprover/comparator), and by the independent kernel
   con-ron. On Lines of code a third kernel, con-leche, must accept it as well. On the other
   leaderboards results of further kernels are reported where they could be run.
7. **Record.** After the merge the judge builds and checks the proof once more. Until that is done
   the leaderboard page lists the submission as being verified. The record's
   [release](https://github.com/AndrewVSutherland2/FLTspeedrun/releases) then carries its
   leaderboard entry (`record.json`), the judge's verdict (`verdict.json`) and the proof export
   (`export.ndjson.zst`), so that anyone can check it again. (Records 0 to 8 of Source tokens
   carry no export of their own: they point to the export of the record of Bytes above Mathlib
   with the same number.) Every record has an entry number, shared by the records that one
   submission sets on different leaderboards, and the leaderboard page identifies records by it.
   For information, the page also shows the checking cost of the records of the other leaderboards,
   except Lines of code, and their [formatted lines](#lines-of-code). Both are counted after the
   records are published. The logs of the workflow runs are kept for a limited time: 14 days for
   builds and 90 days for verdicts.

## Working on the proof

Building a Lean project runs its code. Use the commands below only on sources you trust. To look
at someone else's submission, use the
[sandboxed build](judge/README.md#scoring-a-proof-on-your-own-machine) from a checkout of the
judge that you trust.

```bash
cd proof               # or proof-axioms, proof-tokens, proof-cost or proof-lines
lake exe cache get     # download the Mathlib build for the pinned commit
lake build             # build the proof
```

The commands are the same in `proof-lines/`, but that directory has its own versions of Lean and
Mathlib. The first time, `lake` downloads both. They take about 12 GB of disk space in addition
to what the other directories use.

Instructions for scoring a proof in canonical bytes locally are in
[`judge/README.md`](judge/README.md).

### Checking a proof for Source tokens

The rules of Source tokens and its score need only Python 3 and the files of `judge/`. The tool
reads the Lean files as text and runs nothing from them, so it is safe to use on sources you do
not trust. From the top of your clone of the repository:

```bash
python3 judge/flttokens.py check --dir proof-tokens   # the rules of RULES.md, section 3
python3 judge/flttokens.py count --dir proof-tokens   # the score
```

`check` prints `flttokens check: ok` if there is no violation. Otherwise it prints one line for
each violation, with the rule, the file, the line, the word and the reason, and exits with
status 1. `count` prints the score. For record 8 it prints

```
tokens: 1046985 in 399 files (keyword 156641, name 421118, symbol 452490, string 293, number 16443, char 0)
```

The first number must be at least 0.5% smaller than the current record of Source tokens
([RULES.md, section 7](RULES.md#7-records)). To check exactly what you have committed, rather than
the files on disk, replace `--dir proof-tokens` by `--repo . --rev HEAD`. To see where the tokens of
a file go, `python3 judge/flttokens.py tokens FILE` lists them one per line with their cost.

The proof must also build in `proof-tokens/` with the commands above, and the judge's build and
export must finish within 30 minutes on its runner. On four processor cores, record 8 builds and
exports in about 7 minutes.

### Checking a proof for Checking cost

You can count the instructions with the programs that the judge uses. You need Linux on an x86-64
processor, [elan](https://github.com/leanprover/elan), git, Python 3.11 or later, 16 GB of memory
and a few more packages. On Ubuntu:

```bash
sudo apt-get install bubblewrap curl gcc libc6-dev
```

Lean checks an export inside a sandbox made by bubblewrap. Some systems, Ubuntu 24.04 among them, do
not let bubblewrap do that at first.
[judge/README.md](judge/README.md#scoring-a-proof-on-your-own-machine) says how to test it and what
to do. Then, from the top of your clone of the repository:

```bash
# once: the version of Lean that the judge uses, the counter and the exporter
lean=$(elan run --install leanprover/lean4:v4.36.0 lean --print-prefix)
judge/cost/setup.sh "$lean/counter"
judge/build_lean4export.sh

# for each version of your proof: build it, export it and count
(cd proof-cost && lake exe cache get && lake build)
judge/export_local.sh proof-cost ../cost.ndjson
python3 -I judge/cost/count.py --tools "$lean/counter" --lean "$lean" \
  --challenge judge/challenge --export ../cost.ndjson --out ../cost.json
```

The last command prints the number of instructions and writes it to `../cost.json`, next to your
clone, where a large file cannot get into a commit by mistake. If Lean does not accept the proof, it
prints the reason and there is no number. In a new terminal, set `lean` again with the first of
these commands. The counter is put into the directory of that version of Lean because the sandbox
hides most other places. `rm -r "$lean/counter"` removes it.

For record 13 the number is about 1,312 billion. On a desktop computer with 16 cores the build took
10 minutes, the export half a minute and the count 6 minutes. The number must be at least 0.5%
smaller than the current record of Checking cost ([RULES.md, section 7](RULES.md#7-records)). The
judge's count decides, and it will differ a little from yours
([RULES.md, section 5.5](RULES.md#55-checking-cost)), so aim at more than exactly 0.5%.

This checks the proof with one of the two kernels of the judge. To run all the checks, follow
[Scoring a proof on your own machine](judge/README.md#scoring-a-proof-on-your-own-machine) with
`board=cost`.

### Checking a proof for Lines of code

You need [elan](https://github.com/leanprover/elan), git and Python 3.11 or later. From the top of
your clone of the repository:

```bash
# once: Mathlib for this leaderboard
(cd proof-lines && lake exe cache get)

# for each version of your proof: check the rules and count, then build it
python3 judge/lines/local.py proof-lines
(cd proof-lines && lake build)
```

The counter is the one that the judge uses. The first time, `local.py` builds it, which takes a few
seconds. The count does not need a build of your proof. For record 0 it prints the following, where
`N` is the time of the count in seconds:

```
81800 lines, 1048631 tokens (74983 lines of code as they are written; N s)
```

The first number is the score. It must be at least 0.5% smaller than the current record of Lines of
code, and the second number may not be larger than the tokens of that record
([RULES.md, section 7](RULES.md#7-records)). If the proof breaks a rule, the program prints the
file, the line and the reason instead. It stops in each file at the first command that breaks one,
so there may be more after you have changed that. With `--text DIR` it writes every file to `DIR` as
the judge lays it out, which shows the lines that count.

The judge also refuses a proof whose build prints the warning `linter.ambiguousOpen`. To look for
it, keep the output of the build and give it to the program:

```bash
(cd proof-lines && lake build) > ../build.log
python3 judge/lines/local.py proof-lines --build-log ../build.log
```

The count uses four processor cores and takes about two minutes on them if nothing else runs. The
judge does it in a sandbox, and this program does not. The counter does not run what it reads, but
use it only on proofs that you trust.

## Credits

The contest is run by [Andrew Sutherland](https://math.mit.edu/~drew) (MIT). The judge and the website were built with Claude
Code. The proofs in `proof/`, `proof-axioms/`, `proof-tokens/`, `proof-cost/` and `proof-lines/`
derive from OpenAI's [`openai/math`](https://github.com/openai/math) repository; the leaderboard
names the submitter and the models behind each record. Thanks to Felix Pernegger, who suggested
counting lines after automatic formatting, and to Adam Topaz, who suggested `meta.restrict`.

## License

Everything in this repository is released under the [Apache License 2.0](LICENSE), the license of
the OpenAI proof from which the current records derive. By opening a pull request you agree to
release your submission under the same license.
