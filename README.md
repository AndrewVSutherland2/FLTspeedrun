# FLTspeedrun

**How short can a Lean proof of Fermat's Last Theorem be?**

The first complete Lean proof of Fermat's Last Theorem, published by Anthropic in September 2026,
has [13,499,329 lines](https://math.mit.edu/~drew/flt/). (Anthropic later
[reported](https://claude.dev/blog/safely-scaling-multi-agent-teams-with-fable-5-2/) a second
proof one-seventh that length, but has not released it.) The proof that OpenAI released in
December 2026 has [176,218 lines](https://math.mit.edu/~drew/beal/), about 1/77 as many. Those
are counts of source lines. This contest measures the proof terms that the Lean kernel checks,
and asks how much smaller they can be made. This repository contains the current record proofs,
the judge that checks and scores submissions, and the data behind the
[leaderboards](https://andrewvsutherland2.github.io/FLTspeedrun/).

- **The challenge.** Prove `theorem fermatLastTheorem : FermatLastTheorem` in Lean 4 on top of a
  frozen copy of Mathlib.
- **The score.** *Canonical bytes*; smaller is better. The main leaderboard counts what a proof
  adds to the frozen base. A second leaderboard counts the whole proof, following its
  dependencies through Mathlib and Lean's core library down to the axioms.
- **The seed records.** Record 0, OpenAI's proof, scores 70,058,945 bytes above the base and
  204,674,856 from the axioms. Record 17 scores 33,920,067 and 158,727,714.
- **To enter.** Open a pull request that makes the proof in [`proof/`](proof) or
  [`proof-axioms/`](proof-axioms) smaller; see [How to submit](#how-to-submit). You can
  [reproduce the scores](judge/README.md#reproduce-the-seed-scores) on your own machine first.

People working by hand, with AI systems, or with both are welcome. Any method that yields a proof
the judge accepts is allowed.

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
odd prime exponents and to coprime triples; it contains no proof of `FermatLastTheorem` itself.
The only axioms allowed are Lean's three standard ones: `propext`, `Classical.choice` and
`Quot.sound`.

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
of Fermat's Last Theorem can be. Both leaderboards begin with the same 18 seed records. Record 0 is
OpenAI's proof: its 925 Lean files unchanged, plus a three-line
[entry file](https://github.com/AndrewVSutherland2/FLTspeedrun/blob/main-0000/proof/FLT.lean),
926 modules and 176,221 lines in all. Records 1 to 17 were produced between 17 and 20 December
2026 by GPT 6.3 Astra working with Andrew Sutherland: first by removing the parts of the argument
needed only for Beal's conjecture, then by simplifying individual arguments, and finally by
simplifying the proof terms themselves. Over those records the main score fell by 51.58% and the
score from the axioms by 22.45%.

## The score

### What is measured

Lean source is turned by the elaborator into *declarations* (definitions and theorems), each of
which is a term of Lean's type theory. These terms are what the kernel checks, and they are what
the score measures. The source text is never measured: comments, layout, names and the division
into files do not affect the score. Tactics are not charged either, but two tactics that prove the
same goal can produce different terms, and so different scores.

Take the theorem `fermatLastTheorem` and every declaration it depends on, directly or indirectly,
that is not part of the frozen base. Write out the types and bodies of these declarations as one
directed acyclic graph in which each distinct subterm appears exactly once, however often it is
used. Before doing so, discard what the kernel does not look at (the names of bound variables,
binder annotations, metadata) and refer to bound variables by de Bruijn index, so that terms
differing only in such details become equal. The score is the size of this graph in bytes when
every node is stored in a fixed-width format with one byte for its tag and four bytes for each
pointer, index or count:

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
block. The record at launch consists of 8,933 declarations whose types and bodies contain
3,741,541 distinct expression nodes and 57 distinct universe levels, for a total of 33,920,067
bytes.

### Two leaderboards

The **main leaderboard** uses the score exactly as described above. Mathlib is free there, in the
way that the published literature is free to cite in a paper, and the contest is about the argument
that has to be added to it. The record proof for this leaderboard is in [`proof/`](proof).

The second leaderboard, **from the axioms**, charges for everything. It applies the same accounting
to every declaration the theorem depends on, including those of Mathlib and of Lean's core library;
only Lean's three axioms and its built-in quotient type are free. Here it pays to depend on less of
Mathlib, or to replace a proof in Mathlib by a smaller one of your own. The record proof for this
leaderboard is in [`proof-axioms/`](proof-axioms). At launch the two records are the same proof:
33,920,067 bytes above Mathlib and 158,727,714 bytes from the axioms, so about four fifths of the
whole proof is Mathlib and core.

A pull request may change either directory, or both. Each directory is judged against the record of
its own leaderboard.

### What this means in practice

- **The base is free; references to it are not.** On the main leaderboard a reference to a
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
- **Only the final term counts.** A custom tactic, a metaprogram that rewrites proof terms before
  they reach the kernel, or a program that searches for shorter terms adds nothing to the score
  itself. All of these are allowed.

### Why not count lines?

Line counts reward layout. Before this contest settled on canonical bytes, one sequence of edits
reduced the proof from 89,227 lines to 79,430 while the proof the kernel checks grew by 1.2
million bytes. The leaderboards therefore rank by canonical bytes alone. They also report the number
of lines, and the number of lines that are neither blank nor comments, because they say something
about how readable a proof is. To keep those counts meaningful, no line of a submission may exceed
100 characters.

The score is not a measure of mathematical insight, and a shorter proof is not necessarily a
better one. Each leaderboard gives a precise answer to one question. The main one: how much must
be added to Mathlib for the Lean kernel to accept Fermat's Last Theorem? The second: how large is
the whole proof, starting from the axioms?

## How to submit

1. Fork this repository. Change [`proof/`](proof) for the main leaderboard or
   [`proof-axioms/`](proof-axioms) for the leaderboard from the axioms. Each of them is a
   complete proof whose entry point `FLT.lean` must make `fermatLastTheorem` available.
2. Add a file `submissions/YOUR-GITHUB-LOGIN.json`, named after your GitHub user name, with your
   name as you want it shown, the AI models you used (`[]` if none) and one sentence saying what
   you changed. If you have submitted before, change your own file instead of adding another.
   [RULES.md, section 3](RULES.md#3-what-a-submission-may-contain) shows the format.
3. [Check and score your proof locally](judge/README.md#scoring-a-proof-on-your-own-machine), and
   compare the score with the current record of the leaderboard you are entering.
4. Open a pull request against `main`. It may change only Lean files under `proof/` and
   `proof-axioms/`, and your own file under `submissions/`.

**Every directory you change must beat the record of its own leaderboard.** For example, if your
proof saves 500 bytes above Mathlib but is 200 bytes larger from the axioms, change only `proof/`.
A tie on either changed leaderboard also stops a pull request that changes both.

Every contestant has their own file under `submissions/`, so pull requests by different
contestants conflict only if they change the same lines of Lean. When another submission is
merged before yours, your branch is behind `main`: merge `main` into it and push, or use
GitHub's "Update branch" button. The judge then runs again, against the new record.

An account without write access to this repository can have at most two pull requests open here at
a time. GitHub refuses a third with a message about permissions that does not mention the limit.

The judge builds your proof, scores it and checks it, and reports the result on the pull request.
A maintainer reviews that report before merging. The record to beat is the one in force when the
pull request is merged. Only records are listed. The full rules are in [RULES.md](RULES.md).

Questions and feedback are welcome in
[Discussions](https://github.com/AndrewVSutherland2/FLTspeedrun/discussions).

## How submissions are checked

Building a Lean project runs arbitrary code, so the judge does not trust the build. It trusts only
a *proof export*: a file listing every declaration the theorem depends on, in the format read by
independent implementations of the Lean kernel.

1. **Intake.** The pull request may touch only the permitted files, which must meet the size and
   format limits in the rules.
2. **Build and export.** The proof is built from source in a sandbox with no network access, and
   `fermatLastTheorem` is exported with
   [lean4export](https://github.com/leanprover/lean4export).
3. **Statement, base and axioms.** From the export alone the judge checks that the theorem has
   exactly the type `FermatLastTheorem`, that every declaration with the name of a base
   declaration is identical to it, and that no axioms other than the three standard ones occur.
4. **Score.** The canonical bytes are computed from the same export. A submission that does not
   beat the current record stops here.
5. **Kernels.** The export is checked by the Lean kernel, through
   [`lake comparator`](https://github.com/leanprover/comparator), and by the independent kernel
   con-ron. Results of further kernels are reported where they could be run.
6. **Record.** After the merge the judge builds and checks the proof once more. The record's
   [release](https://github.com/AndrewVSutherland2/FLTspeedrun/releases) then carries its
   leaderboard entry (`record.json`), the judge's verdict (`verdict.json`) and the proof export
   (`export.ndjson.zst`), so that anyone can check it again. The logs of the workflow runs are
   kept for a limited time: 14 days for builds and 90 days for verdicts.

## Working on the proof

Building a Lean project runs its code. Use the commands below only on sources you trust. To look
at someone else's submission, use the
[sandboxed build](judge/README.md#scoring-a-proof-on-your-own-machine) from a checkout of the
judge that you trust.

```bash
cd proof
lake exe cache get     # download the Mathlib build for the pinned commit
lake build             # build the proof
```

Instructions for scoring a proof locally are in [`judge/README.md`](judge/README.md).

## Credits

The contest is run by [Andrew Sutherland](https://math.mit.edu/~drew) (MIT). The judge and the website were built with Claude
Code. The proof in `proof/` derives from OpenAI's
[`openai/math`](https://github.com/openai/math) repository; the leaderboard names the submitter
and the models behind each record.

## License

Everything in this repository is released under the [Apache License 2.0](LICENSE), the license of
the OpenAI proof from which the current record derives. By opening a pull request you agree to
release your submission under the same license.
