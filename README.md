# FLTspeedrun

**Find the shortest Lean proof of Fermat's Last Theorem.**

> **Status (20 December 2026).** The leaderboards and the seed records are public. Submissions are
> **not yet open**: the automated judge is still being tested on GitHub and will be switched on
> shortly. Until then the rules below may still change in detail.

In December 2026 OpenAI released a Lean proof of Fermat's Last Theorem that is about 77 times
shorter than the first complete Lean proof, published by Anthropic three months earlier. This
repository hosts a public contest to find out how much shorter it can get. It contains the current
record proof, the judge that checks and scores submissions, and the data behind the
[leaderboard](https://andrewvsutherland2.github.io/FLTspeedrun/).

- **The challenge.** Prove `theorem fermatLastTheorem : FermatLastTheorem` in Lean 4 on top of a
  frozen copy of Mathlib.
- **The score.** *Canonical bytes*: the size of the proof the Lean kernel checks, not of the source
  text. Smaller is better. The main leaderboard counts everything your proof adds to Mathlib; a
  second leaderboard counts the whole proof, Mathlib included, down to the axioms.
- **Where things stand.** On the main leaderboard OpenAI's proof scores 70,058,945 bytes and the
  record at launch is 33,920,067. From the axioms the same two proofs measure 204,674,856 and
  158,727,714.
- **To enter.** Open a pull request that makes the proof in [`proof/`](proof) smaller. A new
  record needs a strictly smaller score than the current one.

People, AI systems and any combination of the two are welcome. Any method that yields a proof the
judge accepts is allowed.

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
repository a Lean proof of Beal's conjecture produced by "an unnamed internal OpenAI model", which
OpenAI describes as "giving a new proof of Fermat's Last Theorem". Fermat's Last Theorem is deduced
from Beal's conjecture in a 40-line module. The theorem and everything it depends on outside
Mathlib come to 925 modules and 176,218 lines. OpenAI's notes say that the proofs "use height
inequalities from arithmetic tensor geometry" and that "the Lean proof of Beal's conjecture differs
from the proof in the first paper"; for exponents 3 and 4 the Lean proof uses the proofs already in
Mathlib. An independent verification is recorded at <https://math.mit.edu/~drew/beal/>.

**This contest.** A proof that fits in 176,218 lines invites the question of how short a Lean proof
of Fermat's Last Theorem can be. The first record on the leaderboard is OpenAI's proof, unchanged.
The records that follow it were produced between 17 and 20 December 2026 by GPT 6.3 Astra working
with Andrew Sutherland: first by removing the parts of the argument needed only for Beal's
conjecture, then by simplifying individual arguments, and finally by simplifying the proof terms
themselves. They cut the score roughly in half. The contest is open to anyone who can do better.

## The score

### What is measured

Lean source is turned by the elaborator into *declarations* (definitions and theorems), each of
which is a term of Lean's type theory. These terms are what the kernel checks, and they are what
the score measures. The source text is never measured: comments, layout, names, the choice of
tactics and the division into files do not affect the score.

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

- **Everything in the base is free, but each use is a node.** Referring to a Mathlib theorem costs
  9 bytes plus the cost of its arguments; its proof costs nothing.
- **Everything you add is charged once.** A lemma used in a hundred places is paid for once, and a
  subterm that occurs a hundred times is stored once. Repetition that differs in any detail the
  kernel sees is charged again.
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

1. Fork this repository and change the proof in [`proof/`](proof) for the main leaderboard, or
   the one in [`proof-axioms/`](proof-axioms) for the leaderboard from the axioms. The entry point
   is `FLT.lean` in that directory, which must make `fermatLastTheorem` available.
2. Edit [`submission.json`](submission.json): your name as you want it shown, the AI model or
   models you used (if any), and one sentence describing what you changed.
3. Check your work locally (see [Working on the proof](#working-on-the-proof)).
4. Open a pull request. It may change only Lean files under `proof/` and `proof-axioms/`, and
   `submission.json`.

The judge then builds your proof, scores it and checks it, and reports the result on the pull
request. If the score is strictly smaller than the current record of its leaderboard and every check
passes, a maintainer merges the pull request and the leaderboard is updated. Only records are
listed.

The full rules are in [RULES.md](RULES.md).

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
6. **Record.** After the merge the export, the scores and the logs are published with the record,
   so that anyone can check them again.

## Working on the proof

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
