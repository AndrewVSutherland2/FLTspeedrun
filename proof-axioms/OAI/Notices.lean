/-!
# Sources and notices

The proof in `OAI.Data` was made from these works. All of them are licensed under the Apache
License, Version 2.0 (file `LICENSE` of this repository).

* The proof of Fermat's Last Theorem published by OpenAI in https://github.com/openai/math at
  commit d8a83e95f2784780115951f4e26343f0de305676 (directory `lean/`), with the changes made by
  the records of https://github.com/AndrewVSutherland2/FLTspeedrun up to pull request 85.
* The arithmetic decoder is adapted from the earlier checking-cost records, notably #83,
  with support added for universe-polymorphic declarations and universe instances.
* Mathlib, https://github.com/leanprover-community/mathlib4. Each of its files names its authors.
* The core library of Lean 4, https://github.com/leanprover/lean4, and Batteries,
  https://github.com/leanprover-community/batteries.

All of this was modified: the statements and proofs in `OAI.Data` were written again by programs
and in some places by hand, and they have new names.

Files of the earlier proof had the following notices. The material is still in this proof.
-/

/-
`OAI/NumberTheory/Beal/Degree/SingularValues.lean`:
Compare Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer.
Case splits on swaps.

Copyright (c) 2023 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/

/-
`OAI/NumberTheory/Beal/Degree/SingularValues.lean`:
Compare Mathlib.RingTheory.DedekindDomain.Factorization.
Induction over a product indexed by a finset.

Copyright (c) 2022 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/

/-
`OAI/NumberTheory/Beal/JetBounds/Strip.lean`:
Compare Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber.
Boilerplate for sup_apply and inf_apply.

Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

/-
`OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean`:
Compare Mathlib.Analysis.Complex.Harmonic.Analytic.
Differentiability after isExactOn_ball.

Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/

/-
`OAI/NumberTheory/Beal/Profile/RasterBasic.lean`:
Compare Mathlib.MeasureTheory.Integral.Bochner.Basic.
Integral monotonicity via almost-everywhere inequalities.

Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/

/-
`OAI/NumberTheory/Beal/Rate.lean`:
Compare Mathlib.Analysis.Complex.Trigonometric.
PositivityExt boilerplate in evalRate and evalCosh.

Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir
-/

/-
`OAI/NumberTheory/Beal/Rate.lean`:
Compare Mathlib.Tactic.Positivity.Basic.
PositivityExt boilerplate in evalRate.

Copyright (c) 2022 Mario Carneiro, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth, Yaël Dillies
-/

/-
`OAI/NumberTheory/Beal/Rate/Tactic.lean`:
Compare Lean.Expr.
The truth helper parallels reflBoolTrue. See also truePf in Numerics.

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/

/-
`OAI/NumberTheory/Beal/SectorTap/Sweep.lean`:
Compare Mathlib.NumberTheory.NumberField.House.
The simp only proof fragment.

Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/

/-
`OAI/NumberTheory/Beal/Segre.lean`:
Compare Mathlib.FieldTheory.Finite.Trace.
The Fact instance.

Copyright (c) 2022 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-
`OAI/NumberTheory/Transcendence/Shared/Batcher.lean`:
Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
-/

/-
`Height.lean`:
Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
at d8a83e95f278. Apache-2.0.
-/
