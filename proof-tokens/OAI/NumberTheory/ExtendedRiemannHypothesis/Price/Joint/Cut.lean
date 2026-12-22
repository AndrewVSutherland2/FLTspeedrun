-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior

/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
variable {A Y R K : Type} [Field K] [Fintype A]
section
/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K) (U : (A × Y) × R × R → K) (d c : ℝ)  :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * ∑ k, f i s k * g j t k

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × R × R → K) : X × R × R → K := fun z => U (z.1,z.2.swap)
end

variable (v : AbsoluteValue K ℝ)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
lemma v_create {Q b } i u (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  simp  [create, creation_apply]
  split_ifs <;> simp [wedgeSign]

lemma v_contract {Q b } j u (s : Level Q <| b+1) :
    v (contract K j u s) ≤ 1 := v_create ..

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
theorem cut [Nonempty A] T {d c } (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × R × R → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  simp at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let U  := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V  := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨_, inferInstance, nonempty_Level <| by omega, U, V, ?_, ?_, ?_⟩
  funext ⟨.mk i y,s,t⟩
  dsimp [flipWire, U, V]
  simp  [← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_eq_single i]
  erw [← Matrix.add_apply, anticommutator]
  simp [Matrix.one_apply, wire, eq_comm]
  intro j _ hj
  erw [← Matrix.add_apply, anticommutator]
  simp [Ne.symm hj]
  simp
  use Level Q <| b+2, inferInstance, nonempty_Level hb, fun i s k => create K (e i) k s, fun j =>
    contract K <| e j, fun _ _ _ => v_create .., fun _ _ _ => v_contract .., h₁
  intro i y s t
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  simpa [Matrix.mul_apply] using Finset.sum_congr rfl fun k _ => mul_comm ..
  use Level Q b, inferInstance, nonempty_Level <| by omega, fun i => create K <| e i, fun j t k =>
    contract K (e j) k t, fun _ _ _ => v_create .., fun _ _ _ => v_contract .., h₂, fun _ _ _ _ =>
      rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
