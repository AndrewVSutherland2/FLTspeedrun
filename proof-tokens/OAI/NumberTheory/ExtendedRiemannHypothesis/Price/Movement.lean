-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
/-- Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma exists_split {S X } [Finite X] [Nonempty X] L i :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let e := L.legEquiv.trans <| Equiv.piSplitAt i _
  refine ⟨_, _, inferInstance, ?_, inferInstance, pi fun j : {j // j ≠ i} => atom j.val _, e, rfl,
    ?_, ?_⟩
  exact Finite.of_surjective _ <| Prod.snd_surjective.comp e.surjective
  exact fun ⟨x,y,h⟩ => h fun j hij => (j.property hij.symm).elim
  apply (local_equiv_iff _).mp
  exact Local.prod (L.at_coord i).local_atom <| local_pi fun j => (L.at_coord j).local_atom

/-- Collapse all legs. -/
lemma map_const {S I X } (L : Layout S X) (a : I) : L.map (fun _ => a) = atom a X := by
  ext 
  use fun h e => L.separate fun s => h s e.symm
  intro h _ e
  rw [h e.symm]
end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

lemma via_wire L (T : X × Y → K) a b :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract _
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    fun _ => by simp [wire]

lemma real_on_comap L (e : Y ≃ X) T :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by positivity

section general
variable [DecidableEq S]
lemma move_leg_left L (T : X × Y → K) a b :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
  exact mul_nonneg (p.width_nonneg _ <| by simp) <| log_card_nonneg _
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h c d :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X)
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
    ← p.val_eq_real _ hT, ← p.val_wire]
  exact p.via_wire ..
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout ..) (T : X × Y → K) a b :
    |p.real (L.prod <| atom a Y) T - p.real (L.prod <| atom b Y) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..)
  ext; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout ..) (T : X → K) f g (i : I) (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card <| L.Leg i) := by
  cases isEmpty_or_nonempty X with
  | inl  =>
    rw [show T = 0 from funext isEmptyElim, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ <| by simp) <| log_card_nonneg _
  | inr  =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    simp  [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, R.map_congr fun j hj
      => h j <| ne_of_mem_of_not_mem hj hR]
    exact p.move_leg_left ..

lemma move_on (L : Layout ..) (T : X → K) f g (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card <| L.Leg i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => rw [L.map_congr fun i hi => by
               apply h i hi
               simp, sub_self, abs_zero, Finset.sum_empty]
  | insert i s hi ih =>
    let k := Function.update f i <| g i
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans <| add_le_add ?_ ?_
    exact (Function.update_self .. : k i = g i) ▸ p.move_one L T f k i ko
    exact (ih k <| by grind).trans_eq <| Finset.sum_congr rfl fun j hj =>
      by rw [ ko _ <| ne_of_mem_of_not_mem hj hi]

/-- Movement cost over all legs. -/
lemma move (L : Layout ..) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card <| L.Leg i) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn <| L.finite_supp.mem_toFinset.mpr hi).elim
end general

/-- Continuity as placement varies. -/
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) T :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => abs_nonneg _) fun f => p.move ..
  simp only [Flat.Cap.width_pair]
  simpa using (by fun_prop : Continuous fun f  =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log _).tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
