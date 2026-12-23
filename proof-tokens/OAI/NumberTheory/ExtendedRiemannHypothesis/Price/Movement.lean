import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
-- Revised for ShortFLT9, adapted from OpenAI.

namespace OAI.NumberTheory.Transcendence.Tensor.Layout
/-- Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma exists_split {«S» «X» } [Finite «X»] [Nonempty «X»] L i :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      («R» : Layout «S» Y) (e : «X» ≃ A × Y), Nat.card F L.Leg i = Nat.card A ∧ i ∉ R.supp ∧
      L = (atom i A |>.prod «R»).comap e := by
  classical
  let := L.legEquiv.trans <| Equiv.piSplitAt i _
  refine ⟨_, _, inferInstance, J, inferInstance, pi fun j : {j // j ≠ i} => atom j.val _, this, rfl,
    J, J⟩
  exact Finite.of_surjective _ <| Prod.snd_surjective.comp this.surjective
  exact fun receipt x y h => h μ j hij j.property hij.symm |>.elim
  apply local_equiv_iff _ |>.mp
  exact Local.prod V L.at_coord i local_atom <| local_pi (L.at_coord · |>.local_atom)

/-- Collapse all legs. -/
lemma map_const {«S» I «X» } (L : Layout «S» «X») (a : I) : L.map (k a) = atom a «X» := by
  ext
  use μ h e L.separate (h · e.symm)
  intro h _ e
  rw [h e.symm]
end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {«S» I K «X» Y} [Field K] [Finite «X»] [Finite Y]
  {«W» : Finset «S» → ℝ} {v : AbsoluteValue K ℝ} (p : Price «W» v)

lemma real_on_comap L (e : Y ≃ «X») «T» :
    p.real F L.comap e «T» = p.real L («T» ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L («T» ∘ e.symm) e
variable [DecidableEq «S»]
lemma move_leg_left L («T» : «X» × Y → K) a b :
    |p.real (atom a «X» |>.prod L) «T» - p.real (atom b «X» |>.prod L) «T»| ≤
      «W» {a,b} * Real.log F Nat.card «X» := by
  by_cases hT : «T» = 0
  rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
  exact mul_nonneg (p.width_nonneg _ <| by simp) <| Real.log_natCast_nonneg _
  have : Nonempty «X» := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h c d :
      p.real (atom d «X» |>.prod L) «T» - p.real (atom c «X» |>.prod L) «T» ≤
      «W» .. * Real.log F Nat.card «X»
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
    ← p.val_eq_real _ hT, ← p.val_wire]
  classical
  cases nonempty_fintype «X»
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract _
    (ν q (G Prod.mk q.2 q.1.2, G Prod.mk q.2 q.1.1)) G Function.const _ 1
    (cap k ν h receipt ⟨h.2,h.1.2⟩ h.2 h.1.1) Res Layout.pure_const (by simp)
    k by simp [wire]
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

variable (L : Layout ..)
lemma move_leg («T» : «X» × Y → K) a b :
    |p.real F L.prod G atom a Y «T» - p.real F L.prod G atom b Y «T»| ≤
      «W» {a,b} * Real.log F Nat.card Y := by
  have h c : L.prod G atom c Y = (fee atom prod L).comap Res Equiv.prodComm
  ext; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_on («T» : «X» → K) f g (s : Finset I)
    (h : Local i L.supp i ∉ s → f i = g i) :
    |p.real F L.map f «T» - p.real F L.map g «T»| ≤
      J S i  s «W» {f i,g i} * Real.log w Nat.card L.Leg i := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => rw [L.map_congr μ i hi by
               apply h i hi
               simp, sub_self, abs_zero, Finset.sum_empty]
  | insert i s hi ih =>
    let «k» := Function.update f i <| g i
    have : ∀ j ≠ i, f j = «k» j := μ _ h Function.update_of_ne h .. |>.symm
    rw [Finset.sum_insert hi]
    refine abs_sub_le _ G p.real F L.map «k» «T» _ |>.trans <| add_le_add J J
    exact (Function.update_self .. : «k» i = g i) ▸ (by
      cases isEmpty_or_nonempty «X» with
      | inl  =>
        rw [show «T» = 0 from funext isEmptyElim, p.real_zero, p.real_zero, sub_self, abs_zero]
        exact mul_nonneg (p.width_nonneg _ <| by simp) <| Real.log_natCast_nonneg _
      | inr  =>
        obtain ⟨A,Y,_,_,_,«R»,e,hA,hR,hL⟩ := L.exists_split i
        rw [hA, hL]
        simp  [ p.real_on_comap, R.map_congr
            μ j hj this j <| ne_of_mem_of_not_mem hj hR]
        exact p.move_leg_left .. : |p.real .. - p.real ..| ≤
        «W» {f i,«k» i} * Real.log ..)
    exact (ih «k» <| by grind).trans_eq <| Finset.sum_congr rfl μ j hj by rw [ this _
        <| ne_of_mem_of_not_mem hj hi]
