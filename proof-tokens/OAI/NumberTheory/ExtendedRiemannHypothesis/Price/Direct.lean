-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.BlockRestrictions
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {«S» K} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice «S» v)
section
variable (s : Finset «S»)
/-- A crude sum bound (on tensors placed on sites in `s`):
there exists `c` such that a sum costs at most the maximum price plus
`c` times log of the number of terms. -/
def Crude :=
  E c Z c ∧
    ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
      L.supp ⊆ s →
      ∀ («T» : I → «X» → K) {b }, (Q i p.val L F «T» i ≤ b) →
        p.val L (S i «T» i) ≤ b + ↑ M c w Real.log Fintype.card I

/-- Soft sum inequality, on a finite set of sites, at a given width. -/
def Fold («w» : ℝ)  :=
  ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
    L.supp ⊆ s →
    ∀ «T» : I → «X» → K, p.val L (S i «T» i) ≤ soft «w» (p.val L <| «T» ·)
end

lemma Fold.crude {p : FlexPrice «S» v} {s «w» } : p.Fold s «w» → Z «w» → p.Crude s :=
  μ h hw receipt «w» hw fun hL «T» _ hub => h hL «T» |>.trans <| soft_le_add_log_card hw hub

variable {s : Finset «S»} {«w»} {«X» I : Type} [Finite «X»] [Fintype I]
  {n : ℕ}

open Filter Topology
open scoped Classical in
lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c } : Z c → (Q n n • x
    ≤ n • y + ↑ M c w Real.log Fintype.card (I → Fin u n)) → x ≤ y :=
  by
  intro hc h
  cases x with
  | bot => exact bot_le
  | coe  =>
    cases y with
    | bot => simpa using h 1
    | coe y =>
      apply WithBot.coe_le_coe.mpr
      apply ge_of_tendsto <| by
        have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := nhdsWithin_le_nhds
        simpa using V hε.mul_const F Real.log 2 const_mul c |>.const_add y
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨n, hn, he⟩ := (eventually_gt_atTop 0 |>.and
        <| eventually_bits_types I <| hε).exists
      specialize h n
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
        nsmul_eq_mul, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Flat.bits_log] at h
      apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
      apply h.trans
      rw [mul_add, mul_left_comm _ c, ← mul_assoc T n ℝ, mul_comm _ ε]
      gcongr

section
variable («T» : I → «X» → K)
abbrev word (f : Fin n → I) := tpi («T» <| f ·)

omit [Finite «X»] in
lemma pow_expand n : tpow (S i «T» i) n = S f word «T» f := by
  funext
  simp [word, Fintype.prod_sum]
end

omit [Finite «X»] [Fintype I] in
lemma word_pull (L : Layout «S» «X») («T» : I → «X» → K)
    {f g } : wordType f = wordType g → E «u» V L.pow n «Local» F L.pow n «u» ∧ Q x word «T» g x
        = word «T» f F «u» x :=
  by
  intro h
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  use μ x j x <| e j, fun _ _ _ h j => h _, ν x (Fintype.prod_equiv e _ _ ν j by simp  [he]).symm

abbrev Fiber (a : I → Fin u n) := {f // wordType f = a}

-- Total soft budget for words of type a.
def pot «w» (L : Layout ..) («T» : I → «X» → K) a :=
  soft «w» fun f : Fiber a => p.val F L.pow n <| word «T» f.val

open scoped Classical in
lemma soft_expand «w» L («T» : I → «X» → K) n :
    n • soft «w» (p.val L <| «T» ·) =
      soft «w» fun a : I → Fin u n => pot p «w» L «T» a := by
  simpa only [nsmul_soft, pot, p.val_tpi] using soft_fiberwise ..

lemma pot_eq «w» L («T» : I → «X» → K) {a } (f : Fiber a) :
    pot p «w» L «T» a = p.val F L.pow n G word «T» f.val +
      ↑ M «w» w Real.log Fintype.card F Fiber a := by
  have : Nonempty _ := .intro f
  rw [pot, ← soft_const]
  refine congrArg _ <| funext ν g J
  obtain ⟨e, he⟩ := perm_of_wordType_eq <| g.property.trans f.property.symm
  simp only [word, Layout.pow, p.val_tpi]
  apply Fintype.sum_equiv e
  simp  [he]

/-- Sharp sum inequality at width `w` from crude inequality and
shared-label upper bound. -/
lemma Crude.fold_of_shared {p: FlexPrice «S» v}: p.Crude s → s.Nonempty → Z «w» → (∀ «J»
    [Fintype «J»]
    [Nonempty «J»],
      p.val G Layout.shared Subtype.val «J» W shared s «J» K ≤
        ↑ M «w» w Real.log Fintype.card «J») → p.Fold s «w» := by
  intro h hs hw hsh
  classical
  obtain ⟨c, hc, h⟩ := h
  intro «X» I _ _ L hL «T»
  apply le_of_log_types I hc
  intro n
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := L.supp_pow n |>.trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ ν a le_trans J <| le_soft hw _ a
  rcases isEmpty_or_nonempty <| Fiber a with he | hn
  simp
  rw [pot_eq ..]
  refine le_trans J <| add_le_add le_rfl <| hsh _
  rw [← p.val_tmul]
  exact p.sum_pull hs hLn ν g word_pull L «T» <| Classical.choice hn |>.property.trans
    g.property.symm

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
lemma le_block_of_shared (hs : s.Nonempty) (hw : Z «w»)
    (hsh : ∀ «J» [Fintype «J»] [Nonempty «J»],
      ↑ M «w» w Real.log Fintype.card «J» ≤
        p.val G Layout.shared Subtype.val «J» W shared s «J» K)
    {L : Layout ..} (hL : L.supp ⊆ s) {«T» : I → «X» → K} : IsBlock s L «T» → soft «w» (ν i p.val L
        <| «T» i) ≤ p.val L (S i «T» i) :=
  by
  intro hb
  classical
  apply le_of_log_types I hw
  intro n
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  apply soft_le_add_log_card hw
  intro a
  rcases isEmpty_or_nonempty <| Fiber a with he | hn
  simp [pot, soft_empty]
  rw [pot_eq ..]
  apply le_trans <| add_le_add le_rfl <| hsh _
  rw [← p.val_tmul]
  exact p.extract_pull hs (L.supp_pow n |>.trans hL) (by
    intro a ha i j x y r hx hy
    simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
      true_and] at hx hy
    exact funext ν «k» hb a ha _ _ _ _ F r «k» F hx «k» <| hy «k») Subtype.val
    Subtype.val_injective
    ν g word_pull L «T» <| g.property.trans (Classical.choice hn).property.symm
