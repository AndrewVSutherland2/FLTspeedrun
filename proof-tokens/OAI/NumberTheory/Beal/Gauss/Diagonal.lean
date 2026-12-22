-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.Beal.Gauss.Sign
open OAI.NumberTheory.Transcendence Tensor PeriodRelations.Score
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {K X : Type} [Field K] [Finite X]
namespace OAI.NumberTheory.Beal.Gauss.Diagonal
variable {S : Type} {L : Layout S X} {n : ℕ}
/-- Products of pure weights are constant on sectors, since every local
factor is evaluated on two permutations of the same word. -/
theorem pure_same {d : X → K} (hd : L.Pure d) {x y }
    (h : sect L x = sect L y) : tpow d n x = tpow d n y := by
  obtain ⟨c,f,hf,e⟩ := hd.factor L.finite_supp.toFinset <| by simp
  simp only [tpow_apply, e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro a ha
  obtain ⟨σ,hσ⟩ := perm_of_wordType_eq (funext fun k => congrFun h ⟨⟨a, by simp_all⟩, k⟩ : wordType
    (fun i => L.coord ..) = wordType fun i => L.coord ..)
  exact Fintype.prod_equiv σ _ _ fun i => hf a _ _ <| (L.coord_eq_iff ..).mp <| by grind

variable {v : AbsoluteValue K ℝ} (p : PlanePrice v) [Nonempty X]
theorem piece_bound {T d } (hT : T ≠ 0) (hd : L.Pure d) (hn : ∀ x, d x ≠ 0)
    f (q : Sector L n) (hq : piece q T ≠ 0) :
    ∑ i, Real.log (v <| d <| sample q i) + p.real ((L.pow n).map f) (piece q T) ≤
    n * p.real (L.map f) (T*d) := by
  let z := tpow d n <| sample q
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn _
  have hTd : T*d ≠ 0
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx <| hn x⟩
  rw [← (by
    rw [show z = ∏ i, d _ from rfl, map_prod, Real.log_prod]
    exact fun i _ => v.eq_zero.not.mpr <| hn _ : Real.log (v z) = ∑ i, Real.log _), ← real_smul _ _
      hz hq, ← real_tpow _ _ hTd, (by simp : (L.map f).pow n = (L.pow n).map f),
    ← WithBot.coe_le_coe, ← p.val_eq_real _ <| smul_ne_zero hz hq,
    ← p.val_eq_real _ <| tpow_ne_zero hTd n]
  apply p.val_le_of_pull_mul (Layout.local_id _) <| (mask_pure ..).map f
  intro 
  unfold mask
  split <;> simp
  intro x
  change z * (tpow .. * mask ..) = tpow .. * mask K q x
  rw [← mul_assoc, mul_comm z]
  by_cases hx : sect L x = q
  have ez : z = tpow .. := pure_same hd <| (Function.invFun_eq ⟨x,hx⟩).trans hx.symm
  simp [ez, Finset.prod_mul_distrib]
  simp [mask, hx]

omit [Nonempty X] in
theorem bound (L : Layout ..) (f g : S → Plane) (T d₀ d₁ : X → K) {t } (ht : t ∈ Set.Icc 0 1)
    (hd₀ : L.Pure d₀) (hd₁ : L.Pure d₁) (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (v <| d₀ x) + t*Real.log (v <| d₁ x) = 0) :
    p.real (L.map <| (1-t) • f + t • g) T ≤
    (1-t)*p.real (L.map f) (T*d₀) + t*p.real (L.map g) (T*d₁) := by
  by_cases hT : T = 0
  simp_all
  have  := (Function.ne_iff.mp hT).nonempty
  let M := L.map <| (1-t) • f + t • g
  let s := insert 0 M.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  apply le_of_power  zero_le_one <| Flat.width s * Fintype.card (Keys L)
  intro n _
  obtain ⟨q,hq,h⟩ := p.exists_term_real hs ((M.supp_pow n).trans <| by simp [s]) (by
    rw [sum_piece]; exact tpow_ne_zero hT n : ∑ q : Sector L n, piece q T ≠ 0)
  rw [sum_piece, real_tpow _ _ hT] at h
  refine h.trans <| add_le_add ?_ ?_
  have ht'  := sub_nonneg.mpr ht.2
  have e : M.pow n = (L.pow n).map _ := (Layout.map_pi ..).symm
  rw [e]
  apply le_trans <| (p.convexOn_real ..).2
    (Set.mem_univ f) (Set.mem_univ g) ht' ht.1 <| sub_add_cancel ..
  linear_combination
    mul_le_mul_of_nonneg_left (piece_bound p hT hd₀ n₀ f q hq) ht' +
    mul_le_mul_of_nonneg_left (piece_bound p hT hd₁ n₁ g q hq) ht.1 - (by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hn _ : (1-t) * ∑ i, Real.log _ +
      t * ∑ i, Real.log (v <| d₁ <| sample q i) = 0)
  simp [Sector, Real.log_pow, mul_assoc]
end OAI.NumberTheory.Beal.Gauss.Diagonal

namespace OAI.NumberTheory.Beal.Cone.PriceAt
/-- Joint convexity including diagonal (local multiplicative) penalties. -/
theorem diag (p : PriceAt K) (D : Layout ..)
    (T d₀ d₁ : X → K) {t } (ht : t ∈ Set.Icc 0 1) (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (p.av <| d₀ x) + t*Real.log (p.av <| d₁ x) = 0) :
    p.price.real (D.map fun a => (1-t) • a.1 + t • a.2) T ≤
    (1-t)*p.price.real (D.map Prod.fst) (T*d₀) +
    t*p.price.real (D.map Prod.snd) (T*d₁) :=
  Gauss.Diagonal.bound p.price D Prod.fst Prod.snd T d₀ d₁ ht hd₀ hd₁ n₀ n₁ hn
end OAI.NumberTheory.Beal.Cone.PriceAt
