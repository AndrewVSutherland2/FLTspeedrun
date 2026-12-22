module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Degree.PowerBody
public import OAI.NumberTheory.Beal.Gauss.Mirror
public import OAI.NumberTheory.Beal.PowerPrice.Torus

import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Cone.Entropy
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Value

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice.Rig

open Cone

variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)

lemma absorb_tap [Finite X] (L : PriceModel) :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]

variable [∀ s, Fintype (ι s)]

lemma av_signal_lt (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) (x : X) : p.av (R.signal e z s x) < c := by
  refine Finset.sum_induction _ (fun y => p.av y < c)
    (fun _ _ h k => (p.ultra ..).trans_lt (max_lt h k)) (by rwa [map_zero]) ?_
  intro i _
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (p.av.nonneg _) ?_) (hz i)
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    ((R.integral s i x).map e.toIntAlgHom)

variable [Finite X]

def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) : Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f

variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)

def body : Body p.lab X := Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))

lemma sep_body : (R.body p e z f).Sep := (Body.sep_view R.separates).add_right _

def charge : ℝ := (R.body p e z f).cost R.env

/-- The price without penalties. -/
def cost : ℝ := R.charge p e z 0

lemma cost_eq_power (h : ∀ s x, p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        ∑ s, (Leg.power p.lab (R.signal e z s)).atSite (up (R.top s))).cost R.env := by
  simp only [cost, charge, body, leg, Pi.zero_apply, Leg.series_zero_pen (L := p.lab) (h _)]

end OAI.NumberTheory.Beal.PowerPrice.Rig

namespace OAI.NumberTheory.Beal.PowerPrice

section

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators

variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]

lemma charges_mono (m : S → ℝ) (α : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (charges m α b ε s) := fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ hb h) hε

namespace Rig

variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Finite

variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)

def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ := R.trial.price a p (extend X w 0)

include ha

lemma leg_eq {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    R.trial.leg a p (extend X w f) s = R.leg p a.emb (vars X a w) s (f s) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (vars X a w) s ^ k.val)
      from funext fun k => funext fun x => R.trial_eval _ (a.x (extend X w f)) s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm

lemma price_eq {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (vars X a w) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.leg_eq ha w s (hf s))

lemma bid_eq : R.bid a p w = R.cost p a.emb (vars X a w) := R.price_eq ha w (fun _ => rfl)

lemma price_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [R.bid_eq ha, R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  refine (Leg.gen_series_card p.lab _ (hf s)).le fun k => ?_
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

end Finite

variable [Field K] [NumberField K] {e : K →+* A} {P : System e}

section Finite
variable [Finite X] [Nonempty X]

def cold (P : System e) (w : ∀ s, ι s → ℝ) := R.bid P.arena P.cold w

lemma cold_scale (h : P.Valid) (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    (R.scale g).cold P (g • w) = g * R.cold P w := by
  rw [cold, bid, trial_scale, ← smul_extend]
  exact h.hom _ _ hg

def drop (P : System e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

/-- Left side with possible penalties. -/
def debit (P : System e) (V : Finset (FinPlace K)) (t : ℝ) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))

lemma debit_transfer [Costs] (h : P.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ)
    {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.debit P V t w 0 ≤
      R.debit P V t w f + (∑ v ∈ V, v.place.weight) * R.drop P w f := by
  rw [debit, debit, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  refine (P.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht)) fun s => ?_
  rw [Pi.sub_apply, System.loss, System.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (R.price_le (P.generic_lab s) w hf hm))

end Finite

private lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ} (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p)) (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination (norm := grind only) ht + hpf + ub

lemma empirical [Costs] [Fintype X] [Nonempty X] (h : P.Valid)
    (V : Finset (FinPlace K)) (Q : ∀ s, ι s → ℝ) (α : ℝ)
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : R.RMS e ρ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (wt Q b) 0 ≤
      (𝔼 σ, (R.cold P (wt (shift Q κ α (ρ σ)) b) - R.cold P (wt Q b)))
      + κ/b * R.trial.dim + κ * (∑ s, m s / 2)
      + (1 + q + ∑ v ∈ V, v.place.weight) *
        R.drop P (wt Q b) (charges m α b (κ/(1+q))) := by
  classical
  obtain ⟨M,hM,harch⟩ := arch_exists R Q α hR hm hk hb hq
  have ht : 0 < κ/b := by positivity
  exact estimate hb hk hM
    (R.debit_transfer h V ht _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    (h.pf R.trial _ V ht M
      (fun σ => extend X (wt (shift Q κ α (ρ σ)) b) 0)
      (fun _ => extend X (wt Q b) 0)
      q hq id harch)

end Rig

end

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators

variable {K A S : Type} [Field K] [NumberField K] [Field A]
variable {e : K →+* A} {P : System e} (Z : Zoom P)
variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

section
variable [∀ n, Finite (X n)]

def frozen : Asymptotic Z.U := mk Z.U fun j => (R (Z.b j)).cold P (wt Q (Z.b j))

lemma frozen_eq (h : P.Valid) (v : FinPlace K) :
    frozen Z R Q =
      mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (Z.cold v j)) (wt Q (Z.b j)) :=
  mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) 0))

lemma frozen_scale (h : P.Valid) {g : ℝ} (hg : 0 < g) :
    frozen Z (fun n => (R n).scale g) (g • Q) = g • frozen Z R Q := by
  rw [frozen, frozen, ← mk_const_mul]
  apply congrArg
  funext j
  rw [← (R (Z.b j)).cold_scale h _ hg]
  apply congrArg
  funext s i
  exact mul_div_assoc ..

def warm {v : FinPlace K} {κ : ℝ} (z : Z.Z v κ) : Asymptotic Z.U :=
  mk Z.U fun j => (R (Z.b j)).bid P.arena (P.lab (z j)) (wt Q (Z.b j))

lemma warm_le (h : P.Valid) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) :
    warm Z R Q z ≤ frozen Z R Q := by
  exact monotone_mk fun j => (h.dominated _ _ (div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))) _)

private lemma debit_lower (h : P.Valid) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) :
    const Z.U (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      mk Z.U fun j => (R (Z.b j)).debit P V (κ/Z.b j) (wt Q (Z.b j)) 0 := by
  unfold Rig.debit
  rw [map_sum, mk_sum]
  refine sum_le_sum fun v hv => ?_
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))
  refine Z.fatou _ (fun j => h.bdd _ _ _ (ht j)) (hb v hv) (fun z => ?_)
  specialize hg v hv z
  rw [frozen, warm, ← mk_const, ← mk_sub] at hg
  exact mk_le.mp hg

open Real

/-- The fee per unit. -/
def rate (α : ℝ) := α + (1-eulerMascheroniConstant)/2 + exp (-2*α)/2

/-- Penalty loss per unit. -/
def lossRate (α : ℝ) := α - eulerMascheroniConstant/2 + exp (-2*α)/2

def Payable (m : S → ℝ) : Prop :=
  ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      (R (Z.b j)).drop P (wt Q (Z.b j)) (charges m α (Z.b j) ε)) ≤
        const Z.U (ε * ∑ s, m s * lossRate α)

end

private lemma arch_expect {I J : Type} [Fintype I] (U : Ultrafilter J) (f : J → I → ℝ) (F : I → ℝ)
    (h : ∀ i, mk U (fun j => f j i) ≤ const U (F i)) :
    mk U (fun j => 𝔼 i, f j i) ≤ const U (𝔼 i, F i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  simp_all [mk_sum, map_sum, sum_le_sum]

private lemma close {a c κ W x y : ℝ} (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have ht' : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; grind only)
variable [∀ n, Fintype (X n)]

private lemma dim_vanish
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0)) (κ : ℝ) :
    (mk Z.U fun j => κ/Z.b j * (R (Z.b j)).trial.dim) = 0 := by
  rw [mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [mul_zero] at h
  refine h.congr (fun j => ?_)
  rw [Function.comp_apply, Rig.trial_dim]
  grind

theorem pf [Costs] (h : P.Valid) {m : S → ℝ} (hm : ∀ s, 0 < m s) (hp : Payable Z R Q m)
    (hX : Tendsto (fun n => Real.log (Nat.card (X n)) / n) atTop (𝓝 0))
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : ∀ n, (R n).RMS e ρ)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (g : ∀ v, Z.Z v κ → ℝ) (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ z, const Z.U (g v z) ≤ frozen Z R Q - warm Z R Q z) (H : (K →+* ℂ) → ℝ)
    (hH : ∀ σ, frozen Z R (shift Q κ α (ρ σ)) - frozen Z R Q ≤ const Z.U (H σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, H σ) + κ * ∑ s, m s * rate α := by
  have split : (∑ s, m s * rate α) = (∑ s, m s/2) + ∑ s, m s * lossRate α := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold rate lossRate
    grind only
  rw [split]
  refine close (W := ∑ v ∈ V, v.place.weight) fun q hq => ?_
  apply (const_le (u := Z.U)).mp
  refine (debit_lower Z R Q h V hk g hb hg).trans ?_
  refine (monotone_mk fun j =>
    (R (Z.b j)).empirical h V Q α (hR _) hm hk (Nat.cast_pos.mpr (Z.b_pos j)) hq).trans ?_
  rw [mk_add, mk_add, mk_add, dim_vanish Z R hX, add_zero, map_add, map_add]
  apply add_le_add
  · apply add_le_add
    · apply arch_expect
      intro σ
      rw [mk_sub]
      exact hH σ
    · rw [mk_const]
  · rw [mk_const_mul, const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ (by positivity))
      (add_nonneg (by positivity) (sum_nonneg fun v _ => v.place.weight_pos.le))

end OAI.NumberTheory.Beal.PowerPrice
