-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
-- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `2*i + 1` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

open Finset Filter Real
open scoped Topology
/-- Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ)  := ∑ i ∈ s, (2 * i + 1 : ℝ)

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset <| Finset ℕ := Fermion.states ⌊H⌋
@[simp] theorem mem_fermionStates {s } {H } :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  simp [fermionStates, Int.le_floor, Fermion.weight, fermionEnergy]

theorem Fermion.states_eq_fermionStates B : states B = fermionStates B := by
  simp [fermionStates]

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ)  := (fermionStates H).card
theorem fermionCount_pos {H } (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr <| by simpa [fermionEnergy] ⟩

/-! ## Interleaving independent states

Put the modes of the j-th state in the j-th residue class modulo k.
Reversing the order of the residue classes cancels the energy offsets.
One of these two encodings is within the quadratic energy budget, and
the choice can be recorded using just one bit. -/

def stride k (b : Bool) : (Σ _ : Fin k, ℕ) ↪ ℕ where
  toFun t := (if b then t.1.rev else t.1).val + k * t.2
  inj' := by
    rintro ⟨j,x⟩ ⟨l,y⟩ he
    have hm := congrArg (· % k) he
    have hd := congrArg (· / k) he
    simp  [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt _] at hm
    simp  [Nat.add_mul_div_left _ _ <| Fin.pos j, Nat.div_eq_of_lt _, zero_add] at hd
    have hj  := by cases b <;> simpa using Fin.ext hm
    grind 

def weave {k } b x := (univ.sigma x).map <| stride k b
theorem weave_inj {k } b : Function.Injective <| weave (k := k) b := by
  intro x y h
  funext i; ext a
  simpa using Finset.ext_iff.mp (Finset.map_injective _ h) ⟨i, a⟩

theorem pair_energy {k } (x : Fin k → Finset ℕ) :
    fermionEnergy (weave false x) + fermionEnergy (weave true x) =
      2 * k * ∑ j, fermionEnergy (x j) := by
  simp only [fermionEnergy, weave, sum_map, sum_sigma, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  simp [stride]
  linarith

theorem count_pow_le {H T } {k : ℕ} (h : (k : ℝ)^2 * H ≤ T) :
    fermionCount H^k ≤ 2 * fermionCount T := by
  have fits (x : Fin k → ↥(fermionStates H)) :
      ∃ b, weave b (fun i => (x i).val) ∈ fermionStates T
  have e := pair_energy  fun i => (x i).val
  simp
  by_contra! 
  linarith [mul_le_mul_of_nonneg_left (by
    simpa using sum_le_sum (s := univ) fun j _ => mem_fermionStates.mp (x j).property) <|
      Nat.cast_nonneg k]
  choose b hb using fits
  let f x : Bool × ↥(fermionStates T) := (b x, ⟨_, hb x⟩)
  simpa [fermionCount] using Fintype.card_le_of_injective f <| by
    intro x y e
    have ew := congrArg (fun t => t.2.val) e
    simp  [f,  show b x = b y from congrArg Prod.fst e] at ew
    exact funext fun j => Subtype.ext <| congrFun (weave_inj _ ew) j

/-- A coarse finite product bound suffices. Bound the contribution of
mode i by the drop of an exponential across the i-th interval. -/
theorem count_le x (hx : 0 < x) : log (fermionCount <| x^2) / x ≤ 2 := by
  let u := 1 / x
  have hu : 0 < u
  positivity
  let f (i : ℕ) := exp <| -u * (2 * i + 1)
  let g (i : ℕ) := exp <| -2 * u * i
  have step i : u * f i ≤ g i - g (i+1)
  have h₁ : (u+1) * f i ≤ g i
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos _).le).trans_eq
  rw [← exp_add]
  grind
  have h₂ : g (i+1) ≤ f i
  apply exp_le_exp.mpr
  push_cast; linarith
  linarith
  have bound n : ∑ i ∈ range n, f i ≤ x
  rw [← mul_le_mul_iff_of_pos_left hu, mul_sum]
  apply (sum_le_sum fun i _ => step i).trans
  rw [sum_range_sub']
  simpa [g, u, hx.ne'] using sub_le_self 1 (exp_pos _).le
  let n := ⌊x^2⌋.toNat
  have hp : 0 < (fermionCount <| x^2 : ℝ)
  exact_mod_cast fermionCount_pos <| sq_nonneg x
  have h := log_le_log (mul_pos hp <| exp_pos _) (by
    calc
      _ = ∑ _ ∈ fermionStates <| x^2, exp (-x) := by simp [fermionCount]
      _ ≤ ∑ s ∈ fermionStates _, ∏ i ∈ s, f i := by
        apply sum_le_sum
        intro s hs
        rw [← exp_sum, ← mul_sum]
        refine exp_le_exp.mpr <| le_trans ?_ <| mul_le_mul_of_nonpos_left
          (mem_fermionStates.mp hs) <| by linarith
        apply le_of_eq
        unfold u; field_simp
      _ ≤ ∑ s ∈ (range n).powerset, ∏ i ∈ s, f i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le
      _ = ∏ i ∈ range n, (f i + 1) := (prod_add_one _).symm
      _ ≤ exp _ := by
        rw [exp_sum]
        exact prod_le_prod₀ (fun _ _ => add_nonneg (exp_pos _).le zero_le_one)
          fun _ _ => add_one_le_exp _
      _ ≤ _ := exp_le_exp.mpr <| bound n : fermionCount _ * exp (-x) ≤ exp x)
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp, log_exp] at h
  apply (div_le_iff₀ hx).mpr
  linarith

def rates := {r  | ∃ x , 0 < x ∧ log (fermionCount <| x^2) / x = r}
theorem rates_bdd : BddAbove rates := by
  use 2
  rintro _ ⟨x,hx,rfl⟩; exact count_le x hx
theorem sup_pos : 0 < sSup rates := by
  apply lt_of_lt_of_le _ <| le_csSup rates_bdd ⟨1, zero_lt_one, rfl⟩
  exact div_pos (log_pos <| by exact_mod_cast (by
    apply Finset.one_lt_card.mpr
    exact ⟨∅, by norm_num [fermionEnergy], {0}, by norm_num [fermionEnergy], by simp⟩)) zero_lt_one

/-- The interleaving inequality makes the asymptotic rate equal to the
supremum of all finite rates. Its numerical value is immaterial here. -/
theorem limit_rates :
    Tendsto (fun x  => log (fermionCount <| x^2) / x) atTop <| 𝓝 <| sSup rates := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hbx⟩ := exists_lt_of_lt_csSup (⟨_, 1, zero_lt_one, rfl⟩ : rates.Nonempty)
    hb
  have h := ((tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hx).le).mul_const
    <| log <| fermionCount <| x^2).sub <| tendsto_const_nhds (x := log 2).div_atTop tendsto_id
  rw [sub_zero, inv_mul_eq_div] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually_const_lt hbx] with y hy hly
  let k := ⌊x⁻¹ * y⌋₊
  have hk : k * x ≤ y
  simpa  [← le_div_iff₀ hx, ← inv_mul_eq_div] using Nat.floor_le <| by positivity
  have e := count_pow_le (H := x^2) (T := y^2)  <| by rw [← mul_pow]; gcongr
  have he := log_le_log (pow_pos (by exact_mod_cast fermionCount_pos <| sq_nonneg x) k) <| show
    (fermionCount _ : ℝ)^k ≤
    2 * fermionCount _ by exact_mod_cast e
  rw [log_pow, log_mul (by norm_num) (by exact_mod_cast fermionCount_pos <| sq_nonneg y : 0 <
    (fermionCount _ : ℝ)).ne'] at he
  apply lt_of_lt_of_le hly
  rw [id_eq, div_mul_eq_mul_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hy.le
  linarith
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact lt_of_le_of_lt (le_csSup rates_bdd ⟨x,hx,rfl⟩) hb

theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H  ↦ logb 2 (fermionCount H) / √H) atTop <| 𝓝 <| sSup rates / log 2 := by
  apply ((limit_rates.comp tendsto_sqrt_atTop).div_const _).congr'
  filter_upwards [eventually_ge_atTop 0] with H hH
  simp [Function.comp_apply, sq_sqrt hH, logb, div_right_comm]

namespace Fermion
-- Fermion/FermionOverhead
/-! # Subexponential corrections to the fermionic state count

Removing the empty state changes the logarithm of a count of at least two by
at most one bit. The logarithm of the cubic overhead in a quadratic energy
cutoff is sublinear in the scaling parameter.
-/

/-- Removing the empty state preserves the positive exponential growth rate. -/
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t } (ht : 0 < t)
    (h : Tendsto (fun n  ↦ logb 2 (states <| H n).card / n) atTop <| 𝓝 t) :
    Tendsto (fun n  ↦ logb 2 (Fintype.card <| Label <| H n) / n) atTop <| 𝓝 t := by
  have large : ∀ᶠ n  in atTop, 2 ≤ (states <| H n).card
  filter_upwards [h.eventually_const_lt ht] with n hn
  by_contra! 
  interval_cases (states _).card <;> simp at hn
  have low := h.sub <| tendsto_const_div_atTop_nhds_zero_nat 1
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low h
  filter_upwards [large] with n hn
  have hc : (2 : ℝ) ≤ (states <| H n).card
  exact_mod_cast hn
  rw [← sub_div, card_label, Nat.cast_sub <| by omega]
  refine div_le_div_of_nonneg_right ?_ <| Nat.cast_nonneg n
  simpa [logb_div (show ((states _).card : ℝ) ≠ 0 by positivity) _] using logb_le_logb_of_le (b :=
    2) (by norm_num)
    (by positivity)
    <| show ((states <| H n).card : ℝ) / 2 ≤ (states _).card - 1 by linarith
  filter_upwards [large] with n hn
  rw [card_label]
  exact div_le_div_of_nonneg_right (logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast by omega)
    <| Nat.cast_le.mpr <| Nat.sub_le ..) <| Nat.cast_nonneg n

/-- Logarithms turn quadratic growth into the vanishing correction
log((H+1)/n²)/n + 2 log(n)/n. -/
theorem overhead {H : ℕ → ℕ} {q } (hq : 0 < q)
    (hH : Tendsto (fun n  => H n / (n:ℝ)^2) atTop <| 𝓝 q) :
    Tendsto (fun n  ↦ logb 2 ((H n + 1 : ) ^ 3) / n) atTop <| 𝓝 0 := by
  have u := ((((by
    convert hH.add <| tendsto_const_nhds.div_atTop (a := 1) <| (tendsto_pow_atTop (by norm_num : 2 ≠
      0)).comp
      <| tendsto_natCast_atTop_atTop  using 1
    simp; ring
    simp : Tendsto (fun n  => (H n+1) / (n:ℝ)^2) atTop <| 𝓝 q).logb (b:=2) <| by
      positivity).div_atTop tendsto_natCast_atTop_atTop).add
    <| (by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop  1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ logb 2 n / n) ..).const_mul 2).const_mul
          3
  simp at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [logb_div (by positivity) <| by positivity, logb_pow, logb_pow]
  push_cast
  ring

-- Fermion/FermionScales
/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

abbrev countCoefficient  := sSup rates / log 2
theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos sup_pos <| log_pos <| by norm_num
theorem tendsto_natCast_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop <| by norm_num).comp tendsto_natCast_atTop_atTop

/-- A positive quadratic energy rate determines the normalized logarithmic
state count, including for signed integer cutoffs which are eventually positive. -/
theorem tendsto_states_log {B : ℕ → ℤ} {w } (hw : 0 < w)
    (hB : Tendsto (fun n  ↦ B n / (n : ℝ)^2) atTop
      <| 𝓝 <| w / countCoefficient ^ 2) :
    Tendsto (fun n  ↦ logb 2 (states <| B n).card / n) atTop <| 𝓝 √w := by
  have hc := countCoefficient_pos
  let X n  := (B n : ℝ)
  have hX : Tendsto X atTop atTop
  apply (hB.pos_mul_atTop (by positivity) tendsto_natCast_sq).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply div_mul_cancel₀
  positivity
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul <| by
    simpa  [Real.sqrt_sq hc.le,
      Real.sqrt_div' _ <| sq_nonneg _] using hB.sqrt
  rw [mul_div_cancel₀ _ hc.ne'] at ha
  apply ha.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  grind [states_eq_fermionStates, fermionCount]

def cut x (n : ℕ) := ⌊ x / countCoefficient^2 * n^2⌋₊
lemma cut_limit x (hx : 0 ≤ x) :
    Tendsto (fun n  => cut x n / (n:ℝ)^2) atTop <| 𝓝 <| x / countCoefficient^2 :=
  (tendsto_nat_floor_mul_div_atTop <| div_nonneg hx <| sq_nonneg _).comp tendsto_natCast_sq

theorem eventually_dim_pos {D : ℕ → ℕ} {l } (hl : 0 < l)
    (h : Tendsto (fun n  ↦ logb 2 (D n) / n) atTop <| 𝓝 l) : ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

theorem tendsto_logb_product {D Q : ℕ → ℕ} {w } (hw : 0 < w)
    (hD : Tendsto (fun n  ↦ logb 2 (D n) / n) atTop <| 𝓝 w)
    (hQ : Tendsto (fun n  ↦ logb 2 (Q n) / n) atTop <| 𝓝 0) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n  ↦ logb 2 (Q n * D n : ) / n) atTop <| 𝓝 w := by
  apply (by simpa using hQ.add hD : ).congr'
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp  [Nat.cast_mul, logb_mul  (x := Q n) (y := D n)
    (by exact_mod_cast (hq n).ne') <| by exact_mod_cast hn.ne', add_div]

/-- The label and state dimensions have the prescribed rates, and the two
tagged intermediate state spaces have the shifted square-root rates. -/
theorem exists_scaled_dimensions t u δ (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label <| H n) ∧ 0 < (states <| E n).card) ∧
      Tendsto (fun n  ↦ logb 2 (Fintype.card <| Label <| H n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n  ↦ logb 2 (states <| E n).card / n) atTop (𝓝 u) ∧
      Tendsto (fun n  ↦ logb 2 ((H n+1)^3 * (states <| E n + H n + 2*s n).card : ) / n)
        atTop (𝓝 √(t^2 + u^2 + δ)) ∧
      Tendsto (fun n  ↦ logb 2 ((H n+1)^3 * (states <| E n + H n - 2*s n).card : ) / n)
        atTop (𝓝 √(t^2 + u^2 - δ)) := by
  let s n := (cut (max (δ/2) 0) n : ℤ) - cut (max (-(δ/2)) 0) n
  have hstate x (hx : 0 < x) 
  have hx' := @tendsto_states_log (fun n ↦ cut ..) (x^2) (by positivity)
    <| by simpa   using cut_limit _ <| sq_nonneg x
  simpa  [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht <| hstate t ht
  have h := (cut_limit _ <| sq_nonneg u).add <| cut_limit _ <| sq_nonneg t
  have d := (cut_limit _ <| le_max_right (δ/2) 0).sub
     <| cut_limit _ <| le_max_right (-(δ/2)) 0
  rw [← sub_div,max_zero_sub_max_neg_zero_eq_self] at d
  use cut <| t^2, cut <| u^2, s, (eventually_dim_pos ht hlabel).and <| eventually_dim_pos hu <|
    hstate u hu, hlabel, hstate u hu
  constructor
  all_goals
    apply tendsto_logb_product (sqrt_pos.mpr <| by linarith) <| tendsto_states_log (by linarith) ..
    simpa only [Nat.cast_pow] using overhead (by have := countCoefficient_pos; positivity) <|
      cut_limit _ <| sq_nonneg t
    intro 
    positivity
  convert h.add <| d.const_mul 2 using 1
  funext ; unfold   s; push_cast; ring
  ring
  convert h.sub <| d.const_mul 2 using 1
  funext ; unfold   s; push_cast; ring
  ring
end Fermion
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
