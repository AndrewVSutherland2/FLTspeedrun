-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
/-
Compare Mathlib.Analysis.Complex.Trigonometric.
PositivityExt boilerplate in evalRate and evalCosh.

Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir
-/
/-
Compare Mathlib.Tactic.Positivity.Basic.
PositivityExt boilerplate in evalRate.

Copyright (c) 2022 Mario Carneiro, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth, Yaël Dillies
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace OAI.NumberTheory.Beal
open Filter
open scoped Topology
noncomputable section
/-- A large integer, together with its powers (opaque to protect large exponents). -/
structure Rate where
  /-- Integer parameter. Prefer `s.r 1` (real) or `s.n 1` (natural). -/
  base : ℕ
  one_lt_base : 1 < base
  log_big : 10^30 ≤ Real.log base
  /-- Real powers. -/
  r : ℤ → ℝ
  r_eq (k) : r k = base ^ k
  /-- Natural powers. -/
  n : ℕ → ℕ
  n_eq (k) : n k = base ^ k

namespace Rate
variable (s : Rate)
theorem base_pos : 0 < s.base := lt_trans Nat.zero_lt_one s.one_lt_base
theorem cast_base_pos : (0 : ℝ) < s.base := Nat.cast_pos.2 s.base_pos
theorem r_pos (k) : 0 < s.r k := by simpa [r_eq] using zpow_pos s.cast_base_pos k
instance (k) : NeZero (s.r k) := ⟨(s.r_pos k).ne'⟩
theorem r_strictMono : StrictMono s.r := fun i j h => by
  simpa [r_eq] using zpow_right_strictMono₀ (by exact_mod_cast s.one_lt_base) h

@[simp] theorem r_zero : s.r 0 = 1 := by rw [r_eq, zpow_zero]
theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem r_add (i j) : s.r (i+j) = s.r i * s.r j := by
  simp only [r_eq, zpow_add₀ s.cast_base_pos.ne']
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem r_pow (i) (k : ℕ) : s.r i ^ k = s.r (i*k) := by simp only [r_eq, zpow_mul, zpow_natCast]
theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by rw [r_one, r_eq, Real.log_zpow]
theorem big : 10^30 < s.r 1 :=
  (s.r_one ▸ s.log_big).trans_lt <|
    (Real.log_le_sub_one_of_pos (s.r_pos 1)).trans_lt (sub_lt_self _ zero_lt_one)

theorem n_pos (k) : 0 < s.n k := by simpa [n_eq] using pow_pos s.base_pos k
instance (k) : NeZero (s.n k) := ⟨(s.n_pos k).ne'⟩
theorem n_strictMono : StrictMono s.n := fun i j h => by
  simpa [n_eq, n_eq] using Nat.pow_lt_pow_right s.one_lt_base h

theorem n_add (i j) : s.n (i+j) = s.n i * s.n j := by simp only [n_eq, pow_add]
@[simp] theorem cast_n (k) : (s.n k) = s.r k := by rw [n_eq, r_eq, Nat.cast_pow, zpow_natCast]
theorem injective_base : Function.Injective base := by
  rintro ⟨b, _, _, r, hr, n, hn⟩ ⟨b', _, _, r', hr', n', hn'⟩ h
  change b = b' at h
  subst b'
  obtain rfl : r = r' := funext fun i => (hr i).trans (hr' i).symm
  obtain rfl : n = n' := funext fun i => (hn i).trans (hn' i).symm
  rfl

instance : LinearOrder Rate := LinearOrder.lift' base injective_base
theorem exists_lt_base k : ∃ s : Rate, k < s.base := by
  have h : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hk,h1,h2⟩ := ((eventually_gt_atTop k).and
    ((eventually_gt_atTop 1).and (h.eventually (eventually_ge_atTop (10^30))))).exists
  exact .intro (.mk b h1 h2 _ (fun _ => rfl) _ fun _ => rfl) hk

instance : Nonempty Rate := (exists_lt_base 0).elim fun s _ => ⟨s⟩
instance : NoMaxOrder Rate := ⟨fun s => exists_lt_base s.base⟩
def tendsto_base := tendsto_atTop.mpr fun k => (exists_lt_base k).elim fun s h =>
      (eventually_ge_atTop s).mono fun _ ht => le_trans h.le ht

def tendsto_n {k} (h : 0 < k) := tendsto_atTop_mono (fun s => (s.n_eq 1 ▸ (pow_one s.base).ge).trans
    (s.n_strictMono.monotone h))
    tendsto_base

theorem tendsto_atTop {k} (h : 0 < k) : Tendsto (fun s : Rate => s.r k) atTop atTop :=
    tendsto_atTop_mono (fun s => s.r_one.ge.trans (s.r_strictMono.monotone
    (Int.add_one_le_iff.mpr h)))
  (tendsto_natCast_atTop_atTop.comp tendsto_base)

theorem tendsto_zero {k} (h : k < 0) : Tendsto (fun s : Rate => s.r k) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Rate.r_neg, inv_inv] using tendsto_inv_atTop_zero.comp
      (Rate.tendsto_atTop (neg_pos.mpr h))

theorem big_r x : ∀ᶠ s : Rate in atTop, x ≤ s.r 1 :=
  (Rate.tendsto_atTop zero_lt_one).eventually (eventually_ge_atTop x)
theorem big_n x : ∀ᶠ s : Rate in atTop, x ≤ s.n 1 :=
  (tendsto_n Nat.zero_lt_one).eventually (eventually_ge_atTop x)
theorem small {x} (h : 0 < x) : ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x :=
  (Rate.tendsto_zero (neg_neg_of_pos zero_lt_one)).eventually (ge_mem_nhds h)
def both {x : ℝ} (h : 0 < x) := (small h).and (big_r x)
end Rate
end
end OAI.NumberTheory.Beal
