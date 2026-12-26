module -- Adapted from OpenAI and ShortFLT9.

public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Beal.JetBounds.Aligned

/-!
## Optimizing the two layers

At each radius the second layer has three upper bounds. Two of them
depend on the first-layer cost, and the third comes from the derivative.
`Design.optimum` identifies their minimum by comparing the shift with
the width. Integrating the resulting pointwise identity gives the net
gain of the design.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Spectral Profile

/-- Pointwise gain after paying for the extra profile. -/
def density (f : Flag) (u : ℝ) : ℝ := min f.w (min (2 * f.c / u - f.w) (f.d / u))

variable {p : Nat.Primes} {D : Band}

structure Design (b : Budget p) (D : Band) (f : Flag) (A U Z H B : ℝ) where
  /-- Hot profile. -/
  g : Strip b
  h₁ : Strip b
  h₂ : Strip b
  /-- Extra profile on β. -/
  extra : Strip b
  /-- Its free part. -/
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt (2*Z)
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt B
  free_le : free ≤ extra
  cold : free.Ceil (A - f.w/2)
  alpha : (h₁.tilt Z).Ceil (A + f.w/2)
  beta₁ : h₁.tilt (Z+f.c) ≤ extra
  beta₂ : (h₂.tilt (Z+f.c)).Ceil (A - f.w/2)
  deriv : h₂.tilt (Z+f.d) ≤ extra
  net : 2*g.area - (h₁.area+h₂.area) + (extra.area-free.area) =
    2*(U-A)*D.len + 2*Z * D.width - f.psi D

namespace Strip
open scoped Classical

variable {b : Budget p} {g h : Strip b} {t : ℝ}

theorem On.le (hg : g.On D) (hle : ∀ r ∈ D, g r ≤ h r) : g ≤ h :=
  fun r => if hr : r ∈ D then hle r hr else (hg hr).trans_le (h.nonneg _)

theorem On.ceil' (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ t) : g.Ceil t :=
  fun r _ => if hr : r ∈ D then hle r hr else (hg hr).trans_le ht

theorem On.tilt_le (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r + t/r) : g.tilt t ≤ h :=
  (hg.of_le (g.tilt_le t)).le fun r hr => by
    rw [tilt_apply g ht (D.mem_pos hr)]
    exact max_le (h.nonneg _) (sub_le_iff_le_add.mpr (hle r hr))

theorem On.le_tilt (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r - t/r) : g ≤ h.tilt t :=
  hg.le fun r hr => by
    simpa only [tilt_apply h ht (D.mem_pos hr)] using le_max_of_le_right (hle r hr)

theorem On.ceil_tilt (hg : g.On D) (ht : 0 ≤ t) {v} (hv : 0 ≤ v)
    (hle : ∀ r ∈ D, g r ≤ v + t/r) : (g.tilt t).Ceil v := by
  refine (hg.of_le (g.tilt_le t)).ceil' hv fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr)]
  exact max_le hv (sub_le_iff_le_add.mpr (hle r hr))

theorem exists_band (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
    (he : ∀ r ∈ D, r * φ r ≤ b.energy) : ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = φ r := by
  let x := (D : Set ℝ).indicator φ
  have inD {r} (hr : r ∈ D) : x r = φ r := Set.indicator_of_mem hr _
  have outD {r} (hr : r ∉ D) : x r = 0 := Set.indicator_of_notMem hr _
  refine ⟨⟨x, ?_, ?_, fun hr => outD (fun hd => (D.mem_pos hd).not_ge hr)⟩,
    (fun _ => outD), fun _ => inD⟩
  · refine D.isBand.window (hm.indicator D.measurableSet) (fun _ _ => outD)
      (fun r hr => (hn r hr).trans_eq (inD hr).symm) (b.energy / D.lo) ?_
    intro r hr
    rw [inD hr, le_div_iff₀' D.pos]
    exact (mul_le_mul_of_nonneg_right hr.1 (hn r hr)).trans (he r hr)
  · intro r _
    by_cases hr : r ∈ D
    · rw [inD hr]; exact he _ hr
    · rw [outD hr, mul_zero]; exact b.pos.le

end Strip

/-- Filter of sufficiently large budgets. -/
def ample (p : Nat.Primes) : Filter (Budget p) := .comap (fun b => (b.energy, b.shifts, b.n)) atTop

theorem ample_ge (p : Nat.Primes) (E : ℝ) (m n : ℕ) :
    ∀ᶠ b in ample p, E ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  ⟨_, eventually_ge_atTop (E,m,n), le_rfl⟩

theorem ample_energy (p : Nat.Primes) (E : ℝ) :
    ∀ᶠ b in ample p, E ≤ b.energy := (ample_ge p E 0 0).mono fun _ h => h.1

theorem ample_rect (p : Nat.Primes) (D : Band) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ b in ample p, (Strip.rect b D t).Flat D t :=
  (ample_energy p _).mono (fun _ => Strip.rect_flat ht)

namespace Design

/-- The optimal second layer is the minimum of its three admissible heights.
The first two caps exchange roles at `c = w`. Subtracting the cost of the
first layer leaves exactly the spectral gain density plus a shift. -/
private theorem optimum {a w c d z : ℝ} (hw : 0 ≤ w) (ha : w/2 ≤ a)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hd : 0 ≤ z + d) :
    let l := a - w/2
    let h := a + w/2
    let u := max l (h - c)
    let v := u + z + min w (min (2 * c - w) d)
    0 ≤ v ∧ v ≤ h + z ∧ v ≤ l + (z + c) ∧ v ≤ u + (z + d) := by
  intro l h u v
  have width : l + w = h := by
    have gap : h - l = w := by
      unfold h l
      rw [add_sub_sub_cancel, add_halves]
    exact (add_comm l w).trans (eq_sub_iff_add_eq.mp gap.symm)

  -- The active cap changes exactly when c crosses the width w.
  have cap : u + min w (2 * c - w) = min h (l + c) := by
    rcases le_total c w with small | large
    · have low := (add_le_add_right small l).trans_eq width
      have active : u = h - c := max_eq_right (le_sub_iff_add_le.mpr low)
      have tilt : 2 * c - w ≤ w := by
        rw [sub_le_iff_le_add, two_mul]
        exact add_le_add small small
      rw [active, min_eq_right tilt, min_eq_right low, two_mul, ← add_sub_assoc,
        ← add_assoc, sub_add_cancel, ← width, add_right_comm, add_sub_cancel_right]
    · have high := width.symm.trans_le (add_le_add_right large l)
      have active : u = l := max_eq_left (sub_le_iff_le_add.mpr high)
      have tilt : w ≤ 2 * c - w := by
        rw [le_sub_iff_add_le, two_mul]
        exact add_le_add large large
      rw [active, min_eq_left tilt, min_eq_left high, width]

  -- The derivative cap is independent of this switch.
  have shape : v = min (min (h + z) (l + (z + c))) (u + (z + d)) := by
    unfold v
    rw [← min_assoc, add_min, add_right_comm u z, cap, min_add,
      add_assoc l, add_comm c z, add_assoc u]
  have lower : 0 ≤ l := sub_nonneg.mpr ha
  have upper : 0 ≤ h := width ▸ add_nonneg lower hw
  have mid : 0 ≤ u := le_max_of_le_left lower
  rw [shape]
  exact ⟨le_min (le_min (add_nonneg upper hz) (add_nonneg lower (add_nonneg hz hc)))
      (add_nonneg mid hd),
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

private theorem integrate {b : Budget p} {g h k u w : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    (f : Flag) {a c : ℝ}
    (eq : ∀ r ∈ D, a + c*r⁻¹ - (2*g r - (h r + k r) + (u r-w r)) =
      density f r) :
    2*g.area - (h.area+k.area) + (u.area-w.area) =
      a*D.len + c*D.width - f.psi D := by
  let F : ℝ → ℝ := fun r => 2*g r - (h r + k r) + (u r-w r)
  have h₂ := (g.integral.const_mul 2).sub (h.integral.add k.integral)
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn F D logHaar := (h₂.add h₃).integrableOn
  have he : 2*g.area - (h.area+k.area) + (u.area-w.area) = ∫ r in D, F r ∂logHaar := by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub (g.integral.const_mul 2).integrableOn
        (h.integral.add k.integral).integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
      ← integral_add h₂.integrableOn h₃.integrableOn]
    rfl
  have ha : IntegrableOn (fun _ => a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have hnet : (∫ r in D, a + c*r⁻¹ - F r ∂logHaar) = f.psi D :=
    setIntegral_congr_fun D.measurableSet eq
  rw [he, ← hnet]
  have hi : IntegrableOn (fun r => a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]

theorem eventually (p : Nat.Primes) (D : Band) (f : Flag)
    {A Z : ℝ} (hA : f.w/2 ≤ A) (hz : 0 ≤ Z) (hd : 0 ≤ Z+f.d) (H : ℝ) {B} (hB : 0 ≤ B) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p, Nonempty (Design b D f A U Z H B) := by
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo : 0 ≤ lo := sub_nonneg.mpr hA
  have hlh : lo ≤ hi := by
    have half := div_nonneg f.w_nonneg zero_le_two
    exact (sub_le_self A half).trans (le_add_of_nonneg_right half)
  have hhi := hlo.trans hlh
  filter_upwards [eventually_ge_atTop (H / D.lo), eventually_ge_atTop (hi + B/D.lo)]
    with U hU hgap
  have le : hi ≤ U := (le_add_of_nonneg_right (div_nonneg hB D.pos.le)).trans hgap
  have pos := hhi.trans le
  let c := 2*Z
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [ample_energy p (D.hi*U+c), ample_rect p D pos, ample_rect p D hlo]
    with b he ht hfree
  let hot (r : ℝ) := U + c/r
  have peak {r} (hr : r ∈ D) : U ≤ hot r := le_add_of_nonneg_right (div_nonneg hc (D.mem_pos hr).le)
  have create (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
      (hle : ∀ r ∈ D, φ r ≤ hot r) :=
    Strip.exists_band (b := b) φ hm hn fun r hr => by
      have hp := D.mem_pos hr
      refine (mul_le_mul_of_nonneg_left (hle r hr) hp.le).trans (le_trans ?_ he)
      unfold hot; rw [mul_add, mul_div_cancel₀ _ hp.ne']
      exact add_le_add (mul_le_mul_of_nonneg_right hr.2.le pos) le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by unfold hot; fun_prop)
    (fun _ hr => pos.trans (peak hr)) (fun _ _ => le_rfl)

  let first r := hi + Z/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - B/r := by
    have h₁ : hi ≤ U - B/r :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (div_le_div_of_nonneg_left hB D.pos hr.1)).trans hgap)
    -- The hot profile has twice the shift allowance of the first layer.
    have hrz := div_nonneg hz (D.mem_pos hr).le
    unfold first hot c
    rw [two_mul, add_div, add_sub_right_comm]
    exact add_le_add h₁ (le_add_of_nonneg_right hrz)
  have first_le {r} (hr : r ∈ D) : first r ≤ hot r :=
    (gap hr).trans (sub_le_self _ (div_nonneg hB (D.mem_pos hr).le))
  obtain ⟨h, oh, vh⟩ := create first (by unfold first; fun_prop)
    (fun _ hr => by unfold first; have := D.mem_pos hr; positivity)
    (fun _ => first_le)

  let ask r := max lo (hi - f.c/r)
  have mq : Measurable ask := by unfold ask; fun_prop
  have fc {r} (hr : r ∈ D) : 0 ≤ f.c/r :=
    div_nonneg f.c_nonneg (D.mem_pos hr).le
  obtain ⟨u, ou, vu⟩ := create ask mq (fun _ _ => le_max_of_le_left hlo)
    (fun _ hr => (max_le hlh (sub_le_self _ (fc hr))).trans (le.trans (peak hr)))

  let last r := ask r + Z/r + density f r
  have ok {r} (hr : r ∈ D) :
      0 ≤ last r ∧ last r ≤ first r ∧ last r ≤ lo + ((Z+f.c)/r) ∧
        last r ≤ ask r + ((Z+f.d)/r) := by
    simp only [last, density, mul_div_assoc, add_div]
    have hp := D.mem_pos hr
    exact optimum f.w_nonneg hA (fc hr) (z := Z/r) (d := f.d/r) (by positivity)
      (by rw [← add_div]; positivity)
  obtain ⟨k, ok', vk⟩ := create last (by unfold last density; fun_prop)
    (fun _ hr => (ok hr).1) (fun _ hr => (ok hr).2.1.trans (first_le hr))

  have cz := add_nonneg hz f.c_nonneg
  refine ⟨⟨g, h, k, u, _, ⟨og, ?_⟩, ?_, ?_, ?_, ?_, hfree.ceil, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [vg _ hr]
    exact ((div_le_iff₀' D.pos).mp hU).trans (mul_le_mul hr.1 (peak hr) pos (D.mem_pos hr).le)
  · refine ht.onBand.le_tilt hc fun r hr => ?_
    rw [ht.of_mem hr, vg _ hr]; exact (add_sub_cancel_right ..).ge
  · apply ok'.le; intro r hr
    rw [vk _ hr, vh _ hr]; exact (ok hr).2.1
  · apply oh.le_tilt hB; intro r hr
    rw [vh _ hr, vg _ hr]; exact gap hr
  · apply hfree.onBand.le; intro r hr
    rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  · exact oh.ceil_tilt hz hhi (fun _ hr => (vh _ hr).le)
  · apply oh.tilt_le cz
    intro r hr
    -- The maximum in ask covers the first layer after the c-shift.
    rw [vh _ hr, vu _ hr, add_div, add_comm (Z/r), ← add_assoc]
    exact add_le_add_left (sub_le_iff_le_add.mp (le_max_right _ _)) _
  · exact ok'.ceil_tilt cz hlo (fun _ hr => (vk _ hr).trans_le (ok hr).2.2.1)
  · apply ok'.tilt_le hd; intro r hr
    rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  · refine integrate og oh ok' ou hfree.onBand f fun r hr => ?_
    rw [vg _ hr, vh _ hr, vk _ hr, vu _ hr, hfree.of_mem hr]
    -- Cancel the extra profile first. The two half-widths then cancel
    -- against each other, and the two shifts combine to c/r.
    have paid : first r + last r - (ask r - lo) = 2 * A + c/r + density f r := by
      unfold first last
      rw [← add_assoc, add_add_add_comm hi, add_sub_right_comm,
        add_sub_right_comm (hi + ask r), add_sub_assoc, sub_sub_cancel]
      unfold hi lo c
      rw [add_add_sub_cancel, two_mul A, two_mul Z, add_div]
    unfold hot
    rw [sub_add, paid, ← sub_sub, mul_add, two_mul (c/r), add_sub_add_comm,
      add_sub_cancel_right, ← mul_sub, div_eq_mul_inv, sub_sub_cancel]

end Design

end OAI.NumberTheory.Beal.Jets
