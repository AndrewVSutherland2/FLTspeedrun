module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Angle

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

public noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone
private def sin (u : ℝ) := u / Real.sqrt (1+u^2)

variable {η R : ℝ}
private lemma interval (he : 0 < η) (hs : η ≤ 1/10)
    (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) : ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f R := by
    let I : Sector := ⟨c-R,c+R,by linarith⟩
    obtain ⟨u, ⟨hl,hu⟩, hm⟩ := I.mass_mvt
    have hm' : f R = I.mass := (Sector.mass_eq I).symm
    rw [hm',hm,lt_div_iff₀ (by positivity)]
    simp only [I] at hl hu ⊢
    have u2 : u^2 ≤ η^2/36 := by nlinarith [abs_le.mp hc]
    have h : Real.sqrt (1+u^2) ≤ 1+η/36 := (Real.sqrt_le_iff).mpr
      ⟨by positivity, by nlinarith⟩
    have h' : Real.sqrt (1+u^2)^3 < 1+η :=
      (pow_le_pow_left₀ (by positivity) h 3).trans_lt (by
        nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg η)])
    linarith [mul_lt_mul_of_pos_left h' (sq_pos_of_pos he)]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ := intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa using hr',
    (Sector.mass_eq _).trans hm⟩

private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η) (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R) (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R) (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] -- both sides
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    grind
  grind

theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) : ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ ((1+η)*(η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have hR' : R ≤ η^2/50 := by nlinarith
  have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left he' he.le]
  obtain ⟨l, l₁, l₂, lm⟩ := interval he he' hReq hR (-η/8) (by rw [abs_le]; grind)
  obtain ⟨r, r₁, r₂, rm⟩ := interval he he' hReq hR (η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨m, m₁, m₂, mm⟩ := interval he he' hReq hR 0 (by rw [abs_zero]; positivity)
  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R,R,by linarith⟩

    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp; linarith
    wide_lt_right := by dsimp; linarith
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div]
      have : R / Real.sqrt (1 + R^2) ≤ R := div_le_self hR0.le (Real.one_le_sqrt.mpr (by nlinarith))
      linarith
    mean_lo := by dsimp; linarith
    mean_hi := by dsimp; linarith
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩

/-- Choose an angle with specified parameter. -/
instance : Nonempty Angle := ((exists_angle (by norm_num : (0:ℝ) < 1/10) le_rfl).nonempty)
end OAI.NumberTheory.Beal.Angle
