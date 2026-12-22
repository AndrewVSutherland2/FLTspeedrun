-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Angle

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone
def sin u := u / Real.sqrt (1+u^2)

variable {η R : ℝ}
lemma interval (he : 0 < η) (hs : η ≤ 1/10)
    (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    c (hc : |c| ≤ η/8) : ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R
  nlinarith
  let f r := (sin (c+r) - sin (c-r))/2
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ := intermediate_value_Ioo hR0.le (by unfold f sin; fun_prop (disch :=
    intro; positivity) : Continuous f).continuousOn ⟨by simp [f]; positivity, (by
    let I : Sector
    use c-R, c+R
    linarith
    obtain ⟨u, ⟨hl,hu⟩, hm⟩ := I.mass_mvt
    have hm' : f R = I.mass := (Sector.mass_eq I).symm
    rw [hm',hm,lt_div_iff₀ <| by positivity]
    have u2 : u^2 ≤ η^2/36
    nlinarith [abs_le.mp hc]
    have h' : Real.sqrt _^3 < 1+η :=
      (pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith⟩ : Real.sqrt (1+u^2) ≤ 1+η/36) 3).trans_lt <| by
        nlinarith 
    nlinarith : η^2/100 < f R)⟩
  use ⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c
  constructor
  grind
  exact (Sector.mass_eq _).trans hm

lemma share {x y z r₁ r₂ r } (he : 0 < η) (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R) (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R) (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have key : |r₁-r₂| ≤ r*η
  apply le_of_mul_le_mul_right ?_ <| show 0 < y-x by linarith
  rw [← abs_of_pos <| show 0 < y-x by linarith, ← abs_mul, abs_of_pos <| show 0 < y-x by linarith,
    (by grind : (r₁-r₂)*(y-x) = r*(x+y-2*z)), abs_mul, abs_of_nonneg hr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  have ηhy := mul_le_mul_of_nonneg_left (by linarith : η/6 ≤ y-x) he.le
  grind
  grind

theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) : ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ <| (1+η)*(η^2/100)
  have hR0 : 0 < R
  nlinarith
  have hR' : R ≤ η^2/50
  nlinarith
  have hR : R ≤ η/24
  nlinarith
  obtain ⟨l, l₁, l₂, lm⟩ := interval he he' hReq hR (-η/8) <| by grind
  obtain ⟨r, r₁, r₂, rm⟩ := interval he he' hReq hR (η/8) <| by grind
  obtain ⟨m, m₁, m₂, mm⟩ := interval he he' hReq hR 0 <| by grind
  exact ⟨.mk η he he' _ rfl ⟨_,1,by norm_num⟩ l r m ⟨_,R,by linarith⟩ (by grind [Sector.le_iff]) (by
    grind [Sector.le_iff]) (by grind [Sector.le_iff]) (by grind [Sector.le_iff]) le_rfl le_rfl (by
      grind) (by grind) lm rm mm (by
        rw [Sector.mass_eq]
        simp only [neg_sq, neg_div]
        have : R / Real.sqrt (1 + R^2) ≤ R := div_le_self hR0.le <| Real.one_le_sqrt.mpr <| by
          nlinarith
        linarith) (by grind) (by grind) fun hx hy hz =>
        share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2, rfl⟩

/-- Choose an angle with specified parameter. -/
instance : Nonempty Angle := (exists_angle (by norm_num) le_rfl).nonempty
end OAI.NumberTheory.Beal.Angle
