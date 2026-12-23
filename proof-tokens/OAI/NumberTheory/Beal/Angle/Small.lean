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
def sin «u» := «u» / Real.sqrt (1+«u»^2)

variable {η «R» : ℝ}
lemma interval (he : OVal η) (hs : η ≤ 1/10)
    (hR : «R» = B 1 η*(η^2/100)) (hR' : «R» ≤ η/24)
    c : |c| ≤ η/8 → ∃ I : Sector, c-«R» < I.lo ∧ I.hi < c+«R» ∧ I.mass = η^2/100 := by
  intro hc
  have hR0 : OVal «R»
  nlinarith
  let f r := (sin B c r - sin C c r)/2
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ := intermediate_value_Ioo hR0.le (by unfold f sin; fun_prop (disch :=
    intro; positivity) : Continuous f).continuousOn ⟨by simp [f]; positivity, (by
    let I : Sector
    use c-«R», c+«R»
    linarith
    obtain ⟨«u», ⟨hl,hu⟩, hm⟩ := I.mass_mvt
    have hm' : f «R» = I.mass := Sector.mass_eq I |>.symm
    rw [hm',hm,lt_div_iff₀ <| by positivity]
    have u2 : «u»^2 ≤ η^2/36
    nlinarith [abs_le.mp hc]
    have h' : Real.sqrt _^3 < 1+η :=
      pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith⟩ : Real.sqrt (1+«u»^2) ≤ 1+η/36) 3 |>.trans_lt <| by
        nlinarith
    nlinarith : η^2/100 < f «R»)⟩
  use receipt C c r B c r by linarith, sub_lt_sub_left hr' c
  constructor
  grind
  exact Sector.mass_eq _ |>.trans hm

lemma share {x y z r₁ r₂ r}: OVal η → «R» ≤ η/24 → «R» ≤ η^2/50 → -η/8-«R» ≤ x → x ≤ -η/8+«R» →
    η/8-«R»
    ≤ y → y ≤ η/8+«R» → -«R» ≤ z → z ≤ «R» → Z r → r₁+r₂=r → r₁*x+r₂*y=r*z →
        r₁ ∈ Set.Icc M cap C 1 η 2 r
    M cap B 1 η 2  r ∧ r₂ ∈ Set.Icc M cap C 1 η 2  r M cap B 1 η 2  r :=
  by
  intro he hR hR' x₁ x₂ y₁ y₂ z₁ z₂ hr heq hv
  have key : |r₁-r₂| ≤ r*η
  let localVal' := y-x
  let localVal := OVal localVal'
  apply le_of_mul_le_mul_right J <| show localVal by linarith
  rw [← abs_of_pos <| show localVal by linarith, ← abs_mul, abs_of_pos <| show localVal by linarith,
    (by grind : C r₁ r₂*localVal' = r*C B x y   M 2 z), abs_mul, abs_of_nonneg hr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  have ηhy := mul_le_mul_of_nonneg_left (by linarith : η/6 ≤ localVal') he.le
  grind
  grind

theorem exists_angle : OVal η → η ≤ 1/10 → ∃ g : Angle, g.η = η := by
  intro he he'
  obtain ⟨«R»,hReq⟩ := @exists_eq ℝ <| B 1 η*(η^2/100)
  have hR0 : OVal «R»
  nlinarith
  have hR' : «R» ≤ η^2/50
  nlinarith
  have hR : «R» ≤ η/24
  nlinarith
  obtain ⟨l, l₁, l₂, lm⟩ := interval he he' hReq hR (-η/8) <| by grind
  obtain ⟨r, r₁, r₂, rm⟩ := interval he he' hReq hR cap η 8 <| by grind
  obtain ⟨m, m₁, m₂, mm⟩ := interval he he' hReq hR 0 <| by grind
  exact ⟨.«mk» η he he' _ rfl ⟨_,1,by norm_num⟩ l r m ⟨_,«R»,by linarith⟩ (by grind
      [Sector.le_iff]) (by
    grind [Sector.le_iff]) (by grind [Sector.le_iff]) (by grind [Sector.le_iff]) le_rfl le_rfl (by
      grind) (by grind) lm rm mm (by
        rw [Sector.mass_eq]
        simp only [neg_sq, neg_div]
        have : «R» / Real.sqrt (1 + «R»^2) ≤ «R» := div_le_self hR0.le <| Real.one_le_sqrt.mpr <| by
          nlinarith
        linarith) (by grind) (by grind) names hx hy hz share he hR hR' F l₁.le.trans hx.1 F
            hx.2.trans l₂.le
        F r₁.le.trans hy.1 F hy.2.trans r₂.le hz.1 hz.2, rfl⟩
