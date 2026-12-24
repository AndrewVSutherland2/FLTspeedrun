import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

def _root_.Angle.sin «u» := «u» / Real.sqrt (1+«u»^2)

theorem _root_.Angle.exists_angle {η : ℝ} : OVal η → η ≤ 1/10 → ∃ g : Angle, g.η = η := by
  intro he he'
  let mk «R» hReq := @exists_eq ℝ <| B 1 η*(η^2/100)
  have hR0 : OVal «R»
  nlinarith
  have : «R» ≤ η^2/50
  nlinarith
  have : «R» ≤ η/24
  nlinarith
  have aux c : |c| ≤ η/8 → ∃ I : Cone.Sector, c-«R» < I.lo ∧ I.hi < c+«R» ∧ I.mass = η^2/100
  intro hc
  let f r := (Angle.sin B c r - Angle.sin C c r)/2
  let receipt r ⟨hr, hr'⟩ hm := intermediate_value_Ioo hR0.le ((by
   unfold f Angle.sin
   fun_prop (disch :=
    intro; positivity) : Continuous f)).continuousOn ⟨by simp [f]; positivity, (by
    let : Cone.Sector := receipt C c «R» B c «R» by linarith
    let receipt «u» ⟨hl, hu⟩ hm := this.mass_mvt
    rw [show f «R» = this.mass from this.lt.le.slopeVol_Icc.symm,hm,lt_div_iff₀ <| by positivity]
    have : «u»^2 ≤ η^2/36
    nlinarith [abs_le.mp hc]
    have : Real.sqrt _^3 < 1+η :=
      pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith⟩ : Real.sqrt (1+«u»^2) ≤ 1+η/36) 3 K trans_lt by
        nlinarith
    nlinarith : η^2/100 < f «R»)⟩
  use receipt C c r B c r by linarith, sub_lt_sub_left hr' c
  constructor
  grind
  exact (show C c r ≤ B c r by linarith).slopeVol_Icc R hm
  let mk l receipt l₁ l₂ lm := aux (-η/8) <| by grind
  let mk r receipt r₁ r₂ rm := aux J C η 8 <| by grind
  let mk m receipt m₁ m₂ mm := aux 0 <| by grind
  refine ⟨.«mk» η he he' _ rfl receipt _ 1
      by norm_num l r m receipt (-«R») «R» by linarith J J J J le_rfl
      le_rfl J J lm rm mm (by
        erw [Cone.Sector.mass, hR0.neg_lt_self.le.slopeVol_Icc]
        simp  [ neg_div]
        have : «R» / Real.sqrt (1 + «R»^2) ≤ «R» := hR0.le.div_le_self p Real.one_le_sqrt.mpr by
          nlinarith
        linarith) J J <| by
          intro x y z a b t ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨hz,hz'⟩ hr heq hv
          have : |a-b| ≤ t*η
          let := y-x
          have ht : OVal this
          linarith
          apply ht.le_of_mul_le_mul_right J
          rw [← ht.abs_of_pos, ← abs_mul, ht.abs_of_pos,
            (by grind : C a b*this = t*C B x y   M 2 z), abs_mul, hr.abs_of_nonneg, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hr
          have := mul_le_mul_of_nonneg_left (by linarith : η/6 ≤ this) he.le
          grind
          grind, rfl⟩
  all_goals grind [Cone.Sector.le_iff]
