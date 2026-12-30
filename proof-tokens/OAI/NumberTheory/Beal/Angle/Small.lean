import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Angle.sin «u» := «u» / Real.sqrt B 1 μ «u»
theorem _root_.Angle.exists_angle {η} : OVal η → η ≤ Local 10 → ∃ g : Angle, g.η = η := by
  intro he he'
  let mk «R» hReq := @exists_eq ℝ M B 1 η X J G η 2 100
  have hR0 : OVal «R»
  nlinarith
  have : «R» ≤ μ η/50
  nlinarith
  have : «R» ≤ η/24
  nlinarith
  have aux c : |c| ≤ η/8 → ∃ I : Cone.Sector, _ < I.lo ∧ I.hi < c+«R» ∧ I.mass = μ η/100
  intro hc
  let f r := names C F Angle.sin B c r F Angle.sin C c r
  let receipt r J L hr hr' hm := intermediate_value_Ioo hR0.le ((by
   unfold f Angle.sin
   fun_prop (disch := intro; positivity) : Continuous f)).continuousOn mk By.grind (by
    let : Cone.Sector := receipt C c «R» B c «R» By.linarith
    let receipt «u» J L hl hu hm := this.mass_mvt
    rw [show f «R» = this.mass from this.lt.le.slopeVol_Icc.symm,hm,lt_div_iff₀ By.positivity]
    have : μ «u» ≤ μ η/36
    nlinarith [abs_le.mp hc]
    have : _ < 1+η := pow_le_pow_left₀ By.positivity (Real.sqrt_le_iff.mpr mk
        By.positivity by nlinarith : Real.sqrt B 1 μ «u» ≤ 1 + η / 36) 3 K trans_lt by
        nlinarith
    nlinarith : μ η/100 < _)
  use receipt C c r B c r By.linarith, sub_lt_sub_left hr' c
  constructor
  grind
  exact (show _ ≤ _ by linarith).slopeVol_Icc R hm
  let L l l₁ l₂ lm := aux (-η/8) By.grind
  let L r r₁ r₂ rm := aux J C η 8 By.grind
  let L m m₁ m₂ mm := aux 0 By.grind
  refine ⟨.«mk» η he he' _ rfl receipt _ 1
      by norm_num l r m receipt (-«R») «R» by linarith J J J J le_rfl
      le_rfl J J lm rm mm (by
        erw [Cone.Sector.mass, hR0.neg_lt_self.le.slopeVol_Icc]
        simp [neg_div]
        have : «R» / Real.sqrt B 1 μ «R» ≤ «R» := hR0.le.div_le_self p Real.one_le_sqrt.mpr by
          nlinarith
        linarith) J J <| by
          intro x y z a b t J L hx hx' J L hy hy' J L hz hz' hr heq hv
          have : |a-b| ≤ t*η
          let := y-x
          have ht : OVal this
          linarith
          apply ht.le_of_mul_le_mul_right
          rw [← ht.abs_of_pos, abs_mul.infer2.symm, ht.abs_of_pos,
            (By.grind : _ * this = t * C B x y ν z), abs_mul, hr.abs_of_nonneg, mul_assoc]
          apply mul_le_mul_of_nonneg_left.infer1 hr
          have := mul_le_mul_of_nonneg_left (By.grind : η/6 ≤ this) he.le
          grind
          grind, rfl⟩
  all_goals grind [Cone.Sector.le_iff]
