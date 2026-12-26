module -- Adapted from OpenAI and ShortFLT9.
public import OAI.NumberTheory.Beal.Angle

/-!
## Making small equal-mass sectors

Choose three sectors with slopes centered at `-η/8`, `0` and `η/8`. For each
center, vary the half-width up to `R = (1 + η) * (η^2/100)`. The slope density
near zero ensures that the mass passes through the target value `η^2/100`.

The left and right sectors are at least `η/6` apart. Their centers cancel,
so the mean of any pair of outer slopes lies in the wider middle sector
`[-R, R]`. The same geometry controls how unequally the two slopes can be
weighted while keeping their weighted mean in that middle sector.
-/

public noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone

private def sin (u : ℝ) := u / Real.sqrt (1 + u^2)

variable {η R : ℝ}

/-- On the entire search interval the cubic factor in the density denominator
is less than the enlargement factor. A fourth power avoids estimating
the square root itself. -/
private lemma density_bound {u : ℝ} (he : 0 < η) (hs : η ≤ 1/10)
    (hu : |u| ≤ η/6) : Real.sqrt (1 + u^2)^3 < 1 + η := by
  have small : η/6 ≤ 1 :=
    (div_le_self he.le (by norm_num : (1:ℝ) ≤ 6)).trans (hs.trans (by norm_num))
  have sq : u^2 ≤ η/6 := by
    rw [← sq_abs]
    exact (sq_le (abs_nonneg u) (hu.trans small)).trans hu
  have ht : 1 ≤ Real.sqrt (1 + u^2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (1 + u^2)^(2 * 2) := pow_le_pow_right₀ ht (by decide)
    _ = (1 + u^2)^2 := by rw [pow_mul, Real.sq_sqrt (by positivity)]
    _ = 1 + (u^2 + u^2 + (u^2)^2) := by grind only
    _ ≤ 1 + (η/6 + η/6 + η/6) := add_le_add_right
      (add_le_add (add_le_add sq sq) ((sq_le (sq_nonneg _) (sq.trans small)).trans sq)) 1
    _ = 1 + η/2 := by grind only
    _ < 1 + η := add_lt_add_right (half_lt_self he) 1

-- The whole search interval about η/8 lies between η/12 and η/6.
private lemma inner (h : R ≤ η/24) : η/12 ≤ η/8 - R :=
  (show η/12 = η/8 - η/24 by grind only).trans_le (sub_le_sub_left h _)

private lemma outer (h : R ≤ η/24) : η/8 + R ≤ η/6 :=
  (add_le_add_right h _).trans_eq (by grind only)

/-- A sector of the prescribed mass fits strictly inside the search interval. -/
private lemma interval (he : 0 < η) (hs : η ≤ 1/10)
    (hR : R = (1 + η) * (η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) : ∃ I : Sector, c - R < I.lo ∧ I.hi < c + R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  let f (r : ℝ) := (sin (c + r) - sin (c - r))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  -- At full width the mean value theorem gives the mass as R divided by
  -- the cubic factor at some intermediate slope.
  have high : η^2/100 < f R := by
    let I : Sector := ⟨c - R, c + R, (sub_lt_self _ hR0).trans (lt_add_of_pos_right _ hR0)⟩
    obtain ⟨u, ⟨hl, hu⟩, hm⟩ := I.mass_mvt
    have hm' : f R = I.mass := (Sector.mass_eq I).symm
    rw [hm', hm, lt_div_iff₀ (by positivity)]
    simp only [I] at hl hu ⊢
    have bound : |u| ≤ η/6 := by
      obtain ⟨cl, ch⟩ := abs_le.mp hc
      refine le_trans (abs_le.mpr ⟨?_, hu.trans (add_le_add_left ch R)⟩) (outer hR')
      rw [neg_add, ← sub_eq_add_neg]
      exact (sub_le_sub_right cl R).trans hl
    have h := mul_lt_mul_of_pos_left (density_bound he hs bound)
      (show 0 < η^2/100 by positivity)
    rw [add_sub_sub_cancel, two_mul, mul_add, hR, mul_comm (1 + η)]
    exact add_lt_add h h

  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ := intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c - r, c + r, (sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr)⟩,
    sub_lt_sub_left hr' c, add_lt_add_right hr' c,
    (Sector.mass_eq _).trans hm⟩

-- In the two outer sectors the centers cancel when we add endpoints.
private lemma upper_sum (η R : ℝ) : -η/8 + R + (η/8 + R) = R + R := by
  rw [neg_div, add_add_add_comm, neg_add_cancel, zero_add]

private lemma lower_sum (η R : ℝ) : -η/8 - R + (η/8 - R) = -(R + R) := by
  rw [neg_div, sub_add_sub_comm, neg_add_cancel, zero_sub]

/-- The weighted mean condition forces each weight within `η * r/2` of `r/2`. -/
private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η) (hR : R ≤ η/24) (hR' : R ≤ η^2/24)
    (x₁ : -η/8 - R ≤ x) (x₂ : x ≤ -η/8 + R)
    (y₁ : η/8 - R ≤ y) (y₂ : y ≤ η/8 + R) (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁ + r₂ = r) (hv : r₁ * x + r₂ * y = r * z) :
    r₁ ∈ Set.Icc ((1 - η)/2 * r) ((1 + η)/2 * r) ∧
    r₂ ∈ Set.Icc ((1 - η)/2 * r) ((1 + η)/2 * r) := by
  -- Control the imbalance by comparing the width of the middle sector
  -- with the separation between the two outer sectors.
  have hy : η/6 ≤ y - x := by
    have hx : x ≤ -(η/8 - R) := by
      rw [neg_sub, sub_eq_add_neg, add_comm, ← neg_div]
      exact x₂
    refine le_trans ?_ (sub_le_sub y₁ hx)
    rw [sub_neg_eq_add]
    exact (show η/6 = η/12 + η/12 by grind only).trans_le (add_le_add (inner hR) (inner hR))
  have pos : 0 < y - x := lt_of_lt_of_le (by positivity) hy

  -- The deviation |x + y - 2z| is at most 4R, hence at most η times the gap.
  have key : |r₁ - r₂| ≤ r * η := by
    apply le_of_mul_le_mul_right _ pos
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
    -- Expand the contribution of each weight around the same midpoint.
    have balance (a u v : ℝ) : a * (v - u) = a * (u + v) - 2 * (a * u) := by
      rw [mul_sub, mul_add, two_mul, add_sub_add_left_eq_sub]
    have e : (r₁ - r₂) * (y - x) = r * (x + y - 2 * z) := by
      calc
        _ = r₁ * (y - x) + r₂ * (x - y) := by
          rw [sub_mul, sub_eq_add_neg, ← mul_neg, neg_sub]
        _ = (r₁ + r₂) * (x + y) - 2 * (r₁ * x + r₂ * y) := by
          rw [balance, balance r₂, add_comm y x, sub_add_sub_comm, ← add_mul, ← mul_add]
        _ = _ := by rw [heq, hv, mul_left_comm (2 : ℝ), mul_sub r]
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    have near : |x + y| ≤ R + R := by
      rw [abs_le]
      constructor
      · simpa only [lower_sum] using add_le_add x₁ y₁
      · simpa only [upper_sum] using add_le_add x₂ y₂
    have az : |z| ≤ R := abs_le.mpr ⟨z₁, z₂⟩
    rw [two_mul]
    have doubled := (abs_add_le z z).trans (add_le_add az az)
    refine (abs_sub _ _).trans ((add_le_add near doubled).trans ?_)
    rw [← two_mul, ← two_mul]
    refine le_trans ?_ ηhy
    calc
      _ ≤ 2 * (2 * (η^2/24)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' zero_le_two) zero_le_two
      _ = η * (η/6) := by grind only

  -- Recover either summand from the sum and signed difference.
  have radius {a b : ℝ} (sum : a + b = r) (diff : |a - b| ≤ r * η) :
      a ∈ Set.Icc ((1 - η)/2 * r) ((1 + η)/2 * r) := by
    have center : a = (r + (a - b))/2 := by
      rw [← sum, add_add_sub_cancel, add_self_div_two]
    rw [Set.mem_Icc, div_mul_eq_mul_div, div_mul_eq_mul_div, sub_mul, add_mul, one_mul,
      mul_comm η r, sub_eq_add_neg, center]
    have h := abs_le.mp diff
    exact ⟨div_le_div_of_nonneg_right (add_le_add_right h.1 r) zero_le_two,
      div_le_div_of_nonneg_right (add_le_add_right h.2 r) zero_le_two⟩
  exact ⟨radius heq key, radius ((add_comm _ _).trans heq) (by rw [abs_sub_comm]; exact key)⟩

/-- Assemble equal-mass sectors and their wider middle interval. -/
theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) : ∃ g : Angle, g.η = η := by
  obtain ⟨R, hReq⟩ := @exists_eq ℝ ((1 + η) * (η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have small : η ≤ 1 := he'.trans (by norm_num)
  -- The choice of 24 makes 4R ≤ η · (η/6), as needed in the share estimate.
  have hR' : R ≤ η^2/24 := by
    rw [hReq]
    calc
      _ ≤ 2 * (η^2/48) := mul_le_mul
        ((add_le_add_right small 1).trans_eq one_add_one_eq_two)
        (div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) (by norm_num))
        (by positivity) zero_le_two
      _ = _ := by grind only
  have hR : R ≤ η/24 :=
    hR'.trans (div_le_div_of_nonneg_right (sq_le he.le small) (by positivity))
  have hc : 0 ≤ η/8 := by positivity

  -- The three intervals lie in [-1, 1], and the outer two miss [-R, R].
  have cap : η/8 + R ≤ 1 :=
    (outer hR).trans ((div_le_self he.le (by norm_num)).trans small)
  have gap : R < η/8 - R := hR.trans_lt <|
    (div_lt_div_of_pos_left he (by norm_num) (by norm_num)).trans_le (inner hR)
  have hcNeg : |-η/8| ≤ η/8 := by rw [neg_div, abs_neg, abs_of_nonneg hc]

  obtain ⟨l, l₁, l₂, lm⟩ := interval he he' hReq hR (-η/8) hcNeg
  obtain ⟨r, r₁, r₂, rm⟩ := interval he he' hReq hR (η/8) (abs_of_nonneg hc).le
  obtain ⟨m, m₁, m₂, mm⟩ := interval he he' hReq hR 0 (by rw [abs_zero]; exact hc)

  have hR1 : R ≤ 1 := (le_add_of_nonneg_left hc).trans cap
  have sepL : l.hi < -R := by
    refine l₂.trans ?_
    rw [neg_div, add_comm, ← sub_eq_add_neg, ← neg_sub]
    exact neg_lt_neg gap
  have sepR := gap.trans r₁

  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1, 1, by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R, R, neg_lt_self hR0⟩

    left_le := Sector.le_iff.mpr ⟨by
      refine le_trans ?_ l₁.le
      simpa only [neg_div, neg_add, sub_eq_add_neg] using neg_le_neg cap,
      (sepL.trans (neg_lt_self hR0)).le.trans hR1⟩
    right_le := Sector.le_iff.mpr ⟨(neg_le_neg hR1).trans
      ((neg_lt_self hR0).trans sepR).le, r₂.le.trans cap⟩
    mid_le_wide := Sector.le_iff.mpr ⟨by simpa using m₁.le, by simpa using m₂.le⟩
    wide_le := Sector.le_iff.mpr ⟨neg_le_neg hR1, hR1⟩
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := sepL
    wide_lt_right := sepR
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div, sub_neg_eq_add, add_self_div_two]
      exact div_le_self hR0.le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))
    mean_lo := by
      have h := div_lt_div_of_pos_right (add_lt_add l₁ r₁) zero_lt_two
      simpa only [lower_sum, neg_div 2 (R + R), add_self_div_two] using h
    mean_hi := by
      have h := div_lt_div_of_pos_right (add_lt_add l₂ r₂) zero_lt_two
      simpa only [upper_sum, add_self_div_two] using h
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩

/-- Choose an angle with specified parameter. -/
instance : Nonempty Angle := ((exists_angle (by norm_num : (0:ℝ) < 1/10) le_rfl).nonempty)

end OAI.NumberTheory.Beal.Angle
