-- Revised for ShortFLT9 (from Endgame.lean).
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import Factor

/-! Adapted from OpenAI via ShortFLT9 and the source-token entries. Use the two
p-adic square roots for the height estimate, followed by one three-gap sieve. -/
noncomputable section
set_option maxRecDepth 5000

theorem flt_of_global (global : Nat.Primes.shapeLocal.Global) : FermatLastTheorem := by
  refine FermatLastTheorem.of_odd_primes fun p hp ho => ?_
  rcases (by grind [hp.two_le] : p = 3 ∨ 5 ≤ p) with rfl | h
  exact fermatLastTheoremThree
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun x y z hx hy _ hg eq => ?_
  have cop : x.Coprime y := Nat.coprime_of_dvd fun q hq qa qb => hq.not_dvd_one <| hg ▸
    Finset.dvd_gcd_iff.mpr (by simp [qa, qb, hq.dvd_of_dvd_pow <|
      eq ▸ dvd_add (dvd_pow qa hp.ne_zero) (dvd_pow qb hp.ne_zero)])
  replace hx := hx.pos_of_ne_zero
  replace hy := hy.pos_of_ne_zero
  have small : z ^ p < 2 ^ 75 := by
    let expense := Real.log 2 + Max.max 0 (Real.log 4.001 + Real.cyclicBudget) + Real.log 2
    have auxLemma l U : l.fiber_ν (U ^ p) = 0 ∨ 5 ≤ Nat.Primes.fiber_ν l (U ^ p)
    simp [Nat.Primes.fiber_ν, hp.ne_zero]
    norm_cast
    exact
      Classical.or_iff_not_imp_left.mpr fun hn =>
        h.trans hn.pos_of_ne_zero.le_mul_of_pos_right.infer1
    symm at eq
    by_contra! ge
    let U := x ^ p
    let V := y ^ p
    let T := z ^ p
    have hu : 0 < U := hx.pow_pos.infer1
    have hv : 0 < V := hy.pow_pos.infer1
    change T = U + V at eq
    have upper : Real.log (√U + √V) ≤ (Real.log 2 + Real.log T) / 2 := by
      rw [← Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
        ← Real.log_sqrt (by positivity), eq, Nat.cast_add]
      apply Real.log_le_log (by positivity) Real.le_sqrt_of_sq_le.infer1
      linarith [sq_nonneg <| √U - √V, U.cast_nonneg.sq_sqrt, V.cast_nonneg.sq_sqrt]
    let X := U
    let Y := -(V : ℤ)
    have low : 75 * Real.log 2 ≤ Real.log T := by
      simpa [Real.log_pow] using
        Real.log_le_log (pow_pos two_pos 75) (by exact_mod_cast ge : (2 : ℝ) ^ 75 ≤ T)
    have hT := T.hasPrimeSumFactorization
    have h2 := Cyclic.HasPrimeSum.two
    have :
      Cyclic.HasPrimeSum (fun l => 0.5507 * l.fiber_ν T - if l.val = 2 then 1 else 0)
        (0.5507 * Real.log T - Real.log 2)
    use hT.fin.mul_right.infer1.sub h2.fin
    rw [hT.eq.symm, h2.eq.symm]
    simp only [Function.primeSum, sub_mul, mul_assoc, mul_finsum, Nat.Primes.fiber_ν]
    exact finsum_sub_distrib (hT.fin.mul_left.infer1.mul_right _) h2.fin.mul_left.infer1
    have estimate : 0.5507 * Real.log T ≤ (Real.log 2 + Real.log T) / 2 + expense
    rw [show expense = _ from rfl, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← this.eq]
    refine global X Y _ _ (by omega) (by omega) this.fin (by simpa [Y] using upper) ?_
      (by linarith [low, Real.log_two_gt_d9])
    intro l
    have nc {n : ℕ} (hn : n ≠ 0) :
      Real.JExact (n : l.val.PadicAlgCl) (l.fiber_ν n) <| l.fiber_ν n - 1
    rw [Nat.Primes.fiber_ν, Nat.factorization_def _ l.property]
    use hn.vExactNatCast
    generalize hm : multiplicity l.val n = m
    let ⟨k, hk⟩ := hm ▸ pow_multiplicity_dvd l.val n
    rw [hk, Nat.cast_mul, Nat.cast_pow]
    have : Real.JExact (l.val : l.val.PadicAlgCl) 1 <| 1 - 1
    simpa using Real.JBound.natCast l.val |>.exact Nat.VExact.self
    have :=
      this.pow_loss m |>.bound.mul_loss <| (Real.JBound.natCast k).mono le_rfl <| by norm_num
    simpa using this.der
    have pay U (hu : 0 < U ^ p) :=
      let r := l.fiber_ν (U ^ p)
      let this := nc hu.ne'
      And.intro this
        (by
          rcases auxLemma l U with e | large
          simpa [r, e] using Real.JBound.natCast.infer1.exact this.val
          grind [this.mono] : Real.JExact (↑(U ^ p)) r (r - r / 4))
    have hx := pay x hu
    have hy := And.intro (pay y hv).1.neg (pay y hv).2.neg
    have hm := auxLemma l z
    have cop : Min.min (l.fiber_ν U) (l.fiber_ν V) = 0
    unfold Nat.Primes.fiber_ν
    rw [Nat.cast_min.infer2.symm]
    exact (by simp [← Nat.factorization_gcd hu.ne' hv.ne', show U.gcd V = 1 from cop.pow.infer2] :
        ((U.factorization ⊓ V.factorization) l.val : ℝ) = 0)
    have ht := nc (n := T) (by omega)
    nth_rw 1 [eq] at ht
    rw [Nat.cast_add, sub_neg_eq_add.infer2.symm] at ht
    let gain b := Real.shapeScore (Bool.weightLog b) 1 <| 4 / 5
    have hgain : 2 * 0.5507 ≤ gain Bool.true + gain Bool.false := by
      have he : 0.84089 ≤ Real.exp (-(Real.log 2 / 2) / 2) := by
        apply (pow_le_pow_iff_left₀ (by norm_num) Real.exp_pos.infer1.le (Nat.succ_ne_zero 3)).mp
        rw [Real.exp_natCast_mul.infer2.symm, show (4:ℕ) * (-(Real.log 2/2)/2)
            = -Real.log 2 by ring,
            Real.exp_neg, Real.exp_log two_pos]
        norm_num
      have a := Real.le_sqrt_of_sq_le (show 1.38563^2 ≤ 2 * (4/5*(2-4/5)) by norm_num)
      rw [Real.sqrt_mul (by norm_num)] at a
      simp only [gain, Real.shapeScore, Bool.weightLog, q, ite_true, Bool.false_eq_true, ite_false,
        neg_zero, zero_div, Real.exp_zero, one_mul, mul_one]
      linear_combination 2 * a + 2 * mul_le_mul he a (by norm_num) Real.exp_pos.infer1.le
    simp only [X, Y, Int.cast_neg, Int.cast_natCast]
    clear * - hx hy cop hm ht hgain
    generalize (U : l.val.PadicAlgCl) = X, -(V : l.val.PadicAlgCl) = Y, l.fiber_ν T = t,
      l.fiber_ν U = x, l.fiber_ν V = y at *
    constructor
    have : Antitone fun x : ℝ => (l.val : ℝ) ^ (-x) := fun _ _ le =>
      Real.rpow_le_rpow_of_exponent_le (mod_cast l.property.one_le) le.neg_le_neg
    rw [hx.1.val, hy.1.val, this.map_min.symm, cop]
    simp
    intro r hr
    rcases hm with h0 | hm
    have H {r} (hr : r ^ 2 = X / Y) : Nat.Primes.shapeLocal l r (-l.val.wild)
    have :=
      (hr ▸ Real.JExact.mul_loss (hx.2.mono (by grind)) (hy.2.inv.mono <| by grind) :
            Real.JExact (r ^ 2) _ <| x - y - (x + y) / 4).of_sq (b := Nat.wild l.val)
        Nat.VExact.two
    rw [sub_sub.infer3] at this
    refine .inactive this rfl (by grind) ?_
    rw [hr, div_sub_one hy.1.val.ne, div_eq_mul_inv]
    convert ht.val.mul hy.1.val.inv using 1
    grind
    refine ⟨_, _, H hr, H (by grind), ?_⟩
    grind [Nat.wild]
    let z := t - 4 * l.val.wild
    have : 0 ≤ z := by grind [Nat.wild]
    have good b r (hr : Real.JExact (r - b.ε) (t - l.val.wild) (t - l.val.wild - 1)) :
      Nat.Primes.shapeLocal l r (2 * l.val.vf b + z * gain b)
    · refine
        Nat.Primes.shapeLocal.active b z (z * (4 / 5)) hr ?_ ?_ ?_ (by positivity) (by grind) ?_
      all_goals
        try
          solve
          | grind [Nat.wild, Nat.shapeDepth, Nat.vf]
      nth_rw 2 [← mul_one z]
      erw [LE.le.shapeScore_scale _ _ _ this]
    have : Nat.VExact l.val _ l.val.wild := Nat.VExact.two
    · rcases
        (by   have := ht.mul_loss <| hy.1.inv.mono (by linarith)
              rw [div_eq_mul_inv.infer2.symm, sub_div, div_self hy.1.val.ne,
                (by
                  by_contra h
                  have := hx.1.val.add_of_lt hy.1.val.neg.bound (by grind)
                  rw [sub_eq_add_neg.infer2.symm] at this
                  grind [ht.val.unique this] : y = 0)] at this
              grind : Real.JExact (r ^ 2 - 1) t _).peel_sq_one this (by grind)
          (by grind) with this | this
      refine
        ⟨_, _, good Bool.true r this,
          good Bool.false _ <| by simpa [Bool.ε, sub_eq_add_neg, add_comm] using this.neg, ?_⟩
      swap
      refine
        ⟨_, _, good Bool.false r <| by simpa [Bool.ε],
          good Bool.true _ <| by simpa [Bool.ε, sub_eq_add_neg, add_comm] using this.neg, ?_⟩
      all_goals
        have := hgain.mul_le_mul_of_nonneg_left ‹0 ≤ z›
        simp [Nat.vf, z, Nat.wild] at this ⊢
        split_ifs at this ⊢
        all_goals linarith
    have exp_le : expense ≤ 2.283 := by
      have hl := Real.log_le_sub_one_of_pos (show 0 < 4.001 / 2^2 by norm_num)
      rw [Real.log_div (by norm_num) (pow_ne_zero 2 two_ne_zero), Real.log_pow] at hl
      norm_num [expense, Real.cyclicBudget, q, max_def] at hl ⊢
      split <;> linarith only [hl, Real.log_two_lt_d9]
    linarith only [estimate, exp_le, low, Real.log_two_gt_d9]
  exact no_small_fermat hx hy hp h eq small cop.pow.infer2
