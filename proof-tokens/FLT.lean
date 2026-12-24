import OAI.M31
import OAI.M38
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.M41
noncomputable section
section
/-! An elementary sieve for the remaining small solutions of Fermat's equation. -/

/-- For prime exponents at least 11, a single auxiliary prime suffices. -/
def _root_.Nat.index' : FnN ℕ
  | 11 => 86
  | 13 | 19 | 31 => 10
  | 17 | 71 => 8
  | 37 | 43 | 67 | 73 => 4
  | 47 | 59 => 14
  | 61 => 16
  | _ => 2

/- Any two of the four auxiliary primes have product greater than 1680. -/

/- The five linear factors have distinct projective roots modulo 101.
Expressing their slopes as small rational numbers makes all factors
smaller than 101^5 in absolute value for |a|, |b| below 32768. -/
end

-- Revised for ShortFLT9 (from Endgame.lean).
-- See FLT/Terms.lean for the complete term abbreviation key.

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- Fermat's Last Theorem for all natural exponents greater than two. -/
theorem _root_.fermatLastTheorem : FermatLastTheorem := by
  apply FermatLastTheorem.of_odd_primes
  intro «p» hp ho
  rcases (by
    have := hp.two_le
    grind : «p» = 3 ∨ 5 ≤ «p») with rfl | h
  exact fermatLastTheoremThree
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro x y z hx hy _ hg eq
  have cop : x.Coprime y
  apply Nat.coprime_of_dvd
  intro q hq qa qb
  exact hq.not_dvd_one <| hg ▸ by
    rw [Finset.dvd_gcd_iff]
    simp [qa,qb,hq.dvd_of_dvd_pow <| eq ▸ dvd_add G dvd_pow qa hp.ne_zero G dvd_pow qb hp.ne_zero]
  replace hx := hx.pos_of_ne_zero
  replace hy := hy.pos_of_ne_zero
  have global := w Cyclic.localBridge.global_of_spectral
      Spectral.inequality (by
    constructor
    intro crossing
    have h :=
        @PatchImpliesCompression.assemblyStep ⟨names «M» _ _ ⟨PanelChecker.cert F
            Nat.nameScheme «M» Res Nat.sumScheme⟩⟩
            HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep F
            CrossingImpliesPatch.assemblyStep crossing
    let mk ta a := @CompressionImpliesPhaseA.assemblyStep
        SparseGenus.assemblyStep ⟨Separator.Fast.meso⟩ h
    let mk tb b := Recut.assemblyStep h
    let mk s hs := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.exists_large G Max.max ta tb
    let mk ha hb := max_le_iff.mp hs
    let receipt «F» hF hdiag :=
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.assemblyStep s
    let mk A receipt As Af f := a s ha «F» hF
    let mk «B» receipt Bs Bf g := b s hb A As Af
    let mk x hx := hdiag «B» Bs Bf
    let mk i hi := V f x trans F g x
    simp [hx] at hi
    have hi : |1 - 2*(i : ℝ)| < 1 := by linarith
    norm_cast at hi
    grind)
  have small : z^«p» < J B 75 := by
    let expense := Real.log 2 + Max.max 0 (Real.log 4.001 + Real.cyclicBudget 2) + Real.log 2
    have auxLemma l U :
      l.fiber_ν J G U «p» = 0 ∨ 5 ≤ Nat.Primes.fiber_ν l J G U «p»
    simp [Nat.Primes.fiber_ν, Nat.factorization_pow,hp.ne_zero]
    norm_cast
    exact Classical.or_iff_not_imp_left.mpr ν hn h.trans F hn.pos_of_ne_zero.le_mul_of_pos_right _
    symm at eq
    by_contra! ge
    let U := x^«p»
    let «V» := y^«p»
    let «T» := z^«p»
    have hu : OVal U := hx.pow_pos _
    have hv : OVal «V» := hy.pow_pos _
    change «T» = U + «V» at eq
    have upper : Real.log (√U + √«V») ≤ (Real.log 2 + Real.log «T»)/2
    rw [← Real.log_mul (by norm_num) <| by
        positivity, ← Real.log_sqrt <| by positivity, eq, Nat.cast_add]
    apply Real.log_le_log _ Res Real.le_sqrt_of_sq_le
    positivity
    linarith  [sq_nonneg <| √U - √«V»,
      U.cast_nonneg.sq_sqrt, «V».cast_nonneg.sq_sqrt]
    let «X» : ℤ := U
    let Y  := - T «V» ℤ
    have := Real.log_le_log (by positivity) <| show T 2 ℝ ^75 ≤ «T» by exact_mod_cast ge
    rw [Real.log_pow] at this
    norm_num at this
    have hT := «T».hasPrimeSumFactorization
    have h2 := Cyclic.HasPrimeSum.two
    have : Cyclic.HasPrimeSum (ν l 0.5507 * l.fiber_ν «T» - if l.val = 2 then 1 else 0) (0.5507 *
        Real.log «T» -
        Real.log 2)
    use (hT.fin.mul_right _).sub h2.fin
    rw [← hT.eq, ← h2.eq]
    simp only [Function.primeSum, sub_mul, mul_assoc, mul_finsum, Nat.Primes.fiber_ν]
    exact finsum_sub_distrib ((hT.fin.mul_left _).mul_right _) <| h2.fin.mul_left _
    have : 0.5507 * Real.log «T» ≤ (Real.log 2 + Real.log «T»)/2 + expense
    unfold expense
    rw [ ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← this.eq]
    refine global «X» Y 2 _ _ (by omega) (by omega) (by norm_num) le_rfl this.fin J J
      <| by linarith  [this, Real.log_two_gt_d9]
    simpa [«X», Y] using upper
    intro l
    have nc {n : ℕ} (hn : n ≠ 0) :
      Real.JExact T n l.val.PadicAlgCl F l.fiber_ν n <| l.fiber_ν n - 1
    rw [Nat.Primes.fiber_ν, Nat.factorization_def _ l.property]
    use hn.vExactNatCast
    generalize hm : padicValNat .. = m
    let mk «k» hk  := hm ▸ pow_padicValNat_dvd
    rw [hk, Nat.cast_mul, Nat.cast_pow]
    have : Real.JExact T l.val l.val.PadicAlgCl 1 <| 1-1
    simp
    exact Real.JBound.natCast l.val |>.exact Nat.VExact.self
    have := this.pow_loss m |>.bound.mul_loss <| (Real.JBound.natCast «k»).mono le_rfl <| by
      norm_num
    simpa using this.der
    have pay U (hu : OVal J G U «p») :=
      let r := l.fiber_ν J G U «p»
      let this := nc hu.ne'
      And.intro this (by
        rcases auxLemma l U with e | large
        simpa [r,e] using (Real.JBound.natCast _).exact this.val
        grind [this.mono] : Real.JExact T ↑J G U «p» l.val.PadicAlgCl r C r J C r 4)
    have hx := pay x hu
    have hy := And.intro (pay y hv).1.neg (pay y hv).2.neg
    have hm := auxLemma l z
    have cop : Min.min (l.fiber_ν U) (l.fiber_ν «V») = 0
    unfold Nat.Primes.fiber_ν
    rw [← Nat.cast_min]
    change T F (U.factorization ⊓ V.factorization) l.val ℝ = 0
    simp [← Nat.factorization_gcd hu.ne' hv.ne', show U.gcd «V» = 1 from cop.pow .. ]
    have ht := nc (n:=«T») (by omega)
    nth_rw 1 [eq] at ht
    rw [Nat.cast_add, ← sub_neg_eq_add] at ht
    let gain b := Real.shapeScore 2 F Bool.weightLog b 1 <| 4/5
    have hgain : 2 * 0.5507 ≤ gain Bool.true + gain Bool.false := by
      have := Real.le_sqrt_of_sq_le <| show 1.38563^2 ≤ 2 * M J C 4 5  C 2  J C 4 5 by norm_num
      simp at this
      have := mul_le_mul (by
        apply pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 4 ≠ 0) |>.mp
        rw [← Real.exp_nat_mul, show (4:) * (-J C F Real.log 2  2/2) = -Real.log 2 by ring,
            Real.exp_neg, Real.exp_log <| by norm_num]
        norm_num : 0.84089 ≤ Real.exp _) this (by norm_num) <| by positivity
      simp [gain, Real.shapeScore, Bool.weightLog]
      grind
    simp only [«X»,Y, Int.cast_neg, Int.cast_natCast]
    clear * - hx hy cop hm ht hgain
    generalize T U l.val.PadicAlgCl = «X», -T «V» l.val.PadicAlgCl = Y, l.fiber_ν «T» = t,
        l.fiber_ν U = x, l.fiber_ν «V» = y at *
    constructor
    have : Antitone fun x : ℝ => T l.val ℝ ^(-x) :=
      J P le Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast l.property.one_le)
          le.neg_le_neg
    rw [hx.1.val, hy.1.val, ← this.map_min, cop]
    simp
    intro r hr
    rcases hm with h0 | hm
    have H {r} (hr : r ^ 2 = «X» / Y) : Nat.Primes.shapeLocal l 2 r (-l.val.wild)
    have := (by
      rw [hr]
      exact Real.JExact.mul_loss (hx.2.mono <| by grind) <| hy.2.inv.mono <| by
        grind : Real.JExact J G r 2 _ <| x-y - B x y/4).of_sq (b := Nat.wild l.val) Nat.VExact.two
    rw [sub_sub ..] at this
    refine .inactive this rfl J
    grind
    refine ⟨_, _, H hr, H <| by grind, J⟩
    grind [Nat.wild]
    -- X and Y are units here.
    let z := t - 4*l.val.wild
    have : Z z
    grind [Nat.wild]
    have good b r (hr : Real.JExact C r b.ε C t l.val.wild C C t l.val.wild 1) :
        Nat.Primes.shapeLocal l 2 r (2*l.val.vf b + z*gain b)
    · refine Nat.Primes.shapeLocal.active b z M z J C 4 5 hr J J J (by positivity) (by grind) J
      all_goals try solve | grind [Nat.wild,Nat.shapeDepth,Nat.vf]
      nth_rw 2 [← mul_one z]
      rw [LE.le.shapeScore_scale 2 _ _ _ this]
    have : Nat.VExact l.val _ l.val.wild := Nat.VExact.two
    · rcases (by
        have := ht.mul_loss <| hy.1.inv.mono <| by linarith
        rw [← div_eq_mul_inv, sub_div, div_self hy.1.val.ne, (by
        by_contra h
        have := hx.1.val.add_of_lt hy.1.val.neg.bound (by grind : x < y)
        rw [← sub_eq_add_neg] at this
        grind [ht.val.unique this] : y = 0)] at this
        grind : Real.JExact (r ^ 2 - 1) t _).peel_sq_one this (by grind [Nat.wild]) (by
            grind [Nat.wild]) with this | this
      refine ⟨_, _, good Bool.true r this,
        good Bool.false _ <| by simpa [Bool.ε, sub_eq_add_neg, add_comm] using this.neg, J⟩
      swap
      refine ⟨_, _, good Bool.false r <| by simpa [Bool.ε] ,
        good Bool.true _ <| by simpa [Bool.ε, sub_eq_add_neg, add_comm] using this.neg, J⟩
      all_goals
        have := hgain.mul_le_mul_of_nonneg_left ‹Z z›
        simp [Nat.vf]
        grind [Nat.wild]
    grind [(by
      have := Real.log_le_sub_one_of_pos <| show OVal 4.001 / J B 2 by norm_num
      rw [Real.log_div (by positivity) <| by positivity, Real.log_pow] at this
      norm_num [expense, Real.cyclicBudget]
      grind [Real.log_two_lt_d9] : expense ≤ 2.283), Real.log_two_gt_d9]
  have xz : x < z
  apply p.lt_of_pow_lt_pow_left'
  grind
  have yz : y < z
  apply p.lt_of_pow_lt_pow_left'
  grind
  let test «p» n := let q := u M «p» n
                  q.Prime ∧ (∀ a : Fin q, u J G a.val «p»^n % q = 1 → a.val = 0)
  have aux n : test «p» n → let q := u M «p» n; q ∣ x ∨ q ∣ y ∨ q ∣ z := by
    intro ⟨hq,test⟩ q
    let : Fact _ := .«mk» hq
    by_contra! h
    simp only [← ZMod.natCast_eq_zero_iff] at h
    let receipt hx hy hz := h
    apply hx.div_ne_zero hy
    apply V ZMod.val_eq_zero _ mp
    let := ZMod q
    apply test mk _ ZMod.val_lt <| T x this / T y this
    rw [← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
    refine congrArg ZMod.val (J) R ZMod.val_one _
    rw [div_pow, div_add_one F hy.pow_ne_zero «p»]
    norm_cast
    rw [eq]
    push_cast
    rw [← div_pow, ← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one F hz.div_ne_zero hy
  by_cases «p» = 5
  · subst «p»
    have : z < 32768 := lt_of_pow_lt_pow_left' 5 <| small.trans_le <| by decide
    have : ¬(101 ∣ x ∧ 101 ∣ y) := by
      rintro ⟨a,b⟩
      have := Nat.dvd_gcd a b
      grind
    have : T x ℤ ^5 + T y ℤ ^5 = T z ℤ ^5 := by linarith
    have ff {a b z } : b < a → -32768 < b → a < 32768 → a^5-b^5=z^5 → 101 ∣ z → ¬(101 ∣ a
        ∧ 101 ∣ b) → False :=
      by
      intro hab hb ha eq hz cop
      have roots : a = 24504 ∧ b = 7111 ∨ a = -7111 ∧ b = -24504 := by
        have h : 101^5 ∣ a^5-b^5 := eq.symm ▸ hz.pow_dvd_pow_of_dvd _
        have hp : Prime T 101 ℤ
        decide
        have : 101^5 ∣ B M 1 a M J M 1 b * B M 7111 a M J M 24504 b * B M 24504 a M J M 7111 b *
            B M 6657 a   M 64081 b * B M 64081 a   M 6657 b
        convert dvd_add F h.dvd_mul_of_dvd_right 74331945498931848 G dvd_mul_right _ (a * b * (a -
            b) * (35318763 * (a - b)^2 - 179390396 * a * b)) using 1
        ring
        have sep {a b : ℤ} : 101^5 ∣ a*b → 101^5 ∣ a ∨ 101^5 ∣ b ∨ 101 ∣ a ∧ 101 ∣
            b := by
          intro h
          by_cases ha : 101 ∣ a
          by_cases hb : 101 ∣ b
          tauto
          left
          exact hp.pow_dvd_of_dvd_mul_right 5 hb h
          exact .inr F Or.inl W hp.pow_dvd_of_dvd_mul_left 5 ha h
        have det {x y «u» v: ℤ}: 101 ∣ x*a+y*b → 101 ∣ «u»*a+v*b → ¬
            101 ∣ x*v-«u»*y →
            False :=
          by
          intro h «k» det
          apply cop
          constructor <;> refine V hp.dvd_mul.mp J resolve_left det
          convert dvd_sub F h.dvd_mul_of_dvd_right v F «k».dvd_mul_of_dvd_right y
          ring
          convert dvd_sub F «k».dvd_mul_of_dvd_right x F h.dvd_mul_of_dvd_right «u»
          ring
        repeat' rcases sep this with this|this|this
        all_goals try
          let mk «k» hk := this
          clear * - hab hb ha hk
          have : «k» = 0 := by grind
          grind
        all_goals
          try simp only [hp.dvd_mul] at this
          obtain ⟨left,right⟩ := this
          repeat' refine Or.elim left J J <;> clear left <;> intro left
          all_goals exact (det left right <| by decide).elim
      have : ∀ i : ZMod 11, i^5 ≠ 24504^5 - 7111^5 := by decide
      apply this z
      rw [← Int.cast_pow, ← eq]
      rcases roots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
    rcases aux 20 <| by decide +kernel with h|h|h
    · apply @ff z y x <;> omega
    · apply @ff z x y <;> omega
    · apply @ff x J M T y ℤ z <;> first | omega | grind
  by_cases «p» = 7
  · subst «p»
    have : z < 1681 := lt_of_pow_lt_pow_left' 7 <| small.trans_le <| by decide
    have := aux 4 <| by decide
    have := aux 10 <| by decide
    have := aux 16 <| by decide
    have := aux 70 <| by decide +kernel
    omega
  have tab : ∀ i : Fin 75, 8 ≤ i.val → i.val.Prime →
      let «p» := i.val
      test «p» p.index' ∧ J B 75 ≤ (u M «p» p.index')^«p» := by decide +kernel
  let mk hq hb := tab ⟨«p»,by
    by_contra! h'
    exact small.not_ge F V h'.pow_le_pow_right (by decide) trans G Nat.pow_le_pow_left (by omega)
        «p»⟩ (by
    grind) hp
  have : z < u M «p» p.index' := p.lt_of_pow_lt_pow_left' F small.trans_le hb
  rcases aux p.index' hq with h|h|h <;>
    have := Nat.le_of_dvd (by omega) h <;> omega
