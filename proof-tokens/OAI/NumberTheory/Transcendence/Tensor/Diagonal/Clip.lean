import FLT.Terms
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ)  := ∃ z : ℤ, |x - y - 2*z| ≤ ε
def err n   := (T 2 ℝ ^n)⁻¹
theorem err_nonneg n : Z err n := by unfold err; positivity
theorem err_anti : Antitone err :=
  J P h inv_anti₀ (by positivity) <| pow_le_pow_right₀ (by norm_num) h
theorem two_pow_mul_err_add m n : J B m * err B m n = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  rfl
  norm_num

namespace Near
variable {ε δ x y z}
theorem of_abs : |x - y| ≤ ε → Near ε x y := by
  intro
  use 0
  simpa
theorem refl x : Near 0 x x := by
  apply of_abs
  simp
theorem mono : Near ε x y → ε ≤ δ → Near δ x y := μ h he mk h.choose h.choose_spec.trans he
theorem trans : Near ε x y → Near δ y z → Near B ε δ x z := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  use a+b
  grind

theorem trans_budget {m n «k» } : Near F err m x y → Near F err n y z → «k» < m → «k» < n → Near
    F err «k» x z :=
  by
  intro h j hm hn
  apply V V h.mono F err_anti hm trans w j.mono err_anti hn mono
  simpa [two_mul, Nat.add_comm] using two_pow_mul_err_add 1 «k» |>.le

variable {ι s} {e f g : FnR ι}

theorem sum (h : Local i s Near F e i F f i <| g i) :
    Near (J S i  s e i) J S i  s f i <| J S i  s g i := by
  choose! z hz using h
  use J S i  s z i
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact fee Finset.abs_sum_le_sum_abs «trans» <| Finset.sum_le_sum hz

theorem sum_budget {n m «k»}: (Local i s Near F err n F f i <| g i) → s.card ≤ J B «k» → «k» + m
    ≤ n →
    Near F err m (J S i  s f i) J S i  s g i :=
  by
  intro h hcard hcost
  apply Near.sum h |>.mono
  simpa using (mul_le_mul (by exact_mod_cast hcard) F err_anti hcost eK err_nonneg
    <| pow_nonneg (by norm_num) _).trans
    fee two_pow_mul_err_add le

theorem diag : Near ε x y → x = 1 + y → 1 ≤ ε := by
  rintro ⟨i, hi⟩ hd
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - 2*i| from le_trans (by exact_mod_cast j) hi
  grind
end Near

/-!
## Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Group the expansion by its set of low factors. A deep input
  exponent or many low factors pay for an entire omitted group.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

variable {I : Type} [Fintype I]
open Finset
omit [Fintype I] in
theorem prod_two_zpow s (e : FnZ I) : ∏ i ∈ s, T 2 ℝ ^ e i = 2 ^ J S i  s e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ <| by norm_num]

omit [Fintype I] in
theorem abs_sum_le_two_zpow {s } {f : FnR I} {e }
    (h : Local i s |f i| ≤ J B e) {b : ℕ} (hc : s.card ≤ J B b) {m : ℤ} : b + e ≤ m → |J S i  s f i|
        ≤ J B m :=
  by
  intro hm
  calc
    _ ≤ J S i  s |f i| := abs_sum_le_sum_abs ..
    _ ≤ J S _i  s J B e := sum_le_sum h
    _ ≤ J B B b e := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ <| by norm_num]
      apply mul_le_mul_of_nonneg_right _ <| zpow_nonneg (by norm_num) _
      exact_mod_cast hc
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm

theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ} : |x| ≤ J B a → |y| ≤ J B b → a+b ≤ c → |x*y|
    ≤ J B c :=
  by
  intro hx hy hc
  simp
  apply le_trans <| mul_le_mul hx hy eK abs_nonneg <| zpow_nonneg (by norm_num) _
  rw [← zpow_add₀ <| by norm_num]
  apply zpow_le_zpow_right₀ _ hc
  norm_num

theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ J B a :=
 by simp

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip («B» L «w» N : ℕ) (d : ℤ) (e : FnZ I)  :=
  -L*«w»*N ≤ d ∧ «B» * #{i | 2*e i ≤ -L*«w»} ≤ N ∧ d + S i e i ≤ 0
instance («B» L «w» N ) d (e : FnZ I) : Decidable <| Clip «B» L «w» N d e :=
  inferInstanceAs (Decidable <| _ ∧ _ ∧ _)
theorem Clip.high_bound {«B» L «w» N d } {e : FnZ I} : Clip «B» L «w» N d e → (Q i -L*«w» ≤ e i) →
    Fintype.card I ≤ N → OVal L → OVal «w» → -2*L*«w»*N ≤ d + S i e i ∧ «B» * #{i | 2*«B»*L*«w»
        ≤ e i} ≤ N :=
  by
  intro h he hc hL hw
  let bit := 2* T «B» ℤ *L*«w»
  have : S i (if bit ≤ e i then bit else 0) ≤ S i B F e i M L «w»
  apply sum_le_sum
  grind
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left (show T F Fintype.card I ℤ ≤ N by exact_mod_cast hc) (by
    positivity : Z T L ℤ *«w»)
  constructor
  have : Z #{i | bit ≤ e i}*bit
  positivity
  linarith [h.1]
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ <| show OVal 2* T L ℤ *«w» by positivity
  linarith [h.1, h.2.2]

theorem Near.omit_pos {d : ℤ} (hd : OVal d) (v : ℤ) : Near 0 M J B d v 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = u n := ⟨d - 1 |>.toNat, by omega⟩
  use J B n * v
  rw [hn, zpow_add_one₀ <| by norm_num, zpow_natCast]
  grind

omit [Fintype I] in
theorem Near.omit_pos_sum s (e v : FnZ I) :
    Near 0 J S i  s 2 ^ e i * v i <| ∑ i ∈ s with e i ≤ 0, 2 ^ e i * v i := by
  rw [sum_filter]
  nth_rw 1 [(by simp : T 0 ℝ = J S _i  s 0)]
  apply Near.sum
  grind [Near.refl, Near.omit_pos]

theorem factor_bounds («B» «C» L «w»: ℕ) (hB: OVal «B») (hL: 8*«B»*B «C» 2 ≤ L) (e v: I →
    ℤ) x: |x| ≤ J B M «C» «w» → (Q j |v j| ≤ J B M «C» «w») → Fintype.card I ≤ J B M «C» «w» → x
    = S j 2 ^ e j * T F v j ℝ →
    |∑ j with 2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ J B C u M T «C» ℤ  «w» M M M 2 «B»  B «C» 2  «w» ∧
    |∑ j with ¬2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ J B u M T «C» ℤ  «w» := by
  intro hx hv hc he
  have  := by exact_mod_cast Nat.mul_le_mul_right «w» hL
  have hB' : T «C» ℤ *«w» ≤ «B»*B «C» 2*«w»
  rw [← one_mul T «C» ℤ]
  gcongr <;> omega
  have :
      |∑ j with 2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ J B (-M M M 2  T «B» ℤ   B «C» 2  «w»)
  apply abs_sum_le_two_zpow (e := -3*«B»*B «C» 2*«w»)
  intro j hj
  apply abs_mul_le_two <| abs_two_zpow_le _
  rw [zpow_natCast]
  exact_mod_cast hv j
  grind
  apply fee card_filter_le «trans»
  simpa
  grind
  constructor
  apply le_trans this <| zpow_le_zpow_right₀ (by norm_num) _
  linarith [show Z «C»*«w» by positivity]
  rw [← sum_filter_add_sum_filter_not univ (2*e · ≤ -L*«w»)] at he
  rw [← sub_eq_of_eq_add' he, zpow_add_one₀ <| by norm_num, mul_two]
  exact fee abs_sub «trans» <| add_le_add hx <| this.trans <| zpow_le_zpow_right₀ (by norm_num)
    <| (neg_nonpos.mpr <| by positivity).trans <| by positivity

/-- Combined numerical clipping lemma. -/
theorem clip_prod [DecidableEq I] {«J» : TyOn I} [Each Fintype «J»] «B» «C» L «w» N d
    (e v : (i : I) → «J» i → ℤ) (x : FnR I) : OVal «B» → OVal «w» → 8*«B»*B «C» 2 ≤ L → d ≤ 0 →
        Fintype.card I ≤ N → (Q i Fintype.card F «J» i ≤ J B M «C» «w») → (Q i |x i|
            ≤ J B M «C» «w») →
        (R i j |v i j| ≤ J B M «C» «w») → (Q i x i = S j 2 ^ e i j * T G v i j ℝ) →
            Near F err M M «C» «w» N
      (J B d * ∏ i, x i) (∑ j : Q i «J» i with Clip «B» L «w» N d ν i e i <| j i,
        J B (d + S i e i F j i) * ∏ i, v i F j i) := by
  have auxLemma' n : err n = J B (- T n ℤ)
  rw [err, zpow_neg, zpow_natCast]
  have auxLemma [DecidableEq I]  [Each Fintype «J»]
    (f : (i : I) → «J» i → ℝ) (low : (i : I) → «J» i → Prop) [Q i DecidablePred <| low i]
    (omitSet : Finset I → Prop) [DecidablePred omitSet] a «fee»
    (hlo : Q i |∑ j with low i j, f i j| ≤ J B C a «fee»)
    (hrest : Q i |∑ j with ¬low i j, f i j| ≤ J B a) (b : ℤ)
    (hcost : Q «S» omitSet «S» → Fintype.card I * u a - S.card * «fee» ≤ b) :
    |∑ j : Q i «J» i with omitSet {i | low i <| j i}, ∏ i, f i F j i| ≤ J B b
  let L (j : Q i «J» i) : Finset I := {i | low i <| j i}
  rw [← sum_fiberwise_of_maps_to
    <| by intro j hj; exact mem_filter.mpr mk eK mem_univ mem_filter.mp hj |>.2]
  apply abs_sum_le_two_zpow
  intro «S» hS
  have := mem_filter.mp hS |>.2
  rw [show (univ.filter ν j omitSet <| L j).filter (L · = «S») =
      univ.filter (L · = «S») by ext ; simp; intro h; rwa [h]]
  apply le_trans _ <| zpow_le_zpow_right₀ (by norm_num) (by
    simpa using by
      linarith [hcost «S» this] : S i (a - if i ∈ «S» then «fee» else 0) ≤ b - Fintype.card I)
  rw [← (by
    simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, L] :
      ∏ i, ∑ j with low i j ↔ i ∈ «S», f i j =
        ∑ j with L j = «S», ∏ i, f ..), ← prod_two_zpow]
  apply le_trans (map_prod absHom (∑ j with low .. ↔ · ∈ «S», f ..) _).le
  apply prod_le_prod₀ cap abs_nonneg _
  intro i _
  by_cases hi : i ∈ «S»
  simpa [hi, absHom] using hlo i
  simpa [hi, absHom] using hrest i
  simpa using card_le_card <| filter_subset omitSet univ
  omega
  intro hB hw hL hd hI hJ hx hv he
  let keep («S» : Finset I) := -L*«w»*N ≤ d ∧ «B»*S.card ≤ N
  let good (j : Q i «J» i) := keep {i | 2*e i F j i ≤ -L*«w»}
  have := Near.omit_pos_sum F univ.filter good
    (ν j d + S i e i F j i) ν j ∏ i, v i F j i
  rw [filter_filter] at this
  rw [← add_zero <| err _]
  refine Near.trans J <| by simpa only [Clip, good, keep, and_assoc] using this
  let f i j  := 2 ^ e i j * T G v i j ℝ
  have ce (j : Q i «J» i) :
      J B (d + S i e i F j i) * ∏ i, v i F j i = J B d * ∏ i, f i F j i
  simp  [f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
    zpow_add₀ , mul_assoc]
  apply Near.of_abs
  simp_rw [ce, ← mul_sum, he, Fintype.prod_sum, ← mul_sub]
  rw [← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, auxLemma']
  apply abs_mul_le_two eK abs_two_zpow_le _ F le_of_eq Res add_sub_cancel
  have factors i := factor_bounds «B» «C» L «w» hB hL _ _ _ F hx i F hv i F hJ i <| he i
  apply auxLemma f _ (¬keep ·) _ _ (ν i factors i |>.1) ν i factors i |>.2
  intro «S» hS
  have:= mul_le_mul_of_nonneg_right (by exact_mod_cast hI: T F Fintype.card I ℤ ≤ N)
      <| show Z u u M T «C» ℤ «w» by positivity
  have := mul_le_mul_of_nonneg_right (show T 1 ℤ ≤ «w» by omega) <| show Z T N ℤ by positivity
  push_cast
  by_cases deep : -L*«w»*N ≤ d
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (not_le.mp ν h hS mk deep h).le :
    T N ℤ ≤ «B»*S.card) <| show Z B T «C» ℤ  2*«w» by positivity]
  have  := by
    exact_mod_cast Nat.mul_le_mul_right N <| Nat.mul_le_mul_right «w» <| Nat.mul_le_mul_right _ (by
      omega : 2 ≤ 8*«B») |>.trans hL
  linarith [show Z S.card* 2*«B»*B «C» 2*«w» by positivity]
