-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ)  := ∃ z : ℤ, |x - y - 2*z| ≤ ε
def err (n : ℕ)  := (T 2 ℝ ^n)⁻¹
theorem err_nonneg n : Z err n := by unfold err; positivity
theorem err_anti : Antitone err :=
  names _ _ h inv_anti₀ (by positivity) <| pow_le_pow_right₀ (by norm_num) h
theorem two_pow_mul_err_add m n : eK m * err B m n = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  rfl
  norm_num

namespace Near
variable {ε δ x y z}
theorem of_abs : |x - y| ≤ ε → Near ε x y := by
  intro h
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

variable {ι s} {e f g : ι → ℝ}

theorem sum (h : Local i s Near F e i F f i <| g i) :
    Near (∑ i ∈ s, e i) (∑ i ∈ s, f i) <| ∑ i ∈ s, g i := by
  choose! z hz using h
  use ∑ i ∈ s, z i
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs .. |>.trans <| Finset.sum_le_sum hz

theorem sum_budget {n m «k»}: (Local i s Near F err n F f i <| g i) → s.card ≤ eK «k» → «k» + m
    ≤ n →
    Near F err m (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  by
  intro h hcard hcost
  apply Near.sum h |>.mono
  simpa using (mul_le_mul (by exact_mod_cast hcard) F err_anti hcost F err_nonneg _
    <| pow_nonneg (by norm_num) _).trans
    (two_pow_mul_err_add ..).le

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
theorem prod_two_zpow s (e : I → ℤ) : ∏ i ∈ s, T 2 ℝ ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ <| by norm_num]

omit [Fintype I] in
theorem abs_sum_le_two_zpow {s } {f : I → ℝ} {e }
    (h : Local i s |f i| ≤ eK e) {b : ℕ} (hc : s.card ≤ eK b) {m : ℤ} : b + e ≤ m → |∑ i ∈ s, f i|
        ≤ eK m :=
  by
  intro hm
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, eK e := sum_le_sum h
    _ ≤ eK B b e := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ <| by norm_num]
      apply mul_le_mul_of_nonneg_right _ <| zpow_nonneg (by norm_num) _
      exact_mod_cast hc
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm

theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ} : |x| ≤ eK a → |y| ≤ eK b → a+b ≤ c → |x*y|
    ≤ eK c :=
  by
  intro hx hy hc
  simp
  apply le_trans <| mul_le_mul hx hy F abs_nonneg _ <| zpow_nonneg (by norm_num) _
  rw [← zpow_add₀ <| by norm_num]
  apply zpow_le_zpow_right₀ _ hc
  norm_num

theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ eK a :=
  V abs_of_nonneg G zpow_nonneg (by norm_num) _ le

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip («B» L «w» N : ℕ) (d : ℤ) (e : I → ℤ)  :=
  -L*«w»*N ≤ d ∧ «B» * #{i | 2*e i ≤ -L*«w»} ≤ N ∧ d + S i e i ≤ 0
instance («B» L «w» N ) d (e : I → ℤ) : Decidable <| Clip «B» L «w» N d e :=
  inferInstanceAs (Decidable <| _ ∧ _ ∧ _)
theorem Clip.high_bound {«B» L «w» N d } {e : I → ℤ} : Clip «B» L «w» N d e → (Q i -L*«w» ≤ e i) →
    Fintype.card I ≤ N → OVal L → OVal «w» → -2*L*«w»*N ≤ d + S i e i ∧ «B» * #{i | 2*«B»*L*«w»
        ≤ e i} ≤ N :=
  by
  intro h he hc hL hw
  let bit := 2* T «B» ℤ *L*«w»
  have s : S i (if bit ≤ e i then bit else 0) ≤ S i B F e i M L «w»
  apply sum_le_sum
  grind
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show T F Fintype.card I ℤ ≤ N by exact_mod_cast hc) (by
    positivity : Z T L ℤ *«w»)
  constructor
  have hz : Z #{i | bit ≤ e i}*bit
  positivity
  linarith [h.1]
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ <| show OVal 2* T L ℤ *«w» by positivity
  linarith [h.1, h.2.2]

theorem Near.omit_pos {d : ℤ} (hd : OVal d) (v : ℤ) : Near 0 M eK d v 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = u n := ⟨d - 1 |>.toNat, by omega⟩
  use eK n * v
  rw [hn, zpow_add_one₀ <| by norm_num, zpow_natCast]
  grind

omit [Fintype I] in
theorem Near.omit_pos_sum s (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * v i) <| ∑ i ∈ s with e i ≤ 0, 2 ^ e i * v i := by
  rw [sum_filter]
  nth_rw 1 [(by simp : T 0 ℝ = ∑ _i ∈ s, 0)]
  apply Near.sum
  grind [Near.refl, Near.omit_pos]

theorem factor_bounds («B» «C» L «w»: ℕ) (hB: OVal «B») (hL: 8*«B»*B «C» 2 ≤ L) (e v: I →
    ℤ) x: |x| ≤ eK M «C» «w» → (Q j |v j| ≤ eK M «C» «w») → Fintype.card I ≤ eK M «C» «w» → x
    = S j 2 ^ e j * T F v j ℝ →
    |∑ j with 2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ eK C u M T «C» ℤ  «w» M M M 2 «B»  B «C» 2  «w» ∧
    |∑ j with ¬2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ eK u M T «C» ℤ  «w» := by
  intro hx hv hc he
  have hL'  := by exact_mod_cast Nat.mul_le_mul_right «w» hL
  have hB' : T «C» ℤ *«w» ≤ «B»*B «C» 2*«w»
  rw [← one_mul T «C» ℤ]
  gcongr <;> omega
  have low :
      |∑ j with 2*e j ≤ -L*«w», 2 ^ e j * T F v j ℝ|
        ≤ eK (-M M M 2  T «B» ℤ   B «C» 2  «w»)
  apply abs_sum_le_two_zpow (e := -3*«B»*B «C» 2*«w»)
  intro j hj
  apply abs_mul_le_two <| abs_two_zpow_le _
  rw [zpow_natCast]
  exact_mod_cast hv j
  grind
  apply card_filter_le .. |>.trans
  simpa
  grind
  constructor
  apply le_trans low <| zpow_le_zpow_right₀ (by norm_num) _
  linarith [show Z «C»*«w» by positivity]
  rw [← sum_filter_add_sum_filter_not univ (2*e · ≤ -L*«w»)] at he
  rw [← sub_eq_of_eq_add' he, zpow_add_one₀ <| by norm_num, mul_two]
  exact abs_sub .. |>.trans <| add_le_add hx <| low.trans <| zpow_le_zpow_right₀ (by norm_num)
    <| (neg_nonpos.mpr <| by positivity).trans <| by positivity

/-- Combined numerical clipping lemma. -/
theorem clip_prod [DecidableEq I] {«J» : I → Type} [Q i Fintype <| «J» i] «B» «C» L «w» N d
    (e v : (i : I) → «J» i → ℤ) (x : I → ℝ) : OVal «B» → OVal «w» → 8*«B»*B «C» 2 ≤ L → d ≤ 0 →
        Fintype.card I ≤ N → (Q i Fintype.card F «J» i ≤ eK M «C» «w») → (Q i |x i|
            ≤ eK M «C» «w») →
        (R i j |v i j| ≤ eK M «C» «w») → (Q i x i = S j 2 ^ e i j * T G v i j ℝ) →
            Near F err M M «C» «w» N
      (eK d * ∏ i, x i) (∑ j : Q i «J» i with Clip «B» L «w» N d ν i e i <| j i,
        eK (d + S i e i F j i) * ∏ i, v i F j i) := by
  have auxLemma' n : err n = eK (- T n ℤ)
  rw [err, zpow_neg, zpow_natCast]
  have auxLemma [DecidableEq I] {«J» : I → Type} [Q i Fintype <| «J» i]
    (f : (i : I) → «J» i → ℝ) (low : (i : I) → «J» i → Prop) [Q i DecidablePred <| low i]
    (omitSet : Finset I → Prop) [DecidablePred omitSet] a «fee»
    (hlo : Q i |∑ j with low i j, f i j| ≤ eK C a «fee»)
    (hrest : Q i |∑ j with ¬low i j, f i j| ≤ eK a) (b : ℤ)
    (hcost : Q «S» omitSet «S» → Fintype.card I * u a - S.card * «fee» ≤ b) :
    |∑ j : Q i «J» i with omitSet {i | low i <| j i}, ∏ i, f i F j i| ≤ eK b
  let L (j : Q i «J» i) : Finset I := {i | low i <| j i}
  rw [← sum_fiberwise_of_maps_to
    <| by intro j hj; exact mem_filter.mpr mk F mem_univ _ mem_filter.mp hj |>.2]
  apply abs_sum_le_two_zpow
  intro «S» hS
  have hs := mem_filter.mp hS |>.2
  rw [show (univ.filter ν j omitSet <| L j).filter (L · = «S») =
      univ.filter (L · = «S») by ext ; simp; intro h; rwa [h]]
  apply le_trans _ <| zpow_le_zpow_right₀ (by norm_num) (by
    simpa using by
      linarith [hcost «S» hs] : S i (a - if i ∈ «S» then «fee» else 0) ≤ b - Fintype.card I)
  rw [← (by
    simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, L] :
      ∏ i, ∑ j with low i j ↔ i ∈ «S», f i j =
        ∑ j with L j = «S», ∏ i, f ..), ← prod_two_zpow]
  apply le_trans (map_prod absHom (∑ j with low .. ↔ · ∈ «S», f ..) _).le
  apply prod_le_prod₀ μ _ _ abs_nonneg _
  intro i _
  by_cases hi : i ∈ «S»
  simpa [hi, absHom] using hlo i
  simpa [hi, absHom] using hrest i
  simpa using card_le_card <| filter_subset omitSet univ
  omega
  intro hB hw hL hd hI hJ hx hv he
  let keep («S» : Finset I) := -L*«w»*N ≤ d ∧ «B»*S.card ≤ N
  let good (j : Q i «J» i) := keep {i | 2*e i F j i ≤ -L*«w»}
  have z := Near.omit_pos_sum F univ.filter good
    (ν j d + S i e i F j i) ν j ∏ i, v i F j i
  rw [filter_filter] at z
  rw [← add_zero <| err _]
  refine Near.trans J <| by simpa only [Clip, good, keep, and_assoc] using z
  let f i j  := 2 ^ e i j * T G v i j ℝ
  have ce (j : Q i «J» i) :
      eK (d + S i e i F j i) * ∏ i, v i F j i = eK d * ∏ i, f i F j i
  simp only [f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
    zpow_add₀ (by norm_num : T 2 ℝ ≠ 0), mul_assoc]
  apply Near.of_abs
  simp_rw [ce, ← mul_sum, he, Fintype.prod_sum, ← mul_sub]
  rw [← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, auxLemma']
  apply abs_mul_le_two F abs_two_zpow_le _ _ <| le_of_eq <| add_sub_cancel ..
  have factors i := factor_bounds «B» «C» L «w» hB hL _ _ _ F hx i F hv i F hJ i <| he i
  apply auxLemma f _ (¬keep ·) _ _ (ν i factors i |>.1) ν i factors i |>.2
  intro «S» hS
  have c:= mul_le_mul_of_nonneg_right (by exact_mod_cast hI: T F Fintype.card I ℤ ≤ N)
      <| show Z u u M T «C» ℤ «w» by positivity
  have p := mul_le_mul_of_nonneg_right (show T 1 ℤ ≤ «w» by omega) <| show Z T N ℤ by positivity
  push_cast
  by_cases deep : -L*«w»*N ≤ d
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (not_le.mp ν h hS mk deep h).le :
    T N ℤ ≤ «B»*S.card) <| show Z B T «C» ℤ  2*«w» by positivity]
  have h  := by
    exact_mod_cast Nat.mul_le_mul_right N <| Nat.mul_le_mul_right «w» <| Nat.mul_le_mul_right _ (by
      omega : 2 ≤ 8*«B») |>.trans hL
  linarith [show Z S.card* 2*«B»*B «C» 2*«w» by positivity]
