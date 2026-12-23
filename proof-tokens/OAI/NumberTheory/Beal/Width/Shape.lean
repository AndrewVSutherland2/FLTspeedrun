-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Width.Sphere
import OAI.NumberTheory.Beal.Packet
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators
/-! ### Projecting the candidate set -/

section Project
open scoped Classical
section
variable {«X» Y : Type} [Fintype «X»] [Nonempty «X»] [Fintype Y]
def miss (p : «X» → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) F Classical.propDecidable _ 0 1

/-- Centered collision kernel. -/
def ker (x y : Y)  := (if x = y then T F Fintype.card Y ℝ else 0) - 1
theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  simp [Fintype.expect_eq_sum_div_card, ker, Finset.sum_sub_distrib]

theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → «X» → Y)
    (h : R x z x ≠ z → 𝔼 i, ker G p i x G p i z = 0) :
    E i 𝔼 y, miss F p i y ≤ Fintype.card Y / Fintype.card «X» := by
  have auxLemma (p : «X» → Y) : 𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker F p x F p z
  have auxLemma (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z
  have : Nonempty Y := .intro x
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left <| Finset.mem_univ _,
    mul_div_cancel_right₀ _ <| by positivity]
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker F p x y) ^ 2 := by
      apply Finset.expect_le_expect
      intro y _
      unfold miss
      split
      exact sq_nonneg _
      rename_i h
      have hn x : p x ≠ y := (h ⟨x, ·⟩)
      simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      simp [Finset.expect_comm, auxLemma]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty <| by
    apply (Finset.expect_le_expect μ i _ auxLemma _).trans
    rw [Finset.expect_comm]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ <| by positivity
    rw [Fintype.sum_eq_single x μ z hz h x z <| Ne.symm hz]
    simp [ker]

omit [Fintype «X»] [Nonempty «X»] in
theorem exists_pair [AddCommGroup Y] {p : «X» → Y} (h : 𝔼 y, miss p y < 1 / 2)
    z : ∃ x y, p x - p y = z := by
  obtain  := Finset.exists_lt_of_expect_lt Finset.univ_nonempty (by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv F Equiv.addLeft z (miss p <| z + ·) _ k rfl]
    exact add_lt_add h h |>.trans_eq <| add_halves _ : 𝔼 y, B Res miss G miss p y < 1)
  grind [miss]
end

theorem matrix_project {«X» «F» } [Fintype «X»] [Nonempty «X»] [Field «F»] [Fintype «F»]
    {q d } (v : «X» → Fin q → «F») : Function.Injective v → ∃ «M» : Matrix F Fin d ..,
      𝔼 y, miss («M» *ᵥ v ·) y ≤ Fintype.card «F» ^ d / Fintype.card «X» := by
  have auxLemma {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : Q y E j Q i g B i j - f B i j = g i - f i + y) : 𝔼 i, ker F f i F g i = 0
  have e y : 𝔼 i, ker F f i B F g i y = 𝔼 i, ker F f i F g i
  obtain ⟨j, hj⟩ := h y
  apply Fintype.expect_equiv <| Equiv.addRight j
  intro i
  simp  [ker, (by
    rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm] : f i = g i + y ↔ f
      _ = g _)]; rfl
  rw [← Fintype.expect_const (ι := Y) <| 𝔼 i, ker ..,
    ← Finset.expect_congr rfl μ y _ e y, Finset.expect_comm]
  have a i : 𝔼 y, ker _ B F g i y = 0 :=
    (Fintype.expect_equiv F Equiv.addLeft _ _ _ k rfl).trans <| expect_ker <| f i
  simp_rw [a, Fintype.expect_const]
  intro hv
  rw [show T F Fintype.card «F» ℝ ^ d = Fintype.card (Fin d → «F») by simp]
  apply exists_projection
  intro x z h
  apply auxLemma
  obtain ⟨j, hj⟩ := Function.ne_iff.mp <| hv.ne h.symm
  intro y
  let «T»  := of μ i j' if j' = j then y i / (v z j - v x j) else 0
  use «T»
  intro
  simp  [← mulVec_sub]
  rw [add_mulVec, (by
    funext i
    simpa [mulVec,dotProduct,«T»] using div_mul_cancel₀ _ <| sub_ne_zero.mpr hj: «T» *ᵥ
        (v z - v x) =
      y)]
end Project

/-! ### Auxiliary prime -/

variable {K : Type} [Field K] [NumberField K]
local notation "L" => finrank ℚ K
local notation "ΣK" => K →+* ℂ
section
/-- Residue field. -/
def «Res» (v : FinPlace K)  := 𝓞 K ⧸ v.asIdeal

namespace «Res»
variable (v : FinPlace K)
instance : Field <| «Res» v := Ideal.Quotient.field _
instance : Fintype <| «Res» v := @Fintype.ofFinite _ <| Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
theorem card : Fintype.card F «Res» v = Ideal.absNorm v.asIdeal :=
  Nat.card_eq_fintype_card (α := «Res» v).symm
def red : 𝓞 K →+* «Res» v := Ideal.Quotient.mk v.asIdeal
theorem red_surjective : Function.Surjective <| red v := Ideal.Quotient.mk_surjective
theorem red_eq_zero {x } : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem
end «Res»
end

section
variable (v : FinPlace K)
/-- Width at the auxiliary prime. -/
def start := log w Fintype.card «Res» v / M 2 L
theorem start_pow : exp F start v ^ M 2 L = Fintype.card F «Res» v := by
  have he : OVal L := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ <| by positivity,
    exp_log <| by positivity]
end

theorem choose_prime {D : ℕ} (hD : OVal D) {«P» : ℝ → Prop} (h : tail t atTop «P» t) :
    E v T D F 𝓞 K ∉ v.asIdeal ∧ «P» w exp start v := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt <| t ^ M 2 L
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes <| u B D N
  have : Fact p.Prime := .«mk» hp'
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine receipt v J ht _ J
  simpa [v.natCast_mem] using ν h by
    apply Nat.le_of_dvd hD h |>.not_gt
    omega
  have le : N ≤ Fintype.card F «Res» v
  rw [Res.card, v.absNorm_eq, hv]
  exact show N ≤ p by omega |>.trans <| Nat.le_self_pow (by have := v.f_pos; omega) p
  by_contra! h
  have hv := pow_le_pow_left₀ V exp_pos _ le h.le <| 2 * L
  rw [start_pow] at hv
  exact hN.not_ge <| (by exact_mod_cast le : T N ℝ ≤ Fintype.card _).trans hv

theorem vanish_short {v } {x : 𝓞 K} (hx : Res.red v x = 0)
    {r } : (∀ σ : ΣK, ‖σ x‖ ≤ r) → r < exp F start v ^ 2 → x = 0 := by
  intro h hr
  by_contra hne
  suffices T F Ideal.absNorm v.asIdeal ℝ < Ideal.absNorm v.asIdeal from lt_irrefl _ this
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd w abs_pos.mpr Algebra.norm_ne_zero_iff.mpr hne
        <| by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr <| Ideal.absNorm_dvd_norm_of_mem <| Res.red_eq_zero v |>.mp hx
    _ = ‖algebraMap ℚ ℂ <| Algebra.norm ℚ T x K‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ L := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      apply (Finset.prod_le_prod₀ (μ _ _ norm_nonneg _) μ σ _ h σ.toRingHom).trans_eq
      simp
    _ < (exp _ ^ 2) ^ L :=
      pow_lt_pow_left₀ hr w V norm_nonneg _ trans h Classical.ofNonempty Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

/-! ### Candidates -/

variable {q : ℕ}
/-- Embedding on integers. -/
def embO (σ : ΣK) : 𝓞 K →+* ℂ := σ.comp <| algebraMap ..
/-- Mean-square size with margin. -/
def power («B» : ℝ) (x : Fin q → 𝓞 K)  :=
  𝔼 i, 𝔼 σ , (1 + (‖embO σ <| x i‖ + «B») ^ 2)

/-- Coordinate size. -/
def Small («C» : ℝ) (x : Fin q → 𝓞 K)  := Q i Q σ ‖embO σ <| x i‖ ≤ «C»
omit [NumberField K] in
theorem Small.sub {«C» } {x y : Fin q → 𝓞 K} : Small «C» x → Small «C» y → Small M 2 «C» C x y := by
  intro hx hy i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact norm_sub_le .. |>.trans <| add_le_add Res hx <| hy ..

theorem small_of_ms {«W» } (hW: Z «W») {x: Fin q → 𝓞 K}: ms x ≤ «W» ^ 2 → Small («W» * √ M q L) x :=
  by
  intro hx i σ
  have hq := i.pos
  have he : OVal L := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ <| by positivity] at hx
  apply le_of_sq_le_sq _ <| by positivity
  rw [mul_pow, sq_sqrt <| by positivity]
  apply le_trans _ hx
  exact (Finset.single_le_sum (f := (‖· <| x i‖ ^ 2)) (μ _ _ sq_nonneg _)
    <| Finset.mem_univ σ).trans <| Finset.single_le_sum (f := (∑ τ : ΣK, ‖τ <| x ·‖ ^ 2))
    (μ _ _ Finset.sum_nonneg μ _ _ sq_nonneg _) <| Finset.mem_univ i

theorem power_bound [NeZero q] {«C» «B» } (hB : Z «B») {x : Fin q → 𝓞 K} : Small «C» x → power «B» x
    ≤ ms x + (1 + «B» ^ 2 + 2 * «C» * «B») :=
  by
  intro h
  calc
    _ ≤ 𝔼 i, 𝔼 σ , (‖embO σ _‖ ^ 2 + (1 + «B» ^ 2 + 2 * «C» * «B»)) := by
      refine Finset.expect_le_expect μ i _ Finset.expect_le_expect μ σ _ J
      linarith  [mul_le_mul_of_nonneg_right G h i σ hB]
    _ = _ := by simp  [Finset.expect_add_distrib, Fintype.expect_const]; rfl

structure Candidates (v : FinPlace K) «B» «L» «W» «C» q d where
  «X» : Type
  [fin : Fintype «X»]
  vec : «X» ↪ Fin q → 𝓞 K
  size : «L» * T w Fintype.card «Res» v ℝ ^ d ≤ Fintype.card «X»
  small x : Small «C» <| vec x
  bound x : power «B» F vec x ≤ «W» ^ 2
attribute [instance] Candidates.fin
theorem exists_candidates {D: ℕ} (hD: OVal D) {«B» «L» ε}: Z «B» → Z «L» → OVal ε →
    E v T D F 𝓞 K ∉ v.asIdeal ∧
    E «C» Z «C» ∧ 2 * «C» < exp F start v ^ 2 ∧
    E «k» OVal «k» ∧
      Nonempty (Candidates v «B» «L» M w exp start v F exp B F sphereTerm K ε «C» M 2 «k» «k») := by
  let localVal := 1 + «B» ^ 2
  have auxLemma {A A' } (hA : OVal A) (h : A < A') («B» «C» : ℝ) :
    tail t atTop M t A ^ 2 + B localVal M M 2 M t «C» «B» ≤ M t A' ^ 2
  have hp := sub_pos.mpr <| pow_lt_pow_left₀ h hA.le two_ne_zero
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop <| B localVal M M 2 «C» «B» / (A' ^ 2 - A ^ 2)] with t ht h
  linarith  [mul_le_mul_of_nonneg_left (div_le_iff₀ hp |>.mp h) <| zero_le_one.trans ht,
    le_mul_of_one_le_left (show Z localVal by positivity) ht]
  intro hB hL hε
  obtain ⟨«k», hk, hs⟩ := exists_sphere_block K F half_pos hε hL
  let A := exp <| sphereTerm K + ε / 2
  let «C» := A * √ M (2 * «k» : ) L
  obtain ⟨v, hv, ht, he, «S», hS, hms⟩ := choose_prime (K := K) hD
    <| V eventually_gt_atTop M 2 «C» and <| auxLemma F exp_pos _ (exp_lt_exp.mpr <| by linarith :
        A
      < exp B F sphereTerm K ε) .. |>.and hs
  let t := exp <| start v
  have hsmall x (hx : x ∈ «S») : Small M t «C» x
  simpa only [ mul_assoc] using small_of_ms (by positivity) <| hms x hx
  refine ⟨v, hv, t * «C», by positivity, J, «k», hk, J⟩
  simpa [mul_left_comm, pow_two] using mul_lt_mul_of_pos_left ht <| exp_pos _
  have : NeZero <| 2 * «k» := ⟨by positivity⟩
  exact ⟨«S»,
      Function.Embedding.subtype _,
      by rw [Fintype.card_coe, ← start_pow]; exact hS.le,
      ν x hsmall _ x.2,
      ν x X power_bound hB G hsmall _ x.2 trans
        <| add_le_add_left G hms _ x.2 _ |>.trans he⟩

section
variable {v : FinPlace K} {«B» «L» «W» «C» d}
theorem Candidates.repeatBlock (s : Candidates v «B» «L» «W» «C» q d)
    (hL: 1 ≤ «L») {m } (hm : OVal m) : Nonempty <| Candidates v «B» «L» «W» «C» M m q <| m * d := by
  let e : Fin _ ≃ Fin m × Fin q := finProdFinEquiv.symm
  let «u» (x : Fin m → s.X) i := s.vec F x (e i).1 (e i).2
  refine .intro ⟨_, mk «u» by
    intro x y h
    funext j
    apply s.vec.injective
    funext «k»
    simpa [«u»] using congrFun h <| e.symm (j, «k»), J, μ x i s.small _ _, J⟩
  rw [mul_comm m d, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right G le_self_pow₀ hL hm.ne' <| by positivity).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg F zero_le_one.trans hL <| by positivity) s.size _
  intro x
  have : NeZero m := .«mk» hm.ne'
  calc
    _ = 𝔼 j, power .. := by
      unfold power
      rw [← Finset.expect_product' (ι := Fin m)]
      exact Fintype.expect_equiv e _ _ k rfl
    _ ≤ _ := Finset.expect_le Finset.univ_nonempty μ _ _ s.bound _

/-- Short vectors representing every target after matrix and reduction. -/
theorem Candidates.encode: Candidates v «B» «L» «W» «C» q d → Z «B» → 2 < «L» → Z «C» → 2 * «C»
    < exp
    F start v ^ 2 → ∃ («T» : Matrix ..)
      (f : (Fin d → «Res» v) → Fin q → 𝓞 K),
      (Q y «T» *ᵥ (Res.red v <| f y ·) = y) ∧
      (Q y Small M 2 «C» <| f y) ∧
      𝔼 y, power «B» F f y ≤ (1 + 3 * «L»⁻¹) * «W» ^ 2 := by
  intro s hB hL hC hshort
  have  := Fintype.card_pos_iff.mp
    <| Nat.cast_pos.mp <| lt_of_lt_of_le (by positivity) s.size
  obtain ⟨«T», h⟩ := matrix_project  _ <| by
    intro x y h
    refine s.vec.injective <| funext ν i sub_eq_zero.mp <| vanish_short J
      (s.small x |>.sub F s.small y i) hshort
    simp
    exact sub_eq_zero.mpr <| congrFun h i
  let «P» (x : Fin q → 𝓞 K) := «T» *ᵥ ν i Res.red v <| x i
  let p x := «P» <| s.vec x
  have hm : 𝔼 y, miss .. ≤ «L»⁻¹ := h.trans <| by
    rw [← one_div, div_le_div_iff₀ (by positivity) <| two_pos.trans hL, one_mul, mul_comm]
    exact s.size
  have e y :
      E z «P» z = y ∧ Small M 2 «C» z ∧ power «B» z ≤ B 1 M 3 G miss p y * «W» ^ 2
  unfold miss
  split
  rename_i hy
  obtain ⟨x, rfl⟩ := hy
  use s.vec x, rfl, μ i σ s.small .. |>.trans <| le_mul_of_one_le_left hC one_le_two
  simpa using s.bound x
  obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt <| by
    rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL) y
  refine ⟨_, J, s.small a |>.sub <| s.small b, J⟩
  simp  [«P», p, Pi.sub_apply, map_sub, ← mulVec_sub]
  rfl
  let localVal := s.vec b
  let localVal' := s.vec a
  have hLocal : power «B» C localVal' localVal ≤ 2 * (power «B» localVal' + power «B» localVal)
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  refine Finset.expect_le_expect μ i _ Finset.expect_le_expect μ σ _ J
  linarith  [pow_le_pow_left₀ (by positivity) (by
    linarith [norm_sub_le G embO σ F localVal' i <| embO σ <| localVal i] :
        ‖embO σ _ - embO σ _‖ + «B» ≤ ‖embO σ <|
      localVal' i‖ + «B» + (‖embO σ <| localVal i‖ + «B»)) 2 |>.trans add_sq_le]
  apply hLocal.trans
  linarith  [s.bound a, s.bound b]
  choose f hf hsmall hpow using e
  use «T», f, hf, hsmall, (Finset.expect_le_expect μ y _ hpow y).trans J
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr
end

/-! ### Shape and existence -/

variable {v : FinPlace K} {D}
/-- Initial leaf and pre-matrix data. -/
structure Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  «M» : Matrix ..
  sig : (Fin d → «Res» v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v F («M» *ᵥ sig x) i = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : T D F 𝓞 K ^ 2 ∣ («M» *ᵥ x) i - x i

namespace Shape
variable («S» : Shape v D q)
def leaf : Leaf K q := .«mk» _ S.sig
theorem width : OVal q → S.leaf.width = start v := by
  intro hq
  have hd  := Nat.pos_of_mul_pos_left <| S.len ▸ hq
  change log (Fintype.card <| Fin S.d → «Res» v) / M q L = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start, show T q ℝ = 2 * S.d by
    exact_mod_cast S.len]
  field_simp

structure Bounds «B» ε «C»  where
  mat i : Small «C» <| S.M i
  signal x : Small «C» <| S.sig x
  power_le : 𝔼 x, power «B» F S.sig x ≤ exp (start v + sphereTerm K + ε) ^ 2
end Shape

/-- Shapes in every positive multiple of a certain block length, with a fixed
auxiliary prime and uniform bounds on entries. -/
theorem exists_shapes (hD : OVal D) {«B» ε } : Z «B» → OVal ε → ∃ (v : FinPlace K) («C» : ℝ), Z «C»
    ∧ E b OVal b ∧
      Q m OVal m → ∃ «S» : Shape v D <| m * b, S.Bounds «B» ε «C» := by
  intro hB hε
  obtain ⟨«L», hL, hLe⟩ : E «L» 2 < «L» ∧ 1 + 3 * «L»⁻¹ ≤ exp ε
  obtain ⟨«L», hL⟩ := exists_gt <| max 2 <| 3 / C F exp ε 1
  obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
  use «L», h₂
  rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ <| two_pos.trans h₂, mul_comm]
  exact V div_lt_iff₀ w sub_pos.mpr one_lt_exp_iff.mpr hε mp h₃ |>.le
  obtain ⟨v, hv, «C», hC, hshort, «k», hk, ⟨s⟩⟩ :=
    exists_candidates (K := K) hD hB V two_pos.trans hL le <| half_pos hε
  let localVal := T D F 𝓞 K ^ 2
  obtain ⟨«R», hR⟩ : E «C» ∀ {q d } («T» : Matrix F Fin d ..),
    E «M» (Q i Small «C» <| «M» i) ∧ (R x i localVal ∣ («M» *ᵥ x) i - x i) ∧
      ∀ x (i : Fin q), Res.red v F («M» *ᵥ x) i =
        if hv : i.val < d then («T» *ᵥ (Res.red v <| x ·)) ⟨i, hv⟩ else 0
  have hlift y : E z Res.red v z = y ∧ localVal ∣ z
  obtain ⟨a, ha⟩ := Res.red_surjective v _
  exact receipt M _ a (by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ <| pow_ne_zero _ <| mt
    V Res.red_eq_zero v mp hv]) dvd_mul_right ..
  choose f hf hdvd using hlift
  obtain ⟨«C», hC⟩ := Finite.exists_le fun (x : «Res» v × ΣK) => ‖embO x.2 <| f x.1‖
  use 1 + «C», fun {q d} «T» => J
  let I : Matrix F Fin q F Fin q <| 𝓞 K := 1
  let «F» := of μ i j f <| (if hv: (i : Fin q).val < d then «T» ⟨i,hv⟩ j else 0) - Res.red v G I i j
  refine ⟨I + «F», names i j σ J, μ x i J, μ x i J⟩
  simp
  refine norm_add_le .. |>.trans <| add_le_add J <| hC (_, σ)
  simp  [I, Matrix.one_apply]
  split <;> simp
  rw [add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_left]
  simp only [mulVec, dotProduct, «F», of_apply]
  exact Finset.dvd_sum μ j _ dvd_mul_of_dvd_left F hdvd _ _
  simp only [mulVec, dotProduct, Matrix.add_apply, «F», of_apply, map_sum, map_mul, map_add, hf,
    add_sub_cancel]
  by_cases hi : i.val < d <;> simp only [hi, reduceDIte, zero_mul, Finset.sum_const_zero]
  rfl
  use v, max «R» <| 2 * «C», le_max_of_le_right <| by positivity, 2 * «k»
  constructor
  positivity
  intro m hm
  obtain ⟨s'⟩ := s.repeatBlock V one_lt_two.trans hL le hm
  obtain ⟨«T», f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨«M», hM, hdvd, ht⟩ := hR «T»
  use .«mk» _ Res mul_left_comm «M» f μ x i by rw [ht, hf] hdvd
  use names i j σ le_max_of_le_left <| hM .., names x i σ le_max_of_le_right <| hsmall ..,
    hp.trans <| X mul_le_mul_of_nonneg_right hLe F sq_nonneg _ trans_eq J
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  grind
