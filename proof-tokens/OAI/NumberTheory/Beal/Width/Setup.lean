-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Width.Shape
import OAI.NumberTheory.Beal.Width.Laws
import OAI.NumberTheory.Beal.Rate.Tactic
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators
section
open IsDedekindDomain
/-- Prime ideal factorization of the expansion step. -/
structure Low (K : Type) [Field K] [NumberField K] D where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : Q i OVal m i
  factor : Ideal.span {T D F 𝓞 K} = ∏ i, V v i asIdeal ^ m i
attribute [instance] Low.fin
variable {K} [Field K] [NumberField K] {D}

namespace Low
variable (L : Low K D)
section
variable (i : L.ι)
abbrev prime := L.v i |>.asIdeal
abbrev «k» := «Res» <| L.v i
end
abbrev red i : 𝓞 K →+* L.k i := Res.red _
theorem dvd_iff x : T D F 𝓞 K ∣ x ↔ Q i x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  simp
  exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ <| L.inj.ne h).pow

theorem prod_card : ∏ i, Fintype.card F L.k i ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [Res.card, map_pow] using h.symm

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) : E y Q i y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal  L.prime n
    (μ i _ L.v i |>.prime) (fun _ _ _ _ h e => h <| L.inj <| HeightOneSpectrum.ext e)
      (x ·)
  use y, k h _ <| Finset.mem_univ _

theorem exists_uniformizer : E x Q i V L.v i intValuation x = WithZero.exp (-1) := by
  choose x hx using (L.v · |>.intValuation_exists_uniformizer)
  obtain ⟨y, hy⟩ := L.crt ..
  use y
  intro i
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  exact hx i ▸ (L.v i |>.intValuation_le_pow_iff_mem _ 2 |>.mpr <| hy i).trans_lt
    (WithZero.exp_lt_exp.mpr <| by decide)

/-- Wrap multiplier. -/
def δ  := L.exists_uniformizer.choose
section
variable (i) (b : ℕ)
theorem val_delta_pow :
    V L.v i intValuation (L.δ ^ b) = WithZero.exp (- T b ℤ) := by
  simp_all [δ, map_pow, L.exists_uniformizer.choose_spec]

theorem delta_pow_mem : L.δ ^ b ∈ L.prime i ^ b :=
  L.v i |>.intValuation_le_pow_iff_mem .. |>.mp (L.val_delta_pow ..).le
theorem dvd_delta_pow : E b T D F 𝓞 K ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  use b
  exact L.dvd_iff _ |>.mpr ν i Ideal.pow_le_pow_right F h i <| L.delta_pow_mem ..

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def Prefix := 𝓞 K ⧸ L.prime i ^ u b
deriving CommRing
end

instance (i ) b : Finite <| L.Prefix i b :=
  Ideal.finiteQuotientOfFreeOfNeBot _ <| pow_ne_zero _ V L.v i ne_bot
section
variable (i b)
def clip : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _
theorem clip_zero {i b x } : L.clip i b x = 0 ↔ x ∈ L.prime i ^ u b :=
  Ideal.Quotient.eq_zero_iff_mem
theorem prefix_char {i b } : b < 2 * L.m i → T (D ^ 2 : ) G L.Prefix i b = 0 := by
  intro hb
  rw [← map_natCast <| L.clip .., clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  have hd := L.dvd_iff _ |>.mp dvd_rfl i
  exact Ideal.mul_mem_mul hd hd

theorem clip_shift_zero x :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, Res.red_eq_zero]

/-- Insert into last digit: here digit operations are additive. -/
def insertLast : L.k i →+ L.Prefix i b :=
  L.red i |>.toAddMonoidHom.liftOfSurjective F Res.red_surjective _
    ⟨L.clip .. |>.toAddMonoidHom.comp <| AddMonoidHom.mulLeft _,
      k L.clip_shift_zero .. |>.mpr⟩

theorem insertLast_red x :
    L.insertLast i b G L.red i x = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj : Function.Injective <| L.insertLast i b := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := Res.red_surjective _ y
  rw [insertLast_red]
  exact L.clip_shift_zero .. |>.mp
end

/-! ### Low signal -/

def rep i (y : L.k i)  := Res.red_surjective _ y |>.choose
theorem red_rep i y : L.red i G L.rep i y = y :=
  Res.red_surjective .. |>.choose_spec
def table (z : Q i Fin F L.m i → L.k i)  :=
  (L.crt L.m ν i S «k» L.δ ^ k.val * L.rep i G z i «k»).choose

/-- Length of low input for one prime residue. -/
abbrev len (q : ℕ) (i : L.ι)  := L.m i * q

/-- Low digits. -/
abbrev Digits q := Q i Fin G L.len q i → L.k i

variable {q}
def signal (z : L.Digits q) (j : Fin q)  := L.table μ i «k» z i <| finProdFinEquiv («k», j)
theorem signal_lead z (j : Fin q) i :
    L.signal z j -
        S «k» L.δ ^ k.val * L.rep i G z i F finProdFinEquiv («k», j) ∈
      L.prime i ^ L.m i := L.crt .. |>.choose_spec i

theorem log_sum : S i L.m i * log w Nat.card L.k i = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log n) L.prod_card
  simp at h
  rw [Real.log_prod <| by intros; positivity] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h
end Low

structure Setup K [Field K] [NumberField K] D where
  angle : Angle
  q : ℕ
  pos : OVal q
  aux : FinPlace K
  L : Low K D
  «S» : Shape aux D q

local notation "p" => finrank ℚ K
namespace Setup
variable («P» : Setup K D)
instance : NeZero P.q := .«mk» P.pos.ne'
def stage : Stage K P.q := .«mk» P.L.δ P.S.M
def packet {A } : (A → Leaf K P.q) → Packet K P.q A := .«mk» P.angle P.stage
def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q)  := D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q := ⟨l.α × P.L.Digits P.q, ν x P.mix F l.sig x.1 x.2⟩
def leaf : ℕ → Leaf K P.q := Nat.rec P.S.leaf k P.expand
def family : Family K := .«mk» P.q P.angle P.stage P.leaf
theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ n : P.leaf u n = P.expand F P.leaf n := rfl

include «P» in
theorem D_two : T 2 ℝ ≤ D := by exact_mod_cast P.L.gt
include «P» in
def D_pos := two_pos.trans_le P.D_two
theorem width_expand l : V P.expand l width = l.width + log D := by
  have hD := P.D_pos
  rw [Leaf.width, Leaf.width, (by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, (by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← P.L.prod_card, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul] : Nat.card F P.L.Digits P.q =
          (D ^ finrank ℚ K) ^ P.q), Nat.card_eq_fintype_card] : Fintype.card _ = Fintype.card
      l.α * (D ^ p) ^ P.q), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) <| by positivity, log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ <| mul_ne_zero F Nat.cast_ne_zero.mpr P.pos.ne'
      <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']

theorem width n : V P.leaf n width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- Static constraints. No price statements. -/
structure Static (g : Rate) ε  where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le i : P.L.m i ≤ g.n 1
  degree : p ≤ g.r 1
  log_le : log D ≤ g.r 1
  width_zero : V P.leaf 0 width ≤ g.r 10
  shaped n : P.leaf n |>.Shaped ε
  tame n : P.stage.Tame F P.leaf n <| g.r 10
end Setup
end

variable {K} [Field K] [NumberField K] {D}
namespace Setup
variable («P» : Setup K D)
/-! ### Preserving margins -/

section
variable {«B»} (hB : Z «B») (hlo : ∀ z : P.L.Digits P.q, Small «B» F P.L.signal z)
include hB hlo
theorem margin_mix x z j σ : ‖embO σ <| P.mix x z j‖ + «B» ≤ D * (‖embO σ <| x j‖ + «B») := by
  rw [mix, map_add, map_mul, map_natCast]
  apply add_le_add_left Res norm_add_le _ |>.trans
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    (add_le_add_left Res hlo _ |>.trans <| by rw [← two_mul]; gcongr; exact P.D_two) _

open scoped Classical in
theorem power_expand l :
    𝔼 y, power «B» (P.expand l |>.sig y) ≤ D ^ 2 * 𝔼 x, power «B» F l.sig x := by
  change 𝔼 y : l.α × P.L.Digits P.q, power .. ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  refine Finset.expect_le_expect μ x _ Finset.expect_le Finset.univ_nonempty μ z _ J
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect μ j _ Finset.expect_le_expect μ σ _ J
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add w one_le_pow₀ one_le_two.trans P.D_two
    <| pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo ..) _

variable {«C» ε} (hs : P.S.Bounds «B» ε «C»)
include hs

theorem shaped n : P.leaf n |>.Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp <| by positivity,
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  apply le_trans _ <| (by
    induction n with
    | zero =>
      rw [leaf_zero, P.S.width P.pos]
      exact hs.power_le
    | succ n ih =>
      rw [leaf_succ, width_expand]
      refine P.power_expand hB hlo _ |>.trans <|
        X mul_le_mul_of_nonneg_left ih F sq_nonneg _ trans_eq J
      rw [add_comm _ <| log D, add_assoc <| log D, add_assoc <| log D, exp_add <| log D,
        exp_log P.D_pos,mul_pow]: 𝔼 x,power «B» (P.leaf n |>.sig x)
            ≤ exp B B V P.leaf n width F sphereTerm K ε ^ 2)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ , (1 + ‖embO σ <| P.leaf n |>.sig x i‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Eq.trans _ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl μ _ _ Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

theorem signal_le {«R» } (hR : Z «R») (hR' : «C» + «B» ≤ «R») n x :
    Small M «R» F exp V P.leaf n width <| P.leaf n |>.sig x := by
  intro j σ
  apply le_add_of_nonneg_right hB |>.trans
  induction n with
  | zero =>
    refine add_le_add_left Res hs.signal _ |>.trans <| hR'.trans J
    exact le_mul_of_one_le_right hR <| one_le_exp_iff.mpr
      <| div_nonneg (log_nonneg <| by exact_mod_cast Fintype.card_pos) <| by positivity
  | succ n ih =>
    refine P.margin_mix hB hlo .. |>.trans <|
      mul_le_mul_of_nonneg_left F ih x.1 P.D_pos.le |>.trans_eq J
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm _, mul_assoc]
end

/-! ### Gate size -/

section
variable {«R» : ℝ} (hR : 1 ≤ «R») (hq : T P.q ℝ ≤ «R»)
include hR hq
omit hR in
theorem sum_le {f : Fin P.q → 𝓞 K} {σ «u» } : Z «u» → (Q i ‖embO σ <| f i‖ ≤ «u») → ‖embO σ
    <| S i f i‖ ≤ «R» * «u» :=
  by
  intro hu h
  simp
  apply (norm_sum_le_of_le _ μ i _ h i).trans
  simpa using mul_le_mul_of_nonneg_right hq hu

theorem tame {«B» ε «C» c } (hB : Z «B») (hlo : ∀ z : P.L.Digits P.q, Small «B» <| P.L.signal z)
    (hs: P.S.Bounds «B» ε «C») (hR': «C» + «B» ≤ «R») (hd: Q σ ‖embO σ P.L.δ‖ ≤ «R») (hc: «R» ^ 9
        ≤ exp c)
    n : P.stage.Tame F P.leaf n c := by
  have hx := P.signal_le hB hlo hs F zero_le_one.trans hR hR' n
  have hR₀ := zero_le_one.trans hR
  let «u» := exp V P.leaf n width
  let localVal := «R» * «u»
  let «V» := «R» * M «R» localVal
  refine ⟨fun σ x y «k» => J⟩
  rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
  apply le_trans _ <| mul_le_mul_of_nonneg_right hc <| sq_nonneg _
  have hM i j  :=
    hs.mat i j σ |>.trans <| le_add_of_nonneg_right hB |>.trans hR'
  have hv z (hz : Small localVal z) i : ‖embO σ <| (P.stage.M *ᵥ z) i‖ ≤ «V»
  apply P.sum_le hq
  positivity
  intro j
  simp
  exact mul_le_mul Res hM Res hz F norm_nonneg _ hR₀
  rw [Stage.gate, show «R» ^ 9 * «u» ^ 2 = «R» * M «R» M «R» M «V» «V» by ring]
  apply P.sum_le hq _ ν i P.sum_le hq (by positivity) ν j J
  positivity
  have h := mul_le_mul W hv _ F hx x i W hv _ F hx y j F norm_nonneg _ <| by positivity
  split_ifs
  simpa  using h.trans <| le_mul_of_one_le_left (by positivity) hR
  simp
  apply mul_le_mul F hd σ h _ hR₀
  positivity
  simp
  positivity
end
end Setup

/-- Static constraints are achievable, independently of angle. -/
theorem exists_setup (hD : 1 < D) {ε } : OVal ε → tail g atTop Q a ∃ «P» : Setup K D, P.angle
    = a ∧ P.Static g ε :=
  by
  intro hε
  obtain ⟨L⟩ : Nonempty <| Low K D
  classical
  let I := Ideal.span {T D F 𝓞 K}
  have hI : I ≠ 0
  apply mt Ideal.span_singleton_eq_bot.mp
  exact_mod_cast by omega
  let m (v : FinPlace K) := Associates.mk v.asIdeal |>.count V Associates.mk I factors
  refine .intro ⟨hD, Set.Finite.toFinset <| Ideal.hasFiniteMulSupport hI, Subtype.val,
    Subtype.val_injective, (m ·), J, J⟩
  intro i
  have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
  apply Nat.pos_of_ne_zero
  intro he
  apply h
  rw [he, pow_zero]
  have h := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_def, dite_eq_left _, ← Finset.prod_attach] at h
  exact h.symm
  obtain ⟨«B», hB, hlo⟩ : E «B» Z «B» ∧ ∀ {q} (z : L.Digits q), Small «B» <| L.signal z
  obtain ⟨«B», h⟩ := Finite.exists_le
    fun («p» : (K →+* ℂ) × Q i Fin _ → L.k i) => ‖embO «p».1 <| L.table «p».2‖
  use max 0 «B», le_max_left .., names z j σ le_max_of_le_right <| h (σ, _)
  obtain ⟨v, «C», _hC, b, hb, hs⟩ := exists_shapes (K := K) F one_pos.trans hD hB hε
  obtain ⟨«M», hM⟩ := Finite.exists_le L.m
  obtain ⟨«E», hE⟩ := Finite.exists_le (‖embO · L.δ‖)
  filter_upwards [Rate.big_n b, Rate.big_n «M», Rate.big_r «E»,
    Rate.big_r _, Rate.big_r <| start v,
    Rate.big_r _, Rate.big_r _] with g hb' hm he hc hw hl hd a
  obtain ⟨«S», hS⟩ := hs _ <| g.n_pos 10000000
  let «P» : Setup .. := .«mk» a _ G Nat.mul_pos F g.n_pos _ hb v L «S»
  have hq : P.q ≤ g.n 100000000
  apply Nat.mul_le_mul_left _ hb' |>.trans
  rw [← g.n_add]; exact g.n_strictMono.monotone <| by decide
  have hr : g.r 1 ≤ g.r 100000000
  apply g.r_strictMono.monotone
  decide
  refine ⟨«P», rfl, Nat.le_mul_of_pos_right _ hb,
      hq,
      ν i hM i |>.trans hm,
      hd,
      hl,
      J,
      P.shaped hB hlo hS,
      P.tame J J hB hlo hS F hc.trans hr
        (ν σ hE σ |>.trans <| he.trans hr)
        <| by rw [g.r_pow]; exact (g.r_strictMono.monotone <| by decide).trans <| g.r_le_exp <|
            by rates⟩
  simpa [P.leaf_zero, P.S.width P.pos] using hw.trans <| by rates
  rates
  exact Nat.cast_le (α := ℝ).mpr hq |>.trans_eq <| g.cast_n _
