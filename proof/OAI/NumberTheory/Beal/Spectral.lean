module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

namespace Band

instance : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩

instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2

instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩

variable {I J : Band} {r : ℝ}

theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)

theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl

@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩

theorem hi_pos : 0 < I.hi := I.pos.trans I.lt

theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1

/-- Length in logarithmic frequency, integrating `dr/r`. -/
def len : ℝ := Real.log (I.hi / I.lo)

theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem len_eq : I.len = Real.log I.hi - Real.log I.lo := Real.log_div I.hi_pos.ne' I.pos.ne'

@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo := Real.exp_log (div_pos I.hi_pos I.pos)

/-- Width in reciprocal frequency, integrating `dr/r²`. -/
def width : ℝ := 1 / I.lo - 1 / I.hi

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

variable (c : ℝ) (hc : 0 < c)

def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩

@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl

theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]

@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']

@[simp] theorem len_scale : (I.scale c hc).len = I.len := by grind [len, hi_scale, lo_scale]

@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]

@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  ext <;> simp

end Band

variable (p : ℕ) [Fact p.Prime]

/-- An approximate derivation. -/
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- The ordinary valuation is bounded below, in units of primes. -/
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)

/-- The ordinary valuation equals this value, in units of primes. -/
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)

variable {p}

/-- Jet estimates. -/
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Jet estimates where ordinary valuation is exact. -/
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Multiplexed variant of ψ, taking the ratio (lo / hi) as argument. -/
def WindowPrice.psi (z : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators

/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace Flag
variable (F : Flag)

abbrev α := F.mat 0
abbrev β := F.mat 1

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R := F.α 0 * z 1 - F.α 1 * z 0

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R := z 0 * F.β 1 - z 1 * F.β 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R := F.cross z / F.pivot z

def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)

def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)

/-- Flag norm penalty. -/
def penalty : ℝ := log ((F.α 0 : ℝ) ^ 2 + (F.α 1 : ℝ) ^ 2) / 2

def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

end Flag

def band : Band where
  lo := 2⁻¹
  hi := 1
  pos := inv_pos.mpr zero_lt_two
  lt := two_inv_lt_one

/-- Every prime separates consecutive dilates of the dyadic band. -/
lemma band_simple (p : Nat.Primes) : band.hi ≤ p.val * band.lo := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  exact le_trans (by simp [band]) (mul_le_mul_of_nonneg_right hp band.pos.le)

def Stable (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ := -log (max (v.abv (z 0)) (v.abv (z 1)))

/-- Sensor comparison fee for the dyadic band after Gaussian normalization. -/
def theta : ℝ := WindowPrice.psi (band.lo / band.hi) - log (2 * π * exp 1) / 2

/-- The row indices encode a rotation and two signs. Keep the enumeration
abstract so determinant identities do not compute permutations of all rows. -/
def BaseRows := Bool × Bool × Bool

instance : DecidableEq BaseRows := inferInstanceAs (DecidableEq (Bool × Bool × Bool))
instance : Fintype BaseRows :=
  have : Finite BaseRows := inferInstanceAs (Finite (Bool × Bool × Bool))
  Fintype.ofFinite _

abbrev Rows := BaseRows ⊕ Fin 2

/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure Input (K : Type) [Field K] [NumberField K] where
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable flag
  finite : {v | ¬ (flag v).Null}.Finite
  L : Matrix Rows (Fin 2) (𝓞 K)
  pos : Gal(K/ℚ) → Rows
  slot_eq : ∀ τ i, L (pos τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0
  xi : ℝ
  xi_pos : 0 < xi
  gram_eq : ∀ σ : K →+* ℂ,
    1 + (L.map fun a ↦ σ a)ᴴ * (L.map fun a ↦ σ a) = (xi : ℂ) • 1

namespace Input

variable (s : Input K)

abbrev band (_s : Input K) : Band := Spectral.band

abbrev Rows (_s : Input K) := Spectral.Rows

/-- `pos`, typed by `s.Rows` so that `s` can be recovered from a row. -/
abbrev slot (τ : Gal(K/ℚ)) : s.Rows := s.pos τ

def j : ℝ := log s.xi

def S (v : FinPlace K) : ℝ := (s.flag v).penalty

def δ (v : FinPlace K) : ℝ := delta v (fun i ↦ s.x i)

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta)

end Input

/-- The spectral inequality interface. -/
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Input K), s.Bound

end OAI.NumberTheory.Beal.Spectral
