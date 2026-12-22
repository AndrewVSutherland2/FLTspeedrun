-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
noncomputable section
namespace OAI.NumberTheory.Beal
@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

namespace Band
instance : Inhabited Band := .mk ⟨1, 2, zero_lt_one, one_lt_two⟩
instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff <| .inl I.lt).mp h
    exact Band.ext h1 h2

instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective
instance : IsConcreteLE Band ℝ := .mk Iff.rfl

variable {I J : Band} {r : ℝ}
theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl
theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)
theorem coe_eq : I = Set.Ico I.lo I.hi := rfl
@[simp] theorem lo_mem : I.lo ∈ I := .intro le_rfl I.lt
theorem hi_pos : 0 < I.hi := I.pos.trans I.lt
theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1

/-- Length in logarithmic frequency, integrating `dr/r`. -/
def len  := Real.log <| I.hi / I.lo
theorem len_pos : 0 < I.len := Real.log_pos <| (one_lt_div I.pos).mpr I.lt
theorem len_eq : I.len = Real.log I.hi - Real.log I.lo := Real.log_div I.hi_pos.ne' I.pos.ne'
@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo := Real.exp_log <| div_pos I.hi_pos I.pos

/-- Width in reciprocal frequency, integrating `dr/r²`. -/
def width  := 1 / I.lo - 1 / I.hi
theorem width_pos : 0 < I.width := sub_pos.mpr <| one_div_lt_one_div_of_lt I.pos I.lt

variable (c : ℝ) (hc : 0 < c)
def scale  : Band :=
  ⟨c * I.lo, _, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩
@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl
theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp  [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]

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
  add x y : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul x y : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- The ordinary valuation is bounded below, in units of primes. -/
def VBound {E } [Norm E] (x : E) (c : ℝ)  := ‖x‖ ≤ p ^ (-c)

/-- The ordinary valuation equals this value, in units of primes. -/
def VExact {E } [Norm E] (x : E) (c : ℝ)  := ‖x‖ = p ^ (-c)

variable {p}
/-- Jet estimates. -/
structure JBound (x : PadicAlgCl p) c d  where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Jet estimates where ordinary valuation is exact. -/
structure JExact (x : PadicAlgCl p) c d  where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d
end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators
/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure Flag where
  mat : Matrix _ (Fin 2) ℤ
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
def cross {R } [Ring R] (z : Fin 2 → R)  := F.α 0 * z 1 - F.α 1 * z 0
def pivot {R } [Ring R] (z : Fin 2 → R)  := z 0 * F.β 1 - z 1 * F.β 0
def slope {R } [Field R] (z : Fin 2 → R)  := F.cross z / F.pivot z
def FitsLocal {p } [Fact p.Prime] (z : Fin 2 → PadicAlgCl p)  :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)
def Fits (v : FinPlace K) (z : Fin 2 → K)  :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding <| F.slope z)
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def psi (band : Band)  :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) <| F.d / u)
    ∂ volume.map exp

/-- Flag norm penalty determined by the metric `M`. -/
def fee (M : Matrix (Fin 2) (Fin 2) ℂ)  :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖ a ᵥ* M⁻¹ ⬝ᵥ a‖ / 2

def Null  := F.w = 0 ∧ F.c = 0 ∧ F.d = 0
end Flag

def Stable (band : Band) (flag : FinPlace K → Flag)  :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2

def delta (v : FinPlace K) (z : Fin 2 → K)  := -log (max (v.abv <| z 0) <| v.abv <| z 1)

/-- Sensor comparison fee after Gaussian normalization. -/
def theta (band : Band)  :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2

/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure Input K [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v fun i ↦ x i
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix _ _ <| 𝓞 K
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i)
  Ldummy : ∀ i j, L (.inr i) j = 0
  narrow : band.hi ≤ 2 * band.lo

namespace Input
variable (s : Input K)
abbrev Rows := Fin s.m ⊕ Fin 2
def Xi (σ : K →+* ℂ)  :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T

def j  := 𝔼 σ , log ‖(s.Xi σ).det‖ / 2
def S (v : FinPlace K)  := 𝔼 σ , (s.flag v).fee (s.Xi σ)
def δ (v : FinPlace K)  := delta v fun i ↦ s.x i
def Bound  :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
end Input

/-- The spectral inequality interface. -/
def SpectralInequality  :=
  ∀ {K } [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
end OAI.NumberTheory.Beal.Spectral
