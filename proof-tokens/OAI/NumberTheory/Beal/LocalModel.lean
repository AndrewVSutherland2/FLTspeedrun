-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.Transcendence.Arith.Place.Value
section
namespace OAI.NumberTheory.Beal
noncomputable section
open Cone Filter
namespace LocalModel
open scoped Classical
/-- Inner stage; the finite set will allow approximation sequences, not just constants. -/
def ι («B» : Type)  := ℕ × Finset (ℕ → «B»)

/-- Exhaustion ultrafilter. -/
def U «B» : Ultrafilter <| ι «B» := (Ultrafilter.of atTop : Ultrafilter <| ℕ × Finset (ℕ → «B»))

variable {«B»}
def prec (i : ι «B»)  := u i.1

theorem eventually_ge_mem «k» (s : Finset <| ℕ → «B») : tail i F U «B» «k» ≤ prec i ∧ s ⊆ i.2 := by
  filter_upwards [Ultrafilter.of_le (atTop : Filter <| ℕ × Finset _) <| eventually_ge_atTop («k»,s)]
    with i hi
  use le_trans hi.1 <| Nat.le_add_right .., hi.2

theorem tendsto_prec : Tendsto prec V U «B» toFilter atTop :=
  tendsto_atTop.2 ν «k» eventually_ge_mem «k» ∅ |>.mono μ _ hi hi.1
end LocalModel

open LocalModel in
/-- Data needed for an inner lab. -/
structure LocalModel «B» [Field «B»] [CharZero «B»] (p : Nat.Primes) extends PriceAt «B» where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty <| AlgebraicClosure ℚ →+* «B»
  /-- Lab scalars (includes strict integers and all algebraic local integers). -/
  O : Subring «B»
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  /-- Stage subrings included in the lab scalars; exhaustion even for sequences indexed
  by precision. -/
  «S» : ι «B» → Subring «B»
  S_le_O : Q i «S» i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → «B»), (Q n x n ∈ O) →
    tail i F U «B» x F prec i ∈ «S» i
  /-- Finite ring at this precision. -/
  «R» : ι «B» → Type
  [commRing : Q i CommRing <| «R» i] [finite : Q i Finite <| «R» i]
  π : Q i «S» i →+* «R» i
  π_surj : Q i Function.Surjective <| π i
  π_eq_zero : ∀ {i} x, π i x = 0 ↔ av x ≤ av p.val ^ prec i
attribute [instance] LocalModel.commRing LocalModel.finite
namespace LocalModel
variable {«B»} [Field «B»] [CharZero «B»] {p}
  (L : LocalModel «B» p) {i x y}
open scoped Classical
theorem mem_O_of_isIntegral (hx : IsIntegral ℤ x) : x ∈ L.O :=
  L.mem_O_of_alg
    G OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral L.ultra hx
    hx.tower_top.isAlgebraic

theorem av_le_one (hx : x ∈ L.O) : L.av x ≤ 1 := L.mem_int.mp <| L.O_le_int hx
theorem av_le_one_of_mem (hx : x ∈ L.S i) : L.av x ≤ 1 := L.av_le_one <| L.S_le_O i hx
theorem eventually_mem_S (hx : x ∈ L.O) : tail i F U «B» x ∈ L.S i :=
  L.eventually_mem_S_seq _ k hx
theorem av_p_pos : OVal L.av p.val := L.av.pos <| Nat.cast_ne_zero.mpr p.property.ne_zero
def threshold (i : ι «B»)  := L.av p.val ^ prec i
theorem threshold_pos i : OVal L.threshold i := pow_pos L.av_p_pos _
theorem threshold_lt i : L.threshold i < 1 :=
  pow_lt_one₀ F L.av.nonneg _ L.av_p_lt V Nat.succ_pos _ ne'

open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold F U «B» <| 𝓝 0 :=
  tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt |>.comp tendsto_prec

instance (i ) : Nontrivial <| L.R i :=
  nontrivial_of_ne G L.π i 1 0 ν h by
  apply L.threshold_lt i |>.not_ge
  simpa [threshold] using L.π_eq_zero _ |>.mp h

/-- Reduction of general elements, outside `S` dummy. -/
def red i (x : «B»)  :=
  if h : x ∈ L.S i then L.π i ⟨x, h⟩ else 0
theorem red_of_mem hx : L.red i x = L.π i mk x hx := dite_eq_left hx
@[simp] theorem red_coe (x : L.S i) : L.red i x = L.π i x := L.red_of_mem x.property
section
variable (hx : x ∈ L.S i) (hy : y ∈ L.S i)
include hx hy in
theorem red_eq_iff :
    L.red i x = L.red i y ↔ L.av C x y ≤ L.threshold i := by
  simpa only [L.red_of_mem hx, L.red_of_mem hy] using by
    rw [← sub_eq_zero, ← map_sub]
    exact L.π_eq_zero _

@[simp] theorem red_zero i : L.red i 0 = 0 :=
  L.red_of_mem _ |>.trans <| map_zero _
@[simp] theorem red_one i : L.red i 1 = 1 :=
  L.red_of_mem _ |>.trans <| map_one _
include hx hy in
theorem red_add : L.red i B x y = L.red i x + L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_add F L.π i ⟨x, hx⟩ mk y hy

include hx hy in
theorem red_mul : L.red i M x y = L.red i x * L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul F L.π i ⟨x, hx⟩ mk y hy

include hx hy in
theorem red_sub : L.red i C x y = L.red i x - L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub F L.π i ⟨x, hx⟩ mk y hy
end

theorem red_pow (hx : x ∈ L.S i) n : L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem _, L.red_of_mem hx]
  exact map_pow F L.π i ⟨x, hx⟩ n

@[simp] theorem red_natCast i (n : ℕ) : L.red i n = n := by
  simpa using L.red_coe _ |>.trans <| map_natCast ..

theorem lift_aux i x : ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases hx : x = 0
  use 0, L.S i |>.zero_mem, L.red_zero _ |>.trans hx.symm, Function.const _ rfl
  obtain ⟨y, hy⟩ := L.π_surj ..
  use y, y.property, L.red_coe y |>.trans hy, (hx · |>.elim)

/-- Chosen lift to the lab integers. -/
def lift i (x : L.R i)  := L.lift_aux i x |>.choose
theorem lift_mem x : L.lift i x ∈ L.S i := (L.lift_aux ..).choose_spec.1
theorem lift_av x : L.av G L.lift i x ≤ 1 := L.av_le_one_of_mem <| L.lift_mem x
@[simp] theorem red_lift x : L.red i G L.lift i x = x := (L.lift_aux ..).choose_spec.2.1
theorem lift_red_sub (hx : x ∈ L.S i) : L.av C G L.lift i G L.red i x x ≤ L.threshold i :=
  L.red_eq_iff F L.lift_mem _ hx |>.mp <| L.red_lift _
