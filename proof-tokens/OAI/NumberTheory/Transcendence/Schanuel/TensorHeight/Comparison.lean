-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBounds

/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Pointwise Classical
set_option maxHeartbeats 50000
variable {K «S»} [Field K] [NumberField K] [Places K]
/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def PriceComparison (lo hi : Price K «S» → ℝ)  :=
  Q a ∃ («J»: ℕ) (_: OVal «J») («T»: Type) (_: Finite «T») (i: «S» → «T»)
      (_: Function.Injective i) («P» :
      WeightedPrices ..) (_ : Q p V P.price p pull i = p),
    ∃ U : Menu .., UniformBound «P» U M «J» a («J» * hi ·) ∧
      ∀ q : Price .., «J» * lo F q.pull i ≤ q.pay U

def Finance (D Y : Menu K «S»)  := PriceComparison (·.pay D) ν p p.pay Y

universe «u»
/-- Crude finance of a menu, with no discount. -/
theorem crude d :
    E a ∀ {«T»} {I : Type «u»} («P» : WeightedPrices K «T» I) (i : «S» → «T»),
      UniformBound «P» G Menu.map i d a ν p P.price p |>.pull i |>.pay d := by
  choose mass h using fun x : d => PowerBound.crude.{«u»} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine mk F mass y μ «P» i J
  rintro _ ⟨x,hx,rfl⟩
  exact h ⟨x,hx⟩ «P» i |>.mono F hy _ ν p P.price p |>.pull i |>.le_pay hx

namespace Finance
variable {D Y : Menu K «S»}
lemma pow (h : Finance D Y) {n : ℕ} : OVal n → Finance (D^n) (Y^n) := by
  intro _ a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h _
  refine ⟨«J», hj, «T», ft, i, hi, «P», ext, U^n, fund.pow n |>.mono J J, ν q J⟩
  rw [mul_left_comm, mul_div_cancel₀ _ <| by positivity]
  intro p
  dsimp
  rw [mul_left_comm, p.pay_pow]
  dsimp
  rw [Price.pay_pow, q.pay_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left F low q <| Nat.cast_nonneg _

lemma credit s
    (h : PriceComparison (ν p p.pay D - p.pay s) ν p p.pay Y - p.pay s) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h <| a-b
  refine ⟨«J», hj, «T», ft, i, hi, «P», ext, Menu.map i s^«J» * U,
    crude «P» i |>.pow «J» |>.mul fund |>.mono (by linarith ) J, ν q J⟩
  grind
  rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
  linarith  [low q]

lemma spectator (h : Finance D Y) s : Finance M s D <| s*Y := by
  apply credit s
  simpa

lemma buy [Finite «S»] [Nonempty «S»] (h: Finance D Y) {x z}: x ∈ D → x.Res z →
    AsymptoticSpan z Y :=
  by
  intro hx rel
  apply engine z Y _ Y.live <| Menu.finite_pow Y.finite
  intro p
  obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
  use y, hy, eq.le
  intro a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h a
  have  := Nonempty.map i inferInstance
  use «J», hj, «T», ft, i, hi, «P», ext, U, fund, buy_of_prices _ _ U.finite U.live ν q J
  obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
  use y, hy, le_trans J <| low q |>.trans eq.le
  rw [q.pow]
  exact mul_le_mul_of_nonneg_left (q.pull i |>.res rel |>.trans
    <| q.pull i |>.le_pay hx) <| Nat.cast_nonneg _

lemma tx (h : ∀ {«T»} [Finite «T»] [Nonempty «T»] (f : «S» → «T»),
    Finance G Menu.map f D <| Menu.map f Y) :
    AsymptoticOrder T D F Set G Obj K «S» Y := by
  intro «T» ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  exact AsymptoticSpan.res receipt _ G Set.mul_mem_mul F Set.mem_singleton _ hx rel
  by_cases hz : z = 0
  simp [hz, AsymptoticSpan.zero]
  exact (h f |>.pow pos |>.spectator <| Menu.single ..).buy
    G Menu.mul_mem (Menu.mem_single w left_ne_zero_of_mul rel.ne hz |>.mpr rfl) hx rel
