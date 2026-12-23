-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cut
import OAI.NumberTheory.Beal.JetBounds.Aligned
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
variable {p K} [Field K]
namespace ProbeCalculus.World
variable {c : Cut} {«W» : World L}
section
variable {«X» Y : ι → Type} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
  [ΣK i Finite Y] [ΣK i AddCommGroup Y]
  {«P» «Q»} {«F» : BProbe L c.J Y}
  {x x' : W.Val «X»}
/-- Supplied through a cut (focused with floor zero). -/
def SuppliesAtCut («W» : World L) (c : Cut) («P» : BProbe L c.J «X») (x : W.Val «X»)  :=
  W.Has G P.raw.focus c.I 0 x
@[simp] theorem supplies_full {I } {«P» : BProbe L I «X»} :
    W.SuppliesAtCut F .full I «P» x ↔ W.Has P.raw x := by
  change W.Has G P.raw.focus I 0 x ↔ _
  simp

section
variable (hx : W.SuppliesAtCut c «P» x)
include hx
theorem SuppliesAtCut.mono (h : «Q» ≤ «P») : W.SuppliesAtCut c «Q» x :=
  Has.mono hx <| Probe.focus_mono c.le h
theorem SuppliesAtCut.congr (h : tail i «u» x i = x' i) :
    W.SuppliesAtCut c «P» x' := Has.congr hx h
theorem SuppliesAtCut.add (hx' : W.SuppliesAtCut c «P» x') :
    W.SuppliesAtCut c «P» <| x+x' := Has.add hx hx'
end
theorem supplies_bot : W.SuppliesAtCut c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I «X») x := by
  rw [SuppliesAtCut, raw_bot, Probe.focus_tap _ c.le]

theorem supplies_pull {f } :
    W.SuppliesAtCut c F F.pull f x ↔ W.SuppliesAtCut c ⊥ x ∧
      W.SuppliesAtCut c «F» μ i «w» f i <| x i «w» := by
  rw [supplies_bot, SuppliesAtCut, raw_pull, ← Probe.pull_focus _ _ _ c.le, has_pull, SuppliesAtCut]

theorem SuppliesAtCut.image {f } (hx : W.SuppliesAtCut c F F.pull f x) :
    W.SuppliesAtCut c «F» μ i «w» f i <| x i «w» := supplies_pull.mp hx |>.2
theorem supplies_sup : W.SuppliesAtCut c («P» ⊔ «Q») x ↔ W.SuppliesAtCut c «P» x ∧
    W.SuppliesAtCut c «Q» x := by
  simp  [SuppliesAtCut, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]

theorem supplies_finset_sup {α } {«S» : Finset α} {p }
    (hx : W.SuppliesAtCut c ⊥ x) :
    W.SuppliesAtCut c F S.sup p x ↔ Local i «S» W.SuppliesAtCut c F p i x := by
  classical
  induction «S» using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]
end

variable {«X» : ι → Type} [ΣK i Finite «X»] [ΣK i CommRing «X»]
  {«P»} {x : W.Val «X»}
theorem SuppliesAtCut.mul_const (hx : W.SuppliesAtCut c «P» x) (h : P.Stable) (d : Q i «X» i) :
    W.SuppliesAtCut c «P» μ i «w» d i * x i «w» := V hx.mono F h d image
theorem supplies_bot_mul {I «J» } (hi : I ≤ c.I) (hj : «J» ≤ c.I) {y }
    (hx : W.Has (Probe.tap 0 : Probe L I «X») x) (hy : W.Has (Probe.tap 0 : Probe L «J» «X») y) :
    W.SuppliesAtCut c ⊥ <| x * y :=
  supplies_bot.mpr <| has_tap.mpr mk w V hx.typed.mono hi mul hy.typed.mono hj
      (has_tap.mp hx).2.mul (has_tap.mp hy).2
end ProbeCalculus.World

namespace Jets
/-- Gate output cut. -/
abbrev output (a : Angle) : Cut := .«mk» a.all a.mid a.mid_le

namespace Frame
variable [NumberField K] {b} {«P» : Prism p K}
  («T» : Frame L «P» b) {s f g «k»}
variable {I c a}
def etaVal («W» : World L) : Slot p K → W.Val T.X := names s i _ T.C.rep F P.eta s i

variable {«W» : World L} {x y : W.Val T.X}
theorem supply_eta {A } (hx : W.SuppliesAtCut c G T.C.star F P.eta s A x) :
    W.SuppliesAtCut c A <| T.etaVal «W» s * x := World.SuppliesAtCut.image hx
theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has X T.F I f raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal «W» s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  use x - T.etaVal «W» s * e, e, hx, h, sub_add_cancel .. |>.symm

theorem gate_F (h : Strip.Gate a f g «k») (hx : W.Has X T.F a.left f raw x)
    (hy : W.Has X T.F a.right g raw y) : W.SuppliesAtCut F output a G T.F a.mid «k» <| x*y :=
  T.gate a h hx hy

theorem mul_expand {d x' y' e z } (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*B M e y M x' z := by rw [hx, hy]; ring
theorem gate_one : s.1 ≤ b.shifts → Strip.Gate a f g «k» → W.Has (T.jet a.left s 1 f).raw x → W.Has
    (T.jet a.right s 1 g).raw y → W.SuppliesAtCut F output a (T.jet a.mid s 1 «k») M x y :=
  by
  intro hs h hx hy
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine (T.gate_F h hx' hy' |>.mono <| T.jet_le _ _ _ _).add <| T.supply_eta J
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul  a.left_le a.right_le he
    <| hy.mono <| floor _).add <| World.supplies_bot_mul a.left_le a.right_le
      w hx'.mono floor _ hz

theorem gate_two : s.1 ≤ b.shifts → Strip.Gate a f ⊥ «k» → Strip.Gate a ⊥ g «k» → W.Has
    (T.jet a.left s 1 f).raw x → W.Has (T.jet a.right s 1 g).raw y → W.SuppliesAtCut F output a
    (T.jet a.mid s 2 «k») M x y :=
  by
  intro hs hf hg hx hy
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F hf hx' <| by simpa  using hy'.mono <| floor _).mono <| T.jet_le _ _ _ _).add <|
    T.supply_eta J
  rw [cancel]
  refine T.gate_one hs hg (by rwa [jet_bot]) hy |>.add
    <| T.gate_F hf hx' J |>.mono <| T.jet_le _ _ _ _
  simp [F_bot, hz]
