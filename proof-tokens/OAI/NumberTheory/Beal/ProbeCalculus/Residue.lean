-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Basic

noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix
variable {ι} {«u» : Ultrafilter ι} {«L» : Series «u»} {«W» : World «L»}
variable {I «J»}
  {K} [Field K] [NumberField K] {N : ℕ} [NeZero N]
local notation "p" I:arg => Probe «L» I (fun _ => ModO K N)
local notation "L" «W»:arg => World.Val «W» (fun _ => 𝓞 K)
def World.HasResidue («W» : World «L») («P» : p I) (x : L «W»)  :=
  W.Has «P» μ i «w» modO N <| x i «w»

def Probe.ScalarStable («P» : p I)  :=
  Q c P.pull 0 (k .mulLeft c) ≤ «P»

theorem Probe.ScalarStable.focus {«P» : p «J»} : P.ScalarStable → «J» ≤ I →
    X P.focus I 0 ScalarStable :=
  by
  intro h hle c
  rw [pull_focus _ _ _ hle]
  exact focus_mono hle <| h c

namespace World
variable {«P» : Probe «L» I (k ModO K N)} {x y}
@[simp] theorem hasResidue_zero : W.HasResidue «P» 0 := by
  change W.Has «P» μ _ _ modO N 0
  exact has_const ..

theorem HasResidue.sub : W.HasResidue «P» x → W.HasResidue «P» y → W.HasResidue «P» C x y := Has.sub

theorem HasResidue.smul (hx : W.HasResidue «P» x) (h : P.ScalarStable) (a : 𝓞 K) :
    W.HasResidue «P» <| a • x := (has_pull.mp <| Has.mono hx <| h <| modO N a).2

theorem hasResidue_pointwise_sum {A } {x : A → L «W»} {s }
    (h : Local a s W.HasResidue «P» <| x a) : W.HasResidue «P» μ i «w» ∑ a ∈ s, x a i «w» := has_sum
      h |>.congr <| .of_forall k funext k by simp

theorem hasResidue_mulVec {A «B» } [Fintype «B»] (hp : P.ScalarStable)
    «M» (z : Q _ W.Ω → «B» → 𝓞 K) (a : A)
    (hz : Q b «M» a b ≠ 0 → W.HasResidue «P» μ i «w» z i «w» b) :
    W.HasResidue «P» μ i «w» («M» *ᵥ z i «w») a := by
  apply hasResidue_pointwise_sum
  intro b _
  by_cases h : «M» a b = 0
  simp  [h, zero_mul]
  exact hasResidue_zero
  exact hz b h |>.smul hp _

theorem hasResidue_focus {«P» : p «J»} (hle : «J» ≤ I) (ht : W.Typed «J» x) :
    W.HasResidue G P.focus I 0 x ↔ W.HasResidue «P» x := by
  have h := has_res (x := μ i «w» modO N <| x i «w») («P» := P.focus I 0) hle
  rw [Probe.res_focus _ _ hle, and_iff_right <| ht.map _] at h
  exact h.symm

variable {c } {d }
theorem HasTapMod.hasResidue {m } {«P» : p c.J}
    (hx : W.HasTapMod c d m x) (hd : N ∣ m) (hp : «P» ≤ Probe.tap F up d) :
    W.HasResidue G P.focus c.I 0 x := hx.dvd hd |>.send_mod.mono <| Probe.focus_mono c.le hp

theorem HasTapMod.hasResidue_exact {«P» : p c.J}
    (hx : W.HasTapMod c d 0 x) (hp : «P» ≤ Probe.tap F up d) : W.HasResidue G P.focus c.I 0 x :=
  hx.hasResidue F dvd_zero _ hp
