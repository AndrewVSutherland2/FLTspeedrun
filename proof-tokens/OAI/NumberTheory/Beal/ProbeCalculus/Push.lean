-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
open scoped PointwiseFamily

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
variable [ΣK i Finite Y] [ΣK i AddCommGroup Y] [ΣK i Finite «Z»] [ΣK i AddCommGroup «Z»]
variable {I a}
  {«P» : Probe L I «X»} {«Q»}
  {x y} {f : Q i «X» i →+ Y i}
lemma World.Has.post_tapSeq {s} (hx: W.Has (Probe.tapSeq s: Probe L I «X») x) (g: Q i «X» i → Y i) :
    W.Has (Probe.tapSeq s : Probe L I Y) μ i ω g i <| x i ω := by
  rw [World.has_tapSeq] at hx ⊢
  use hx.1.map _
  exact hx.2.map _

/-- Quotient probe; intended for surjective `f`. -/
def Probe.push («P» : Probe L I «X») (f : Q i «X» i →+ Y i)  :=
  Probe.tapSeq (up <| P.exists_le_tapSeq.choose ·) |>.transfer f «P»
lemma World.Has.post_push (hx : W.Has «P» x) (f : Q i «X» i →+ Y i) :
    W.Has F P.push f μ i ω f i <| x i ω := by
  rw [Probe.push, World.has_transfer]
  use x, hx
  simp; exact World.has_zero

lemma World.has_push (hf : Q i Function.Surjective <| f i) :
    W.Has F P.push f y ↔ E x W.Has «P» x ∧ (μ i ω f i <| x i ω) = y := by
  refine mk J by rintro ⟨x,hx,rfl⟩; exact hx.post_push f
  rw [Probe.push, World.has_transfer]
  rintro ⟨x,hx,ht⟩
  refine ⟨_, ht.post_tapSeq (Function.surjInv <| hf ·) |>.mono
    P.exists_le_tapSeq.choose_spec |>.add hx, J⟩
  simp [Function.surjInv_eq]

namespace Probe

section
variable (hf : Q i Function.Surjective <| f i) (hp : tap a ≤ «P»)
include hf hp
lemma pull_le_iff_le_push :
    Q.pull a f ≤ «P» ↔ «Q» ≤ P.push f := by
  rw [(by
    use fun h «W» x hx => hx.post_push f |>.mono h, ν h le_iff.mpr names «W» y hy J
    obtain  := World.has_push hf |>.mp hy
    grind : «Q» ≤ P.push f ↔ ∀ («W» : World L) x, W.Has «P» x → W.Has «Q» μ i ω f i <| x i ω)]
  use fun h «W» x hx => (World.has_pull.mp
      <| h «W» x hx).2,fun h «W» x hx => World.has_pull.mpr mk F hx.mono hp by grind

lemma tap_le_push : tap a ≤ P.push f := by
  rwa [← pull_le_iff_le_push hf hp, pull_tap]

lemma pull_push_le :
    V P.push f pull a f ≤ «P» := pull_le_iff_le_push hf hp |>.mpr le_rfl
end

variable (g : Q i «Z» i →+ «X» i)
lemma cap_push : (Q i Function.Surjective <| f i) → (Q i Function.Exact
    F g i <| f i) → tap a ≤ «P» → V P.push f «cap» a = P.cap a - X P.pull a g «cap» a :=
  by
  intro hf h hp
  rw [← cap_pull_of_surjective _ _ G tap_le_push hf hp <| Eventually.of_forall hf,
    (by
      apply le_antisymm <;> intro «W» x <;>
        rw [World.has_transfer, World.has_pull, World.has_push hf]
      rintro ⟨z,hz,hx⟩
      refine ⟨J, _, hx, J⟩
      apply (hx.mono hp |>.add <| hz.post_tapSeq (g ·)).congr
      apply Eventually.of_forall
      intro
      apply funext
      simp
      funext i ω
      rw [map_sub, h .. |>.mpr mk _ rfl, sub_zero]
      rintro ⟨hx,b,hb,hbe⟩
      refine ⟨_, V hx.sub F hb.mono hp post_tapSeq (Function.invFun <| g ·), J⟩
      apply hb.congr
      refine Eventually.of_forall ν i funext ν ω J
      have hr : x .. - b .. ∈ Set.range _ :=
        h .. |>.mp <| by rw [map_sub, sub_eq_zero]; exact congrFun G congrFun hbe.symm i ω
      simp_all [Pi.sub_apply, Function.invFun_eq, sub_sub_cancel] : V P.push f pull a f
          = P.transfer g F tap a),
    «cap», len_transfer _ _ le_rfl, defect_tap_right <| tap_le_pull _ _ _, sub_right_comm]
  rfl

lemma push_eq_of_exact : (Q i Function.Surjective <| f i) →
    (Q i Function.Exact F g i <| f i) → tap a ≤ «P» → Q.pull a f ≤ «P» → P.cap a = Q.cap a +
    X P.pull a g «cap» a → P.push f = «Q» :=
  by
  intro hf h hp hq hc
  have : V P.push f «cap» a = Q.cap a
  grind [cap_push, add_sub_cancel_right]
  exact X eq_of_len (pull_le_iff_le_push hf hp |>.mp hq) F sub_left_inj.mp this.symm symm
