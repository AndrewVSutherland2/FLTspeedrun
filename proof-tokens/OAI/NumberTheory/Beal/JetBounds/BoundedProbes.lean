-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Push
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Probe
open Cone Filter
variable {ι «u»} {L : Series «u»} {I}
  {«X» Y : ι → Type} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {a b} {«P» : Probe L I «X»} {«F» «G»}
  (f : Q i «X» i →+ Y i)
/-- A probe free on all floor-tapped assignments in the kernel descends
along a surjection. The quotient is its pushforward. -/
theorem pull_push_of_kernel : (Q i Function.Surjective <| f i) → tap a ≤ «P» → (∀ («W» :
    World L) x, W.Has (tap a : Probe L I «X») x →
      (R i «w» f i G x i «w» = 0) → W.Has «P» x) → V P.push f pull a f = «P» := by
  intro hf hp hk
  refine le_antisymm G pull_push_le hf hp <| le_iff.mpr names «W» x hx J
  obtain ⟨ht, hy⟩ := World.has_pull.mp hx
  obtain ⟨y, hy, he⟩ := World.has_push hf |>.mp hy
  simpa   using (hk «W» _ w ht.sub hy.mono hp μ j ω by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun G congrFun he.symm j ω).add hy
end OAI.NumberTheory.Beal.ProbeCalculus.Probe

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
/-- Probe with bounded length above floor zero. -/
@[ext]
structure BProbe {ι «u» } L I («X» : ι → Type)
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] where
  raw : Probe L I «X»
  floor : Probe.tap 0 ≤ raw
  bd : E r raw.len ≤ Asymptotic.const «u» r

namespace BProbe
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
  {I «J» K : Sector} {«X» Y «Z» : ι → Type} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
variable [Q i Finite F «Z» i] [Q i AddCommGroup F «Z» i]
  {«P» «Q» «R» : BProbe L I «X»} {«F» «G» : BProbe L I Y}
  {«W» : World L} {x : W.Val «X»} {y : W.Val Y}
  {κ : Type*} {s : Finset κ}
/-! ## Lattice -/

theorem raw_injective : Function.Injective (raw : BProbe L I «X» → _) := μ _ _ BProbe.ext
instance : PartialOrder <| BProbe L I «X» := PartialOrder.lift _ raw_injective
theorem raw_le : P.raw ≤ Q.raw ↔ «P» ≤ «Q» := .rfl
theorem raw_mono : Monotone (raw : BProbe L I «X» → _) := μ _ _ id
theorem le_iff :
    «P» ≤ «Q» ↔ ∀ («W» : World L) x, W.Has Q.raw x → W.Has P.raw x := Probe.le_iff
instance : OrderBot <| BProbe L I «X» where
  bot := ⟨_, le_rfl, 0, by simp⟩
  bot_le := floor

@[simp] theorem raw_bot : (⊥ : BProbe L I «X»).raw = Probe.tap 0 := rfl
theorem bd_of_le {q } (h : q ≤ P.raw) : E r q.len ≤ Asymptotic.const «u» r :=
  let .intro r hr := P.bd
  mk r Probe.len_mono h |>.trans hr

instance : Min <| BProbe L I «X» where
  min «P» «Q» := receipt _ G le_inf P.floor Q.floor bd_of_le  inf_le_left
theorem len_nonneg («P» : BProbe L I «X») : Z P.raw.len := by
  simpa   using Probe.len_mono P.floor

instance : Max <| BProbe L I «X» where
  max «P» «Q» := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    obtain ⟨a, ha⟩ := P.bd
    obtain ⟨b, hb⟩ := Q.bd
    use a+b
    apply (le_add_of_nonneg_right <| len_nonneg <| «P» ⊓ «Q»).trans
    change _ + (P.raw ⊓ Q.raw).len ≤ _
    simp_all [Probe.len_sup_add_len_inf, map_add, add_le_add]⟩

instance : Lattice <| BProbe L I «X» :=
  raw_injective.lattice _ raw_le .rfl (μ _ _ rfl) μ _ _ rfl
@[simp] theorem raw_sup («P» «Q» : BProbe L I «X») : («P» ⊔ «Q»).raw = P.raw ⊔ Q.raw := rfl
@[simp] theorem raw_inf («P» «Q» : BProbe L I «X») : («P» ⊓ «Q»).raw = P.raw ⊓ Q.raw := rfl
theorem raw_finset_sup hne (p : κ → BProbe L I «X») :
    V s.sup p raw = s.sup' hne (p · |>.raw) := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' T G .«mk» raw raw_sup Res SupHom ..

theorem through_sup {α β } [SemilatticeSup α] [OrderBot α] [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : R x y f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥) (s : Finset κ) p :
    f F s.sup p = s.sup (f <| p ·) := map_finset_sup T G .«mk» ⟨f, h⟩ hb Res SupBotHom ..

/-! ## Capacity -/

/-- Convert real capacity (normalized by sector mass) to probe length. -/
def scale («u» : Ultrafilter ι) (I : Sector)  :=
  Asymptotic.const «u» |>.comp <| I.mass • LinearMap.id
theorem scale_apply r : scale «u» I r = Asymptotic.const «u» M I.mass r := rfl
theorem scale_strictMono : StrictMono <| scale «u» I :=
  names _ _ h Asymptotic.const_strictMono <| mul_lt_mul_of_pos_left h I.mass_pos
theorem scale_inj («u» : Ultrafilter ι) I : Function.Injective <| scale «u» I :=
  scale_strictMono.injective
theorem scale_le («u» : Ultrafilter ι) I {r s } : scale «u» I r ≤ scale «u» I s ↔ r ≤ s :=
  scale_strictMono.le_iff_le

/-- Real length, normalized by sector mass. -/
def «cap» («P» : BProbe L I «X»)  := Asymptotic.st P.raw.len / I.mass
@[simp] theorem scale_cap («P» : BProbe L I «X») : scale «u» I P.cap = P.raw.len := by
  obtain ⟨_, hb⟩ := P.bd
  rw [«cap», scale_apply, mul_div_cancel₀ _ I.mass_pos.ne']
  exact Asymptotic.const_st_of_nonneg P.len_nonneg hb

theorem len_raw («P» : BProbe L I «X») : P.raw.len = Asymptotic.const «u» M I.mass P.cap :=
  scale_cap «P» |>.symm
@[simp] theorem cap_bot : (⊥ : BProbe L I «X»).«cap» = 0 := by simp [«cap»]
theorem cap_mono : «P» ≤ «Q» → P.cap ≤ Q.cap := by
  intro h
  rw [← scale_le .., scale_cap, scale_cap]
  exact Probe.len_mono h

theorem cap_nonneg («P» : BProbe L I «X») : Z P.cap := cap_bot   («X» := «X») ▸ cap_mono bot_le

/-- Capacity squeeze. -/
theorem eq_of_cap_le : «P» ≤ «Q» → Q.cap ≤ P.cap → «P» = «Q» := by
  intro h hc
  rw [← scale_le .., scale_cap, scale_cap] at hc
  exact raw_injective <| Probe.eq_of_len_le h hc

@[simp] theorem cap_le_zero : P.cap ≤ 0 ↔ «P» = ⊥ :=
  by
  constructor
  exact ν h (eq_of_cap_le bot_le <| by simpa).symm
  simp_all
@[simp] theorem cap_eq_zero : P.cap = 0 ↔ «P» = ⊥ := by
  rw [← cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]

theorem cap_modular («P» «Q»: BProbe L I «X»): («P» ⊔ «Q»).«cap» + («P» ⊓ «Q»).«cap» = P.cap
    + Q.cap:= by
  apply scale_inj «u» I
  simp only [map_add, scale_cap, raw_sup, raw_inf, Probe.len_sup_add_len_inf]

/-- Real defect: price for adding `P` given `Q`. -/
def defect («P» «Q» : BProbe L I «X»)  := («P» ⊔ «Q»).«cap» - Q.cap
@[simp] theorem scale_defect («P» «Q» : BProbe L I «X») :
    scale «u» I F P.defect «Q» = P.raw.defect Q.raw := by
  rw [defect, map_sub, scale_cap, scale_cap, raw_sup, Probe.defect]

theorem defect_raw («P» «Q» : BProbe L I «X») :
    P.raw.defect Q.raw = Asymptotic.const «u» M I.mass F P.defect «Q» := scale_defect .. |>.symm
theorem defect_of_ge : «Q» ≤ «P» → P.defect «Q» = P.cap - Q.cap := by grind [defect, sup_eq_left]
theorem defect_inf («P» «Q» : BProbe L I «X») : P.defect «Q» = P.cap - («P» ⊓ «Q»).«cap» := by
  rw [defect, sub_eq_sub_iff_add_eq_add, cap_modular]

theorem cap_sub_le_defect («P» «Q» : BProbe L I «X») : P.cap - Q.cap ≤ P.defect «Q» :=
  sub_le_sub_right F cap_mono le_sup_left _
@[simp] theorem defect_bot («P» : BProbe L I «X») : P.defect ⊥ = P.cap := by simp [defect]
theorem defect_triangle («P» «Q» «R»: BProbe L I «X»): P.defect «R» ≤ P.defect «Q»
    + Q.defect «R»:= by
  rw [← scale_le .., map_add, scale_defect, scale_defect, scale_defect]
  grind [Probe.defect_triangle]

theorem defect_mono {P' Q' } : «P» ≤ P' → Q' ≤ «Q» → P.defect «Q» ≤ P'.defect Q' := by
  intro hp hq
  rw [← scale_le .., scale_defect, scale_defect]
  exact Probe.defect_mono hp hq

theorem defect_sup_right («P» «Q» «R»: BProbe L I «X»): («P» ⊔ «R»).defect («Q» ⊔ «R»)
    ≤ P.defect «Q»:= by
  rw [← scale_le .., scale_defect, scale_defect]
  apply Probe.defect_sup_right

theorem defect_sup {«P» «Q» P' Q' : BProbe L I «X»} :
    («P» ⊔ P').defect («Q» ⊔ Q') ≤ P.defect «Q» + P'.defect Q' := by
  refine defect_triangle .. |>.trans <| add_le_add Res defect_sup_right J
  grind [sup_comm, defect_sup_right]

theorem defect_finset_sup s (p q : κ → BProbe L I «X») :
    V s.sup p defect F s.sup q ≤ ∑ i ∈ s, V p i defect F q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    grind [defect_sup.trans]

theorem cap_finset_sup_le s (p : κ → BProbe L I «X») :
    V s.sup p «cap» ≤ ∑ i ∈ s, V p i «cap» := by simpa using defect_finset_sup s p k ⊥

/-! ## Pull -/

section Pull
variable (f : Q i «X» i →+ Y i)

def pull («F» : BProbe L I Y) (f : Q i «X» i →+ Y i) : BProbe L I «X» :=
  receipt _ W Probe.tap_le_pull _ _ _ let .intro r h := F.bd; mk r (by
      simpa   using Probe.cap_pull_le f F.raw F.floor : X F.raw.pull 0 f len ≤ F.raw.len).trans h

theorem raw_pull («F» : BProbe L I Y) : V F.pull f raw = F.raw.pull 0 f := rfl
@[simp] theorem pull_bot : (⊥ : BProbe L I Y).pull f = ⊥ := raw_injective <| Probe.pull_tap ..
theorem pull_sup («F» «G» : BProbe L I Y) : («F» ⊔ «G»).pull f = F.pull f ⊔ G.pull f :=
  raw_injective <| Probe.pull_sup ..
theorem pull_mono : «F» ≤ «G» → F.pull f ≤ G.pull f := Probe.pull_mono f
theorem pull_finset_sup (s : Finset κ) (p : κ → BProbe L I Y) :
    V s.sup p pull f = s.sup ν i p i |>.pull f :=
  through_sup (pull · f) F pull_sup f F pull_bot f ..

theorem defect_pull_le («F» «G» : BProbe L I Y) : V F.pull f defect F G.pull f ≤ F.defect «G» := by
  rw [← scale_le .., scale_defect, scale_defect]
  apply Probe.defect_pull_le

theorem cap_pull_le («F» : BProbe L I Y) : V F.pull f «cap» ≤ F.cap := by
  simpa   using defect_pull_le f «F» ⊥

theorem cap_pull («F» : BProbe L I Y) (hf : tail i «u» Function.Surjective <| f i) :
    V F.pull f «cap» = F.cap := by
  apply scale_inj ..
  rw [scale_cap, scale_cap, raw_pull]
  simpa   using Probe.cap_pull_of_surjective f F.raw F.floor hf

theorem pull_le_iff (hf: tail i «u» Function.Surjective <| f i): F.pull f ≤ G.pull f ↔ «F»
    ≤ «G»:= by
  refine ⟨ν h J, pull_mono f⟩
  apply sup_eq_right.mp
  symm
  apply eq_of_cap_le le_sup_right
  rw [← cap_pull f _ hf, ← cap_pull f «G» hf, pull_sup, sup_eq_right.mpr h]

theorem pull_inj (hf: tail i «u» Function.Surjective <| f i) : F.pull f = G.pull f ↔ «F» = «G» := by
  simp_all [le_antisymm_iff, pull_le_iff]

theorem pull_loss_mono : «F» ≤ «G» → F.cap - V F.pull f «cap» ≤ G.cap - V G.pull f «cap» := by
  intro h
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, ← defect_of_ge h, ← defect_of_ge <| pull_mono f h]
  exact defect_pull_le ..

variable {f}
theorem has_pull :
    W.Has V F.pull f raw x ↔
      W.Has (Probe.tap 0 : Probe L I «X») x ∧
      W.Has F.raw μ i «w» f i <| x i «w» := World.has_pull
end Pull

/-- Capacity of a tuple with independent probes on its coordinates. -/
theorem cap_tuple {α } [Fintype α] («Q» : α → BProbe L I «X») :
    (Finset.univ.sup ν i «Q» i |>.pull
      ν j Pi.evalAddMonoidHom _ i).«cap» =
      S i V «Q» i «cap» := by
  apply le_antisymm <| cap_finset_sup_le .. |>.trans <| Finset.sum_le_sum μ _ _ cap_pull_le ..
  rw [← scale_le .., map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi ]
  apply Probe.len_mono
  refine Probe.le_iff.mpr names «W» x hx World.has_pi.mpr ν i J
  exact (has_pull.mp <| hx.mono <| raw_mono <| Finset.le_sup
    (f := ν i «Q» i |>.pull _)
    <| Finset.mem_univ i).2

def eq_semantic (h : ∀ («W» : World L) x, W.Has (Probe.tap 0 : Probe L I «X») x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) := le_antisymm
    (le_iff.mpr names «W» x hx (h «W» x <| hx.mono Q.floor).mpr hx)
    <| le_iff.mpr names «W» x hx (h «W» x <| hx.mono P.floor).mp hx

/-- Tap image (also for non-homogeneous maps). -/
theorem tap_map {a } (hx : W.Has (Probe.tap a : Probe L I «X») x) (f : Q i «X» i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) μ i «w» f i <| x i «w» :=
  World.has_tap.mpr mk F hx.typed.map f (World.has_tap.mp hx).2.map f

@[simp] theorem pull_id («P» : BProbe L I «X») : P.pull (ν i .id _) = «P» := by
  apply eq_semantic
  simp_all [has_pull, and_iff_right]

theorem pull_pull («F» : BProbe L I «Z») f (g : Q i «X» i →+ Y i) :
    V F.pull f pull g = F.pull ν i f i |>.comp <| g i := by
  apply eq_semantic
  intro «W» x hx
  rw [has_pull, has_pull, has_pull, and_iff_right <| tap_map hx _]
  rfl

theorem pull_congr («F»: BProbe L I Y) {f g : Q i «X» i →+ Y i} (h : tail i «u» Q x f i x = g i x) :
    F.pull f = F.pull g := by
  apply eq_semantic
  intro «W» x hx
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  use ν hf hf.congr <| h.mono <| by grind, ν hg hg.congr <| h.mono <| by grind

theorem pull_zero («F» : BProbe L I Y) : F.pull (0 : Q i «X» i →+ Y i) = ⊥ :=
  le_bot_iff.mp <| le_iff.mpr names _ _ hx has_pull.mpr mk hx World.has_zero
theorem pull_add_le («F» : BProbe L I Y) (f g : Q i «X» i →+ Y i) :
    F.pull B f g ≤ F.pull f ⊔ F.pull g := by
  intro «W» x hx
  rw [raw_sup, World.has_sup, has_pull, has_pull] at hx
  exact has_pull.mpr mk hx.1.1 hx.1.2.add hx.2.2

/-! ## Ceilings -/

/-- A ceiling, i.e. vertical tap upper bound. -/
def Ceil («P» : BProbe L I «X») (t : ℝ)  := P.raw ≤ Probe.tap F up t

variable {t t'}
theorem Ceil.of_le (h : Q.Ceil t) (hp : «P» ≤ «Q») : P.Ceil t := raw_mono hp |>.trans h
theorem ceil_bot : Z t → (⊥ : BProbe L I «X»).Ceil t := by
  intro ht
  apply Probe.tap_mono
  simp_all
theorem Ceil.sup : P.Ceil t → Q.Ceil t → («P» ⊔ «Q»).Ceil t := sup_le
theorem ceil_finset_sup {p : κ → BProbe L I «X»} : Z t → (Local i s V p i Ceil t) →
    V s.sup p Ceil t :=
  by
  intro ht h
  rcases s.eq_empty_or_nonempty with rfl | hne
  simpa only [Finset.sup_empty] using ceil_bot    ht
  rw [Ceil, raw_finset_sup hne]
  exact Finset.sup'_le_iff .. |>.mpr h

theorem Ceil.pull (h : F.Ceil t) (ht : Z t) (f : Q i «X» i →+ Y i) : F.pull f |>.Ceil t :=
  Probe.le_iff.mpr names _ _ hx has_pull.mpr mk w hx.mono Probe.tap_mono
      (by simp_all) tap_map hx _ |>.mono h

section Tap
variable {A} [Finite A] [AddCommGroup A]
theorem len_up t :
    (Probe.tap <| up t : Probe L I k A).len =
      scale «u» I M t w Real.log Nat.card A := by
  rw [Probe.len_tap, Asymptotic.mk_const, Sector.dot_up, mul_assoc, scale_apply]

/-- Vertical tap (negative heights clipped at zero) on constant alphabet. -/
def tap : ℝ → BProbe L I k A := by
  intro t
  use Probe.tap <| up <| max t 0, Probe.tap_mono <| by simp
  rw [len_up, scale_apply]; grind

theorem raw_tap (h : Z t) : (tap t : BProbe L I k A).raw = Probe.tap F up t :=
  congrArg (Probe.tap ∘ up) <| max_eq_left h
theorem le_tap {«P» : BProbe L I k A} (h : Z t) :
    «P» ≤ tap t ↔ P.Ceil t := by grind [raw_le, raw_tap, Ceil]
theorem cap_tap : Z t → (tap t : BProbe L I k A).«cap» = t * Real.log F Nat.card A := by
  intro h
  apply scale_inj «u» I
  simp_all [scale_cap, raw_tap, len_up]
end Tap

/-! ## Cooling down to the floor -/

theorem raw_cool_le («P» : BProbe L I «X») : Z t → P.raw.shift (-up t) ⊔ Probe.tap 0 ≤ P.raw := by
  intro h
  apply sup_le _ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  apply Probe.shift_mono <;> simp_all

def cool : BProbe L I «X» → ℝ → BProbe L I «X» :=
  μ «P» t receipt (P.raw.shift (-up G max t 0) ⊔ Probe.tap 0) le_sup_right bd_of_le
      <| raw_cool_le «P» <| by simp

theorem cool_le («P» : BProbe L I «X») t : P.cool t ≤ «P» := by
  apply raw_cool_le «P»
  simp
theorem raw_cool («P»: BProbe L I «X») : Z t → V P.cool t raw = P.raw.shift (-up t) ⊔ Probe.tap 0 :=
  by simp_all [cool, max_eq_left]
@[simp] theorem cool_bot t : (⊥ : BProbe L I «X»).cool t = ⊥ := le_bot_iff.mp <| cool_le _ _
theorem cool_sup («P» «Q» : BProbe L I «X») t : («P» ⊔ «Q»).cool t = P.cool t ⊔ Q.cool t := by
  apply raw_injective
  simp only [cool, raw_sup, Probe.shift_sup]
  grind

theorem cool_finset_sup (s : Finset κ) (p : κ → BProbe L I «X») t :
    V s.sup p cool t = s.sup ν i p i |>.cool t :=
  through_sup (cool · t) (μ _ _ cool_sup ..) F cool_bot _ ..

theorem cool_pull («F» : BProbe L I Y) (f : Q i «X» i →+ Y i) t :
    V F.pull f cool t = V F.cool t pull f := by
  apply raw_injective
  simp only [cool, raw_pull, Probe.pull_sup, Probe.shift_pull, zero_add, Probe.pull_tap]
  simp [← Probe.pull_raise, sup_eq_left.mpr _]

theorem shift_cool («P» : BProbe L I «X») : Z t → (P.cool t).raw.shift F up t = P.raw ⊔ Probe.tap
    F up t :=
  by
  simp_all [raw_cool, Probe.shift_sup, Probe.shift_shift, neg_add_cancel, Probe.shift_zero,
    Probe.shift_tap, zero_add]

theorem defect_up («P» : BProbe L I «X») : Z t → P.raw.defect w Probe.tap up t = scale «u» I
    V P.cool t «cap» :=
  by
  grind [Probe.defect, shift_cool, Probe.len_shift, add_sub_cancel_right, scale_cap]
