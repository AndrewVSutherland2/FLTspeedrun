-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
section
open Filter Cone ProbeCalculus Asymptotic
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
  {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»} {«G»} [AddCommGroup «G»] [Finite «G»]
  {I «J» J' «T»}

variable («R» : Read L k A) {f } (hf : A.Typed I f)
include hf
lemma fresh
    (h: «T» ≤ I) {«P» «Q»: Probe L I _}: «P» ≤ «Q» → P.res «T» = .tap 0 → Q.defect «P»
        = V Q.res «T» defect
        F .tap 0 → (R.left (k Env.atom «T» «G») ⊔ Q.read μ _ z f z.1 + z.2).cost =
      («R» ⊔ P.read k f).cost + Q.defect «P» := by
  intro hle hfresh hdef
  let «B» := Env.atom «T» «G»
  let g (z : «X» × «G») := f z.1 + z.2
  have hf' : tail _ u.toFilter A.Typed .. := .of_forall k hf
  have hg : tail _ u.toFilter V A.prod «B» Typed I g := .of_forall fun _ _ _ e => congrArg₂ _
    F hf e.1 <| e.2 h
  have hfst : tail _ u.toFilter (A.prod «B»).«Local» .. := .of_forall k Env.local_fst
  -- The old probe is invariant under noise.
  have eq : (P.read k f).left _ =
      P.read k g
  apply Read.ext
  intro «W» z hz
  rw [World.sees_comap hfst, World.sees_read hf', World.sees_read hg]
  have hy  :=
    (World.has_res h |>.mp <| by
      rw [hfresh, World.has_tap]
      exact World.assigns_atom.mp (World.assigns_prod.mp hz).2).2
  use fun receipt _ _ hx => mk hz hx.add hy,fun mk _ hx => receipt hz
      (World.assigns_prod.mp hz |>.1) hx.sub hy |>.congr <| .of_forall k by ext; simp [g]
  unfold Read.left at eq
  apply le_antisymm
  rw [← Read.cost_left (k «B») <| «R» ⊔ _]
  unfold Read.left
  rw [Read.comap_sup hfst, eq]
  exact Probe.read_ub hg .. |>.sup_left _ |>.cost
  rw [hdef, ← Probe.cost_read_id]
  refine Read.cost_decouple' J (Q.read k f) J
  rw [Read.left, Read.comap_sup hfst, eq]
  exact sup_le_sup_left G Probe.read_mono hg hle _
  -- The new probe, if available also on x, recovers its restriction on y.
  intro «W» z hz
  rw [World.sees_comap <| .of_forall k Env.local_snd,
    World.sees_read <| .of_forall k Env.typed_atom,
    World.has_res h]
  have hy := World.assigns_prod.mp hz.assigns |>.2
  let localVal := World.sees_sup.mp hz
  use hz.assigns, hy, World.assigns_atom.mp hy |>.1, (World.sees_read hg |>.mp (World.sees_sup.mp
    localVal.1).2).2.sub (World.sees_read hf' |>.mp
    (World.sees_comap hfst |>.mp localVal.2).2).2 |>.congr <| .of_forall k by
      ext; simp [g]

/-- Growing the mask from `J` to `J'` while adding independent noise. -/
lemma grow_mask (hs : J'.Bisect «J» «T») (hi : J' ≤ I) {t } : Z t → (R.left (k Env.atom «T» «G») ⊔
      (Probe.mask (I := I) J' 0 <| up t).read μ _ z f z.1 + z.2).cost =
        («R» ⊔ (Probe.mask (I := I) «J» 0 <| up t).read k f).cost +
          const «u» M M T.mass t w Real.log Nat.card «G» := by
  intro ht
  let m U : Probe L I k «G» := Probe.mask U 0 <| up t
  have hl := hs.left_le.trans hi
  have hr := hs.right_le.trans hi
  let localVal := m J'
  have hon {U } (hu : U ≤ J') : localVal.res U = Probe.tap F up t
  rw [← Probe.res_res _ hi hu, Probe.res_mask _ _ hi, Probe.res_tap _ hu]
  have hle : m «J» ≤ localVal :=
    (Probe.focus_le_iff hl <| Probe.tap_le_mask hi μ _ _ by simp [ht]).mpr
      V hon hs.left_le ge
  have len {U } (hu : U ≤ I) :
      V m U len = const «u» M M U.mass t w Real.log Nat.card «G»
  simpa [Probe.len_tap, mk_const, m, Probe.mask] using Probe.cap_focus
    (Probe.tap <| up t : Probe L U k «G») 0 hu
  have cost : localVal.defect F m «J» = const «u» M M T.mass t w Real.log Nat.card «G»
  rw [Probe.defect_of_ge hle, len hi, len hl, hs.elim (·.mass) ν h h.mass.trans <|
    add_comm .., ← map_sub]
  ring
  rw [← cost]
  apply fresh «R» hf hr hle <| Probe.res_mask_apart _ _ hl hr hs.apart
  rw [cost, hon hs.right_le, Probe.defect_of_ge <| Probe.tap_mono <| by simp [ht]]
  simp [Probe.len_tap, mk_const]
end

/-!
# Reducing the tests needed to construct a system

In order to construct a pricing system (`WindowPrice.System`), given a
candidate (`WindowPrice.Frame`), we only have to check the properties on
tests with **literal** taps: ordinary (finite residue) taps, without
sector masking.

We grow the mask of a residue tap with `WindowPrice.Unmask` and pay an exact
surcharge, and approximate exact taps by residue ones via the shadow
results.
-/

open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical
variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
def Tap.Literal (a : Tap K A)  := a.m ≠ 0 ∧ a.cut.J = a.cut.I
def Test.Literal (t : Test K A)  := R a h (.tap a, h) ∈ t → a.Literal
section Grow
variable {J' «T» : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J «T») (hi)
/-- Add a new noise atom to the value. -/
def grow : Tap K <| A.prod <| Env.atom «T» <| ModO K a.m :=
  ⟨.«mk» a.cut.I J' hi, ν z V modO_surjective B G modO a.m F a.x z.1 z.2 choose,
    by
      intro x y e
      dsimp
      rw [a.typed e.1, e.2 <| s.right_le.trans hi],
    a.m⟩

end Grow

section Pull
variable {Y} {«E» : Env Y} (t : Test K A)
section
variable {f} (hf : E.Local A f)
omit [NumberField K] in
lemma all_pull p :
    V t.pull hf All p ↔ t.All ν «w» p <| w.pull hf := by
  induction t using Test.induct2 <;> simp_all

omit [NumberField K] in
lemma discount_pull d :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Test.induct2 <;> simp_all
end

variable [Finite «X»] [Finite Y] [Nonempty Y]

lemma fee_left : (t.pull <| Env.local_fst («B» := «E»)).«fee» = t.fee := by
  have auxLemma («w» : Win K A) : (w.pull <| Env.local_fst («B» := «E»)).rms = w.rms
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp only [Win.rms, (by ext; simp : @Finset.univ _ F Fintype.ofFinite _ =
      T Finset.univ F Finset «X» ×ˢ T Finset.univ F Finset Y), Finset.expect_product]
  simp
  induction t using Test.induct2 <;> simp_all [auxLemma]
end Pull

section Steps
variable [Profiles] [Finite «X»] [Nonempty «X»] («F» : Frame K)
variable (t) (a : Tap K A)
lemma ok_grow h [NeZero a.m]
    {J' «T» } (s : J'.Bisect a.cut.J «T») (hi : J' ≤ a.cut.I)
    (ih : F.OK <| t.pull Env.local_fst + Test.tap W grow a s hi h) : F.OK <| t + Test.tap a h := by
  have auxLemma [NeZero a.m]
    {v } {κ} {b : TestPrice K} (hb : b.At v κ) t h :
    b.cost (t.pull Env.local_fst + Test.tap W grow a s hi h) =
      b.cost B t G Test.tap a h +
        T.mass * max h 0 * Real.log F Nat.card G ModO K a.m
  apply hb.eq F .cost _ <| .add F .cost _ <| .const _
  intro L
  rw [← Asymptotic.const_inj , map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh|hh
  rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh]
  simpa [hh] using Read.cost_left ..
  rw [max_eq_left hh]
  simp only [Tap.read, grow]
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simp only [modO_surjective _ |>.choose_spec]
  exact grow_mask _ F a.typed.post _ s hi hh
  apply F.ok_limit _ _ (k ih) <| T.mass * max h 0 * Real.log F Nat.card G ModO K a.m
  simp [Test.Taps, all_pull]
  simp [Test.Pure, all_pull]
  simp [Test.Covered, all_pull]
  simp [fee_left]
  intro b _ _ hb d g hg
  apply tendsto_const_nhds.congr'
  refine .of_forall k J
  simp only [map_add, Test.tap, Test.discount_run, Cmd.discount,
    mul_zero, sub_zero, Test.scale_run, discount_pull, ← Test.pull_scale]
  rw [auxLemma hb]
  have e : g * max h 0 = max M g h 0
  rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
  grind

lemma ok_exact h (ha : a.m = 0)
    (ih : Q n F.OK <| t + Test.tap {a with m := u n} h) :
    F.OK <| t + Test.tap a h := by
  apply F.ok_limit _ _ ih 0
  simp
  simp
  simp
  simp
  intro b _ _ hb d g _
  simp
  refine tendsto_order.2 ⟨μ x hx J, μ x hx J⟩
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  let localVal := g * h
  filter_upwards [tendsto_add_atTop_nat 1 |>.eventually
    <| Read.tapMod_ub a.typed localVal _ <| sub_pos.mpr hy] with n hn
  refine hxy.trans_le <| sub_le_sub_iff_left F b.cost B w F Test.scale g F Test.discount d t G
      Test.tap a localVal |>.mp J
  refine sub_le_iff_le_add'.mpr <| hb.le F .cost _ G .add F .cost _ F .const _
    ν L L.testPrice_le_of_ub J
  simpa only [Test.read_add, Test.read_tap, Tap.read, ha] using hn L.series |>.sup_left _
  refine .of_forall ν n lt_of_le_of_lt (hb.le F .cost _ F .cost _ ν L L.testPrice_le J) hx
  simp only [Test.read_add, Test.read_tap, Tap.read, ha]
  exact sup_le_sup_left G Read.tapMod_dvd a.typed F dvd_zero _ _
end Steps

def gaps (I «J» : Sector)  := (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1
lemma grow_sector {I «J»}: «J» ≤ I → «J» ≠ I → ∃ J' «T» ,J'.Bisect «J» «T» ∧ J' ≤ I ∧ gaps I J'
    < gaps I «J» :=
  by
  intro h hne
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  have hlt  := hu.lt_of_ne (hne <| Sector.ext he.symm ·)
  obtain ⟨«T», ht⟩ := Sector.split_of_left he hlt
  use I, «T», .inl ht
  simp [gaps, he, hlt.ne]
  let J' : Sector := .«mk» I.lo J.hi <| hlt.trans J.lt
  obtain ⟨«T», ht⟩ := Sector.split_of_right (I := J') hlt rfl
  use J', «T», .inr ht, Sector.le_iff.mpr mk le_rfl hu
  simp [J', gaps, hlt.ne']

def weight : Cmd K A → ℕ
  | .win .. => 0
  | .tap a => gaps a.cut.I a.cut.J + if a.m = 0 then 1 else 0

def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp <| Multiset.mapAddMonoidHom ν ch weight ch.1

omit [NumberField K] in
lemma fuel_run (c : Cmd K A) h : fuel G Test.run c h = weight c := by
  simp [fuel, Test.run]

omit [NumberField K] in
lemma fuel_pull (t : Test K A) {Y } {«E» : Env Y} {f} (hf : E.Local A f) :
    fuel F t.pull hf = fuel t := by
  induction t using Test.induct2 <;> simp_all [fuel_run, weight]

/-- It suffices to check literal tests. -/
lemma Frame.reduce [Profiles] («F» : Frame K)
    (h : ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
      (t : Test K A), t.Literal → F.OK t) :
    Nonempty <| System K := by
  apply F.assemble
  intro «X» _ _ A t
  induction he : fuel t using Nat.strong_induction_on generalizing «X» with
  | _ n ih =>
    by_cases hl : t.Literal
    exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap .. at ht'
    subst t
    by_cases ha : a.m = 0
    refine ok_exact «F» t' a d ha ν m ih _ J _ rfl
    simp [← he, fuel_run, weight, ha]
    have : NeZero a.m := .«mk» ha
    obtain ⟨J', «T», s, hi, hg⟩ := grow_sector a.cut.le (hbad ⟨ha, ·⟩)
    refine ok_grow «F» t' a d s hi <| ih _ J _ rfl
    simpa [← he, fuel_run, weight, fuel_pull, grow]
