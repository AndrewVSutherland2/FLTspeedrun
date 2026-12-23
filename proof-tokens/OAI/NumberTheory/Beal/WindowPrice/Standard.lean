-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Test
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
import OAI.NumberTheory.Beal.SectorTap
noncomputable section
/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
/-- An oracle telling the total price for any test. -/
structure TestPrice K [Field K] where
  cost {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} : Test K A → ℝ

namespace TestPrice
variable {K} [Field K] {b b' : TestPrice K}
/-- Affine expressions in prices. -/
inductive Aff : (TestPrice K → ℝ) → Prop
  | const c : Aff k c
  | cost {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} (t : Test K A) :
      Aff ν b b.cost t
  | add {f g} : Aff f → Aff g → Aff ν b f b + g b
  | const_mul c {f} : Aff f → Aff (c * f ·)

/-- The oracle can be simulated (for affine inequalities) by the specified
family of oracles. Transfer an inequality by supplying its two
affine derivations, for example `h.le (.cost t) (.add (.cost t') (.const c))`
for an estimate with additive slack `c`. -/
structure Transfer b {ι } (c : ι → TestPrice K)  where
  le {f g} : Aff f → Aff g → (Q i f F c i ≤ g F c i) → f b ≤ g b

variable {f g : TestPrice K → ℝ}
theorem Aff.sub : Aff f → Aff g → Aff ν b f b - g b := by
  intro hf hg
  simpa  [sub_eq_add_neg] using hf.add <| hg.const_mul <| -1

theorem Aff.div_const (hf : Aff f) c : Aff (f · / c) := by
  simpa  [div_eq_inv_mul] using hf.const_mul _

theorem Aff.sum {ι } s {f : TestPrice K → ι → ℝ}
    (hf : Local i s Aff (f · i)) : Aff (∑ i ∈ s, f · i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Aff.const ..
  | insert i s h ih =>
    simpa [Finset.sum_insert h] using (hf i <| by simp).add <| ih μ j hj by
      apply hf
      simp [hj]

variable {ι : Sort*} {c : ι → TestPrice K}
theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : Q i f F c i = g F c i) : f b = g b :=
  le_antisymm (h.le hf hg (he · |>.le)) <| h.le hg hf (he · |>.ge)

theorem transfer_of_eq i (e : b = c i) : Transfer b c := ⟨names _ _ h e.symm ▸ h i⟩
theorem Transfer.trans {ι' } {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : Q i Transfer F c i d) : Transfer b d :=
  ⟨names hf hg e h.le hf hg ν i h' i |>.le hf hg e⟩

theorem Transfer.reindex {ι' d } (h : Transfer b c)
    (g : ι → ι') (he : Q i c i = d F g i) : Transfer b d :=
  h.trans (transfer_of_eq _ <| he ·)

/-- Agreement on all windowless tests. -/
def SameTaps (b b' : TestPrice K)  :=
  ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t
end TestPrice
end OAI.NumberTheory.Beal.WindowPrice

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
variable {«X»} {A : Env «X»}
section
variable («w» : Win K A)
/-- Top correction before division by frequency. -/
def Win.slope (v : FinPlace K) (κ : ℝ)  := κ * - Real.log F v.abv w.d
@[simp] theorem Win.slope_zero : w.slope v 0 = 0 := by simp [slope]
end
@[simp] theorem Win.slope_one {«w» : Win K A} : w.d = 1 → w.slope v κ = 0 := by
  intro h
  simp [slope, h]

variable [Finite «X»] [Nonempty «X»]
def Tap.read : Tap K A → ℝ → Read L.series k A := μ t h .tapMod t.cut h t.m t.x

/-- Ask with slope `s`, i.e. top `h+s/r` at frequency `r`, clipped at zero.
No other correction; does *not* use the denominator. -/
def Win.read : Win K A → Band → ℝ → ℝ → Read L.series k A :=
  fun «w» D h s => (L.view w.cut Shape.id 0 <| D.lid 0 h s).read μ j x L.glob j <| w.x x
@[simp] def Cmd.read : Cmd K A → ℝ → Read L.series k A
  | .tap t, h => t.read L h
  | .win «w» D, h => w.read L D h <| w.slope v κ

def Test.read (t : Test K A)  :=
  (t.map ν ch ch.1.read L ch.2).sup

namespace Test
@[simp] theorem read_zero : read L T 0 G Test K A = ⊥ := by simp [read]
@[simp] theorem read_add (t t' : Test K A) : read L B t t' = t.read L ⊔ t'.read L := by
  simp [read, Multiset.sup_add]

@[simp] theorem read_run (c : Cmd K A) h : read L G run c h = c.read L h := by
  simp [read, run]

theorem read_tap (t : Tap K A) h : read L G tap t h = t.read L h := by simp
theorem read_win («w» : Win K A) D h :
    (win «w» D h).read L = w.read L D h G w.slope v κ := by simp
@[simp] theorem read_sum {ι } s (t : ι → Test K A) :
    read L (∑ i ∈ s, t i) = s.sup ν i t i |>.read L := by
  classical
  induction s using Finset.induction_on <;> simp_all
end Test
end WindowPrice

/-- Charge for a test according to the cost of the corresponding reading.
We apply `st` here; we'll show later that these costs are standard. -/
def ScaledModel.testPrice : WindowPrice.TestPrice K where
  cost t := Asymptotic.st V t.read L cost

namespace WindowPrice
open Filter
variable {«X» : Type} [Finite «X»] [Nonempty «X»] {A : Env «X»}
variable {L} {«W» : World L.series} {x : W.Val (k «X»)}
theorem Tap.sees_read {t : Tap K A} {h } :
    W.Sees G t.read L h x ↔ W.Assigns (k A) x ∧
      W.HasTapMod t.cut h t.m μ j ω t.x <| x j ω := World.sees_tapMod t.typed

omit [Finite «X»] [Nonempty «X»] in
theorem Win.glob_typed («w» : Win K A) : tail j L.U A.Typed w.cut.I (L.glob j <| w.x ·) :=
  Eventually.of_forall k w.typed.post _
theorem Win.sees_read {«w» : Win K A} {D h s } :
    W.Sees (w.read L D h s) x ↔ W.Assigns (k A) x ∧
      L.RealizesProfile «W» w.cut W D.lid 0 h s μ j ω w.x <| x j ω := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right ν hx ⟨ν hh ⟨hx.typed
      <| Eventually.of_forall k w.typed,hx.zero.map _,hh⟩,(·.has)⟩

namespace Win
variable (L) [L.WindowLaws]
  («w» : Win K A) {D «E» : Band} {h s h' s' : ℝ}
theorem read_mono_band : D ≤ «E» → (Local r D h + s/r ≤ h' + s'/r) → w.read L D h s
    ≤ w.read L «E» h' s' :=
  by
  intro le ht
  refine Probe.read_mono w.glob_typed <| L.view_mono (D.window_lid ..).toRadial
    (E.window_lid ..).toRadial μ r hr J
  by_cases hd : r ∈ D
  simpa [D.lid_of_mem _ _ _ hd, E.lid_of_mem _ _ _ <| le hd] using max_le_max_left _ <| ht _ hd
  simpa [D.lid_of_notMem _ _ _ hd] using E.window_lid .. |>.le hr

theorem read_mono_top (ht : Local r D h + s/r ≤ h' + s'/r) : w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_band L le_rfl ht

theorem read_le_tap_top {d} (ht : Local r D h + s/r ≤ d) :
    w.read L D h s ≤ Read.tap F up d k w.x :=
  (by
    intro «W» x h
    obtain ⟨ha, he⟩ := World.sees_tapMod w.typed |>.mp h
    refine sees_read.mpr mk ha .of_exact he (D.window_lid ..).toRadial μ r _ J
    by_cases hd : r ∈ D
    exact D.lid_of_mem _ _ _ hd ▸ max_le_max_left _ G ht _ hd
    exact D.lid_of_notMem _ _ _ hd ▸ le_max_left .. : w.read L D h s
        ≤ Read.tapMod w.cut d 0 w.x).trans <| Read.tapMod_le_tap w.typed

theorem read_le_tap (hs : s ≤ 0) : w.read L D h s ≤ Read.tap F up h k w.x :=
  w.read_le_tap_top L μ _ hr add_le_of_nonpos_right
      <| div_nonpos_of_nonpos_of_nonneg hs V D.mem_pos hr le

def read_bot_of_nonpos (hh : h ≤ 0) (hs : s ≤ 0) := le_bot_iff.mp
    <| by simpa using w.read_le_tap_top L μ _ hr add_nonpos hh
        <| div_nonpos_of_nonpos_of_nonneg hs V D.mem_pos hr le

@[simp] theorem read_zero : w.read L D 0 0 = ⊥ := w.read_bot_of_nonpos L le_rfl le_rfl

open MeasureTheory
/-- Capacity bound. Excess height is bounded by `a + b/r` over this band. -/
theorem read_ub_excess {a b } (h₀ : Local r D Z a + b/r)
    (ht : Local r D h + s/r ≤ h' + s'/r + B a cap b r) :
    w.read L D h s |>.UB (w.read L D h' s')
      <| Asymptotic.const L.U <| w.cut.J.mass * B M D.len a M b D.width := by
  apply Probe.read_ub w.glob_typed .. |>.weaken
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := D.window_lid ..
  have hi : Integrable (ν r max (f r - g r) 0) logHaar
  simpa using! hf.logIntegrable.sub hg.logIntegrable |>.sup <| integrable_zero ..
  rw [L.view_defect hf.toRadial hg.toRadial hi, Nat.card_unique, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [show D.len * a + b * D.width = ∫ r, D.lid .. - 0 ∂logHaar by
    rw [D.integral_lid _ _ _ h₀, sub_zero]]
  apply integral_mono hi (D.window_lid ..).logIntegrable
  intro r
  by_cases hr : r ∈ D
  simp only [f, g, sub_zero, D.lid_of_mem _ _ _ hr]
  grind
  simp [f, g, D.lid_of_notMem _ _ _ hr]

theorem read_ub_top {a } (ha : Z a) (ht : Local r D h + s/r ≤ h' + s'/r + a) :
    w.read L D h s |>.UB (w.read L D h' s')
      <| Asymptotic.const L.U <| w.cut.J.mass * D.len * a := by
  rw [mul_assoc, ← add_zero <| D.len * a, ← zero_mul D.width]
  apply w.read_ub_excess L
  simpa using μ _ _ ha
  simpa

theorem read_ub (hh : h' ≤ h) :
    w.read L D h s |>.UB (w.read L D h' s)
      <| Asymptotic.const L.U <| w.cut.J.mass * D.len * C h h' :=
  w.read_ub_top L F sub_nonneg.mpr hh μ _ _ (by ring : _ = _).le

theorem read_ub_bot: Z h → Z s → (w.read L D h s).UB ⊥ G Asymptotic.const L.U M w.cut.J.mass B M
    D.len h M s D.width :=
  μ hh hs w.read_zero .. ▸
        w.read_ub_excess L (μ _ hr add_nonneg hh <| div_nonneg hs V D.mem_pos hr le) (by simp)

theorem interp_read_top {t H «S» } (ht : t ∈ Set.Icc 0 1)
    (hle : Local r D H + «S»/r ≤ C 1 t * B h cap s r + t * B h' cap s' r) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') <| w.read L D H «S» := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht J w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  simp only [D.lid_of_mem _ _ _ hr]
  have ht' := sub_nonneg.mpr ht.2
  apply max_le _ <| hle r hr |>.trans ..
  have := ht.1; positivity
  have := ht.1
  gcongr <;> exact le_max_right ..
  simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H } : t ∈ Set.Icc 0 1 → H ≤ C 1 t*h + t*h' → Read.Interp t (w.read L D h s)
    (w.read L D h' s) (w.read L D H s) :=
  μ ht hle w.interp_read_top L ht μ _ _ by
  apply add_le_add_left hle _ |>.trans_eq
  ring
end Win

variable (L)

section
variable (t : Tap K A)
theorem Tap.read_bot {h } : h ≤ 0 → t.read L h = ⊥ := Read.tapMod_nonpos t.typed
@[simp] theorem Tap.read_zero : t.read L 0 = ⊥ := t.read_bot L le_rfl
end

variable {Y} [Finite Y] [Nonempty Y] {«E» : Env Y} {f} (hf : E.Local A f)

theorem Cmd.read_pull (c : Cmd ..) h :
    Cmd.read L F c.pull hf h = X c.read L h comap k f := by
  cases c with
  | tap t => exact Read.comap_tapMod hf t.typed |>.symm
  | win «w» D => exact Read.comap_read (.of_forall k hf) w.glob_typed _ |>.symm

theorem Test.read_pull (t : Test ..) : (t.pull hf).read L = V t.read L comap k f := by
  induction t using Test.induct with
  | zero => rw [map_zero, read_zero, read_zero, Read.comap_bot <| .of_forall k hf]
  | run => rw [pull_run, read_run, read_run, Cmd.read_pull]
  | add a b ha hb =>
    rw [map_add, read_add, ha, hb, read_add, Read.comap_sup <| .of_forall k hf]

theorem Tap.interp_read (x : Tap K A) {t h h' H } (hle : H ≤ C 1 t*h + t*h') :
    Read.Interp t G x.read L h G x.read L h' <| x.read L H :=
  Read.interp_tapMod x.typed rfl |>.mono le_rfl le_rfl (Read.tapMod_mono x.typed hle : x.read L _
      ≤ x.read L _)

theorem Cmd.interp_read [L.WindowLaws] (c : Cmd K A) {t h h' H } : t ∈ Set.Icc 0 1 → H ≤ C 1 t*h
    + t*h' → Read.Interp t G c.read L h G c.read L h' G c.read L H :=
  by
  intro ht hle
  cases c with
  | tap x => exact x.interp_read L hle
  | win «w» D => exact w.interp_read L ht hle

/-- A uniform bound over all labs at a given place and temperature. -/
theorem Test.exists_ub (t : Test K A) v κ :
    E c ∀ (L : ScaledModel v κ) [L.WindowLaws], t.read L |>.UB ⊥ <| Asymptotic.const L.U c := by
  induction t using Test.induct2 with
  | zero => use 0
            simp [Read.ub_refl]
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    use c+d
    intro L _
    simpa using hc L |>.sup <| hd L
  | tap x h =>
    use x.cut.I.width (k max h 0) * Real.log V Set.range x.x ncard
    intro L _
    simp
    apply Read.UB.mono _ F Read.tapMod_le_tap x.typed le_rfl
    simpa [Asymptotic.mk_const] using Read.tap_ub   F up h 0
      <| .of_forall k x.typed
  | win «w» D h =>
    use w.cut.J.mass * (D.len * max h 0 + max G w.slope v κ 0 * D.width)
    intro L _
    rw [read_win]
    exact (w.read_ub_bot L Res le_max_right <| le_max_right ..).mono
      (w.read_mono_top L μ _ hr add_le_add Res le_max_left
          <| div_le_div_of_nonneg_right Res le_max_left
            V D.mem_pos hr le) le_rfl
end WindowPrice

namespace ScaledModel
open WindowPrice
variable [L.WindowLaws] {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
/-- Test prices really are the cost of the reading. -/
theorem const_testPrice (t : Test K A) :
    Asymptotic.const L.U F L.testPrice.cost t = V t.read L cost := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply Asymptotic.const_st_of_nonneg  V t.read L cost_nonneg
  simpa using hc L |>.cost

variable {t t' : Test K A}
theorem testPrice_le : t.read L ≤ t'.read L → L.testPrice.cost t
    ≤ L.testPrice.cost t' :=
  by
  intro h
  rw [← Asymptotic.const_le , const_testPrice, const_testPrice]
  exact Read.cost_mono h

omit [L.WindowLaws] in
theorem testPrice_congr : t.read L = t'.read L → L.testPrice.cost t
    = L.testPrice.cost t' :=
  congrArg ν r Asymptotic.st _
theorem testPrice_le_of_ub {c }
    (h : t.read L |>.UB F t'.read L <| Asymptotic.const L.U c) :
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  rw [← Asymptotic.const_le , map_add, const_testPrice, const_testPrice]
  exact h.cost
