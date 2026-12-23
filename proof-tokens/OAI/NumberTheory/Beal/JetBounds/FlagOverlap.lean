-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.OverlapDescent
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.FlagOverlap
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (overlapCoords)
variable {c : Cut} {d}
/-! ## Supply above the basal height -/

section
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
variable [ΣK i Finite Y] [ΣK i AddCommGroup Y]
  {«P» «Q»} {«G» : BProbe L c.J Y} {x : W.Val «X»}
def Gets («W» : World L) (c : Cut) (d : ℝ) («P» : BProbe L c.J «X») (x : W.Val «X»)  :=
  W.Has G V P.raw.shift F up d focus c.I 0 x
def Gets.mono (hx : Gets «W» c d «P» x) (h : «Q» ≤ «P») :=
  World.Has.mono hx <| Probe.focus_mono c.le <| Probe.shift_le_shift_iff.mpr h
theorem gets_sup : Gets «W» c d («P» ⊔ «Q») x ↔ Gets «W» c d «P» x ∧ Gets «W» c d «Q» x := by
  unfold Gets
  rw [raw_sup, Probe.shift_sup, Probe.focus_sup _ _ _ c.le, World.has_sup]

theorem gets_bot : Gets «W» c d ⊥ x ↔ W.Has (Probe.mask c.J 0 <| up d : Probe L c.I «X») x := by
  rw [Gets, raw_bot, Probe.shift_tap, zero_add]; rfl

theorem gets_all {α } {«S»: Finset α} {f } : Gets «W» c d ⊥ x → (Local i «S» Gets «W» c d F f i x) →
    Gets «W» c d F S.sup f x :=
  by
  classical
  induction «S» using Finset.induction_on with
  | empty => simpa
  | insert  =>
    rw [Finset.sup_insert, gets_sup]
    grind

theorem gets_pull (hd : Z d) {f } (hx : Gets «W» c d ⊥ x) :
    Gets «W» c d F G.pull f x ↔ Gets «W» c d «G» μ i «w» f i <| x i «w» := by
  have h : Local r c.J temp r 0 ≤ temp r F up d
  intro _ _
  simpa
  rw [gets_bot] at hx
  unfold Gets
  rw [raw_pull, Probe.shift_pull, zero_add, Probe.pull_raise _ _ h, Probe.focus_sup _ _ _ c.le,
    ← Probe.pull_focus _ _ _ c.le, World.has_sup, World.has_pull]
  use ν hh hh.1.2, (.intro ⟨hx.mono <| Probe.tap_le_mask c.le h, ·⟩ hx)

theorem gets_cool: Z d → Gets «W» c d ⊥ x → W.SuppliesAtCut c «P» x → Gets «W» c d F P.cool d x:= by
  intro hd hx hp
  rw [Gets, shift_cool «P» hd, Probe.focus_sup _ _ _ c.le, World.has_sup]
  use hp, gets_bot.mp hx

variable {K} [Field K] [NumberField K]
  {α : Type} {x : α → W.Val (k 𝓞 K)}
def reduceTuple n («W» : World L) (x : α → W.Val k 𝓞 K) :
    W.Val k α → ModO K n := names i «w» j modO n <| x j i «w»
variable [Finite α]
theorem basal (hx : Q i W.HasTapMod c d 0 <| x i) n [NeZero n] :
    Gets «W» c d ⊥ <| reduceTuple n «W» x :=
  gets_bot.mpr <| World.has_mask_pi  c.le _ |>.mpr ν i hx i |>.send_exact k modO n |>.toAddMonoidHom

theorem gets_lower {n m } [NeZero m] [NeZero n]
    {«P» }
    (hd : Z d) (hx : Q i W.HasTapMod c d 0 <| x i) h :
    Gets «W» c d w P.pull lower h W reduceTuple n «W» x
        ↔ Gets «W» c d «P» W reduceTuple m «W» x:= by
  rw [gets_pull hd <| basal hx n]
  exact iff_of_eq <| congrArg _
    <| funext ν i funext ν «w» lower_modO ..
end

open OAI.NumberTheory.Transcendence.Arith Profile
variable {K} [Field K] [NumberField K]
  {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W»}
  {«P» : Prism v.resPrime K} {b}
  {«T» : Frame L.series «P» b}
variable {s}
variable {A U x}
/-! ## Taps -/

theorem by_taps : Z d → Z U → V s.flag v «w» /2 ≤ A → (Q i W.HasTapMod c d 0 <| x i) →
    (Q i W.HasTapMod c B d U 0 <| x F .inl i - S j s.L i j • x F .inr j) →
        (W.HasTapMod c B d B A cap V s.flag v «w» 2 0 <| S j V s.flag v α j • x F .inr j) →
        (W.HasTapMod c B d C A cap V s.flag v «w» 2 0 <| S j V s.flag v β j • x F .inr j) →
        Gets «W» c d (meet «T» s c.J A U)
    W reduceTuple _ «W» x :=
  by
  have auxLemma (hd : Z d) (hx : Q i W.HasTapMod c d 0 <| x i) {t } (ht : Z t)
    (f : Coord .. →+ b.alphabet K) {y} (hy : W.HasTapMod c B d t 0 y)
    (he : R i «w» f (reduceTuple _ «W» x i «w») = modO _ G y i «w») :
    Gets «W» c d G listen t f <| reduceTuple _ «W» x
  rw [listen, gets_pull hd <| basal hx _, Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact k modO _ |>.toAddMonoidHom
  intro hd hu hA hx hc ha hb
  apply Gets.mono _ inf_le_right
  rw [taps, gets_sup, gets_sup]
  refine receipt J (auxLemma hd hx (by linarith [hA,s.flag v |>.w_nonneg]) _ ha J) auxLemma hd hx
      (sub_nonneg.mpr hA) _ hb J
  refine gets_all G basal hx _ μ i _ auxLemma hd hx hu _ F hc i k k J
  simp [cipher, reduceTuple]
  all_goals simp [flag, reduceTuple, zsmul_eq_mul]

/-! ## Markers -/

theorem by_marker [Profiles] (h : Ready «T») : Z d → Z U → G (Strip.rect b s.band
    <| d+U).Flat s.band B d U → (Q i W.HasTapMod c d 0 <| x i) →
    (Q τ L.Feeds «W» c ⟨τ, s.band.scale κ h.pos⟩ B d U <| x <| .inl <| s.slot τ) → Gets «W» c d
    (meet «T» s c.J A U) W reduceTuple _ «W» x :=
  by
  intro hd hu hs hx hf
  apply Gets.mono _ inf_le_left
  apply gets_all <| basal hx _
  intro τ _
  rw [want, gets_pull hd <| basal hx _]
  apply (gets_cool hd (gets_bot.mpr <| hx _ |>.send_exact (T.global · |>.toAddMonoidHom)) <|
    h.feeds F Nat.zero_le _ F hf τ mk hs.ceil names r _ hr hs.onBand ν hmem by
    apply hr
    rwa [freq_zero, Band.mul_mem_scale]).mono
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc⟩ := Strip.le_rect   hu |>.mp le_rfl
  refine T.jet_mono _ _ _ <| ho.le μ r hr X hc r F s.band.mem_pos hr trans J
  simp [Strip.cool_apply, hd, hs.of_mem, hr, add_sub_cancel_left]
end FlagOverlap

open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
  OAI.NumberTheory.Transcendence.Arith Profile
variable {K} [Field K] [NumberField K]
  {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W»}
  {«P» : Prism v.resPrime K} {b}
  {«T» : Frame L.series «P» b} {x}
section
variable [Profiles] {s}
set_option maxHeartbeats 800000 in
theorem Ready.leafPack [IsGalois ℚ K] {g : Strip b} {t }
    (h : Ready «T») (a : Marker.Active s «P» 1 g t cap 1 2 <| by norm_num) I :
    Nonempty <| L.LeafPack h.pos s I t <| Marker.loss s «P» := by
  let «M» := T.mark s I 1 g
  refine .intro ⟨_, M.raw, M.floor, J, J⟩
  rw [Probe.cap_zero, M.len_raw, T.cap_mark a I le_rfl <| by decide]
  norm_num
  intro «W» x ht hf hp τ
  let D := s.band.scale cap κ 2 <| div_pos h.pos <| by norm_num
  refine h.realizesProfile_iff (g := g)  F Nat.zero_le _ τ
    Res D.window_up J |>.mpr receipt F ht _ F hf _ World.supplies_full.mpr J
  intro r hr
  rw [a.flat.2 r hr, freq_zero]
  have eq : r ∈ s.band.scale cap 1 2 (by norm_num) ↔ κ*r ∈ D
  rw [Band.mem_scale, Band.mem_scale]
  have := h.pos
  rw [show κ*r / cap κ 2 = r / cap 1 2 by field_simp]
  by_cases hm : κ*r ∈ D
  rw [D.up_of_mem _ _ hm, Band.up_of_mem _ _ _ <| eq.mpr hm]
  rw [D.up_of_notMem _ _ hm, Band.up_of_notMem _ _ _ <| mt eq.mp hm]
  exact (has_pull.mp <| hp.mono <| raw_mono <| Finset.le_sup (f := ν σ T.jet .. |>.pull
    _) <| Finset.mem_univ τ).2
end

variable [Profiles] {s}
open ScaledModel (overlapCoords)
open FlagOverlap
theorem flagOverlap [IsGalois ℚ K] (lower : Lower K)
    s (v : FinPlace K) A : V s.flag v «w» /2 ≤ A → E loss Z loss ∧
    (tail t atTop ∀ {κ } (L : ScaledModel v κ) hk I,
      Nonempty <| L.LeafPack hk s I t loss) ∧
    tail U atTop E q OVal q ∧
      ∀ {κ } (L : ScaledModel v κ) hk
        N [NeZero N] (_ : q ∣ N) c d (_ : Z d),
        Nonempty <| L.FlagOverlap hk s c d A U loss N := by
  intro hA
  obtain ⟨«P», hp⟩ := lower v
  use Marker.loss s «P», Marker.loss_nonneg ..
  constructor
  filter_upwards [Marker.eventually_active s ..] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨«T», hr⟩ := hp L hk b
  exact Ready.leafPack  ⟨hk, hr⟩ hb I
  filter_upwards [eventually_ge_atTop 0, eventually_gain «P» hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt <| s.band.hi * U / Real.log v.resPrime.val
  rw [div_lt_iff₀ <| prime_log_pos _] at he
  use v.resPrime.val ^ M e 2, pow_pos v.resPrime.prop.pos _
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ := (hg.and <| (ample_rect v.resPrime s.band <| add_nonneg hd
    hu).and <| ample_ge _ 0 0 _).exists
  obtain ⟨«T», hr⟩ := hp L hk b
  -- Descend the marker/tap meet to the fixed precision, then raise the floor.
  have bd := pow_dvd_pow v.resPrime.val big
  obtain ⟨«Q», hq, ceil⟩ := descend  (I := c.J) «T» hu he.le bd
  let «R» := Q.pull <| FlagOverlap.lower dvd
  have hc : gain s v A G Marker.loss s «P» ≤ R.cap
  rw [cap_pull _ _ <| surj_lower .., ← cap_pull F FlagOverlap.lower bd «Q» <| surj_lower .., hq]
  exact price ..
  have via {«W» x }
      (hx : Q i W.HasTapMod c d 0 <| x i) :
      Gets «W» c d «R» W reduceTuple _ «W» x ↔
      Gets «W» c d (meet «T» s c.J A U) W reduceTuple _ «W» x
  simpa  [← hq, gets_lower hd hx bd] using gets_lower hd hx dvd
  refine .intro ⟨R.raw.shift <| up d, J, J, J, J, J⟩
  simpa  [Probe.shift_tap] using Probe.shift_le_shift_iff (a := up d).mpr R.floor
  rw [add_comm .., up_add, ← Probe.shift_tap]
  exact Probe.shift_le_shift_iff.mpr <| ceil.pull hu _
  rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
  exact scale_le .. |>.mpr hc
  intro «W» x hx hf
  exact via hx |>.mpr <| by_marker  ⟨hk, hr⟩ hd hu size hx hf
  intro «W» x hx hc ha hb
  exact via hx |>.mpr <| by_taps hd hu hA hx hc ha hb
