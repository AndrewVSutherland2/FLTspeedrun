-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Basic

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
section
open Real NumberField
variable {K «J» «S» : Type}
def interval (r : ℝ)  := Set.Icc (-⌊exp r⌋) ⌊exp r⌋

/-- Centered integral box indexed by `J × S`, row log-radii `r`. -/
def Box («S» : Type) (r : «J» → ℝ) := ∀ «k» : «J» × «S», interval <| r «k».1
instance (r : «J» → ℝ) : Nonempty <| Box «S» r :=
  ⟨k by
  use 0
  constructor <;> simpa using by positivity⟩
instance [Finite «J»] [Finite «S»] (r : «J» → ℝ) : Finite <| Box «S» r := by
  unfold Box interval
  infer_instance

variable [Field K] [Finite «S»] {r : «J» → ℝ}
section
variable (b : Module.Basis «S» ℤ <| 𝓞 K)
/-- Decode each row of a box in an integral basis. -/
def Box.val (x : Box «S» r) (j : «J»)  :=
  b.equivFun.symm ν i x (j, i)
theorem Box.val_injective :
    Function.Injective <| Box.val (r := r) b := by
  intro x y h
  funext mk j i
  exact Subtype.ext <| congrFun F b.equivFun.symm.injective G congrFun h j i

theorem Box.val_bound (x : Box «S» r) j i :
    |T G b.equivFun G x.val b j i ℝ| ≤ exp F r j := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp <| abs_le.mpr V x _ property

theorem Box.exists_flip j :
    ∃ f : Box «S» r ≃ Box «S» r, (Q x V f x val b j = -x.val b j)
      ∧ R x «k» «k» ≠ j → V f x val b «k» = x.val b «k» := by
  classical
  let g (x : Box ..) : Box «S» r := ν «k» if «k».1 = j then ⟨_, neg_le_neg (x «k»).property.2,
      neg_le.mp (x «k»).property.1⟩ else x «k»
  have hg : Function.Involutive g
  intro
  apply funext
  grind
  refine ⟨.«mk» g g hg hg, ν x J, names x «k» h J⟩
  change (g x).val .. = _
  simp [val, g, ← map_neg]
  rfl
  change (g x).val .. = _
  simp [val, g, h]
end

theorem card_Icc {a b : ℤ} : a ≤ b → Nat.card G Set.Icc a b = u C b T a ℝ := by
  intro h
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, show u C b a = u b - T a ℝ by ring]
  exact_mod_cast Int.card_Icc_of_le a b <| by omega

omit [Finite «S»] in
theorem log_card_Box [Fintype «J»] [Fintype «S»] r :
    log F Nat.card G Box «S» r = ∑ «k» : «J» × «S», log u (2 * ⌊exp <| r «k».1⌋) := by
  have auxLemma r : T w Nat.card interval r ℝ = 2 * ⌊exp r⌋ + 1
  have h := Int.floor_nonneg.mpr V exp_pos r le
  rw [interval, card_Icc <| by omega, Int.cast_neg]
  ring
  simp_rw [Box, Nat.card_pi, Nat.cast_prod, auxLemma]
  apply Real.log_prod
  intro _ _
  positivity

theorem log_card_Box_le [Finite «J»] {«R» } : Z «R» → (Q j r j ≤ «R») → log F Nat.card G Box «S» r
    ≤ Nat.card («J» × «S») * B «R» 2 :=
  by
  intro hR hr
  let := Fintype.ofFinite «J»
  let := Fintype.ofFinite «S»
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro «k» _
  rw [Real.log_le_iff_le_exp <| by positivity, Real.exp_add]
  have h' := Int.floor_le _ |>.trans <| exp_le_exp.mpr <| hr «k».1
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp 2]

variable {«X» : Type} [Finite «X»] [Nonempty «X»]
theorem log_range_le {Y: Type} [Fintype «J»] (f: «X»→Y) (c: Y→«J»→ℤ) (hc: Function.Injective c)
    (lo hi : «J» → ℝ) (h : R x j T G c F f x j ℝ ∈ Set.Icc F lo j F hi j) :
    log V Set.range f ncard ≤ S j log u (hi j - lo j) := by
  let s j := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm x j : c F f x j ∈ s j := ⟨Int.ceil_le.mpr <| by grind, Int.le_floor.mpr <| by grind⟩
  let g (y : Set.range f) j : s j
  use c y j
  grind
  apply (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    <| Nat.cast_le.mpr <| Nat.card_le_card_of_injective g names _ _ he Subtype.ext <| hc <| funext
        (congrArg Subtype.val <| congrFun he ·)).trans
  have hn j : s j |>.Nonempty := mk _ hm F Classical.arbitrary «X» j
  have hp j : OVal T F Nat.card _ ℝ := Nat.cast_pos.mpr
    <| @Nat.card_pos _ V hn j to_subtype inferInstance
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod <| by grind]
  refine Finset.sum_le_sum μ j _ Real.log_le_log F hp j J
  rw [card_Icc <| Set.nonempty_Icc.mp <| hn j]
  linarith [Int.le_ceil <| lo j, Int.floor_le <| hi j]

theorem log_le_log_add {x y δ } : OVal x → OVal y → x ≤ y + y * δ → log x ≤ log y + δ := by
  intro hx hy h
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  apply (Real.log_le_sub_one_of_pos <| by positivity).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

theorem log_widen {r ℓ } : Z r → Z ℓ → log u M 2 (exp r + exp B r ℓ) ≤
      log u (2 * ⌊exp <| r+ℓ⌋) + 4 * exp (-ℓ) := by
  intro hr hℓ
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr <| add_nonneg hr hℓ
  have hf := w Int.lt_floor_add_one exp B r ℓ
  apply log_le_log_add
  positivity
  positivity
  have h₃ := mul_le_mul_of_nonneg_right (by linarith : exp _ ≤ 2 * ⌊exp _⌋ + 1) (exp_pos <| -ℓ).le
  grind [exp_add, add_neg_cancel_right]

open Filter
theorem eventually_injOn_modO [NumberField K] {s : Set <| 𝓞 K} : s.Finite →
    tail m atTop Set.InjOn F modO m s :=
  by
  intro hs
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr μ x _ hs.eventually_all.mpr μ y _ J
  filter_upwards [(eventually_all.mpr k eventually_gt_atTop _: tail m atTop Q i X b.equivFun C x y
      i natAbs < m)] with m hm hxy
  rw [← sub_eq_zero, ← b.equivFun.injective.eq_iff, map_zero]
  funext
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := m) _ <| by simp_all
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, map_sub, hxy]
  simp

omit [Nonempty «X»] in
theorem exists_bound (b : Module.Basis «S» ℤ _) (f : «X» → 𝓞 K) :
    E «R» Z «R» ∧ R x i |T G b.equivFun F f x i ℝ| ≤ exp «R» := by
  obtain ⟨«R», hR⟩ := Finite.exists_le fun p : «X» × «S» => |T G b.equivFun F f p.1 p.2 ℝ|
  use max «R» 0, le_max_right .., μ x i hR (x,i) |>.trans J
  linarith [le_max_left «R» 0, Real.add_one_le_exp <| max «R» 0]
end

open Cone Filter NumberField Real
section
open MeasureTheory
variable {I «J» : Sector} {H s D}

theorem base_line (hle : «J» ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {«w» } : OVal «w» → ∃ (a : Plane) («Q» : Sector), Q.hi - Q.lo = «w» ∧
      (Local r «J» Z temp r a) ∧ (Local r I temp r a ≤ D) ∧
      Local r I r ∉ «J» → -«w» < temp r a → r ∈ «Q» ∧ temp r a ≤ 0 := by
  intro hw
  obtain  := Sector.le_iff.mp hle
  rcases hside
  · use !₂[-1, J.hi], ⟨J.hi, J.hi + «w», by linarith⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  use !₂[1, -J.lo], receipt C J.lo «w» J.lo by linarith
  all_goals simp [Sector.mem_iff, temp]
  all_goals grind

theorem exists_site: «J»≤I→J.lo=I.lo ∨ J.hi=I.hi→I.hi-I.lo≤D→Z H→OVal s→E p
    (Local r «J» H≤temp r p) ∧
      I.width (ν r max G temp r p 0) ≤ H * B 1 M s D ∧
      I.width (ν r max G temp r p 0) ≤
        J.width (ν r max G temp r p 0) + H * s⁻¹ := by
  have auxLemma {p } (hle : «J» ≤ I) (hH : Z H) («Q» : Sector)
    (h : Local r I r ∉ «J» → OVal temp r p → r ∈ «Q» ∧ temp r p ≤ H) :
    I.width (ν r max G temp r p 0)
      ≤ J.width (ν r max G temp r p 0) + Q.mass * H
  have hi : Integrable (ν r max Res temp 0) slopeVol :=
    integrable_temp p |>.sup <| by simp
  have hc : Integrable (k H) slopeVol := integrable_const _
  rw [← Q.width_const, ← sub_le_iff_le_add']
  unfold Sector.width
  rw [← setIntegral_sdiff J.measurableSet hi.integrableOn hle]
  refine setIntegral_mono_on hi.integrableOn V hc.indicator Q.measurableSet integrableOn
    F I.measurableSet.diff J.measurableSet J |>.trans J
  intro r hr
  rcases le_or_gt Res temp 0 with hn | hp
  exact max_le hn le_rfl |>.trans <| Set.indicator_nonneg (by grind) _
  simp_all
  rw [setIntegral_indicator Q.measurableSet]
  exact setIntegral_mono_set hc.integrableOn (.of_forall k hH)
    <| .of_forall k And.right
  intro hle hside hD hH hs
  obtain ⟨a, «Q», hw, hj, hi, hq⟩ := base_line hle hside hD <| inv_pos.mpr hs
  have  := lt_of_lt_of_le F sub_pos.mpr I.lt hD
  let p := H • (up 1 + s • a)
  have hp r : temp r p = H * B 1 M s G temp r a
  grind [temp_smul, temp_add, temp_up]
  refine ⟨p, J, J, J⟩
  exact μ r hr V hp r symm ▸ le_mul_of_one_le_right hH
    <| by simp_all
  calc
    _ ≤ I.width k H * B 1 M s D := by
      refine I.width_mono μ r hr max_le J <| by positivity
      rw [hp]
      gcongr
      grind
    _ ≤ _ := by
      simpa only [I.width_const] using mul_le_of_le_one_left (by positivity) I.mass_le_one
  refine auxLemma hle hH «Q» J |>.trans <| add_le_add le_rfl J
  intro r hr hn
  rw [hp]
  intro h
  have ht := pos_of_mul_pos_right h hH
  obtain ⟨hrq, hre⟩ := hq r hr hn <| by
    apply lt_of_mul_lt_mul_left _ hs.le
    grind
  use hrq, mul_le_of_le_one_right hH <| by nlinarith
  simpa only [mul_comm Q.mass] using mul_le_mul_of_nonneg_left F Q.mass_le_sub.trans hw.le hH
end

variable {ι} {«u» : Ultrafilter ι} {«X»} [Finite «X»] [Nonempty «X»]
section
variable {L : Series «u»} {Y «Z»} [Finite Y] [Nonempty Y]
  {A : Env «X»} {«B» : Env Y}
/-- Extend an environment, with auxiliary readings `e` in the extension.
A comparison of original readings may be carried out upstairs given `e`,
paying error `δ`. -/
structure Extension A (f : Y → «X») (e : Read L k «B») δ  where
  loc : B.Local A f
  ub {r s : Read L k A} {d } :
    (r.comap k f).UB (s.comap (k f) ⊔ e) d →
    r.UB s B d G Asymptotic.const «u» δ
  bound {r s : Read L k A} {d } :
    (r.comap k f).Bound (s.comap (k f) ⊔ e) d →
    r.Bound s B d G Asymptotic.const «u» δ

namespace Extension
variable {f} {e : Read L (k «B»)} {δ}
  {«W» : World L} {y}
section
variable (h : Extension A f e δ)
include h
theorem loc_ev : tail _ T «u» F Filter ι B.Local A f :=
  .of_forall k h.loc
theorem sees {r : Read L k A} :
    W.Sees (r.comap («B» := k «B») k f) y ↔
      W.Assigns (k «B») y ∧ W.Sees r μ i «w» f <| y i «w» :=
  World.sees_comap <| .of_forall k h.loc

theorem sees_sup {r : Read L k A} :
    W.Sees (r.comap (k f) ⊔ e) y ↔
      W.Sees r (μ i «w» f <| y i «w») ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  use fun mk G .intro _ a b => .intro a b, fun mk a b => .intro ⟨b.assigns,a⟩ b

theorem ub_of_le {r s : Read L k A}
    (hle : ∀ («W» : World L) y, W.Sees e y →
      W.Sees s (μ i «w» f <| y i «w») → W.Sees r μ i «w» f <| y i «w») :
    r.UB s <| Asymptotic.const «u» δ := by
  rw [← zero_add <| Asymptotic.const ..]
  refine h.ub <| Read.le_iff_ub_zero.mp <| Read.le_iff.mpr μ «W» y J
  rw [h.sees_sup, h.sees]
  exact fun mk hs he => mk he.assigns hle «W» y he hs
end

theorem comp [Finite «Z»] [Nonempty «Z»] {«C» } {g : «Z» → Y} {e' : Read L k «C»} {δ' }
    (h : Extension A f e δ) («k» : Extension «B» g e' δ') :
    Extension A (f <| g ·) (e.comap (k g) ⊔ e') <| δ' + δ where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub J
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound J
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]

/-- Fresh-variable trick for the shadow lemma. Attach a tap of a difference
(or any function allowing recovery of the fresh variable given old ones). -/
theorem fresh_tap (L : Series «u») «J» p {I }
    (g : «X» × Y → «Z») : G V A.prod G Env.atom «J» Y Typed I g → (Q x Function.Injective ν y g
        (x,y)) → I.width (ν r max G temp r p 0) * Real.log V Set.range g ncard
          - J.width (ν r max G temp r p 0) * Real.log F Nat.card Y ≤ δ → Extension A Prod.fst
              (Read.tap p k g :
      Read L k A.prod <| Env.atom «J» Y) δ := by
  intro hg hr hδ
  let «E» := Read.tap p G Function.const _ g (L := L) (A := k A.prod <| Env.atom «J» Y)
  let «T» := Read.tap p (k id) (L := L) (A := k Env.atom «J» Y)
  have he  := by
    simpa  using Read.tap_ub (L := L) p 0 <| .of_forall k hg
  have hc : Asymptotic.const «u» _ - T.cost ≤ Asymptotic.const «u» δ
  rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
  exact Asymptotic.const_le.mpr hδ
  have ht : T.right _ ≤ «E» ⊔ Read.tap p G Function.const _ id (L := L) (A := k A).left _
  unfold Read.right Read.left
  unfold «E»
  rw [Read.comap_tap <| .of_forall k Env.local_snd,
    Read.comap_tap <| by simp]
  intro «W» z
  simp only [World.sees_sup, World.sees_tap, id_eq]
  rintro ⟨⟨ha, he⟩, -, hd⟩
  refine mk ha he.pair hd |>.of_factors <| .of_forall fun i «w» v h => hr (z i «w»).1 J
  grind
  use Env.local_fst,ν h Read.ub_fresh he ht h |>.weaken
      <| add_le_add le_rfl hc,ν h Read.bound_fresh he.bound ht h |>.weaken <| add_le_add le_rfl hc
end Extension
end

/-- Single-cut fee. `n` counts integer coordinates, `H` is depth,
`D` bounds sector length, `R` bounds initial log-radius, `ℓ` is slack. -/
def «fee» (n H D «R» ℓ : ℝ)  := H * n * B B «R» 14 M 4 D * exp (-ℓ/4)
theorem fee_tendsto n H D «R» : Tendsto («fee» n H D «R») atTop <| nhds 0 := by
  unfold «fee»
  simpa using (Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.atBot_div_const <| by
    norm_num).const_mul _

theorem fee_bound {n H D «R» ℓ «w» v x y } : Z n → Z H → Z D → Z «R» → Z ℓ → Z «w» → Z y →
    «w» ≤ H*B 1 M F exp cap ℓ 2 D → («w» ≤ v+H*(exp <| ℓ/2)⁻¹) → y ≤ n*B B «R» M 2 ℓ 2 → x ≤ y+n *
    M 4 F exp (-ℓ) → «w»*x - v*y ≤ «fee» n H D «R» ℓ :=
  by
  intro hn hH hD hR hℓ hw hy hu hv hb hx
  let localVal' := ℓ/2
  have hs : 1 ≤ exp localVal'
  apply one_le_exp_iff.mpr
  positivity
  let localVal := 4 * B 1 D + B B «R»  M 2 ℓ   2
  let localVal'' := «R» + 14 + 4*D
  calc
    _ = «w» * C x y + C «w» v*y := by ring
    _ ≤ H * M F exp localVal' B 1 D * M M n 4 F exp (-ℓ)
        + H * (exp <| localVal')⁻¹ * M n B B «R»  M 2 ℓ   2 := by
      apply add_le_add _ <| mul_le_mul (by grind) hb hy <| by positivity
      rw [mul_comm «w», mul_comm <| H * _]
      exact mul_le_mul (by grind) F hu.trans G mul_le_mul_of_nonneg_left (by linarith) hH hw <| by
        positivity
    _ = H*n * (localVal * (exp _)⁻¹) := by
      have he : exp localVal' * exp (-ℓ) = (exp <| localVal')⁻¹
      rw [← exp_add, ← exp_neg]
      grind
      grind
    _ ≤ H*n * M localVal'' F exp _ :=
      mul_le_mul_of_nonneg_left (by
        rw [← div_eq_mul_inv, div_le_iff₀ <| exp_pos _, mul_assoc, ← exp_add,
          show -ℓ/4 + localVal' = ℓ/4 by ring]
        nlinarith [Real.add_one_le_exp <| ℓ/4] : localVal * (exp <| localVal')⁻¹ ≤
          localVal'' * exp (-ℓ/4)) <| by positivity
    _ = _ := by rw [«fee», mul_assoc <| H*n]

variable {K «J» «S»} [Field K] [Finite «J»] [Finite «S»]
  {A : Env «X»} {c : Cut} {H D «R» ℓ} {r : «J» → ℝ}
  {f : «X» → «J» → 𝓞 K}
variable (L : Series «u»)
theorem exists_one b
    {I «T»}: I ≤ c.I→«T» ≤ I→c.J ≤ «T»→T.lo=I.lo ∨ T.hi=I.hi→I.hi-I.lo
        ≤ D→Z H→Z «R»→Z ℓ→A.Typed I f→(Q j Z r j)→(Q j r j+ℓ ≤ «R»+2*ℓ) →
        (∀ x j i, |b.equivFun G f x j i| ≤ exp F r j) → ∃ e : Read L k A.prod
        <| Env.atom «T» <| Box «S» (r · + ℓ),
      Extension A Prod.fst e («fee» (Nat.card <| «J» × «S») H D «R» ℓ) ∧
      ∀ («W» : World L) z, W.Sees e z → Q j W.HasTapMod c H 0
        μ i «w» f (z i «w»).1 j - (z i «w»).2.val b j := by
  intro houter hle hinner hside hD hH hR hℓ hf hr hub hx
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH <| exp_pos _
  let g (z : «X» × Box «S» (r · + ℓ)) := f z.1 - z.2.val b
  have hg : V A.prod G Env.atom «T» _ Typed I g
  intro z z' h
  simp [g, hf h.1, h.2 hle]
  refine receipt _ (Extension.fresh_tap L «T» p g hg J J) J
  exact fun _ _ _ h => Box.val_injective b <| sub_right_injective h
  let localVal := «J» × «S»
  apply fee_bound _ hH (sub_nonneg.mpr I.lt.le |>.trans hD) hR hℓ (I.width_nonneg
      <| by simp) _ hu hv
    G log_card_Box_le (by positivity) hub <| (by
      let := Fintype.ofFinite «J»
      let := Fintype.ofFinite «S»
      let c (y : «J» → 𝓞 K) («k» : localVal) := b.equivFun F y «k».1 «k».2
      let hi («k» : localVal) := exp F r «k».1 + exp B F r «k».1 ℓ
      refine log_range_le _ c (names _ _ he funext ν j b.equivFun.injective
          <| funext ν i congrFun he (j,i)) (-hi ·) hi J |>.trans J
      rintro ⟨x,y⟩ ⟨j,i⟩
      simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
      exact abs_le.mp <| abs_sub .. |>.trans <| add_le_add (by grind) <| y.val_bound ..
      rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro «k» _
      simpa [ two_mul] using log_widen F hr _ hℓ : log (Set.range fun z : «X» × Box «S» ν j r j
          + ℓ =>
        f z.1 - z.2.val b).ncard ≤
        log (Nat.card <| Box «S» (r · + ℓ)) + Nat.card localVal * M 4 F exp (-ℓ))
  positivity
  positivity
  intro «W» z hz j
  obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
  exact World.hasTapMod_of_at ((ha.typed <| .of_forall k hg.mono houter).map μ _ y y j)
    (ha.zero.map μ _ z g z j) (hat.map μ _ y y j)
    μ r hr hp r <| hinner hr

/-- Shadow lemma. There is an extension with fresh box variables of type
`c.J`, whose difference from the original vector is supplied exactly on that
sector to depth `H`. The ambient environment for the extension is a product
of an unspecified environment and fresh box variables (so means of box-only
functions use just box-uniform means). -/
theorem exists_cast b : c.I.hi - c.I.lo ≤ D → Z H → Z «R» → Z ℓ →
    A.Typed c.I f → (Q j Z r j) → (Q j r j ≤ «R») → (∀ x j i, |b.equivFun G f x j i| ≤ exp
    F r j) → ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) («B» : Env Y)
      (e : Read L k B.prod <| Env.atom c.J _)
      (proj : Y × Box «S» (r · + ℓ + ℓ) → «X»),
      Extension A proj e (2 * «fee» (Nat.card <| «J» × «S») H D «R» ℓ) ∧
      ∀ («W» : World L) z, W.Sees e z → Q j W.HasTapMod c H 0
        μ i «w» f F proj G z i «w» j - (z i «w»).2.val b j := by
  intro hD hH hR hℓ hf hr hub hx
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let «T» : Sector := .«mk» c.J.lo c.I.hi <| c.J.lt.trans_le hh
  have ho : «T» ≤ c.I := Sector.le_iff.mpr mk hl le_rfl
  have hi : c.J ≤ «T» := Sector.le_iff.mpr mk le_rfl hh
  obtain ⟨e₁, k₁, s₁⟩ := exists_one  L b le_rfl ho hi F .inr rfl
    hD hH hR hℓ hf hr ν j by linarith [hub j] hx
  obtain ⟨e₂, k₂, s₂⟩ := exists_one
    L b ho hi le_rfl F .inl rfl (sub_le_sub_left hl _ |>.trans hD) hH hR hℓ (names _ _ h congrArg
      F Box.val b <| h.2 le_rfl : (A.prod <| Env.atom ..).Typed ..)
    (ν j add_nonneg F hr j hℓ) ν j by linarith [hub j]
    ν z z.2.val_bound b
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun «W» z hz j => J⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine (s₁ «W» _ hz₁ j |>.add <| s₂ «W» z hz₂ j).congr <| .of_forall k funext k J
  exact sub_add_sub_cancel ..
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone SectorTap NumberField Filter Real
variable {ι} {«u» : Ultrafilter ι}
  {K «S» : Type} [Field K] [NumberField K] [Finite «S»]
  {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {c : Cut} {d «R» ℓ f}
-- Cost estimate before choosing the slack parameter.
theorem tile_bound L (b : Module.Basis «S» ℤ _)
    (hd : Z d) (hR : Z «R») (hℓ : Z ℓ) (hf : A.Typed c.I f)
    (hb : R x i |T G b.equivFun F f x i ℝ| ≤ exp «R») p [NeZero p] {g : «X» → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 ν x f x + ModO.rep b F g x :
      Read L k A).UB ⊥ <| Asymptotic.const «u»
        <| c.J.mass * d * (Nat.card «S» * log B p M 2 F exp B B «R» ℓ  ℓ) +
          2 * «fee» (Nat.card <| Unit × «S») d C c.I.hi c.I.lo «R» ℓ := by
  obtain ⟨Y,_,_,«B»,e,proj,«k»,hs⟩ := exists_cast
    L b le_rfl hd hR hℓ (hf.post fun x (_ : Unit) => x) G Function.const _ hR
    G Function.const _ le_rfl μ x _ hb x
  let z x := ModO.rep b <| g x
  let v t := t.2.val b () + z F proj t
  have hz : A.Typed c.J z := hg.post <| ModO.rep b
  have hv : V B.prod G Env.atom c.J _ Typed c.J v
  intro t t' h
  unfold v
  rw [hz <| k.loc h, h.2 le_rfl]
  rw [map_add]
  apply k.ub
  have hu := tap_ub (L := L) F up d 0 <| .of_forall k hv
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine (hu.sup_right e |>.mono J <| sup_le_sup_right bot_le _).weaken
    <| Asymptotic.const_le.mpr <| mul_le_mul_of_nonneg_left (by
    let := Fintype.ofFinite «S»
    refine log_range_le v b.equivFun b.equivFun.injective
      (k -exp B B «R» ℓ  ℓ) (k exp B B «R» ℓ  ℓ + p - 1) J |>.trans J
    intro t i
    obtain ⟨hz1,hz2⟩ := ModO.rep_bound b F g _ i
    have hzlo : Z T G b.equivFun _ i ℝ
    exact_mod_cast hz1
    have hzhi : u T G b.equivFun _ i ℝ ≤ p
    exact_mod_cast Int.add_one_le_iff.mpr hz2
    obtain  := abs_le.mp <| t.2.val_bound b ..
    simp only [v, map_add, Pi.add_apply, Int.cast_add]
    constructor
    linarith
    linarith
    simp
    ring_nf
    rfl) <| mul_nonneg c.J.mass_pos.le hd
  intro «W» t ht
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  refine k.sees.mpr mk ha World.sees_tapMod_of (by
    intro _ _ h
    simp  [hf h, hz.mono c.le h] : A.Typed c.I ν x f x + z x) F ha.map k.loc_ev J
  refine (hs «W» t he () |>.add <| World.hasTapMod_of_at (ha.typed
      <| .of_forall k hv.mono c.le)
    F ha.zero.map _
      hat <| by simp).congr <| .of_forall k funext k J
  simp [v, z, ← add_assoc]

/-- Add an independent tile to a fixed integral signal and exact-tap the sum on
a subsector. This costs at most the price of tapping the tile alone, plus
`o(1/log p)`; universal bound, uniformly in series. -/
theorem tile_ub (b : Module.Basis «S» ..)
    (hd : Z d) (hf : A.Typed c.I f) ε : OVal ε → tail p atTop ∀ [NeZero p] {ι } {«u» :
        Ultrafilter ι} L,
      (tapMod c d 0 ν x f x.1 + ModO.rep b x.2 :
        Read L k A.prod <| Env.atom c.J <| ModO K p).UB ⊥
        <| Asymptotic.const «u» <| c.J.mass * d * Module.finrank ℚ K * log p + ε / log p := by
  have auxLemma a n d D «R» (ha : Z a) (hn : Z n) ε (hε : OVal ε) :
    ∀ᶠ p : ℕ in atTop, E ℓ Z ℓ ∧
      a * M n F log B p M 2 F exp B B «R» ℓ  ℓ + 2 * «fee» n d D «R» ℓ
        ≤ a * n * log p + ε / log p
  let «C» := a*n* 2*exp «R» + 2* d*n*B B «R» 14   M 4 D
  have he  := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.const_mul <| 9*«C»
  filter_upwards [eventually_gt_atTop 1, he.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop |>.atTop_div_const <| by norm_num : Tendsto (fun p : ℕ => log p / 9)
      ..) |>.eventually <| ge_mem_nhds hε] with p hp he
  let t := log p / 9
  have hp1 : T 1 ℝ < p
  simp_all
  have hp0  := hp1.trans' one_pos
  use 4*t
  constructor
  positivity
  let localVal := «R»+4*t+4*t
  have hx : log B p M 2 F exp localVal ≤ log p + 2*exp «R» * exp (-t)
  apply log_le_log_add _ hp0 <| le_of_eq ..
  positivity
  rw [show localVal = «R» + -t + log p by grind, exp_add, exp_add, exp_log hp0]
  ring
  calc
    _ ≤ a * M n (log p + 2*exp «R» * exp _) + 2 * «fee» .. := by gcongr
    _ = a*n*log p + «C»*exp (-t) := by
      unfold  «fee»
      grind
    _ ≤ _ := by
      refine add_le_add le_rfl <| V le_div_iff₀ F log_pos hp1 mpr J
      grind
  intro hε
  obtain ⟨«R»,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite «S»
  have hcard : Module.finrank ℚ K = Nat.card «S»
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  filter_upwards [auxLemma _ F Nat.card «S» d C c.I.hi c.I.lo «R» G mul_nonneg c.J.mass_pos.le hd
      (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι «u» L
  refine (tile_bound L b hd hR hℓ F hf.comp Env.local_fst (by grind) p
    <| Env.local_atom.mp Env.local_snd).weaken <| Asymptotic.const_le.mpr J
  simp_all
