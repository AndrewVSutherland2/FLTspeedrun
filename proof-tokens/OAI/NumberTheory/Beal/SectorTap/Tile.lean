-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Basic

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
section
open Real NumberField
variable {K J S : Type}
def interval (r : ℝ)  := Set.Icc (-⌊exp r⌋) ⌊exp r⌋

/-- Centered integral box indexed by `J × S`, row log-radii `r`. -/
def Box (S : Type) (r : J → ℝ) := ∀ k : J × S, interval <| r k.1
instance (r : J → ℝ) : Nonempty <| Box S r :=
  ⟨fun _ => by
  use 0
  constructor <;> simpa using by positivity⟩
instance [Finite J] [Finite S] (r : J → ℝ) : Finite <| Box S r := by
  unfold Box interval
  infer_instance

variable [Field K] [Finite S] {r : J → ℝ}
/-- Decode each row of a box in an integral basis. -/
def Box.val (b : Module.Basis S ℤ <| 𝓞 K) (x : Box S r) (j : J)  :=
  b.equivFun.symm fun i => x (j, i)
theorem Box.val_injective (b : Module.Basis S ℤ <| 𝓞 K) :
    Function.Injective <| Box.val (r := r) b := by
  intro x y h
  funext ⟨j, i⟩
  exact Subtype.ext <| congrFun (b.equivFun.symm.injective <| congrFun h j) i

theorem Box.val_bound (b : Module.Basis S ℤ <| 𝓞 K) (x : Box S r) j i :
    |(b.equivFun (x.val b j) i : ℝ)| ≤ exp (r j) := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp <| abs_le.mpr (x _).property

theorem Box.exists_flip (b : Module.Basis S ℤ <| 𝓞 K) j :
    ∃ f : Box S r ≃ Box S r, (∀ x, (f x).val b j = -x.val b j)
      ∧ ∀ x k, k ≠ j → (f x).val b k = x.val b k := by
  classical
  let g (x : Box ..) : Box S r := fun k =>
    if k.1 = j then ⟨_, neg_le_neg (x k).property.2,
      neg_le.mp (x k).property.1⟩ else x k
  have hg : Function.Involutive g
  intro 
  apply funext
  grind
  refine ⟨.mk g g hg hg, fun x => ?_, fun x k h => ?_⟩
  change (g x).val .. = _
  simp [val, g, ← map_neg]
  rfl
  change (g x).val .. = _
  simp [val, g, h]

theorem card_Icc {a b : ℤ} (h : a ≤ b) :
    Nat.card (Set.Icc a b) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, show b - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b <| by omega

theorem card_interval r : (Nat.card <| interval r : ℝ) = 2 * ⌊exp r⌋ + 1 := by
  have h := Int.floor_nonneg.mpr (exp_pos r).le
  rw [interval, card_Icc <| by omega, Int.cast_neg]
  ring

omit [Finite S] in
theorem log_card_Box [Fintype J] [Fintype S] r :
    log (Nat.card <| Box S r) = ∑ k : J × S, log (2 * ⌊exp <| r k.1⌋ + 1) := by
  simp_rw [Box, Nat.card_pi, Nat.cast_prod, card_interval]
  apply Real.log_prod
  intro _ _
  positivity

theorem log_card_Box_le [Finite J] {R } (hR : 0 ≤ R) (hr : ∀ j, r j ≤ R) :
    log (Nat.card <| Box S r) ≤ Nat.card (J × S) * (R + 2) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro k _
  rw [Real.log_le_iff_le_exp <| by positivity, Real.exp_add]
  have h' := (Int.floor_le _).trans <| exp_le_exp.mpr <| hr k.1
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp 2]

variable {X : Type} [Finite X] [Nonempty X]
theorem log_range_le {Y : Type} [Fintype J] (f : X → Y) (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s j := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm x j : c (f x) j ∈ s j := ⟨Int.ceil_le.mpr <| by grind, Int.le_floor.mpr <| by grind⟩
  let g (y : Set.range f) j : s j
  use c y j
  grind
  apply (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    <| Nat.cast_le.mpr <| Nat.card_le_card_of_injective g fun _ _ he =>
    Subtype.ext <| hc <| funext fun j => congrArg Subtype.val <| congrFun he j).trans
  have hn j : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp j : 0 < (Nat.card _ : ℝ) := Nat.cast_pos.mpr
    <| @Nat.card_pos _ (hn j).to_subtype inferInstance
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod <| by grind]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc <| Set.nonempty_Icc.mp <| hn j]
  linarith [Int.le_ceil <| lo j, Int.floor_le <| hi j]

theorem log_le_log_add {x y δ } (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  apply (Real.log_le_sub_one_of_pos <| by positivity).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

theorem log_widen {r ℓ } (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp <| r+ℓ⌋ + 1) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr <| add_nonneg hr hℓ
  have hf := Int.lt_floor_add_one <| exp <| r+ℓ
  apply log_le_log_add
  positivity
  positivity
  have h₃ := mul_le_mul_of_nonneg_right (by linarith : exp _ ≤ 2 * ⌊exp _⌋ + 1) (exp_pos <| -ℓ).le
  grind [exp_add, add_neg_cancel_right]

theorem log_range_sub [Finite J] b (f : X → J → 𝓞 K) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ x j i, |b.equivFun (f x j) i| ≤ exp (r j)) {ℓ } (hℓ : 0 ≤ ℓ) :
    log (Set.range fun z : X × Box S fun j => r j + ℓ =>
      f z.1 - z.2.val b).ncard ≤
      log (Nat.card <| Box S fun j => r j + ℓ) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let c (y : J → 𝓞 K) (k : J × S) := b.equivFun (y k.1) k.2
  let hi (k : J × S) := exp (r k.1) + exp (r k.1 + ℓ)
  refine (log_range_le _ c (fun _ _ he => funext fun j =>
    b.equivFun.injective <| funext fun i => congrFun he (j,i)) (fun k => -hi k) hi ?_).trans ?_
  rintro ⟨x,y⟩ ⟨j,i⟩
  simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
  exact abs_le.mp <| (abs_sub ..).trans <| add_le_add (by grind) <| y.val_bound ..
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simpa [ two_mul] using log_widen (hr _) hℓ

open Filter
theorem eventually_injOn_modO [NumberField K] {s : Set <| 𝓞 K} (hs : s.Finite) :
    ∀ᶠ m  in atTop, Set.InjOn (modO m) s := by
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  filter_upwards [(eventually_all.mpr fun _ => eventually_gt_atTop _ : ∀ᶠ m  in atTop, ∀ i,
    (b.equivFun (x-y) i).natAbs < m)] with m hm hxy
  rw [← sub_eq_zero, ← b.equivFun.injective.eq_iff, map_zero]
  funext 
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := m) _ <| by simp_all
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, map_sub, hxy]
  simp

omit [Nonempty X] in
theorem exists_bound (b : Module.Basis S ℤ _) (f : X → 𝓞 K) :
    ∃ R , 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|
  use max R 0, le_max_right .., fun x i => (hR (x,i)).trans ?_
  linarith [le_max_left R 0, Real.add_one_le_exp <| max R 0]
end

open Cone Filter NumberField Real
section
open MeasureTheory
variable {I J : Sector} {H s D : ℝ}
theorem width_le_add {p } (hle : J ≤ I) (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  have hi : Integrable (fun r => max (temp ..) 0) slopeVol :=
    (integrable_temp p).sup <| by simp
  have hc : Integrable (fun _  => H) slopeVol := integrable_const _
  rw [← Q.width_const, ← sub_le_iff_le_add']
  unfold Sector.width
  rw [← setIntegral_sdiff J.measurableSet hi.integrableOn hle]
  refine (setIntegral_mono_on hi.integrableOn (hc.indicator Q.measurableSet).integrableOn
    (I.measurableSet.diff J.measurableSet) ?_).trans ?_
  intro r hr
  rcases le_or_gt (temp ..) 0 with hn | hp
  exact (max_le hn le_rfl).trans <| Set.indicator_nonneg (by grind) _
  simp_all
  rw [setIntegral_indicator Q.measurableSet]
  exact setIntegral_mono_set hc.integrableOn (.of_forall fun _ => hH)
    <| .of_forall fun _ => And.right

theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w } (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      ∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0 := by
  obtain  := Sector.le_iff.mp hle
  rcases hside 
  · use !₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  use !₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩
  all_goals simp [Sector.mem_iff, temp]
  all_goals grind

theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p , (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD <| inv_pos.mpr hs
  have  := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp r : temp r p = H * (1 + s * temp r a)
  grind [temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  exact fun r hr => (hp r).symm ▸ le_mul_of_one_le_right hH
    <| by simp_all
  calc
    _ ≤ I.width fun _ => H * (1 + s*D) := by
      refine I.width_mono fun r hr => max_le ?_ <| by positivity
      rw [hp]
      gcongr
      grind
    _ ≤ _ := by
      simpa only [I.width_const] using mul_le_of_le_one_left (by positivity) I.mass_le_one
  refine (width_le_add hle hH Q ?_).trans <| add_le_add le_rfl ?_
  intro r hr hn
  rw [hp]
  intro h
  have ht := pos_of_mul_pos_right h hH
  obtain ⟨hrq, hre⟩ := hq r hr hn <| by
    apply lt_of_mul_lt_mul_left _ hs.le
    grind
  use hrq, mul_le_of_le_one_right hH <| by nlinarith
  simpa only [mul_comm Q.mass] using mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH
end

variable {ι : Type} {u : Ultrafilter ι} {X : Type} [Finite X] [Nonempty X]
section
variable {L : Series u} {Y Z : Type} [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}
/-- Extend an environment, with auxiliary readings `e` in the extension.
A comparison of original readings may be carried out upstairs given `e`,
paying error `δ`. -/
structure Extension A (f : Y → X) (e : Read L fun _ => B) δ  where
  loc : B.Local A f
  ub {r s : Read L fun _ => A} {d } :
    (r.comap fun _ => f).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L fun _ => A} {d } :
    (r.comap fun _ => f).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)

namespace Extension
variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}
theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc
theorem sees (h : Extension A f e δ) {r : Read L fun _ => A} :
    W.Sees (r.comap (B := fun _ => B) fun _ => f) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r fun i w => f <| y i w :=
  World.sees_comap <| .of_forall fun _ => h.loc

theorem sees_sup (h : Extension A f e δ) {r : Read L fun _ => A} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f <| y i w) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  use fun ⟨.intro _ a,b⟩ => .intro a b, fun ⟨a,b⟩ => .intro ⟨b.assigns,a⟩ b

theorem ub_of_le (h : Extension A f e δ) {r s : Read L fun _ => A}
    (hle : ∀ (W : World L) y, W.Sees e y →
      W.Sees s (fun i w => f <| y i w) → W.Sees r fun i w => f <| y i w) :
    r.UB s <| Asymptotic.const u δ := by
  rw [← zero_add <| Asymptotic.const ..]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩

theorem comp [Finite Z] [Nonempty Z] {C } {g : Z → Y} {e' : Read L fun _ => C} {δ' }
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f <| g z) (e.comap (fun _ => g) ⊔ e') <| δ' + δ where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]

/-- Fresh-variable trick for the shadow lemma. Attach a tap of a difference
(or any function allowing recovery of the fresh variable given old ones). -/
theorem fresh_tap (L : Series u) J p {I }
    (g : X × Y → Z) (hg : (A.prod <| Env.atom J Y).Typed I g)
    (hr : ∀ x, Function.Injective fun y => g (x,y))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p fun _ => g :
      Read L fun _ => A.prod <| Env.atom J Y) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod <| Env.atom J Y)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  have he  := by
    simpa  using Read.tap_ub (L := L) p 0 <| .of_forall fun _ => hg
  have hc : Asymptotic.const u _ - T.cost ≤ Asymptotic.const u δ
  rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
  exact Asymptotic.const_le.mpr hδ
  have ht : T.right _ ≤ E ⊔ Read.tap p (fun _ => id) (L := L) (A := fun _ => A).left _
  unfold Read.right Read.left  
  unfold E
  rw [Read.comap_tap <| .of_forall fun _ => Env.local_snd,
    Read.comap_tap <| by simp]
  intro W z
  simp only [World.sees_sup, World.sees_tap, id_eq]
  rintro ⟨⟨ha, he⟩, -, hd⟩
  refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
  grind
  use Env.local_fst, fun h => (Read.ub_fresh he ht h).weaken <| add_le_add le_rfl hc, fun h =>
    (Read.bound_fresh he.bound ht h).weaken <| add_le_add le_rfl hc
end Extension
end

/-- Single-cut fee. `n` counts integer coordinates, `H` is depth,
`D` bounds sector length, `R` bounds initial log-radius, `ℓ` is slack. -/
def fee (n H D R ℓ : ℝ)  := H * n * (R + 14 + 4*D) * exp (-ℓ/4)
theorem fee_tendsto n H D R : Tendsto (fee n H D R) atTop <| nhds 0 := by
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.atBot_div_const <| by
    norm_num).const_mul _

theorem absorb {D R ℓ } (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp <| ℓ/2)⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ <| exp_pos _, mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  nlinarith [Real.add_one_le_exp <| ℓ/4]

theorem fee_bound {n H D R ℓ w v x y }
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D)) (hv : w ≤ v + H * (exp <| ℓ/2)⁻¹) (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) : w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2)
  apply one_le_exp_iff.mpr
  positivity
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ H * (exp (ℓ/2) * (1+D)) * (n * 4 * exp (-ℓ))
        + H * (exp <| ℓ/2)⁻¹ * (n * (R+2*ℓ+2)) := by
      apply add_le_add _ <| mul_le_mul (by grind) hb hy <| by positivity
      rw [mul_comm w, mul_comm <| H * _]
      exact mul_le_mul (by grind) (hu.trans <| mul_le_mul_of_nonneg_left (by linarith) hH) hw <| by
        positivity
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp _)⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp <| ℓ/2)⁻¹
      rw [← exp_add, ← exp_neg]
      grind
      grind
    _ ≤ H*n * ((R + 14 + 4*D) * exp _) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) <| by positivity
    _ = _ := by rw [fee, mul_assoc <| H*n]

variable {K J S : Type} [Field K] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}
theorem exists_one (L : Series u) b
    {I T } (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |b.equivFun (f x j) i| ≤ exp (r j)) :
    ∃ e : Read L fun _ => A.prod <| Env.atom T <| Box S fun j => r j + ℓ,
      Extension A Prod.fst e (fee (Nat.card <| J × S) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        fun i w => f (z i w).1 j - (z i w).2.val b j := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH <| exp_pos _
  let g (z : X × Box S fun j => r j + ℓ) := f z.1 - z.2.val b
  have hg : (A.prod <| Env.atom T _).Typed I g
  intro z z' h
  simp [g, hf h.1, h.2 hle]
  refine ⟨_, Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  exact fun _ _ _ h => Box.val_injective b <| sub_right_injective h
  apply fee_bound _ hH ((sub_nonneg.mpr I.lt.le).trans hD) hR hℓ (I.width_nonneg <| by simp) _ hu hv
    (log_card_Box_le (by positivity) hub) <| log_range_sub b f hr hx hℓ
  positivity
  positivity
  intro W z hz j
  obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
  exact World.hasTapMod_of_at ((ha.typed <| .of_forall fun _ => hg.mono houter).map fun _ y => y j)
    (ha.zero.map fun _ z => g z j) (hat.map fun _ y => y j)
    fun r hr => hp r <| hinner hr

/-- Shadow lemma. There is an extension with fresh box variables of type
`c.J`, whose difference from the original vector is supplied exactly on that
sector to depth `H`. The ambient environment for the extension is a product
of an unspecified environment and fresh box variables (so means of box-only
functions use just box-uniform means). -/
theorem exists_cast (L : Series u) b (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |b.equivFun (f x j) i| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L fun _ => B.prod <| Env.atom c.J _)
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card <| J × S) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        fun i w => f (proj <| z i w) j - (z i w).2.val b j := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := .mk c.J.lo c.I.hi <| c.J.lt.trans_le hh
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one  L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr fun j => by linarith [hub j] hx
  obtain ⟨e₂, k₂, s₂⟩ := exists_one 
    L b ho hi le_rfl (.inl rfl) ((sub_le_sub_left hl _).trans hD) hH hR hℓ (fun _ _ h => congrArg
      (Box.val b) <| h.2 le_rfl : (A.prod <| Env.atom ..).Typed ..)
    (fun j => add_nonneg (hr j) hℓ) fun j => by linarith [hub j]
    fun z => z.2.val_bound b
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add <| s₂ W z hz₂ j).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel ..
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone SectorTap NumberField Filter Real
variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}
-- Cost estimate before choosing the slack parameter.
theorem tile_bound L (b : Module.Basis S ℤ _)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R) p [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 fun x => f x + ModO.rep b (g x) :
      Read L fun _ => A).UB ⊥ <| Asymptotic.const u
        <| c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card <| Unit × S) d (c.I.hi - c.I.lo) R ℓ := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast  
    L b le_rfl hd hR hℓ (hf.post fun x (_ : Unit) => x) (fun _ => hR)
    (fun _ => le_rfl) fun x _ => hb x
  let z x := ModO.rep b <| g x
  let v t := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post <| ModO.rep b
  have hv : (B.prod <| Env.atom c.J _).Typed c.J v
  intro t t' h
  unfold v
  rw [hz <| k.loc h, h.2 le_rfl]
  rw [map_add]
  apply k.ub
  have hu := tap_ub (L := L) (up d) 0 <| .of_forall fun _ => hv
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ <| sup_le_sup_right bot_le _).weaken
    <| Asymptotic.const_le.mpr <| mul_le_mul_of_nonneg_left (by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    intro t i
    obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g _) i
    have hzlo : 0 ≤ (b.equivFun _ i : ℝ)
    exact_mod_cast hz1
    have hzhi : (b.equivFun _ i : ℝ) + 1 ≤ p
    exact_mod_cast Int.add_one_le_iff.mpr hz2
    obtain  := abs_le.mp <| t.2.val_bound b ..
    simp only [v, map_add, Pi.add_apply, Int.cast_add]
    constructor
    linarith
    linarith
    simp 
    ring_nf
    rfl) <| mul_nonneg c.J.mass_pos.le hd
  intro W t ht
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of (fun _ _ h => by
    simp  [hf h, hz.mono c.le h] : A.Typed c.I fun x => f x + z x) (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add <| World.hasTapMod_of_at (ha.typed <| .of_forall fun _ => hv.mono c.le)
    (ha.zero.map _)
      hat <| by simp).congr <| .of_forall fun _ => funext fun _ => ?_
  simp [v, z, ← add_assoc]

theorem tile_small a n d D R (ha : 0 ≤ a) (hn : 0 ≤ n) ε (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ , 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n* 2*exp R + 2* d*n*(R+14+4*D)
  have he  := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul <| 9*C
  filter_upwards [eventually_gt_atTop 1, (he.comp ((tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).atTop_div_const <| by norm_num : Tendsto (fun p : ℕ => log p / 9)
      ..)).eventually <| ge_mem_nhds hε] with p hp he
  let t := log p / 9
  have hp1 : (1 : ℝ) < p
  simp_all
  have hp0  := hp1.trans' one_pos
  use 4*t
  constructor
  positivity
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t)
  apply log_le_log_add _ hp0 <| le_of_eq ..
  positivity
  rw [show R+4*t+4*t = R + -t + log p by grind, exp_add, exp_add, exp_log hp0]
  ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp _)) + 2 * fee .. := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold  fee
      grind
    _ ≤ _ := by
      refine add_le_add le_rfl <| (le_div_iff₀ <| log_pos hp1).mpr ?_
      grind

/-- Add an independent tile to a fixed integral signal and exact-tap the sum on
a subsector. This costs at most the price of tapping the tile alone, plus
`o(1/log p)`; universal bound, uniformly in series. -/
theorem tile_ub (b : Module.Basis S ..)
    (hd : 0 ≤ d) (hf : A.Typed c.I f) ε (hε : 0 < ε) :
    ∀ᶠ p  in atTop, ∀ [NeZero p] {ι } {u : Ultrafilter ι} L,
      (tapMod c d 0 fun x => f x.1 + ModO.rep b x.2 :
        Read L fun _ => A.prod <| Env.atom c.J <| ModO K p).UB ⊥
        <| Asymptotic.const u <| c.J.mass * d * Module.finrank ℚ K * log p + ε / log p := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R (mul_nonneg c.J.mass_pos.le hd)
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (by grind) p
    <| Env.local_atom.mp Env.local_snd).weaken <| Asymptotic.const_le.mpr ?_
  simp_all
end OAI.NumberTheory.Beal.ProbeCalculus.Read
