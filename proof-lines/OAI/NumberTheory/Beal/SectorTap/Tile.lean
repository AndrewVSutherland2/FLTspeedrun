module -- Revised for ShortFLT9, adapted from OpenAI.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Beal.SectorTap.Basic

public noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
section
open Real NumberField
variable {K J S : Type}
private def interval (r : ℝ) : Set ℤ := Set.Icc (-⌊exp r⌋) ⌊exp r⌋

/-- Centered integral box indexed by `J × S`, row log-radii `r`. -/
def Box (S : Type) (r : J → ℝ) := ∀ k : J × S, interval (r k.1)
instance (r : J → ℝ) : Nonempty (Box S r) :=
  ⟨fun _ => ⟨0, by constructor <;> simpa using Int.floor_nonneg.mpr (exp_pos _).le⟩⟩
instance [Finite J] [Finite S] (r : J → ℝ) : Finite (Box S r) := by
  unfold Box interval
  infer_instance

variable [Field K] [Finite S] {r : J → ℝ}
/-- Decode each row of a box in an integral basis. -/
def Box.val (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) : 𝓞 K :=
  b.equivFun.symm fun i => x (j, i)
theorem Box.val_injective (b : Module.Basis S ℤ (𝓞 K)) :
    Function.Injective (Box.val (r := r) b) := by
  intro x y h
  funext ⟨j, i⟩
  exact Subtype.ext (congrFun (b.equivFun.symm.injective (congrFun h j)) i)

theorem Box.val_bound (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) (i : S) :
    |(b.equivFun (x.val b j) i : ℝ)| ≤ exp (r j) := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp (abs_le.mpr (x (j,i)).property)

theorem Box.exists_flip (b : Module.Basis S ℤ (𝓞 K)) (j : J) :
    ∃ f : Box S r ≃ Box S r, (∀ x, (f x).val b j = -x.val b j)
      ∧ (∀ x k, k ≠ j → (f x).val b k = x.val b k) := by
  classical
  let g (x : Box S r) : Box S r := fun k =>
    if k.1 = j then ⟨-(x k : ℤ), neg_le_neg (x k).property.2,
      neg_le.mp (x k).property.1⟩ else x k
  have hg : Function.Involutive g := fun _ => funext fun _ => by grind
  refine ⟨⟨g,g,hg,hg⟩, fun x => ?_, fun x k h => ?_⟩
  · change (g x).val b j = _
    simp [val, g, ← map_neg]
    rfl
  · change (g x).val b k = _
    simp [val, g, h]

private theorem card_Icc {a b : ℤ} (h : a ≤ b) :
    (Nat.card (Set.Icc a b) : ℝ) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (b : ℝ) - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b (by omega)

private theorem card_interval (r : ℝ) : (Nat.card (interval r) : ℝ) = 2 * ⌊exp r⌋ + 1 := by
  have h := Int.floor_nonneg.mpr (exp_pos r).le
  rw [interval, card_Icc (by omega), Int.cast_neg]
  ring

omit [Finite S] in
private theorem log_card_Box [Fintype J] [Fintype S] (r : J → ℝ) :
    log (Nat.card (Box S r)) = ∑ k : J × S, log (2 * ⌊exp (r k.1)⌋ + 1 : ℝ) := by
  simp_rw [Box, Nat.card_pi, Nat.cast_prod, card_interval]
  exact Real.log_prod (fun _ _ => by positivity)

theorem log_card_Box_le [Finite J] {R : ℝ} (hR : 0 ≤ R) (hr : ∀ j, r j ≤ R) :
    log (Nat.card (Box S r)) ≤ Nat.card (J × S) * (R + 2) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h' := (Int.floor_le (exp (r k.1))).trans (exp_le_exp.mpr (hr k.1))
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp (2:ℝ)]

variable {X : Type} [Finite X] [Nonempty X]
theorem log_range_le {Y : Type} [Fintype J] (f : X → Y) (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s (j : J) := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm (x : X) (j) : c (f x) j ∈ s j := ⟨Int.ceil_le.mpr (h x j).1, Int.le_floor.mpr (h x j).2⟩
  let g (y : Set.range f) (j) : s j := ⟨c y j, by obtain ⟨_, x, rfl⟩ := y; exact hm x j⟩
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (hc (funext fun j => congrArg Subtype.val (congrFun he j)))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg))).trans ?_
  have hn (j) : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp (j) : 0 < (Nat.card (s j) : ℝ) := Nat.cast_pos.mpr
    (@Nat.card_pos _ (hn j).to_subtype inferInstance)
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc (Set.nonempty_Icc.mp (hn j))]
  linarith [Int.le_ceil (lo j), Int.floor_le (hi j)]

theorem log_le_log_add {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

private theorem log_widen {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp (r+ℓ)⌋ + 1 : ℝ) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr (add_nonneg hr hℓ)
  have hf := Int.lt_floor_add_one (exp (r+ℓ))
  have hy : exp (r+ℓ) ≤ 2 * ⌊exp (r+ℓ)⌋ + 1 := by linarith
  refine log_le_log_add (by positivity) (lt_of_lt_of_le (exp_pos _) hy) ?_
  have h₃ := mul_le_mul_of_nonneg_right hy (exp_pos (-ℓ)).le
  rw [← exp_add, add_neg_cancel_right] at h₃
  linarith

theorem log_range_sub [Finite J] (b : Module.Basis S ℤ (𝓞 K)) (f : X → J → 𝓞 K) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    log (Set.range (fun z : X × Box S (fun j => r j + ℓ) =>
      f z.1 - z.2.val b)).ncard ≤
      log (Nat.card (Box S (fun j => r j + ℓ))) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let c (y : J → 𝓞 K) (k : J × S) := b.equivFun (y k.1) k.2
  have hc : Function.Injective c := fun _ _ he => funext fun j =>
    b.equivFun.injective (funext fun i => congrFun he (j,i))
  let hi (k : J × S) := exp (r k.1) + exp (r k.1 + ℓ)
  refine (log_range_le _ c hc (fun k => -hi k) hi ?_).trans ?_
  · rintro ⟨x,y⟩ ⟨j,i⟩
    simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
    exact abs_le.mp ((abs_sub _ _).trans (add_le_add (h x j i) (y.val_bound b j i)))
  · rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [sub_neg_eq_add, ← two_mul] using log_widen (hr _) hℓ

open Filter
theorem eventually_injOn_modO [NumberField K] {s : Set (𝓞 K)} (hs : s.Finite) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (modO m) s := by
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, (b.equivFun (x-y) i).natAbs < m :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [hh] with m hm hxy
  rw [← sub_eq_zero, ← b.equivFun.injective.eq_iff, map_zero]
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (m : ℤ)) _ (by simpa using hm i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, map_sub, hxy, sub_self]
  simp

omit [Nonempty X] in
theorem exists_bound (b : Module.Basis S ℤ (𝓞 K)) (f : X → 𝓞 K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le (fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|)
  refine ⟨max R 0, le_max_right _ _, fun x i => (hR (x,i)).trans ?_⟩
  linarith [le_max_left R 0, Real.add_one_le_exp (max R 0)]
end

open Cone Filter NumberField Real
section
open MeasureTheory
variable {I J : Sector} {H s D : ℝ}
private theorem width_le_add {p : Plane} (hle : J ≤ I) (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  have hi : Integrable (fun r => max (temp r p) 0) slopeVol :=
    (integrable_temp p).sup (integrable_const (0 : ℝ))
  have hc : Integrable (fun _ : ℝ => H) slopeVol := integrable_const _
  rw [← Q.width_const, ← sub_le_iff_le_add']
  unfold Sector.width
  rw [← setIntegral_sdiff J.measurableSet hi.integrableOn hle]
  refine (setIntegral_mono_on hi.integrableOn (hc.indicator Q.measurableSet).integrableOn
    (I.measurableSet.diff J.measurableSet) ?_).trans ?_
  · intro r hr
    rcases le_or_gt (temp r p) 0 with hn | hp
    · exact (max_le hn le_rfl).trans (Set.indicator_nonneg (fun _ _ => hH) _)
    simp_all
  · rw [setIntegral_indicator Q.measurableSet]
    exact setIntegral_mono_set hc.integrableOn (.of_forall fun _ => hH)
      (.of_forall fun _ => And.right)

private theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      (∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp hle
  rcases hside with h | h
  · refine ⟨!₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  · refine ⟨!₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind

theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p : Plane, (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD (inv_pos.mpr hs)
  have : 0 < D := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp (r) : temp r p = H * (1 + s * temp r a) := by simp only [p, temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  · exact fun r hr => (hp r).symm ▸ le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (mul_nonneg hs.le (hj r hr)))
  · calc
      _ ≤ I.width (fun _ => H * (1 + s*D)) := by
        refine I.width_mono (fun r hr => max_le ?_ (by positivity)) (by fun_prop) (by fun_prop)
        rw [hp]
        gcongr
        exact hi r hr
      _ ≤ _ := by
        simpa only [I.width_const] using mul_le_of_le_one_left (by positivity) I.mass_le_one
  · refine (width_le_add hle hH Q ?_).trans (add_le_add le_rfl ?_)
    · intro r hr hn
      rw [hp]
      intro h
      have ht := pos_of_mul_pos_right h hH
      have : -s⁻¹ < temp r a := by
        apply lt_of_mul_lt_mul_left _ hs.le
        grind
      obtain ⟨hrq, hre⟩ := hq r hr hn this
      exact ⟨hrq, mul_le_of_le_one_right hH (by simpa using
        (mul_nonpos_of_nonneg_of_nonpos hs.le hre))⟩
    · simpa only [mul_comm Q.mass] using mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH
end

variable {ι : Type} {u : Ultrafilter ι} {X : Type} [Finite X] [Nonempty X]
section
variable {L : Series u} {Y Z : Type} [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}
/-- Extend an environment, with auxiliary readings `e` in the extension.
A comparison of original readings may be carried out upstairs given `e`,
paying error `δ`. -/
structure Extension (A : Env X) (f : Y → X) (e : Read L (fun _ => B)) (δ : ℝ) : Prop where
  loc : B.Local A f
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)

namespace Extension
variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}
theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc
theorem sees (h : Extension A f e δ) {r : Read L (fun _ => A)} :
    W.Sees (r.comap (B := fun _ => B) (fun _ => f)) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r (fun i w => f (y i w)) :=
  World.sees_comap (.of_forall fun _ => h.loc)

theorem sees_sup (h : Extension A f e δ) {r : Read L (fun _ => A)} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f (y i w)) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨b.assigns,a⟩,b⟩⟩

theorem ub_of_le (h : Extension A f e δ) {r s : Read L (fun _ => A)}
    (hle : ∀ (W : World L) (y : W.Val (fun _ => Y)), W.Sees e y →
      W.Sees s (fun i w => f (y i w)) → W.Sees r (fun i w => f (y i w))) :
    r.UB s (Asymptotic.const u δ) := by
  rw [← zero_add (Asymptotic.const _ _)]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩

theorem comp [Finite Z] [Nonempty Z] {C : Env Z} {g : Z → Y} {e' : Read L (fun _ => C)} {δ' : ℝ}
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f (g z)) (e.comap (fun _ => g) ⊔ e') (δ' + δ) where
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
theorem fresh_tap (L : Series u) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x,y)))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p (fun _ => g) :
      Read L (fun _ => A.prod (Env.atom J Y))) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod (Env.atom J Y))
  let D := Read.tap p (fun _ => id) (L := L) (A := fun _ => A)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  let price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  have he : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hc : Asymptotic.const u price - T.cost ≤ Asymptotic.const u δ := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
    exact Asymptotic.const_le.mpr hδ
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left _ := by
    unfold Read.right Read.left T D
    unfold E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    grind
  exact ⟨Env.local_fst,
    fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc)⟩
end Extension
end

/-- Single-cut fee. `n` counts integer coordinates, `H` is depth,
`D` bounds sector length, `R` bounds initial log-radius, `ℓ` is slack. -/
@[expose] def fee (n H D R ℓ : ℝ) : ℝ := H * n * (R + 14 + 4*D) * exp (-ℓ/4)
theorem fee_tendsto (n H D R : ℝ) : Tendsto (fee n H D R) atTop (nhds 0) := by
  have ht : Tendsto (fun ℓ : ℝ => -ℓ/4) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (H*n*(R+14+4*D))

private theorem absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  nlinarith [Real.add_one_le_exp (ℓ/4)]

private theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D)) (hv : w ≤ v + H * (exp (ℓ/2))⁻¹) (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) : w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) := hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        grind
      grind
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]

variable {K J S : Type} [Field K] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}
private theorem exists_one (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    {I T : Sector} (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ e : Read L (fun _ => A.prod (Env.atom T (Box S (fun j => r j + ℓ)))),
      Extension A Prod.fst e (fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (z i w).1 j - (z i w).2.val b j) := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let g (z : X × Box S (fun j => r j + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed I g := by
    intro z z' h
    simp [g, hf h.1, h.2 hle]
  refine ⟨Read.tap p (fun _ => g), Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  · exact fun _ _ _ h => Box.val_injective b (sub_right_injective h)
  · exact fee_bound (by positivity) hH ((sub_nonneg.mpr I.lt.le).trans hD) hR hℓ
      (I.width_nonneg (fun _ _ => le_max_right ..))
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu hv (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
  · intro W z hz j
    obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
    have ht := ha.typed (.of_forall fun _ => hg.mono houter)
    exact World.hasTapMod_of_at (ht.map (fun _ y => y j))
      (ha.zero.map (fun _ z => g z j)) (hat.map fun _ y => y j)
      (fun r hr => hp r (hinner hr))

/-- Shadow lemma. There is an extension with fresh box variables of type
`c.J`, whose difference from the original vector is supplied exactly on that
sector to depth `H`. The ambient environment for the extension is a product
of an unspecified environment and fresh box variables (so means of box-only
functions use just box-uniform means). -/
theorem exists_cast (L : Series u) (b : Module.Basis S ℤ (𝓞 K)) (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L (fun _ => B.prod (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ)))))
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (proj (z i w)) j - (z i w).2.val b j) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one (c := c) L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := fun _ _ h => congrArg (Box.val b) (h.2 le_rfl)
  obtain ⟨e₂, k₂, s₂⟩ := exists_one (r := fun j => r j + ℓ)
    L b ho hi le_rfl (.inl rfl) ((sub_le_sub_left hl _).trans hD) hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone SectorTap NumberField Filter Real
variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}
-- Cost estimate before choosing the slack parameter.
private theorem tile_bound (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R) (p : ℕ) [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 (fun x => f x + ModO.rep b (g x)) :
      Read L (fun _ => A)).UB ⊥ (Asymptotic.const u
        (c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card (Unit × S)) d (c.I.hi - c.I.lo) R ℓ)) := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl hd hR hℓ (hf.post (fun x (_ : Unit) => x)) (fun _ => hR)
    (fun _ => le_rfl) (fun x _ => hb x)
  let z (x : X) := ModO.rep b (g x)
  let v (t : Y × Box S (fun _ : Unit => R+ℓ+ℓ)) := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post _
  have hv : (B.prod (Env.atom c.J _)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [hz (k.loc h), h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ Nat.card S * log (p + 2 * exp (R+ℓ+ℓ)) := by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    · intro t i
      obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g (proj t)) i
      have hzlo : 0 ≤ (b.equivFun (z (proj t)) i : ℝ) := by exact_mod_cast hz1
      have hzhi : (b.equivFun (z (proj t)) i : ℝ) + 1 ≤ p := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      obtain ⟨hl,hh⟩ := abs_le.mp (t.2.val_bound b () i)
      simp only [v, map_add, Pi.add_apply, Int.cast_add]
      exact ⟨by linarith, by linarith⟩
    · simp [Nat.card_eq_fintype_card]
      ring_nf
      exact le_rfl
  rw [map_add]
  refine k.ub ?_
  have hu := tap_ub (L := L) (up d) 0 (.of_forall fun _ => hv)
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hd)))
  refine le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  have htv : W.HasTapMod c d 0 (fun i w => v (t i w)) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => hv.mono c.le)) (ha.zero.map _)
      hat (by simp)
  have hfz : A.Typed c.I (fun x => f x + z x) := fun _ _ h => by
    simp only [hf h, hz.mono c.le h]
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of hfz (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add htv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [v, z, ← add_assoc]

private theorem tile_small (a n d D R : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n*(2*exp R) + 2*(d*n*(R+14+4*D))
  have ht : Tendsto (fun p : ℕ => log p / 9) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he : Tendsto (fun t : ℝ => (9*C) * (t * exp (-t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9*C)
  filter_upwards [eventually_gt_atTop 1, (he.comp ht).eventually (ge_mem_nhds hε)] with p hp he
  let t := log p / 9
  change (9*C) * (t * exp (-t)) ≤ ε at he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := hp1.trans' one_pos
  have ht : 0 < t := div_pos (log_pos hp1) (by norm_num)
  refine ⟨4*t, by positivity, ?_⟩
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t) := by
    refine log_le_log_add (by positivity) hp0 (le_of_eq ?_)
    rw [show R+4*t+4*t = R + -t + log p by unfold t; ring, exp_add, exp_add, exp_log hp0]
    ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp (-t))) + 2 * fee n d D R (4*t) := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold C fee
      grind
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_div_iff₀ (log_pos hp1)).mpr ?_)
      grind only

/-- Add an independent tile to a fixed integral signal and exact-tap the sum on
a subsector. This costs at most the price of tapping the tile alone, plus
`o(1/log p)`; universal bound, uniformly in series. -/
theorem tile_ub (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hf : A.Typed c.I f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p] {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 (fun x => f x.1 + ModO.rep b x.2) :
        Read L (fun _ => A.prod (Env.atom c.J (ModO K p)))).UB ⊥
        (Asymptotic.const u (c.J.mass * d * Module.finrank ℚ K * log p + ε / log p)) := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R (mul_nonneg c.J.mass_pos.le hd)
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (fun x => hb x.1) p
    (Env.local_atom.mp Env.local_snd)).weaken (Asymptotic.const_le.mpr ?_)
  simpa [Nat.card_prod, hcard] using h
end OAI.NumberTheory.Beal.ProbeCalculus.Read
