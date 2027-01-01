-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Jets.WittScale
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
variable {c : Beal.Cut}
section
variable {K J S ι : Type}
section
open NumberField
def _root_.ProbeCalculus.SectorTap.interval r :=
  Set.Icc (-⌊Real.exp r⌋) ⌊Real.exp r⌋
def _root_.Function.Box (S : Type) (r : FnR J) :=
  ∀ k : J × S, ProbeCalculus.SectorTap.interval <| r k.1
instance (r : FnR J) : Nonempty (r.Box S) :=
  ⟨fun _ => ⟨0, by constructor <;> simpa using by positivity⟩⟩
instance [Finite J] [Finite S] (r : FnR J) : Finite (r.Box S) := by
  unfold Function.Box ProbeCalculus.SectorTap.interval
  infer_instance
variable [Field K] [Finite S] {r : FnR J} (b : Module.Basis S ℤ <| 𝓞 K) [FiniteNE ι] (x : r.Box S)
def _root_.Function.Box.val j :=
  b.equivFun.symm fun i => x (j, i)
theorem _root_.Function.Box.val_bound j i : |(b.equivFun (x.val b j) i : ℝ)| ≤ Real.exp (r j) := by
  simpa only [Function.Box.val, b.equivFun.apply_symm_apply, Int.cast_abs.symm] using
      Int.le_floor.mp <| abs_le.mpr (x (j, i)).property
theorem _root_.Module.Basis.exists_flip j :
    ∃ f : Function.Box S r ≃ Function.Box S r,
      (∀ x, (f x).val b j = -x.val b j) ∧ ∀ x k, k ≠ j → (f x).val b k = x.val b k := by
  classical
  let g (x : Function.Box ..) : Function.Box S r := fun k =>
    if k.1 = j then ⟨_, neg_le_neg (x k).property.2, neg_le.mp (x k).property.1⟩ else x k
  have : Function.Involutive g := fun _ => funext fun _ => by grind
  refine ⟨.mk g g this this, fun x => ?_, fun x k h => ?_⟩
  all_goals change (g x).val .. = _
  all_goals simp [Function.Box.val, g, ← map_neg, *]
  rfl
theorem _root_.ProbeCalculus.SectorTap.card_Icc {a b : ℤ} :
    a ≤ b → Nat.card (Set.Icc a b) = b - (a : ℝ) + 1 := by
  intro
  rw [Finset.coe_Icc.infer2.symm, Nat.card_coe_set_eq, show _ + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast a.card_Icc_of_le b (by omega)
theorem _root_.Function.log_range_le {Y : Type} [Fintype J] (f : ι → Y) (c : Y → FnZ J)
    (hc : c.Injective) (lo hi : FnR J) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    Real.log (Set.range f).ncard ≤ ∑ j, Real.log ((hi j - lo j) + 1) := by
  let s j := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm x j : c (f x) j ∈ s j := ⟨Int.ceil_le.mpr (by grind), Int.le_floor.mpr (by grind)⟩
  let g (y : Set.range f) j : s j
  exact ⟨c y j, by grind⟩
  apply
    (Real.log_le_log (mod_cast Nat.card_pos)
        (Nat.cast_le.mpr
          (Nat.card_le_card_of_injective g fun _ _ he =>
            Subtype.ext (hc (funext (congrArg Subtype.val <| congrFun he ·)))))).trans
  have hn j : Nonempty (s j) := ⟨_, hm (Classical.arbitrary ι) j⟩
  have hp j : 0 < (Nat.card (s j) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (by grind)]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (by solve_by_elim) ?_
  rw [ProbeCalculus.SectorTap.card_Icc (by simp_all)]
  exact add_le_add_left (sub_le_sub Int.floor_le.infer1 Int.le_ceil.infer1) _
theorem _root_.ProbeCalculus.SectorTap.log_le_log_add {x y δ} :
    0 < x → 0 < y → x ≤ y + y * δ → x.log ≤ Real.log y + δ := by
  intro hx hy h
  rw [sub_le_iff_le_add'.symm]
  apply hx.ne'.log_div hy.ne' ▸ (Real.log_le_sub_one_of_pos (by positivity)).trans
  simp [hy.div_le_iff₀]
  linarith
theorem _root_.Set.Finite.eventually_injOn_modO [NumberField K] {s : Set <| 𝓞 K} :
    s.Finite → ∀ᶠ m in Filter.atTop, s.InjOn (Nat.modO m) := by
  intro hs
  let := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  filter_upwards [(Filter.eventually_all.mpr fun _ => Filter.eventually_gt_atTop.infer1 :
      ∀ᶠ m in Filter.atTop, ∀ i, (this.equivFun (x - y) i).natAbs < m)] with
    m hm hxy
  rw [sub_eq_zero.symm, this.equivFun.injective.eq_iff.symm, map_zero]
  funext
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := m) _ (by simp_all)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd.infer2.symm, ← Nat.ModO.equiv_modO, map_sub, hxy]
  simp
def _root_.Module.Basis.exists_bound (f : ι → _) :
    ∃ R, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ Real.exp R := by
  let ⟨R, hR⟩ := Finite.exists_le fun p : ι × S => |(b.equivFun (f p.1) p.2 : ℝ)|
  use Max.max R 0, le_max_right.infer2, fun x i => (hR (x, i)).trans ?_
  linarith [le_max_left R 0, Real.add_one_le_exp <| Max.max R 0]
end
open NumberField
variable {u : Ultrafilter ι} [FiniteNE K] {L : u.Series} [FiniteNE J] {A : Cone.Env K}
  {B : Cone.Env J} {f₁} {e₃ : L.Read fun _ => B} {H} {W : L.World} {D}
structure _root_.Function.Extension A (f : J → K) (e : L.Read fun _ => B) δ where
  loc : B.Local A f
  ub {r s : L.Read fun _ => A} {d} :
    (r.comap f).UB (s.comap f ⊔ e) d → r.UB s (d + u.asymptoticConst δ)
  bound {r s : L.Read fun _ => A} {d} :
    (r.comap f).Bound (s.comap f ⊔ e) d → r.Bound s (d + u.asymptoticConst δ)
section
variable (h : Function.Extension A f₁ e₃ H)
include h
theorem _root_.Function.Extension.loc_ev : ∀ᶠ _ in (u : Filter ι), B.Local A f₁ :=
  h.loc
theorem _root_.Function.Extension.sees_sup {r : L.Read A} :
    W.Sees (r.comap f₁ ⊔ e₃) D ↔ W.Sees r (fun i w => f₁ <| D i w) ∧ W.Sees e₃ D := by
  rw [Ultrafilter.Series.World.sees_sup, Filter.Eventually.sees_comap h.loc]
  exact ⟨fun ⟨⟨_, a⟩, b⟩ => .intro a b, fun ⟨a, b⟩ => .intro ⟨b.assigns, a⟩ b⟩
end
def _root_.Real.sectorTapFee n H D R ℓ :=
  H * n * (R + 14 + 4 * D) * Real.exp (-ℓ / 4)
variable {J₁ S₁} [Field S] [Finite J₁] [Finite S₁] {R ℓ} {r : FnR J₁} {f : K → J₁ → 𝓞 S}
  (L₁ : u.Series)
theorem _root_.Ultrafilter.Series.exists_one b {I T} :
    I ≤ c.I →
      T ≤ I →
        c.J ≤ T →
          T.lo = I.lo ∨ T.hi = I.hi →
            I.hi - I.lo ≤ D →
              0 ≤ H →
                0 ≤ R →
                  0 ≤ ℓ →
                    A.Typed I f →
                      (∀ j, 0 ≤ r j) →
                        (∀ j, r j + ℓ ≤ R + 2 * ℓ) →
                          (∀ x j i, |b.equivFun (f x j) i| ≤ Real.exp (r j)) →
                            ∃ e :
                              Ultrafilter.Series.Read L₁ fun _ =>
                                A.prod <| Cone.Sector.atom T <| Function.Box S₁ (r · + ℓ),
                              Prod.fst.Extension A e
                                  (Real.sectorTapFee (Nat.card (J₁ × S₁)) H D R ℓ) ∧
                                ∀ (W : L₁.World) z,
                                  W.Sees e z →
                                    ∀ j,
                                      W.HasTapMod c H 0 fun i w =>
                                        f (z i w).1 j - (z i w).2.val b j := by
  intro houter hle hinner hside hD hH hR hℓ hf hr hub hx
  let s := Real.exp (ℓ / 2)
  have hs : 0 < s := Real.exp_pos.infer1
  obtain ⟨a, Q, hw, hj, hi, hq⟩ :
    ∃ (a : Plane) (Q : Cone.Sector),
      Q.hi - Q.lo = s⁻¹ ∧
        (∀ r ∈ T, 0 ≤ r.temp a) ∧
          (∀ r ∈ I, r.temp a ≤ D) ∧ ∀ r ∈ I, r ∉ T → -s⁻¹ < r.temp a → r ∈ Q ∧ r.temp a ≤ 0
  have hw := inv_pos.mpr hs
  obtain := Cone.Sector.le_iff.mp hle
  rcases hside
  case' inl => use !₂[-1, T.hi], ⟨T.hi, T.hi + s⁻¹, (by linarith)⟩
  case' inr => use !₂[1, -T.lo], ⟨T.lo - s⁻¹, T.lo, (by linarith)⟩
  all_goals try simp [Cone.Sector.mem_iff, Real.temp] <;> grind
  have := Trans.trans (sub_pos.mpr I.lt) hD
  let p := H • (Real.coneUp 1 + s • a)
  have hp r : r.temp p = H * (1 + s * Real.temp r a) := by simp [p, mul_add]
  let φ r := Max.max (Real.temp r p) 0
  have hφ : Cone.slopeVol.Integrable φ := p.integrable_temp.sup (by simp)
  have : I.width φ ≤ H * (1 + s * D)
  refine le_trans (I.width_const.infer1.symm ▸ ?_) (mul_le_of_le_one_left
      (by positivity) I.mass_le_one)
  refine
    I.measurableSet.setIntegral_mono_on hφ.integrableOn
      MeasureTheory.integrable_const.infer1.integrableOn fun r hr => max_le ?_ <| by positivity
  rw [hp]
  gcongr; exact hi r hr
  have : I.width φ ≤ T.width φ + H * s⁻¹
  refine le_trans (b := T.width φ + Q.mass * H) ?_ (le_rfl.add_le_add ?_)
  have : Cone.slopeVol.Integrable fun _ => H := MeasureTheory.integrable_const.infer1
  rw [Q.width_const.infer1.symm, sub_le_iff_le_add'.symm]
  unfold Cone.Sector.width
  refine
    T.measurableSet.setIntegral_sdiff hφ.integrableOn hle ▸
        MeasureTheory.setIntegral_mono_on hφ.integrableOn
          (this.indicator Q.measurableSet).integrableOn (I.measurableSet.diff T.measurableSet)
          ?_ |>.trans
      ?_
  intro r ⟨hr, hn⟩
  unfold φ
  rcases le_or_gt (r.temp p) 0 with h | h
  simp_all [Set.indicator_nonneg]
  rw [hp] at h ⊢
  have := hH.pos_of_mul_pos_right h
  let ⟨hrq, hre⟩ :=
    hq r hr hn <| by
      apply hs.le.lt_of_mul_lt_mul_left.infer1
      grind
  rw [hrq.indicator_of_mem]
  exact max_le (hH.mul_le_of_le_one_right (by nlinarith)) hH
  rw [Q.measurableSet.setIntegral_indicator]
  exact
    MeasureTheory.setIntegral_mono_set this.integrableOn (.of_forall hH)
      (.of_forall fun _ => And.right)
  rw [mul_comm, hw.symm]
  gcongr
  let ⟨s, _, he⟩ := Q.mass_mvt
  exact
    he ▸ div_le_self (sub_nonneg.mpr Q.lt.le) <|
      one_le_mul_of_one_le_of_one_le (by norm_num) <|
        one_le_pow₀ (Real.one_le_sqrt.mpr (by nlinarith))
  let g (z : K × Function.Box S₁ (r · + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (T.atom _)).Typed I g
  exact fun z z' h => by simp [g, hf h.1, h.2 hle]
  refine ⟨p.readTap fun _ => g, ?_, ?_⟩
  let Y := Function.Box S₁ (r · + ℓ)
  let localVal := J₁ × S₁
  let n : ℝ := Nat.card localVal
  let δ := n.sectorTapFee H D R ℓ
  let w := I.width φ
  let v := T.width φ
  let x := Real.log (Set.range g).ncard
  let y := Real.log (Nat.card Y)
  have hδ : w * x - v * y ≤ δ
  let := Fintype.ofFinite J₁
  let := Fintype.ofFinite S₁
  have : y = ∑ k : localVal, Real.log (2 * ⌊Real.exp <| r k.1 + ℓ⌋ + 1)
  have (a : ℝ) :=
    ProbeCalculus.SectorTap.card_Icc <|
      show -⌊a.exp⌋ ≤ ⌊a.exp⌋ by
        simp
        positivity
  simp only [y, Y, Function.Box, Nat.card_pi, Nat.cast_prod, ProbeCalculus.SectorTap.interval,
    this, Int.cast_neg, sub_neg_eq_add, two_mul.infer1.symm]
  apply Real.log_prod
  intros
  positivity
  have hw : 0 ≤ w := MeasureTheory.setIntegral_nonneg I.measurableSet <| by grind
  have hy : 0 ≤ y := by positivity
  have nn (a : ℝ) : n * a = ∑ _ : localVal, a := by simp [n]
  have hb : y ≤ n * (R + 2 * ℓ + 2)
  rw [this, nn]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add (R + 2 * ℓ)]
  have := Trans.trans Int.floor_le.infer1 (Real.exp_le_exp.mpr (hub k.1))
  nlinarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ R + 2 * ℓ), Real.add_one_le_exp 2]
  have : x ≤ y + n * (4 * Real.exp (-ℓ))
  let c (y : J₁ → 𝓞 S) (k : localVal) := b.equivFun (y k.1) k.2
  let hi (k : localVal) := Real.exp (r k.1) + Real.exp (r k.1 + ℓ)
  refine
    g.log_range_le c
        (fun _ _ he => funext fun j => b.equivFun.injective (funext fun i => he.congrFun (j, i)))
        (-hi ·) hi ?_ |>.trans
      ?_
  rintro ⟨x, y⟩ _
  simp only [g, c, Pi.sub_apply, map_sub, Int.cast_sub]
  exact abs_le.mp <| Trans.trans abs_sub.infer2 (add_le_add (by grind) y.val_bound.infer3)
  rw [this, nn, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr := hr i.1
  simp only [hi, sub_neg_eq_add, two_mul.infer1.symm]
  have := Real.one_le_exp_iff.mpr hr
  have := Real.one_le_exp_iff.mpr (hr.add_nonneg hℓ)
  have := Int.lt_floor_add_one (Real.exp (r i.1 + ℓ))
  apply ProbeCalculus.SectorTap.log_le_log_add
  positivity
  positivity
  have :=
    mul_le_mul_of_nonneg_right (by linarith : Real.exp _ ≤ 2 * ⌊Real.exp _⌋ + 1)
      (Real.exp_pos <| -ℓ).le
  grind [Real.exp_add, add_neg_cancel_right]
  have : 1 ≤ s := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ = w * (x - y) + (w - v) * y := by ring
    _ ≤ H * (s * (1 + D)) * (n * 4 * Real.exp (-ℓ)) + H * s⁻¹ * (n * (R + 2 * ℓ + 2)) := by
      apply add_le_add.infer1 <| mul_le_mul (by grind) hb hy (by positivity)
      rw [mul_comm w, mul_comm <| H * _]
      exact mul_le_mul (by grind) (by nlinarith) hw (by positivity)
    _ = H * n * ((4 * (1 + D) + (R + 2 * ℓ) + 2) * s⁻¹) := by
      have : s * Real.exp (-ℓ) = s⁻¹
      unfold s
      grind [Real.exp_add.infer2.symm, Real.exp_neg.infer1.symm]
      grind
    _ ≤ δ := by
      unfold δ Real.sectorTapFee s
      rw [mul_assoc <| H * n]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_eq_mul_inv.infer2.symm, div_le_iff₀ <| Real.exp_pos.infer1, mul_assoc,
        Real.exp_add.infer2.symm, show -ℓ / 4 + ℓ / 2 = ℓ / 4 by ring]
      nlinarith [Real.add_one_le_exp <| ℓ / 4]
  let := p.readTap (fun _ => id) (L := L₁) (A := fun _ => T.atom Y)
  have he := by simpa using p.tap_ub (L := L₁) (.of_forall fun _ => hg)
  have hc : u.asymptoticConst _ - this.cost ≤ u.asymptoticConst δ
  rw [Ultrafilter.Series.Read.cost_tap_atom]
  exact Ultrafilter.Asymptotic.const_le.mpr hδ
  have :
    this.right _ ≤
      p.readTap (fun _ => g) (A := fun _ => A.prod <| Cone.Sector.atom T Y) ⊔
        (p.readTap fun _ => id).left _
  unfold Ultrafilter.Series.Read.left
  intro W z hz
  let ⟨hg, this⟩ := Ultrafilter.Series.World.sees_sup.mp hz
  rw [Filter.Eventually.sees_comap (by simp)] at this
  rw [Filter.Eventually.sees_comap (.of_forall fun _ => Cone.Env.local_snd),
    Ultrafilter.Series.World.sees_tap]
  let ⟨ha, he⟩ := Ultrafilter.Series.World.sees_tap.mp hg
  refine
    ⟨ha, ha.map <| .of_forall fun _ => Cone.Env.local_snd,
      (he.pair (Ultrafilter.Series.World.sees_tap.mp this.2).2).of_factors
        (.of_forall <| fun i w v h => ?_)⟩
  simp [g] at h
  let ⟨h, e⟩ := h
  rw [e] at h
  exact funext fun ⟨j, t⟩ => Subtype.ext (b.equivFun.symm.injective
      (h.sub_right_injective.congrFun j) t)
  use Cone.Env.local_fst, fun h => (he.ub_fresh this h).weaken (le_rfl.add_le_add hc), fun h =>
    (he.bound.bound_fresh this h).weaken (le_rfl.add_le_add hc)
  intro W z hz j
  let ⟨ha, hat⟩ := Ultrafilter.Series.World.sees_tap.mp hz
  exact
    Ultrafilter.Series.World.At.hasTapMod_of_at
        ((ha.typed (.of_forall fun _ => hg.mono houter)).map fun _ y => y j)
        (ha.zero.map fun _ z => g z j) (hat.map fun _ y => y j) <|
      fun r hr => by
        rw [hp]
        exact le_mul_of_one_le_right hH (le_add_of_nonneg_right (hs.le.mul_nonneg (hj r
            (hinner hr))))
theorem _root_.Ultrafilter.Series.exists_cast b :
    c.I.hi - c.I.lo ≤ D →
      0 ≤ H →
        0 ≤ R →
          0 ≤ ℓ →
            A.Typed c.I f →
              (∀ j, 0 ≤ r j) →
                (∀ j, r j ≤ R) →
                  (∀ x j i, |b.equivFun (f x j) i| ≤ Real.exp (r j)) →
                    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Cone.Env Y) (e :
                      Ultrafilter.Series.Read L₁ fun _ => B.prod <| Cone.Sector.atom c.J _)
                      (proj : Y × Function.Box S₁ (r · + ℓ + ℓ) → K),
                      Function.Extension A proj e
                          (2 * Real.sectorTapFee (Nat.card <| J₁ × S₁) H D R ℓ) ∧
                        ∀ (W : Ultrafilter.Series.World L₁) z,
                          W.Sees e z →
                            ∀ j,
                              W.HasTapMod c H 0 fun i w =>
                                f (proj (z i w)) j - (z i w).2.val b j := by
  intro hD hH hR hℓ hf hr hub hx
  let ⟨hl, hh⟩ := Cone.Sector.le_iff.mp c.le
  have ho : (.mk c.J.lo c.I.hi <| c.J.lt.trans_le hh) ≤ c.I :=
    Cone.Sector.le_iff.mpr <| .intro hl le_rfl
  let ⟨e₁, k₁, s₁⟩ :=
    L₁.exists_one b le_rfl ho (Cone.Sector.le_iff.mpr <| .intro le_rfl hh)
        (.inr rfl) hD hH hR hℓ hf hr
      (by grind) hx
  let ⟨e₂, k₂, s₂⟩ :=
    L₁.exists_one (T := c.J) b ho (Cone.Sector.le_iff.mpr ⟨le_rfl, hh⟩) le_rfl (.inl rfl)
      (sub_le_sub_left hl _ |>.trans hD) hH hR hℓ
      (fun _ _ h => congrArg (Function.Box.val b) <| h.2 le_rfl :
        (A.prod <| Cone.Sector.atom ..).Typed ..)
      (fun j => add_nonneg (hr j) hℓ) fun j => by grind fun z => z.2.val_bound b
  rw [two_mul]
  refine
    .intro _ <| .intro inferInstance
      <| .intro inferInstance <| .intro _
        <| .intro _ <| .intro _
          <| .intro (show Function.Extension _ _ ?_ _
              by
              refine .mk (k₁.loc.comp k₂.loc) ?_ ?_
              all_goals
                intros
                rw [map_add, add_assoc.infer3.symm]
                first
                | refine k₁.ub (k₂.ub ?_)
                | refine k₁.bound <| k₂.bound ?_
                rwa [k₂.loc_ev.comap_sup, k₁.loc_ev.readComap_comap k₂.loc_ev,
                  k₁.loc_ev.readComap_comap k₂.loc_ev, sup_assoc])
            fun W z hz j => ?_
  let ⟨hz₁, hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext ?_
  simp
end
variable {K S : Type} [Field K] [NumberField K] [Finite S] {X} [FiniteNE X] {A : Cone.Env X} {d f}
theorem _root_.LE.le.tile_ub (b : Module.Basis S ..) (hd : 0 ≤ d) (hf : A.Typed c.I f) ε (hε : 0
    < ε) : ∀ᶠ p in Filter.atTop,
        ∀ [NeZero p] {ι} {u : Ultrafilter ι} L,
          (c.tapMod d 0 fun x => f x.1 + b.modORep x.2 :
                Ultrafilter.Series.Read L fun _ =>
                  A.prod (Cone.Sector.atom c.J (Nat.ModO K p))).UB
            ⊥
            (u.asymptoticConst
              (c.J.mass * d * Module.finrank ℚ K * Real.log p + ε / Real.log p)) := by
  let ⟨R, hR, hb⟩ := b.exists_bound f
  let := Fintype.ofFinite S
  rw [NumberField.RingOfIntegers.rank.infer1.symm, Module.finrank_eq_card_basis b]
  let a := c.J.mass * d
  let n := Fintype.card S
  let C := a * n * 2 * R.exp + 2 * d * n * (R + 14 + 4 * (c.I.hi - c.I.lo))
  have := by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9 * C)
  filter_upwards [Filter.eventually_gt_atTop 1,
    (this.comp
          ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
              (by norm_num) :
            Filter.Tendsto (fun p : ℕ => Real.log p / 9) ..)).eventually
      hε.ge_mem_nhds] with
    p hp this
  let t := Real.log p / 9
  have hp1 : (1 : ℝ) < p := by simp_all
  have hp0 := hp1.trans' one_pos
  let ℓ := 4 * t
  have : 0 ≤ ℓ := by positivity
  intro _ ι u L
  let E := c.J.atom (p.ModO K)
  have hf := hf.comp <| Cone.Env.local_fst (B := E)
  let ⟨Y, _, ⟨_, B, ⟨e, ⟨proj, k, hs⟩⟩⟩⟩ :=
    L.exists_cast b le_rfl hd hR this (hf.post fun x (_ : Unit) => x) (Function.const _ hR)
      (by simp) (by grind)
  let z (x : X × p.ModO K) := b.modORep x.2
  let v t := t.2.val b () + z (proj t)
  have hz : (A.prod E).Typed c.J z := (Cone.Env.local_atom.mp Cone.Env.local_snd).post b.modORep
  have hv : (B.prod _).Typed c.J v
  intro t t' h
  unfold v
  rw [hz <| k.loc h, h.2 le_rfl]
  have := d.coneUp.tap_ub (L := L) (.of_forall fun _ => hv)
  simp [hd.max_eq_left] at this
  refine Ultrafilter.Series.Read.UB.weaken (k.ub ((this.sup_right e).mono ?_ (by simp))) ?_
  intro W t ht
  let ⟨ht, he⟩ := Ultrafilter.Series.World.sees_sup.mp ht
  let ⟨ha, hat⟩ := Ultrafilter.Series.World.sees_tap.mp ht
  rw [Filter.Eventually.sees_comap k.loc]
  refine
    ⟨ha,
      Ultrafilter.Series.World.Assigns.sees_tapMod_of
        (fun _ _ h => congrArg₂ _ (by solve_by_elim) (hz.mono c.le h)) (ha.map k.loc) ?_⟩
  refine
    ((hs W t he ()).add
          (Ultrafilter.Series.World.At.hasTapMod_of_at (ha.typed (.of_forall (hv.mono c.le)))
            ha.zero.map.infer1 hat (by simp))).congr
      (.of_forall fun _ => funext ?_)
  simp [v, z, ← add_assoc]
  erw [← map_add u.asymptoticConst]
  apply Ultrafilter.Asymptotic.const_le.mpr
  have := c.J.mass_pos.le.mul_nonneg hd
  refine
    le_trans
      (add_le_add_left
        (mul_le_mul_of_nonneg_left
          (by
            apply
              v.log_range_le b.equivFun b.equivFun.injective (fun _ => -_)
                (fun _ => Real.exp (R + ℓ + ℓ) + p - 1)
            intro t i
            let ⟨hz1, hz2⟩ := b.rep_bound (proj t).2 i
            have : 0 ≤ (b.equivFun _ i : ℝ)
            simpa
            have : (b.equivFun _ i : ℝ) + 1 ≤ p
            exact_mod_cast hz2
            obtain := abs_le.mp <| t.2.val_bound b ..
            simp only [v, map_add, Pi.add_apply, Int.cast_add]
            constructor
            linarith
            linarith)
          this)
        _)
      ?_
  let := R + ℓ + ℓ
  simp
  have : (Real.log (this.exp + p - 1 + this.exp + 1) ≤ _ + 2 * R.exp * Real.exp (-t))
  apply ProbeCalculus.SectorTap.log_le_log_add _ hp0 (le_of_eq ..)
  linarith [this.exp_pos]
  simp [show this = R + -t + Real.log p by grind, Real.exp_add, hp0.exp_log]
  ring
  calc
    _ ≤ a * (n * (_ + _ * Real.exp.infer1)) + 2 * Real.sectorTapFee .. := by gcongr
    _ = a * n * Real.log p + C * Real.exp (-t) := by
      unfold Real.sectorTapFee
      grind
    _ ≤ _ := le_rfl.add_le_add (hp1.log_pos.le_div_iff₀.mpr (by grind))
