-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Profile.ProductBinary
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
def _root_.Real.hLow a d (f : FnR ℝ) :=
  ∀ r, 0 < r → r * (f r - a) ≤ d
variable {B} [Field B] [CharZero B] {p} {L : Nat.Primes.LocalModel B p} {F : Type}
  [Finite F] [Field F] {q₁ : ℕ} {l₁ : F → B}
structure _root_.Nat.Labels (L : p.LocalModel B) q (l : F → B) where
  pow : ∀ x, (x : F) ^ q = x
  map :
    ∀ᶠ i in Nat.Primes.LocalModel.U B,
      ∃ φ : F →+* Nat.Primes.Modp .., ∀ x, p.modp (L.red i (l x)) = φ x
def _root_.Nat.Primes.LocalModel.saturationCode (L : p.LocalModel B) (l : F → B) i x :=
  L.red i <| l x
lemma _root_.Nat.Labels.sep_code (hl : q₁.Labels L l₁) :
    ∀ᶠ i in Nat.Primes.LocalModel.U B,
      Pairwise fun x y =>
        L.av
            (L.lift i ((Nat.Primes.LocalModel.saturationCode L l₁) i x) -
              L.lift i ((Nat.Primes.LocalModel.saturationCode L l₁) i y)) =
          1 := by
  filter_upwards [hl.map] with i ⟨φ, hφ⟩ x y hxy
  let ⟨c, hc⟩ :=
    Ideal.Quotient.eq_zero_iff_dvd.infer2
      (show
        p.modp
                (Nat.Primes.LocalModel.saturationCode L l₁ i x -
                  Nat.Primes.LocalModel.saturationCode L l₁ i y) *
              Nat.Primes.LocalModel.saturationCode L l₁ i (x - y)⁻¹ -
            1 =
          0
        by
        simp [Nat.Primes.LocalModel.saturationCode, hφ]
        rw [map_sub.infer3.symm, map_mul.infer3.symm, mul_inv_cancel₀ <| by positivity, map_one,
          sub_self])
  let m z : L.S i := .mk _ <| L.lift_mem z
  have hπ z : L.π i (m z) = z := L.red_coe.infer1.symm.trans <| L.red_lift.infer1
  have :=
    (L.π_eq_zero
          ((m (Nat.Primes.LocalModel.saturationCode L l₁ i x) -
                m (Nat.Primes.LocalModel.saturationCode L l₁ i y)) *
              m (Nat.Primes.LocalModel.saturationCode L l₁ i (x - y)⁻¹) -
            (1 + (p.val : L.S i) * m c))).mp <|
      by grind [map_natCast]
  push_cast [m] at this
  have h1 : L.av (1 + p.val * L.lift i c) = 1
  grind [add_comm, L.ultra.add_eq_right_of_lt L.av.map_neg,
    (mul_le_of_le_one_right (by positivity) <| L.lift_av c).trans_lt L.av_p_lt]
  have :=
    L.ultra.add_eq_right_of_lt L.av.map_neg <|
      (this.trans_lt <| L.threshold_lt i).trans_eq h1.symm
  simp [h1] at this
  exact
    le_antisymm (L.av_le_one_of_mem (sub_mem (by grind) L.lift_mem.infer1)) <|
      this.ge.trans <| mul_le_of_le_one_right (by positivity) <| L.lift_av.infer1
variable [Bose] {I : Cone.Sector} {k A D a b t : ℝ} {s : Set ℝ} [Nonempty F]
def _root_.Set.IsBand.saturationRadial (hs : s.IsBand) :=
  hs.window_rise a b |>.toRadial
theorem _root_.Nat.Labels.saturationBound :
    Nat.Labels L q₁ l₁ →
      (∃ m, q₁ = p.val ^ m) →
        Set.IsBand s →
          0 < A →
            (∀ r, A ≤ r → ∃ n, r / q₁ ^ n ∈ s) →
              (Plane.readTap (Real.coneUp t) fun _ => id :
                    Ultrafilter.Series.Read L.series fun _ => Cone.Sector.atom I F).UB
                (Cone.Sector.Probe.read ((L.raster I Profile.Shape.id 0) (Real.rise 0 t s))
                    (Nat.Primes.LocalModel.saturationCode L l₁))
                ((Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B))
                  (((Nat.card F) - 1) * A * Max.max 0 t)) := @fun hl hq hs hA h => by
  rcases le_or_gt t 0 with ht | ht
  simp [max_eq_left ht, ← Ultrafilter.Series.Read.le_iff_ub_zero]
  exact fun W x hx =>
    Ultrafilter.Series.World.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool <| by simpa⟩
  rw [max_eq_right ht.le]
  let k := -Real.log (L.av p.val)
  have hk : 0 < k := neg_pos.mpr (Real.log_neg L.av_p_pos L.av_p_lt)
  have hc : L.Score p.val k := ⟨natCast_mem .., by simp [k, L.av_p_pos.exp_log]⟩
  have hdiv :
    ∀ᶠ i in Nat.Primes.LocalModel.U B,
      ∀ x n,
          L.red i p.val ∣
            Nat.Primes.LocalModel.saturationCode L l₁ i x -
              Nat.Primes.LocalModel.saturationCode L l₁ i x ^ q₁ ^ n
  filter_upwards [hl.map] with i ⟨φ, hφ⟩ x n
  rw [dvd_neg.symm, neg_sub]
  apply dvd_trans.infer1 <| dvd_pow_pow_sub_self_of_dvd (one_dvd n)
  rw [pow_one, Nat.Primes.LocalModel.red_natCast, Ideal.Quotient.eq_zero_iff_dvd.infer2.symm,
      map_sub,
    map_pow, Nat.Primes.LocalModel.saturationCode, hφ, map_pow.infer3.symm, hl.pow, sub_self]
  refine Ultrafilter.Series.Read.ub_of_approx fun ε hε => ?_
  let ⟨D, hD, hD'⟩ :=
    (Filter.eventually_gt_atTop 0 |>.and <|
        (by   have :=
                MeasureTheory.tendsto_measure_iInter_atTop (by simp)
                  (fun _ _ => Set.Ici_subset_Ici.mpr)
                  ⟨1,
                    MeasureTheory.Measure.Spectrum.tail (μ := L.μShape I Profile.Shape.id 1) _
                        one_pos |>.ne⟩
              rw [(Set.ext fun _ => by simp [NoMaxOrder.exists_gt] : ⋂ x, Set.Ici x = ∅)] at this
              simpa using! (ENNReal.tendsto_toReal (by simp)).comp this :
              Filter.Tendsto
                (MeasureTheory.Measure.real (L.μShape I Profile.Shape.id 1) <| Set.Ici ·)
                ..).eventually
          (ge_mem_nhds (div_pos hε ht))).exists
  let C₀ :=
    ((Nat.card F) - 1) * A +
      MeasureTheory.Measure.real (L.μShape I Profile.Shape.id 1) (Set.Ici D)
  apply
    Ultrafilter.Series.Read.UB.weaken (d :=
      (Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) (C₀ * t))
  swap
  · rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le, add_mul]
    exact add_le_add le_rfl <| le_div_iff₀ ht |>.mp hD'
  let ⟨n, hn⟩ := exists_lt_nsmul hk (D * t)
  simp at hn
  have hn0 := pos_of_mul_pos_left ((hD.mul_pos ht).trans hn) hk.le
  let z := t / n
  have : 0 < z := ht.div_pos hn0
  have e : n * z = t := hn0.ne'.mul_div_cancel₀.infer1
  suffices
    ∀ m : ℕ,
      m * z ≤ t →
        (Plane.readTap (Real.coneUp (m * z)) fun _ => id :
              Ultrafilter.Series.Read L.series fun _ => Cone.Sector.atom I F).UB
          (Cone.Sector.Probe.read ((L.raster I Profile.Shape.id 0) (Real.rise 0 t s))
              (Nat.Primes.LocalModel.saturationCode L l₁))
          ((Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) (C₀ * (m * z)))
    by simpa [e] using this n e.le
  intro m
  induction m
  simp [← Ultrafilter.Series.Read.le_iff_ub_zero]
  rename_i m ih
  intro hb
  let a := m * z
  let b := (m + 1 :) * z
  have hab : a < b := by grind
  have :=
    (ih (hab.le.trans hb)).sup_right
      (Cone.Sector.Probe.read ((L.raster I Profile.Shape.id 0) (Real.rise 0 t s))
          (Nat.Primes.LocalModel.saturationCode L l₁))
  rw [sup_idem] at this
  refine
    Ultrafilter.Series.Read.UB.trans (d :=
        (Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) (C₀ * (b - a))) ?_
        this |>.weaken
      ?_
  swap
  grind
  unfold C₀
  have ha : 0 ≤ a := by positivity
  have hd : D * (b - a) ≤ k
  simpa [a, b, add_mul] using by nlinarith
  have hr := mul_pos (sub_pos.mpr hab) hA
  have :
    ∀ᶠ i in Nat.Primes.LocalModel.U B,
      (Cone.Sector.atom I F).Typed I <| (Nat.Primes.LocalModel.saturationCode L l₁) i
  simp
  rw [add_mul, map_add]
  refine
    ((by  rw [mul_right_comm.infer3, mul_assoc, hr.raster_line]
          apply L.bose.ub_tap_read_ask _ hl.sep_code hr.le
          simp :
          (Plane.readTap (Real.coneUp b) fun _ => id :
                Ultrafilter.Series.Read L.series fun _ => Cone.Sector.atom I F).UB
            ((L.raster I Profile.Shape.id) a _ |>.read
              (Nat.Primes.LocalModel.saturationCode L l₁))
            _)).trans
      (this.probeRead_ub.infer2 |>.mono le_rfl
          (@fun W x => by
            rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
              this.worldSees_read, this.worldSees_read]
            refine fun ⟨⟨hy, ht⟩, _, hx⟩ => ⟨hy, ?_⟩
            let p₀ j :=
              W.Has ((L.raster I Profile.Shape.id) a j) fun i w =>
                (Nat.Primes.LocalModel.saturationCode L l₁) i <| x i w
            have hx : p₀ (a.rise b s) :=
              (Ultrafilter.Series.World.has_sup.mpr
                    ⟨hx,
                      Ultrafilter.Series.World.has_tap.mpr
                        ⟨hx.typed, ht.map (Nat.Primes.LocalModel.saturationCode L l₁)⟩⟩).mono <|
                by
                rw [ha.raster_raise hs.saturationRadial]
                apply hs.saturationRadial.raster_mono (hs.saturationRadial.raise ha)
                unfold Real.rise
                grind
            unfold p₀ at hx
            refine hx.typed.has_of_approx fun ε hε => ?_
            have := hA.isBand_Icc D
            let ⟨m, hm⟩ := hq
            let s' n := Set.Icc A D ∩ (· / q₁ ^ n) ⁻¹' s
            refine
              Exists.elim
                (hε.approx_of_countable (L.μShape I Profile.Shape.id 1)
                  (this.saturationRadial) p₀ ?_ (a.rise b <| s' ·) ?_ ?_)
                fun j hj =>
                ⟨_, hj.2.1,
                  by
                  rw [this.saturationRadial.raster_defect hj.1, Ultrafilter.Asymptotic.const_le]
                  exact hj.2.2⟩
            intro _ _ hf hg
            simp [p₀, ← hf.raster_sup hg]
            grind
            intro n
            have hf : Real.Radial a (a.rise b (s' n)) :=
              Set.IsBand.saturationRadial <|
                this.subset Set.inter_subset_left <|
                  this.measurable.inter (hs.measurable.preimage (by fun_prop))
            have : a.hLow k (a.rise b (s' n)) := fun r hr => by
              simp [Real.rise, hab.le]
              split
              rename_i h
              exact Trans.trans (h.1.2.mul_le_mul_of_nonneg_right (sub_nonneg.mpr hab.le)) hd
              linarith
            have low {f x y} (hf : Real.Radial a f) (he : a.hLow k f) :
              W.Has ((L.raster I Profile.Shape.id) a f) x →
                W.Has (Plane.probeTap <| Real.coneUp a : L.Screen I Profile.Shape.id) y →
                  (∀ᶠ i in Nat.Primes.LocalModel.U B,
                      ∀ w, L.red i p.val ∣ y i w - x i w) →
                    W.Has ((L.raster I Profile.Shape.id) a f) y := fun hx hy hd => by
                      rw [← sub_add_cancel y]
                      apply Ultrafilter.Series.World.Has.add _ hx
                      apply
                        (Ultrafilter.Series.World.has_pull.mp <|
                              ((hy.sub (hx.mono hf.tap_le_raster)).post_tapSeq _).mono <|
                                Trans.trans
                                  (le_rfl.raster_pull hf hc ▸
                                    (hf.radial_bend le_rfl hc.nonneg).raster_mono a.radialConst
                                      (fun _ hr =>
                                        le_rfl.max_le (sub_le_comm.mpr (hr.le_div_iff₀'.mpr
                                            (he _ hr)))))
                                  Nat.Primes.LocalModel.raster_const).2 |>.congr
                      exact
                        hd.mono fun _ hi =>
                          funext fun w => Function.invFun_eq <| hi w |>.imp fun _ h => h.symm
            have aux {f x} (hf : Real.Radial a f) (he : a.hLow k f) :
              W.Has ((L.raster I Profile.Shape.id) a (f <| (q₁ ^ n : ℕ) * ·)) x →
                W.Has ((L.raster I Profile.Shape.id) a f) fun i w =>
                  x i w ^ (q₁ ^ n) := by
              have aux n {f} (hf : Real.Radial a f) :
                W.Has ((L.raster I Profile.Shape.id) a f) x →
                  ∃ y,
                    W.Has (L.raster I (Nat.wShape p (n + 1)) a f) y ∧
                      (fun j ω => TruncatedWittVector.coeff (p := p.val) 0 (y j ω)) = x
              intro hx
              have := p.prop.pos
              have eq n :=
                hf.raster_pull_unary (L := L) (I₁ := I) (by positivity) one_pos _
                  (Nat.reflects_final p n)
              simp at eq
              induction n
              exact
                ⟨_,
                  (Ultrafilter.Series.World.has_pull.mp
                      (by
                        erw [eq]
                        simpa)).2,
                  rfl⟩
              rename_i n ih
              obtain ⟨z, hz, rfl⟩ := ih
              have eq :
                ((L.raster I (Nat.wShape p ((n + 1) + 1)) a f).push fun _ =>
                    LE.le.wTrunc n.succ.le_succ |>.toAddMonoidHom) =
                  L.raster I (Nat.wShape ..) a f
              let n := n.succ
              apply
                LE.le.push_eq_of_exact.infer1 (fun _ => Nat.wittW.trunc_surjective.infer1)
                  (fun _ => Nat.wittW.exact_final) hf.tap_le_raster
              simpa using LT.lt.raster_pull_unary_le one_pos one_pos hf <| Nat.wittW.trunc_op ..
              have : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
              erw [eq,
                hf.raster_cap', hf.raster_cap', (hf.dilate this).raster_cap']
              rw [hf.cost_base _, hf.cost_base _, (hf.dilate this).cost_base _,
                (by simp [Nat.Primes.LocalModel.μShape, n, Fin.sum_univ_castSucc] :
                  L.μShape I .. =
                    L.μShape I (Nat.wShape p n) 1 + L.μShape I .id (1 / (p ^ n : ℕ))),
                MeasureTheory.integral_add_measure (hf.integrable_base _) (hf.integrable_base _),
                Nat.cast_pow, one_div, map_add, Nat.Primes.LocalModel.μShape_id,
                Nat.Primes.LocalModel.μShape_id, ← one_mul _⁻¹, L.bose.μ_mul I 1 this, one_mul,
                MeasureTheory.integral_map (by fun_prop)]
              rfl
              exact hf.measurable.sub measurable_const |>.aestronglyMeasurable
              rw [eq.symm,
                Ultrafilter.Series.World.has_push fun _ => Nat.wittW.trunc_surjective.infer1] at hz
              obtain ⟨y, hy, rfl⟩ := hz
              exact ⟨y, hy, rfl⟩
              intro hx
              rw [hm, pow_mul.infer3.symm] at hx ⊢
              generalize m * n = n at hx ⊢
              have ht := Nat.cast_pos (α := ℝ) |>.mpr (p.prop.pos.pow_pos n)
              obtain ⟨y, hy, rfl⟩ := aux n (hf.dilate ht) hx
              have :=
                one_pos.raster_pull_unary_le (L := L) (I₁ := I) (p.prop.pos.pow_pos n) hf
                  (Nat.ghost_op ..)
              simp only [Nat.cast_one, div_one] at this
              apply
                low hf he (Ultrafilter.Series.World.has_pull.mp (hy.mono this)).2
                  ((hx.mono (Real.Radial.tap_le_raster (hf.dilate ht))).post_tapSeq fun _ x =>
                    x ^ _)
              simp
              refine Filter.Eventually.of_forall fun i ω => ?_
              simp [Nat.wittW.ghost, RingHom.ofDesc, Nat.wittW.ghostFun, Fin.sum_univ_succ]
              exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (by simp) _
            use hf,
              low hf this (aux hf this (hx.mono ?_)) (hx.mono hs.saturationRadial.tap_le_raster)
                (hdiv.mono (by simp_all))
            simp
            have := p.prop.pos
            have : 0 < (q₁ : ℝ) ^ n := hm ▸ by positivity
            apply Real.Radial.raster_mono (hf.dilate this) hs.saturationRadial
            intro r hr
            clear low
            simp [Real.rise]
            grind
            intro r _ t hat ht
            have : r ∈ Set.Icc A D := by grind [Real.rise_of_notMem]
            let ⟨n, hn⟩ := h r this.1
            use n
            grind [Real.rise] :
            ((L.raster I Profile.Shape.id) a (Real.rise a b (Set.Icc A D))).read
                (Nat.Primes.LocalModel.saturationCode L l₁) ≤
              (Plane.readTap (Real.coneUp a) fun _ => id) ⊔
                (Cone.Sector.Probe.read ((L.raster I Profile.Shape.id 0) (Real.rise 0 t s))
                    (Nat.Primes.LocalModel.saturationCode L l₁))) |>.weaken
        ?_)
  rw [hr.radial_line.raster_defect (Set.IsBand.saturationRadial hA.isBand_Icc.infer1),
    Ultrafilter.Asymptotic.const_le, hab.le.max_eq_right.symm, measurableSet_Ici.integral_rise.symm,
    hab.le.max_eq_right]
  apply
    MeasureTheory.Measure.integral_le (L.μShape I Profile.Shape.id 1)
        (hr.radial_line.cost_int (L.μShape I Profile.Shape.id 1)
          (Set.IsBand.saturationRadial hA.isBand_Icc.infer1)) <|
      Real.Radial.integrable_base (L.μShape I Profile.Shape.id 1) <|
        Real.radial_rise.infer2 measurableSet_Ici <|
          (hD.gt_mem_nhds.filter_mono nhdsWithin_le_nhds).mono <| by simp
  intro r h₁
  have := hr.le.div_nonneg h₁.le
  have h₂ (h : r ≤ A) : b - a ≤ (b - a) * A / r
  apply h₁.le_div_iff₀.mpr
  simp_all
  simp [Real.gLine, Real.bend, Real.rise]
  grind
