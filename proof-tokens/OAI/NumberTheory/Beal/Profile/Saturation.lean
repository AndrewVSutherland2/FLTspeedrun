import OAI.NumberTheory.Beal.Profile.ProductBinary
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
def _root_.Real.hLow a d (f : FnR ℝ) := J OVal r r * C F f r a ≤ d
variable {«B»} [FieldZero «B»] {«p»} {«L» : Nat.Primes.LocalModel «B» «p»} {«F» : Type} [Finite
    «F»] [Field «F»] {q₁ : ℕ} {l₁ : «F» → «B»}
structure _root_.Nat.Labels («L» : «p».LocalModel «B») q (l : «F» → «B») where
  pow : Q x (x : «F») ^ q = x
  map : tail i F Nat.Primes.LocalModel.U «B» ∃ φ : «F» →+* Nat.Primes.Modp .., Q x p.modp G «L».red
      i
      F l x = φ x
def _root_.Nat.Primes.LocalModel.saturationCode («L» : «p».LocalModel «B») (l : «F» → «B») i x :=
    «L».red i <| l x
local notation "μ" => Nat.Primes.LocalModel.saturationCode «L» l₁
lemma _root_.Nat.Labels.sep_code (hl : q₁.Labels «L» l₁) : tail i F Nat.Primes.LocalModel.U «B»
    Pairwise μ x y G p «L».av
    «L».lift
    i G (μ) i x - «L».lift i G (μ) i y := by
  filter_upwards [hl.map] with i ⟨φ, hφ⟩ x y hxy
  let mk c hc := Ideal.Quotient.eq_zero_iff_dvd.infer2 (show p.modp (((μ) i x - (μ) i y) * (μ) i
      (x - y)⁻¹ - 1) = 0 by
    simp only [map_sub, map_mul, map_one, Nat.Primes.LocalModel.saturationCode, hφ]
    rw [map_sub.infer3.symm, map_mul.infer3.symm, mul_inv_cancel₀ <| sub_ne_zero.mpr hxy, map_one,
        sub_self])
  let m z : «L».S i := ⟨_, «L».lift_mem z⟩
  have hπ z : «L».π i (m z) = z := V «L».red_coe _ symm.trans <| «L».red_lift _
  have := V «L».π_eq_zero ((m G (μ) i x - m G (μ) i y) * m ((μ) i (x - y)⁻¹) - (1 + (p.val : «L».S
      i) * m c)) mp
      <| by simp only [map_sub, map_mul, map_add, map_one, map_natCast, hπ]; linear_combination hc
  push_cast [m] at this
  have h1 : «L».av (1 + p.val * «L».lift i c) = 1 := by
    rw [add_comm, «L».ultra.add_eq_right_of_lt «L».av.map_neg, map_one]
    simpa using (mul_le_of_le_one_right eK «L».av.nonneg <| «L».lift_av c).trans_lt «L».av_p_lt
  have := «L».ultra.add_eq_right_of_lt «L».av.map_neg <| (this.trans_lt <|
      «L».threshold_lt i).trans_eq h1.symm
  simp [h1] at this
  exact le_antisymm («L».av_le_one_of_mem G sub_mem eK «L».lift_mem eK «L».lift_mem) <|
      this.ge.trans
      <| mul_le_of_le_one_right eK «L».av.nonneg <| «L».lift_av _

variable [Bose] {I : Cone.Sector} {«k» A D a b t : ℝ} {s : Set ℝ} [Nonempty «F»]
def _root_.Nat.Cover (q : ℕ) (s : Set ℝ) (A : ℝ) := Q r A ≤ r → E n r / q ^ n ∈ s
local notation "ΣK" "P" => «L».raster I Profile.Shape.id
omit [Bose] in
def _root_.Set.IsBand.saturationRadial (hs : s.IsBand) := hs.window_rise a b |>.toRadial
local notation "ΣK" "R" => Ultrafilter.Series.Read «L».series k Cone.Sector.atom I «F»
local notation "T(" a ")" => (Plane.readTap F Real.coneUp a k id : ΣK R)
local notation "ΣK" "S" => (Cone.Sector.Probe.read F W «L».raster I Profile.Shape.id 0 W Real.rise 0
    t s μ : ΣK R)
local notation "names" => «L».μShape I Profile.Shape.id 1
local notation "ΣK" "tail" => MeasureTheory.Measure.real names <| Set.Ici D
local notation "ΣK" "fee" => fee T F Nat.card «F» ℝ * A
local notation "ΣK" "C" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
theorem _root_.Nat.Labels.saturationBound: Nat.Labels «L» q₁ l₁ → (E m q₁ = p.val ^ m) → Set.IsBand
    s →
    OVal A → Nat.Cover q₁ s A → T(t).UB ΣK S F ΣK C M ΣK fee G Max.max 0 t := by
  intro hl hq hs hA h
  rcases le_or_gt t 0 with ht | ht
  simp [max_eq_left ht, ← Ultrafilter.Series.Read.le_iff_ub_zero]
  exact names «W» x hx Ultrafilter.Series.World.sees_tap.mpr mk hx.assigns hx.assigns.zero.cool <|
      By.simpa
  rw [max_eq_right ht.le]
  let «k» := -Real.log F «L».av p.val
  have hk : OVal «k» := neg_pos.mpr G Real.log_neg «L».av_p_pos «L».av_p_lt
  have hc : «L».Score p.val «k» := ⟨natCast_mem .., by simp [«k», «L».av_p_pos.exp_log]⟩
  have hdiv : tail i F Nat.Primes.LocalModel.U «B» Q x Q n «L».red i p.val ∣ (μ) i x - (μ) i x ^ q₁
      ^
      n
  filter_upwards [hl.map] with i ⟨φ, hφ⟩ x n
  rw [dvd_neg.symm, neg_sub]
  apply dvd_trans _ <| dvd_pow_pow_sub_self_of_dvd F one_dvd n
  rw [pow_one, Nat.Primes.LocalModel.red_natCast, ← Ideal.Quotient.eq_zero_iff_dvd, map_sub,
      map_pow,
      Nat.Primes.LocalModel.saturationCode, hφ, map_pow.infer3.symm, hl.pow, sub_self]
  apply Ultrafilter.Series.Read.ub_of_approx
  intro ε hε
  let receipt D hD hD' := (Filter.eventually_gt_atTop 0 |>.and
    <| (by
    have := MeasureTheory.tendsto_measure_iInter_atTop By.simp
      (cap Set.Ici_subset_Ici.mpr)
      mk 1 MeasureTheory.Measure.Spectrum.tail («μ» := names) _ one_pos |>.ne
    rw [(by ext
            simp [NoMaxOrder.exists_gt] : ⋂ x , Set.Ici x = ∅)] at this
    simpa using!
      (ENNReal.tendsto_toReal By.simp).comp this : Filter.Tendsto (MeasureTheory.Measure.real
          names
          <| Set.Ici ·)
        ..).eventually p ge_mem_nhds div_pos hε ht).exists
  let C₀ := B ΣK fee G MeasureTheory.Measure.real (names) F Set.Ici D
  apply Ultrafilter.Series.Read.UB.weaken (d := ΣK C M C₀ t)
  swap
  · rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le, add_mul]
    exact add_le_add le_rfl <| le_div_iff₀ ht |>.mp hD'
  let mk n hn := exists_lt_nsmul hk M D t
  simp at hn
  have hn0 := pos_of_mul_pos_left F V hD.mul_pos ht trans hn hk.le
  let z := t / n
  have : OVal z := ht.div_pos hn0
  have e : n * z = t := hn0.ne'.mul_div_cancel₀ _
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB ΣK S F ΣK C M C₀ M m z by
    simpa [e] using this n e.le
  intro m
  induction m
  simp [← Ultrafilter.Series.Read.le_iff_ub_zero]
  rename_i m ih
  intro hb
  let a := m * z
  let b := (u m :) * z
  have hab : a < b
  simp_all [a,b]
  have := V ih F hab.le.trans hb sup_right ΣK S
  rw [sup_idem] at this
  refine Ultrafilter.Series.Read.UB.trans (d := ΣK C (C₀ * C b a)) J this |>.weaken J
  swap
  rw [map_add.infer3.symm, mul_add.infer3.symm, sub_add_cancel]
  unfold C₀
  have ha : Z a
  positivity
  have hd : D * C b a ≤ «k»
  unfold a b
  simpa [add_mul] using by nlinarith
  have hr := mul_pos F sub_pos.mpr hab hA
  have : tail i F Nat.Primes.LocalModel.U «B» X Cone.Sector.atom I «F» Typed I <| (μ) i
  simp
  rw [add_mul, map_add]
  refine (by
    rw [mul_right_comm.infer3, mul_assoc, hr.raster_line]
    apply «L».bose.ub_tap_read_ask _ hl.sep_code hr.le
    simp : T(b).UB (ΣK P a _ |>.read μ) _) K trans this.probeRead_ub .. |>.mono le_rfl (by
    intro «W» x
    rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap, this.worldSees_read,
        this.worldSees_read]
    intro receipt J L hy ht _ hx
    use hy
    let p₀ j := W.Has G ΣK P a j μ i «w» (μ) i <| x i «w»
    have hx : p₀ G a.rise b s := V Ultrafilter.Series.World.has_sup.mpr ⟨hx,
        Ultrafilter.Series.World.has_tap.mpr mk hx.typed ht.map μ⟩ mono <| by
      rw [ha.raster_raise hs.saturationRadial]
      apply hs.saturationRadial.raster_mono F hs.saturationRadial.raise ha
      unfold Real.rise
      grind
    unfold p₀ at hx
    apply hx.typed.has_of_approx
    intro ε hε
    have := hA.isBand_Icc D
    let mk m hm := hq
    let s' n := Set.Icc A D ∩ (· / q₁ ^ n) ⁻¹' s
    refine Exists.elim (hε.approx_of_countable (names) (this.saturationRadial (b := b)) p₀ J (a.rise
        b <|
        s' ·) J J) μ j hj receipt _ hj.2.1 by
      rw [this.saturationRadial.raster_defect hj.1, Ultrafilter.Asymptotic.const_le]
      tauto
    intro _ _ hf hg
    unfold p₀
    rw [← hf.raster_sup hg, Ultrafilter.Series.World.has_sup]
    grind
    intro n
    have hf : Real.Radial a G a.rise b F s' n := Set.IsBand.saturationRadial <| this.subset
        Set.inter_subset_left <| this.measurable.inter p hs.measurable.preimage by fun_prop
    have : a.hLow «k» G a.rise b F s' n
    intro r hr
    simp [Real.rise, hab.le]
    split
    rename_i h
    exact h.1.2.mul_le_mul_of_nonneg_right F sub_nonneg.mpr hab.le R hd
    linarith
    have low {f x y} (hf : Real.Radial a f) (he : a.hLow «k» f) :
        W.Has (ΣK P a f) x → W.Has (Plane.probeTap <| Real.coneUp a : «L».Screen I Profile.Shape.id)
        y → (tail i F Nat.Primes.LocalModel.U «B» Q «w» «L».red i p.val ∣ y i «w» - x i «w») →
        W.Has (ΣK P a f) y := by
      intro hx hy hd
      rw [← sub_add_cancel y]
      apply Ultrafilter.Series.World.Has.add _ hx
      apply (Ultrafilter.Series.World.has_pull.mp <| (V hy.sub F hx.mono hf.tap_le_raster
          post_tapSeq _).mono <| le_rfl.raster_pull hf hc ▸ X hf.radial_bend le_rfl hc.nonneg
          raster_mono a.radialConst (μ _ hr le_rfl.max_le w sub_le_comm.mpr hr.le_div_iff₀'.mpr
          G he _ hr) R Nat.Primes.LocalModel.raster_const).2 |>.congr
      exact hd.mono μ _ hi funext ν «w» Function.invFun_eq <| hi «w» |>.imp μ _ h h.symm
    have aux {f x} (hf : Real.Radial a f) (he : a.hLow «k» f) : W.Has (ΣK P a
        (f <| (q₁ ^ n : ℕ) * ·)) x → W.Has G ΣK P a f μ i «w» x i «w» ^ (q₁ ^ n : ℕ) := by
      have aux n {f} (hf : Real.Radial a f) : W.Has (ΣK P a f) x → E y W.Has («L».raster I G
          Nat.wShape «p» u n a f) y ∧ (μ j ω Nat.wittW.base <| y j ω) = x
      intro hx
      have := p.prop.pos
      have eq n := hf.raster_pull_unary («L» := «L») (I₁ :=
          I) By.positivity one_pos _ G Nat.reflects_final «p» n
      simp at eq
      induction n
      exact receipt _ J receipt Ultrafilter.Series.World.has_pull.mp (by
        erw [eq]
        simpa : W.Has («L».raster .. |>.pull F Real.coneUp a
          k Nat.wittW.final) x) rfl
      rename_i n ih
      obtain ⟨z, hz, rfl⟩ := ih
      have eq : («L».raster I G Nat.wShape «p» u (u n) a
          f).push k LE.le.wTrunc n.succ.le_succ |>.toAddMonoidHom = «L».raster I Res Nat.wShape a f
      let n := n.succ
      apply LE.le.push_eq_of_exact.infer1
        (k Nat.wittW.trunc_surjective _) J k Nat.wittW.exact_final hf.tap_le_raster
      simpa using LT.lt.raster_pull_unary_le one_pos one_pos hf <| Nat.wittW.trunc_op ..
      have : OVal (T «p» ℝ ^ n)⁻¹
      positivity
      erw [eq]
      rw [hf.raster_cap', hf.raster_cap', Real.Radial.raster_cap'
          <|
          hf.dilate this, hf.cost_base _, hf.cost_base _, (hf.dilate this).cost_base _, (by
        simp [Nat.Primes.LocalModel.μShape, n, Fin.sum_univ_castSucc] : «L».μShape I .. =
          «L».μShape I G Nat.wShape «p» n 1 + «L».μShape I .id J C 1 («p» ^ n : ℕ)),
        MeasureTheory.integral_add_measure eK hf.integrable_base eK hf.integrable_base,
        Nat.cast_pow, one_div, map_add, Nat.Primes.LocalModel.μShape_id,
            Nat.Primes.LocalModel.μShape_id, ← one_mul _⁻¹,
        «L».bose.μ_mul I 1 this, one_mul, MeasureTheory.integral_map By.fun_prop]
      exact hf.measurable.sub measurable_const |>.aestronglyMeasurable
      rw [← eq, Ultrafilter.Series.World.has_push k Nat.wittW.trunc_surjective _] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      tauto
      intro hx
      rw [hm, pow_mul.infer3.symm] at hx ⊢
      generalize m * n = n at hx ⊢
      have ht := Nat.cast_pos (α := ℝ) |>.mpr F p.prop.pos.pow_pos n
      obtain ⟨y, hy, rfl⟩ := aux n F hf.dilate ht hx
      have := one_pos.raster_pull_unary_le («L» := «L») (I₁ := I) F p.prop.pos.pow_pos n hf Res
          Nat.ghost_op
      simp only [Nat.cast_one, div_one] at this
      apply low hf he
          J receipt Ultrafilter.Series.World.has_pull.mp F hy.mono this F V hx.mono w
              Real.Radial.tap_le_raster hf.dilate ht
          post_tapSeq μ _ x x ^ _
      simp
      refine Filter.Eventually.of_forall μ i ω J
      simp [Nat.wittW.ghost, RingHom.ofDesc, Nat.wittW.ghostFun, Fin.sum_univ_succ, Nat.wittW.base]
      exact Finset.dvd_sum Local i dvd_mul_of_dvd_left By.simp _
    use hf, low hf this (aux hf this F hx.mono J) F hx.mono hs.saturationRadial.tap_le_raster p
        hdiv.mono by simp_all
    simp
    have := p.prop.pos
    have : OVal T q₁ ℝ ^ n
    rw [hm]
    positivity
    apply Real.Radial.raster_mono F hf.dilate this hs.saturationRadial
    intro r hr
    clear low
    simp [Real.rise, s', this.ne'.mul_div_cancel_left₀]
    grind
    intro r _ t hat ht
    have : r ∈ Set.Icc A D
    grind [Real.rise_of_notMem]
    let mk n hn := h r this.1
    use n
    grind [Real.rise] : X ΣK P a W Real.rise a b G Set.Icc A D read μ ≤ T(a) ⊔ ΣK S) |>.weaken J
  rw [hr.radial_line.raster_defect w Set.IsBand.saturationRadial hA.isBand_Icc _,
      Ultrafilter.Asymptotic.const_le, ← hab.le.max_eq_right, ← measurableSet_Ici.integral_rise,
          hab.le.max_eq_right]
  apply MeasureTheory.Measure.integral_le (names) G hr.radial_line.cost_int (names) w
      Set.IsBand.saturationRadial hA.isBand_Icc _ <| Real.Radial.integrable_base names <| P
      Real.radial_rise measurableSet_Ici <| V hD.gt_mem_nhds.filter_mono nhdsWithin_le_nhds mono <|
      By.simp
  intro r h₁
  have := hr.le.div_nonneg h₁.le
  have h₂ (h : r ≤ A) : b - a ≤ C b a * A / r
  apply h₁.le_div_iff₀.mpr
  simp_all
  simp [Real.gLine, Real.bend, Real.rise]
  grind
