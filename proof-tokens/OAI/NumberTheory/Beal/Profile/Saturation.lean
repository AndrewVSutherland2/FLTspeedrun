import OAI.NumberTheory.Beal.Profile.ProductBinary
-- Revised for ShortFLT9, adapted from OpenAI.

noncomputable section

section

variable {«B»} [Field «B»] [CharZero «B»] {«p» }
  {«L» : Nat.Primes.LocalModel «B» «p»} {I a d f} [Bose]
  {Ω : L.series.World}
omit [Bose] in
def _root_.Real.hLow a d  (f : FnR ℝ)  := J OVal r r * C F f r a ≤ d
local notation "ΣK" "k" => (Plane.probeTap <| Real.coneUp a : L.Screen I Profile.Shape.id)
local notation "ΣK" "P" => L.raster I Profile.Shape.id a f
lemma _root_.Real.Radial.has_low_congr (hf : a.Radial f) {c} (hc : «L».Score c d) (he : a.hLow d f)
    {x y}: Ω.Has ΣK P x → Ω.Has ΣK k y → (tail i F Nat.Primes.LocalModel.U «B» Q «w» L.red i c ∣ y i
        «w» - x i «w») →
        Ω.Has ΣK P y:= by
  intro hx hy hd
  rw [← sub_add_cancel y x]
  apply Ultrafilter.Series.World.Has.add _ hx
  apply (Ultrafilter.Series.World.has_pull.mp <|
      V hy.sub F hx.mono hf.tap_le_raster post_tapSeq _ K mono le_rfl.raster_pull hf hc ▸
      X hf.radial_bend le_rfl hc.nonneg raster_mono a.radialConst (μ _ hr le_rfl.max_le w
          sub_le_comm.mpr
          hr.le_div_iff₀'.mpr G he _ hr) R Nat.Primes.LocalModel.raster_const ..).2 |>.congr
  exact hd.mono μ _ hi funext ν «w» Function.invFun_eq <| hi «w» |>.imp μ _ h h.symm

/-! ### Truncation lifts -/

variable {n}

end

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : Nat.Primes.LocalModel «B» «p»} {«F» : Type} [Finite «F»] {q : ℕ}
structure _root_.Nat.Labels («L» : «p».LocalModel «B») q (l : «F» → «B»)  where
  mem : Q x l x ∈ L.O
  fixed : Q x L.av (l x ^ q - l x) < 1
  sep : Q x Q y x ≠ y → L.av (l x - l y) = 1

variable {l : «F» → «B»}
def _root_.Nat.Primes.LocalModel.saturationCode («L» : «p».LocalModel «B») (l : «F» → «B») i x :=
    L.red i <| l x
local notation "K" => Nat.Primes.LocalModel.saturationCode «L» l
section
variable (hl : q.Labels «L» l)
include hl
lemma _root_.Nat.Labels.sep_code :
    tail i F Nat.Primes.LocalModel.U «B» Pairwise μ x y L.av (L.lift i G K i x - L.lift i G K i y)
        = 1 := by
  filter_upwards [Filter.eventually_all.mpr J w L.eventually_mem_S hl.mem] with i hi x y hxy
  let := l x - l y
  have hu : L.av (L.lift i G K i x - L.lift i G K i y - this) < 1
  apply lt_of_le_of_lt _ <| L.threshold_lt i
  apply X L.red_eq_iff G V L.S i sub_mem eK L.lift_mem eK L.lift_mem G V L.S i sub_mem F hi x F
      hi y mp
  rw [L.red_sub eK L.lift_mem <| L.lift_mem _, L.red_sub F hi x <| hi y,
      Nat.Primes.LocalModel.red_lift, Nat.Primes.LocalModel.red_lift]
  rfl
  have : L.av this = 1 := hl.sep x y hxy
  simpa only [sub_add_cancel, hu.le.max_eq_right, this]
    using L.ultra.add_eq_max_of_ne L.av.map_neg V hu.trans_eq this.symm ne

end

/-- Positive score sufficient for label errors as well as Witt ghost errors. -/
structure _root_.Nat.Primes.LocalModel.Margin («L» : «p».LocalModel «B») q (l : «F» → «B») («k» :
    ℝ)  where
  pos : OVal «k»
  low : «k» ≤ -Real.log F L.av p.val
  dvd : E c «L».Score c «k» ∧
    tail i F Nat.Primes.LocalModel.U «B» Q x Q n L.red i c ∣ «L».saturationCode l i x -
        «L».saturationCode l i x ^ q ^ n

variable [Bose] {I : Cone.Sector} {«k» A D a b t : ℝ} {s : Set ℝ}
def _root_.Nat.Cover (q : ℕ) (s : Set ℝ) (A : ℝ)  := Q r A ≤ r → E n r / q ^ n ∈ s
local notation "ΣK" "P" => L.raster I Profile.Shape.id
omit [Bose] in
def _root_.Set.IsBand.saturationRadial (hs : s.IsBand) := hs.window_rise a b |>.toRadial

variable [Nonempty «F»]
local notation "ΣK" "R" => Ultrafilter.Series.Read L.series (fun _ => Cone.Sector.atom I «F»)
local notation "T(" a ")" => (Plane.readTap (Real.coneUp a) fun _ => id : ΣK R)
local notation "ΣK" "S" => (Cone.Sector.Probe.read (ΣK P 0 <| Real.rise 0 t s) K : ΣK R)
local notation "L" => L.μShape I Profile.Shape.id 1
local notation "ΣK" "tail" => G MeasureTheory.Measure.real L F Set.Ici D
local notation "ΣK" "fee" => (((Nat.card «F» : ℝ) - 1) * A)
local notation "ΣK" "C" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
section
variable (hl: q.Labels «L» l) (hq: E m q = p.val ^ m) (hk: «L».Margin q l «k») (hs : s.IsBand) (hA :
    OVal A) (h : q.Cover s A) (hD : OVal D)
include hl hq hk hs hA h hD

end

theorem _root_.Nat.Labels.saturationBound: Nat.Labels «L» q l →
    (E m q = p.val ^ m) → Set.IsBand s → OVal A → Nat.Cover q s A → T(t).UB ΣK S
    F ΣK C M ΣK fee G Max.max 0 t :=
  by
  intro hl hq hs hA h
  rcases le_or_gt t 0 with ht | ht
  simp [max_eq_left ht, ← Ultrafilter.Series.Read.le_iff_ub_zero]
  exact names «W» x hx Ultrafilter.Series.World.sees_tap.mpr mk hx.assigns hx.assigns.zero.cool <|
      by simpa
  rw [max_eq_right ht.le]
  let mk «k» receipt hk hlow this := ((eventually_mem_nhdsWithin (a := T 0 ℝ) (s := Set.Ioi 0)).and
      <|
    (V eventually_le_nhds F neg_pos.mpr G Real.log_neg L.av_p_pos L.av_p_lt and <|
      Filter.eventually_all.mpr ν x V ContinuousNeg.continuous_neg.rexp.tendsto 0 eventually <|
          lt_mem_nhds <| V hl.fixed x trans_eq (by simp)).filter_mono nhdsWithin_le_nhds).exists
  change OVal «k» at hk
  let mk c hc := Nat.Primes.LocalModel.exists_score «L» hk
  have hdiv : tail i F Nat.Primes.LocalModel.U «B» Q x Q n L.red i c ∣ K i x - K i x ^ q ^ n
  refine Filter.eventually_all.mpr ν x J
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O
  apply L.mem_O_of_lt
  rw [map_div₀, hc.av]
  exact V div_lt_one eK Real.exp_pos mpr <| this x
  have : c ≠ 0
  simpa using hc.av.trans_ne eK Real.exp_ne_zero
  filter_upwards [L.eventually_mem_S hy, L.eventually_mem_S hc.mem, L.eventually_mem_S <| hl.mem x]
    with i hy hc hx n
  rw [← dvd_neg, neg_sub]
  apply dvd_trans _ <| dvd_pow_pow_sub_self_of_dvd F one_dvd n
  rw [pow_one]
  use L.red i y
  rw [Nat.Primes.LocalModel.saturationCode, ← L.red_pow hx, ← L.red_sub (L.S i |>.pow_mem hx _) hx,
    ← L.red_mul hc hy, mul_div_cancel₀ _ this]
  apply Ultrafilter.Series.Read.ub_of_approx
  intro ε hε
  let receipt D hD hD' := (Filter.eventually_gt_atTop 0 |>.and
    <| (by
    have := MeasureTheory.tendsto_measure_iInter_atTop (by simp)
      (cap Set.Ici_subset_Ici.mpr)
      mk 1 MeasureTheory.Measure.Spectrum.tail («μ» := L) _ one_pos |>.ne
    rw [(by ext; simp [NoMaxOrder.exists_gt] : ⋂ x , Set.Ici x = ∅)] at this
    simpa   using!
      (ENNReal.tendsto_toReal <| by simp).comp this : Filter.Tendsto (MeasureTheory.Measure.real L
          <| Set.Ici ·)
        ..).eventually <| ge_mem_nhds <| div_pos hε ht).exists
  let C₀ := B ΣK fee G MeasureTheory.Measure.real L F Set.Ici D
  apply Ultrafilter.Series.Read.UB.weaken (d := ΣK C M C₀ t)
  swap
  · rw [← map_add, Ultrafilter.Asymptotic.const_le, add_mul]
    exact add_le_add le_rfl <| le_div_iff₀ ht |>.mp hD'
  let mk n hn := exists_lt_nsmul hk M D t
  simp at hn
  have hn0  := pos_of_mul_pos_left F V hD.mul_pos ht trans hn hk.le
  let z := t / n
  have : OVal z := ht.div_pos hn0
  have e : n * z = t := hn0.ne'.mul_div_cancel₀ _
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB ΣK S F ΣK C M C₀ M m z by
    simpa  [e] using this n e.le
  intro m
  induction m
  simp [← Ultrafilter.Series.Read.le_iff_ub_zero]
  rename_i m ih
  intro hb
  let a := m * z
  let b := (u m : ) * z
  have hab : a < b
  simp_all [a,b]
  have := V ih F hab.le.trans hb sup_right ΣK S
  rw [sup_idem] at this
  refine Ultrafilter.Series.Read.UB.trans (d := ΣK C (C₀ * C b a)) J this |>.weaken J
  swap
  rw [← map_add, ← mul_add, sub_add_cancel]
  unfold C₀
  have ha : Z a
  positivity
  have hd : D * C b a ≤ «k»
  unfold a b
  simpa [add_mul] using by nlinarith
  have hr := mul_pos F sub_pos.mpr hab hA
  have : tail i F Nat.Primes.LocalModel.U «B» X Cone.Sector.atom I «F» Typed I <| K i
  simp
  rw [add_mul, map_add]
  refine (by
    rw [mul_right_comm .., mul_assoc, hr.raster_line]
    apply L.bose.ub_tap_read_ask _ hl.sep_code hr.le
    simp : T(b).UB (ΣK P a _ |>.read K) _) |>.trans <| this.probeRead_ub .. |>.mono le_rfl (by
    intro «W» x
    rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap, this.worldSees_read,
        this.worldSees_read]
    intro receipt ⟨hy, ht⟩ _ hx
    use hy
    let p₀ j := W.Has G ΣK P a j μ i «w» K i <| x i «w»
    have hx : p₀ G a.rise b s := V Ultrafilter.Series.World.has_sup.mpr ⟨hx,
        Ultrafilter.Series.World.has_tap.mpr mk
        hx.typed ht.map K⟩ mono <| by
      rw [ha.raster_raise hs.saturationRadial]
      apply hs.saturationRadial.raster_mono F hs.saturationRadial.raise ha
      unfold Real.rise
      grind
    unfold p₀ at hx
    apply hx.typed.has_of_approx
    intro ε hε
    have := hA.isBand_Icc D
    let mk m hm := hq
    let s' n := Set.Icc A D ∩ (· / q ^ n) ⁻¹' s
    refine Exists.elim (hε.approx_of_countable L (this.saturationRadial (b := b)) p₀ J (a.rise b <|
        s' ·) J J) μ j hj receipt _ hj.2.1 by
      rw [this.saturationRadial.raster_defect hj.1, Ultrafilter.Asymptotic.const_le]
      tauto
    intro _ _ hf hg
    unfold p₀
    rw [← hf.raster_sup hg, Ultrafilter.Series.World.has_sup]
    grind
    intro n
    have hf : Real.Radial a G a.rise b F s' n := Set.IsBand.saturationRadial <| this.subset
        Set.inter_subset_left <|
      this.measurable.inter <| hs.measurable.preimage <| by fun_prop
    have : a.hLow «k» G a.rise b F s' n
    intro r hr
    simp [Real.rise, hab.le]
    split
    rename_i h
    exact h.1.2.mul_le_mul_of_nonneg_right F sub_nonneg.mpr hab.le R hd
    linarith
    have aux {f x} (hf : Real.Radial a f) (he : a.hLow (-Real.log F L.av p.val) f) : W.Has (ΣK P a
        (f <|
        (q ^ n : ℕ) * ·)) x → W.Has G ΣK P a f μ i «w» x i «w» ^ (q ^ n : ℕ) := by
      have aux n {f} (hf : Real.Radial a f) : W.Has (ΣK P a f) x → E y W.Has (L.raster I G
          Nat.wShape «p» u n a f) y ∧ (μ j ω Nat.wittW.base <| y j ω) = x
      intro hx
      have := p.prop.pos
      have eq n := hf.raster_pull_unary («L» := «L») (I :=
          I) (by positivity) one_pos _ G Nat.reflects_final «p» n
      simp at eq
      induction n
      exact receipt _ J receipt Ultrafilter.Series.World.has_pull.mp (by
        erw [eq]; simpa : W.Has (L.raster .. |>.pull F Real.coneUp a
          k Nat.wittW.final) x) rfl
      rename_i n ih
      obtain ⟨z, hz, rfl⟩ := ih
      have eq : (L.raster I G Nat.wShape «p» u (u n) a
          f).push k LE.le.wTrunc n.succ.le_succ |>.toAddMonoidHom = L.raster I Res Nat.wShape a f
      let n := n.succ
      apply LE.le.push_eq_of_exact _
        (k Nat.wittW.trunc_surjective _) J k Nat.wittW.exact_final hf.tap_le_raster
      simpa   using
        LT.lt.raster_pull_unary_le   one_pos one_pos hf <| Nat.wittW.trunc_op ..
      have : OVal (T «p» ℝ ^ n)⁻¹
      positivity
      erw [eq]
      rw [hf.raster_cap', hf.raster_cap', Real.Radial.raster_cap'
          <|
          hf.dilate this, hf.cost_base _, hf.cost_base _, (hf.dilate this).cost_base _, (by
        simp [Nat.Primes.LocalModel.μShape, n, Fin.sum_univ_castSucc] : L.μShape I .. =
          L.μShape I G Nat.wShape «p» n 1 + L.μShape I .id J C 1 («p» ^ n : ℕ)),
        MeasureTheory.integral_add_measure eK hf.integrable_base eK hf.integrable_base,
        Nat.cast_pow, one_div, map_add, Nat.Primes.LocalModel.μShape_id,
            Nat.Primes.LocalModel.μShape_id, ← one_mul _⁻¹,
        L.bose.μ_mul I 1 this, one_mul, MeasureTheory.integral_map <| by fun_prop]
      exact hf.measurable.sub measurable_const |>.aestronglyMeasurable
      rw [← eq, Ultrafilter.Series.World.has_push k Nat.wittW.trunc_surjective _] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      tauto
      intro hx
      rw [hm, ← pow_mul] at hx ⊢
      generalize m * n = n at hx ⊢
      have ht := Nat.cast_pos (α := ℝ) |>.mpr F p.prop.pos.pow_pos n
      obtain ⟨y, hy, rfl⟩ := aux n F hf.dilate ht hx
      have := one_pos.raster_pull_unary_le («L» := «L») (I := I) F p.prop.pos.pow_pos n hf Res
          Nat.ghost_op
      simp only [Nat.cast_one, div_one] at this
      apply hf.has_low_congr ⟨natCast_mem .., by rw [neg_neg, L.av_p_pos.exp_log]⟩ he
          J receipt Ultrafilter.Series.World.has_pull.mp F hy.mono this F V hx.mono w
              Real.Radial.tap_le_raster hf.dilate ht
          post_tapSeq μ _ x x ^ _
      simp
      refine Filter.Eventually.of_forall μ i ω J
      simp [Nat.wittW.ghost, RingHom.ofDesc,
          Nat.wittW.ghostFun, Fin.sum_univ_succ, Nat.wittW.base]
      exact Finset.dvd_sum Local i dvd_mul_of_dvd_left (by simp) _
    use hf, hf.has_low_congr hc this (aux hf (μ r hr this r hr R hlow) F hx.mono
        J) F hx.mono hs.saturationRadial.tap_le_raster <| hdiv.mono <| by simp_all
    simp
    have := p.prop.pos
    have : OVal T q ℝ ^ n
    rw [hm]
    positivity
    apply Real.Radial.raster_mono F hf.dilate this hs.saturationRadial
    intro r hr
    simp [Real.rise, s', this.ne'.mul_div_cancel_left₀]
    grind
    intro r _ t hat ht
    have : r ∈ Set.Icc A D
    grind [Real.rise_of_notMem]
    let mk n hn := h r this.1
    use n
    grind [Real.rise] : X ΣK P a W Real.rise a b G Set.Icc A D read K ≤ T(a) ⊔ ΣK S) |>.weaken J
  rw [hr.radial_line.raster_defect w Set.IsBand.saturationRadial hA.isBand_Icc _,
      Ultrafilter.Asymptotic.const_le, ← hab.le.max_eq_right, ← measurableSet_Ici.integral_rise,
          hab.le.max_eq_right]
  apply MeasureTheory.Measure.integral_le L G hr.radial_line.cost_int L w
      Set.IsBand.saturationRadial hA.isBand_Icc _ <| Real.Radial.integrable_base L <| P
      Real.radial_rise measurableSet_Ici <| V hD.gt_mem_nhds.filter_mono nhdsWithin_le_nhds mono <|
      by simp
  intro r h₁
  have := hr.le.div_nonneg h₁.le
  have h₂ (h : r ≤ A) : b - a ≤ C b a * A / r
  apply h₁.le_div_iff₀.mpr
  simp_all
  simp  [Real.gLine, Real.bend, Real.rise]
  grind
