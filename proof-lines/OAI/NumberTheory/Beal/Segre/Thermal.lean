-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.WindowProtocol.Main
noncomputable section
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
structure _root_.Angle.Small (g : Angle) (D : Band) (d : ℝ) where
  pos : 0 < d
  dlo : 8 * d < D.lo
  width : D.lo / 2 + 4 * d < D.hi / 2 - 4 * d
  low : 12 * d < D.lo * (g.left.lo + g.right.lo - 2 * g.wide.lo)
  high : 12 * d < D.lo * (2 * g.wide.hi - (g.left.hi + g.right.hi))
variable {g₁ D₁ d₁ t₁}
structure _root_.Angle.Grid g D (d t : ℝ) where
  small : Angle.Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d ^ 2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Set.Icc (D.lo / 2) (D.hi / 2)
  dense : ∀ r ∈ Set.Icc (D.lo / 2) (D.hi / 2), ∃ j : net, |r - j.val| ≤ d
variable (G : Angle.Grid g₁ D₁ d₁ t₁) (j : G.net)
abbrev _root_.Angle.Grid.paid :=
  D₁.lo / 2 ≤ j.val - 3 * d₁ ∧ j.val + 3 * d₁ ≤ D₁.hi / 2
def _root_.Angle.Grid.positive :=
  D₁.pos.half_pos.trans_le (G.subset j.prop |>.1)
def _root_.Angle.Grid.bonus :=
  if G.paid j then t₁ * (j.val - 3 * d₁) else 0
lemma _root_.Angle.exists_gain_gt g₁ D₁ {t₁ b} :
    0 ≤ t₁ → b < D₁.len * t₁ → ∃ M : Segre.Mesh, M.Fits g₁ D₁ t₁ ∧ b < M.gain := by
  have : ∀ᶠ d₁ in 𝓝[>] 0, g₁.Small D₁ d₁ := by
    refine
      Filter.Eventually.mp ?_ <|
        Filter.Eventually.mp ?_ <|
          Filter.Eventually.mp ?_ <|
            Filter.Eventually.mp ?_ <| eventually_mem_nhdsWithin.mono fun d => Angle.Small.mk
    all_goals
      refine
        Filter.Eventually.filter_mono nhdsWithin_le_nhds <|
          ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simp
      try apply D₁.pos.mul_pos
      linarith [D₁.pos, D₁.lt, g₁.mean_lo, g₁.mean_hi]
  intro ht hb
  let f d₁ := Real.log ((D₁.hi / 2 - 4 * d₁) / (D₁.lo / 2 + 4 * d₁)) * (t₁ * (1 - 8 * d₁ / D₁.lo))
  let ⟨d₁, hd, h⟩ :=
    (this.and
        ((by  have := D₁.pos
              have := D₁.hi_pos
              fun_prop (disch := grind) : ContinuousAt.infer2).continuousWithinAt.eventually
          (lt_mem_nhds
            (hb.trans_eq
              (by simp [f, Band.len, div_div_div_cancel_right₀.infer1] :
                  f 0 = D₁.len * t₁).symm)))).exists
  obtain ⟨G⟩ : Nonempty (Angle.Grid ..)
  let ⟨C, hC⟩ := NoMaxOrder.exists_gt <| Max.max 0 <| t₁ * D₁.hi / d₁ ^ 2
  let ⟨N, ⟨hN, hf, h⟩⟩ :=
    CompactIccSpace.isCompact_Icc (a := D₁.lo / 2) (b := D₁.hi / 2).finite_cover_balls hd.pos
  let ⟨hp, hC⟩ := max_lt_iff.mp hC
  refine
    ⟨hd, ht, C, hp, hd.pos.sq_pos_of_pos.div_le_iff₀.mp hC.le, hf.toFinset, (by simp_all), ?_⟩
  intro r hr
  let ⟨w, hw, hwr⟩ := Set.mem_iUnion₂.mp <| h hr
  use ⟨w, hf.mem_toFinset.mpr hw⟩, hwr.le
  have bl j : 0 ≤ G.bonus j ∧ G.bonus j ≤ t₁ * D₁.hi
  unfold Angle.Grid.bonus
  split_ifs with h
  exact ⟨G.ht.mul_nonneg (D₁.pos.half_pos.le.trans h.1), by nlinarith
      [h.2, G.ht, G.small.pos, D₁.hi_pos]⟩
  exact ⟨le_rfl, G.ht.mul_nonneg D₁.hi_pos.le⟩
  have := (G.dense.infer1 (Set.left_mem_Icc.mpr (by linarith [D₁.lt]))).nonempty
  let M : Segre.Mesh :=
    ⟨G.net, fun j => 2 * G.C * j.val, fun j => G.C * j.val ^ 2, G.bonus, fun _ _ he =>
      Subtype.ext (he.mul_left_cancel₀ (two_pos.mul_pos G.pos)), fun j =>
      mul_pos (two_pos.mul_pos G.pos) (G.positive j), fun j =>
      G.pos.mul_pos (sq_pos_of_pos (G.positive j)), (bl · |>.1), fun j =>
      by
      refine Trans.trans (bl j).2 (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
      exact
        pow_le_pow_left₀ G.small.pos.le
          (show d₁ ≤ D₁.lo / 2 by linarith [G.small.dlo, G.small.pos].trans
            (G.subset j.prop).1)
          _⟩
  refine ⟨M, ?_, h.trans_le ?_⟩
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  have := M.gap_nonneg j h₁
  have := M.gap_nonneg j h₂
  have hp : G.paid j := by grind [Angle.Grid.bonus]
  have aux {r} : 0 ≤ r → M.gap j r < G.bonus j → |r - j.val| < 3 * d₁
  intro hr hg
  by_contra! h
  obtain ⟨k, hk⟩ : ∃ k : G.net, |r - k.val| + d₁ ≤ |r - j.val|
  have := G.small.pos
  obtain ⟨⟩ := G.dense (if j.val ≤ r then j.val + 2 * d₁ else j.val - 2 * d₁) (by grind)
  grind
  refine hg.not_ge <| Trans.trans (bl j).2 (G.large.trans ?_)
  have := M.gap_nonneg k hr
  unfold Segre.Mesh.gap at this ⊢
  have h : d₁ ^ 2 ≤ (r - j.val) ^ 2 - (r - k.val) ^ 2
  nlinarith [abs_nonneg (r - k.val), G.small.pos, sq_abs (r - k.val), sq_abs (r - j.val)]
  linarith [h.mul_le_mul_of_nonneg_left G.pos.le]
  have := abs_lt.mp <| aux h₁ (by linarith)
  have := abs_lt.mp <| aux h₂ (by grind)
  have hr : r ∈ D₁ := ⟨by grind, by grind⟩
  use by
    have : |x - y| ≤ 2
    obtain ⟨⟩ := g₁.left_le hx
    obtain ⟨⟩ := g₁.right_le hy
    grind [g₁.all_lo, g₁.all_hi]
    subst r
    constructor <;>
      nlinarith [abs_le.mp this, hx.1, hx.2, hy.1, hy.2, G.small.low, G.small.high, hr.1,
        g₁.mean_lo, g₁.mean_hi],
    hr
  simp [M, Angle.Grid.bonus, ite_eq_left hp]
  nlinarith
  let := M.ne
  let : Band :=
    ⟨D₁.lo / 2 + 4 * d₁, D₁.hi / 2 - 4 * d₁, by linarith [D₁.pos, G.small.pos], G.small.width⟩
  let c := t₁ * (1 - 8 * d₁ / D₁.lo)
  change this.len * c ≤ M.gain
  let p j r := M.e j * M.h.segreLoad M.s j r
  have hp j : Profile.logHaar.Integrable (p j) :=
    Function.segreExposure _ _ M.inj j (M.hpos j) (M.spos j) |>.1.const_mul _
  have hn j {r} (hr : 0 < r) : 0 ≤ p j r :=
    mul_nonneg (M.enonneg j) <| by
      unfold Function.segreLoad
      positivity
  calc
    _ = ∫ r, (this : Set ℝ).indicator .. ∂Profile.logHaar := by
      rw [this.measurableSet.integral_indicator, MeasureTheory.setIntegral_const,
        this.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂Profile.logHaar := by
      apply MeasureTheory.integral_mono_ae
      exact this.measurableSet.integrable_indicator_iff.mpr
        (this.logHaar_lt_top.ne.integrableOn_const eNorm_ne_top)
      fun_prop
      filter_upwards [Profile.logHaar_ae_pos] with r hr
      by_cases hx : r ∈ this
      rw [hx.indicator_of_mem]
      change D₁.lo / 2 + 4 * d₁ ≤ r ∧ r < D₁.hi / 2 - 4 * d₁ at hx
      have := G.small.pos
      let ⟨k, hk⟩ := G.dense r <| by constructor <;> grind
      rcases M.h.roof_choice .. with hz | ⟨j, hj⟩
      have h := Trans.trans le_max_right.infer2 (M.h.hinge_le_roof M.s k r)
      rw [hz, sub_nonpos, hr.le_div_iff₀] at h
      have : k.val < 2 * r := by linarith [hx.1, D₁.pos, abs_le.mp hk]
      refine False.elim <| h.not_lt_of_ge ?_
      linear_combination this.mul_lt_mul_of_pos_left (G.pos.mul_pos (G.positive k))
      have hclose : |r - j.val| ≤ d₁
      refine le_trans ?_ hk
      have := M.gap_nonneg k hr.le
      rw [Segre.Mesh.gap, Segre.Mesh.G, hj, mul_sub r, hr.ne'.mul_div_cancel₀.infer1] at this
      refine sq_le_sq.mp <| G.pos.mul_le_mul_iff_right₀.mp ?_
      linarith
      have : c * r ≤ G.bonus j
      unfold c
      rw [Angle.Grid.bonus, ite_eq_left (by grind), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ G.ht
      have := D₁.pos
      field_simp
      nlinarith [hx.1, abs_le.mp hclose]
      apply le_trans.infer1 <| Finset.single_le_sum (by grind) <| Finset.mem_univ j
      unfold p
      rw [Function.segreLoad, ite_eq_left hj]
      exact hr.le_div_iff₀.mpr this
      simp_all [Finset.sum_nonneg]
    _ = _ := by
      rw [MeasureTheory.integral_finsetSum _ (by simp_all)]
      simp only [p, MeasureTheory.integral_const_mul, Segre.Mesh.gain, Segre.Mesh.exposure]
end
open Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Angle.periods (g : Angle) {q k t} (hq : 2 ≤ q) (hk : 0 < k) (ht : 0 ≤ t) : ∃ D E :
    Band,
            Real.Covers q E ∧
              E.len = q.log ∧
                (1 - 6 * g.η) * q.log ≤ D.len ∧
                  (∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ k) ∧
                    ∀ b,
                      (Cone.Sector.EnergyLe (g.side b) (g.side !b) g.wide (E.up 0 (3 * t))
                          fun _ => 0) <|
                        D.up 0 t := by
  have hq1 : 1 < q := by linarith
  have hq0 := zero_lt_one.trans hq1
  have := g.small
  let c := (1 - g.η) / 2
  have := g.pos
  let d := (1 + g.η) / 2
  have hc3 : 1 / 3 ≤ c := by grind
  have hc : 0 < c := by linarith
  have hd : 0 < d := by grind
  let a := k / (t + 1)
  have : 0 < a := by positivity
  let D : Band :=
    .mk (d * a / q / c) a (by positivity)
      <| hc.div_lt_iff₀.mpr
        (hq0.div_lt_iff₀.mpr
          (by nlinarith [hq.mul_le_mul_of_nonneg_left hc.le, show d < 2 * c by grind]))
  let E := g.leaf D
  have he : q * E.lo = E.hi
  exact (by rw [hc.ne'.mul_div_cancel₀, hq0.ne'.mul_div_cancel₀] : q * (c * (d * a / q / c)) = d
      * a)
  have hlen : E.len = q.log := congrArg Real.log ((div_eq_iff E.pos.ne').mpr he.symm)
  refine ⟨D, E, E.covers hq1 he.le, hlen, ?_, ?_, ?_⟩
  have hlog : 1 / 2 ≤ q.log := by linarith [Real.log_two_gt_d9, hq.log_le_log two_pos]
  linarith [g.leaf_len_le D, hlog.mul_le_mul_of_nonneg_left g.pos.le]
  intro r hr
  by_cases h : r ∈ D
  rw [D.up_of_mem _ _ h, ht.max_eq_right]
  linarith [lt_div_iff₀ (by positivity) h.2]
  simpa [D.up_of_notMem _ _ h] using hk.le
  intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
  simp
  by_cases h : r ∈ D
  have : r₁ ∈ Set.Icc (c * r) (d * r)
  cases b
  exact g.radii_wide hx hy hz hr.le hadd hs |>.1
  exact (g.radii_wide hy hx hz hr.le (by linarith) <| Trans.trans add_comm.infer2 hs).2
  rw [D.up_of_mem _ _ h,
    E.up_of_mem _ _
      ⟨Trans.trans (h.1.mul_le_mul_of_nonneg_left hc.le) this.1,
        this.2.trans_lt (h.2.mul_lt_mul_of_pos_left hd)⟩,
    ht.max_eq_right, max_eq_right (by positivity), mul_assoc.infer3.symm]
  apply mul_le_mul_of_nonneg_right _ ht
  linarith [this.1, hc3.mul_le_mul_of_nonneg_right hr.le]
  rw [D.up_of_notMem _ _ h, MulZeroClass.mul_zero]
  apply h₁.mul_nonneg
  simp [Band.up, Real.rise]
  grind
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} (Z : v.ScaledModel κ) (g : Angle)
  (n : ℕ) (D : Band) (t)
def _root_.FinPlace.ScaledModel.convLift z : ℕ → (Bool × Fin n → Z.R z) → Z.B :=
  Function.segreCoeff fun i x => Z.lab z.1 |>.lift z.2 <| x i
def _root_.FinPlace.ScaledModel.segreFresh : FnR ℝ → Z.series.Read (g.envs n Z.R) := fun f =>
  g.segreInputs n fun _ => Z.win.infer1 .id 0 f
def _root_.FinPlace.ScaledModel.segreWindow : g.all.Probe Z.series Z.R :=
  Z.view (.mk _ _ g.wide_le) .id 0 (D.up 0 t)
def _root_.Nat.mainTerm :=
  2 * n - √(2 * n)
lemma _root_.Nat.mainTerm_nonneg : 0 ≤ n.mainTerm := by
  rcases n
  simp [Nat.mainTerm]
  refine sub_nonneg.mpr <| (Real.sqrt_le_left (by positivity)).mpr ?_
  push_cast
  nlinarith
variable {g D t}
lemma _root_.FinPlace.ScaledModel.meshCompare [Z.WindowLaws] {M : Segre.Mesh} [Bose]
    [Degree.SegreTheory] (h : M.Fits g D t) : Z.U.asymptoticConst (n.mainTerm * (g.ω * M.gain)) ≤
        (g.outputs n (Z.segreWindow g D t)).cost := by
  let localVal := Z.segreFresh g n M.G2
  let localVal' := g.outputs n (Z.segreWindow g D t)
  let localVal'' := Z.segreFresh g n M.G ⊔ g.outputs n (Z.win g.all .id 0 M.F)
  have hLocal : localVal'.Interp (1 / 2) localVal localVal''
  let C P := localVal'.Interp (1 / 2) localVal (g.outputs n P)
  suffices ho : C _
    by
    have hLocal : Ultrafilter.Series.Read.Interp (1 / 2) ⊥ localVal (Z.segreFresh g n M.G)
    rw [Segre.inputs_tap_zero.infer2.symm]
    exact Ultrafilter.Series.Read.interp_finset_sup fun i _ => by
      simpa [FinPlace.ScaledModel.view_full, FinPlace.ScaledModel.win_const] using!
      Z.interp_view (c := Cone.Sector.cutFull.infer1) (S := .id) (Real.radialConst 0) M.radial_G2
        M.radial_G (by norm_num)
        (by
          unfold Segre.Mesh.G2
          simp)
        (Segre.typed_input i)
    simpa using hLocal.sup ho
  have pieces :
    ∀ I (hi : I ≤ g.all), g.wide = I ∨ g.wide.Apart I → C (Z.view (.mk _ _ hi) .id 0 M.F)
  intro I hi hi'
  obtain ⟨w, hw, ok, useWindow⟩ :
    ∃ w,
      Real.Radial 0 w ∧
        (∀ z ∈ I, z ∈ Set.Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) ∧
          Z.view (.mk _ _ hi) .id 0 w ≤ Z.segreWindow g D t
  have hw := D.window_up 0 t |>.toRadial
  rcases hi' with rfl | ha
  exact .intro _ <| .intro hw ⟨fun _ _ _ _ hr => by simp [D.up_of_mem _ _ hr], le_rfl⟩
  exact ⟨_, Real.radialConst 0, ⟨fun z ⟨h₁, h₂⟩ hzw => by grind
      [Cone.Sector.Apart], FinPlace.ScaledModel.view_const ▸ Z.tap_le_view hw⟩⟩
  have := by
    have h : Real.Radial 0 (2 * M.F ·)
    simpa using M.radial_F.const_mul (by simp)
    exact
      h.of_le (measurable_const.max (h.measurable.sub hw.measurable)) (by simp) fun _ hr =>
        max_le (h.le hr) <| sub_le_self _ <| hw.le hr
  refine
    Ultrafilter.Series.Read.Interp.mono ?_ useWindow.outputs_le
      (show
        g.outputs n (Z.view (.mk _ _ hi) .id 0 (M.residual w)) ≤
          FinPlace.ScaledModel.segreFresh ..
        from ?_)
      le_rfl
  exact
    Ultrafilter.Series.Read.interp_finset_sup fun k _ =>
      FinPlace.ScaledModel.interp_view hw this M.radial_F (by norm_num)
          (fun _ _ => by unfold Segre.Mesh.residual; grind) <|
        Segre.typed_output k
  refine Ultrafilter.Series.Read.le_iff.mpr fun W _ hx => ?_
  have hb := Segre.sees_inputs.mp hx
  refine Segre.sees_outputs.mpr <| .intro hb.1 fun k => ?_
  rw [← sub_zero (W.prodCoeff _ k), ←
    (by
      funext
      simp [Function.segreCoeff] : Ultrafilter.Series.World.prodCoeff W 0 k = 0)]
  apply Segre.has_coeff_diff
  intro i j
  change W.Has _ (_ - 0 * 0)
  rw [MulZeroClass.zero_mul, sub_zero]
  refine
    FinPlace.ScaledModel.has_view_bilin_mixed M.radial_G2 M.radial_G2 this le_rfl le_rfl
      g.left_le g.right_le ?_ Profile.Shape.mul (hb.2 (Bool.false, i)) (hb.2 (Bool.true, j))
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  simp only [Segre.Mesh.G2, Pi.sub_apply, mul_max_of_nonneg _ _ hr.le, MulZeroClass.mul_zero,
    max_le_iff]
  have hn : ∀ r, 0 ≤ M.G r := fun _ => Segre.roof_nonneg.infer3
  have := hn r₁
  have := hn r₂
  refine ⟨by positivity, ?_⟩
  unfold Segre.Mesh.F
  have := hr.le.mul_nonneg (hw.le hr)
  rcases M.h.roof_choice .. with he | ⟨j, he⟩
  nlinarith
  have : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r
  rcases lt_or_ge _ <| M.e j with ha | ha
  let ⟨hz', hr', he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
  nlinarith [M.gap_nonneg j h₁, M.gap_nonneg j h₂, ok z hz hz' r hr']
  grind
  rw [he, mul_sub, mul_left_comm, mul_sub, hr.ne'.mul_div_cancel₀.infer1, Segre.Mesh.so]
  unfold Segre.Mesh.gap at this
  subst r
  grind
  let c : Beal.Cut := .mk _ _ g.wide_le
  have hp := c.partition_parts
  let q (i : c.parts) : g.all.Probe Z.series Z.R :=
    Z.view ⟨_, _, hp.le i.prop⟩ .id 0 M.F
  have : Nonempty ↥c.parts := ⟨.mk _ c.mem_parts⟩
  have hq : C (Finset.univ.sup' Finset.univ_nonempty q)
  apply Finset.univ_nonempty.sup'_induction q
  · exact fun _ hQ _ hR => by simpa [C, Segre.outputs_sup] using hQ.sup hR
  exact fun i _ => pieces _ (hp.le i.prop) (or_iff_not_imp_left.mpr <| hp.apart c.mem_parts i.prop)
  refine hq.mono le_rfl le_rfl <| LE.le.outputs_le
      <| hp.le_partition.mpr fun I hi => le_trans ?_ <| LE.le.res_mono (hp.le hi)
      <| Finset.le_sup' q <| Finset.mem_univ <| .mk I hi
  rw [Z.win_res M.radial_F <| hp.le hi]
  exact Z.view_res.ge
  have hu := hLocal.cost (by norm_num)
  have hd : localVal.cost = (2 : ℝ) • (Z.segreFresh g n M.G).cost
  simp only [localVal, FinPlace.ScaledModel.segreFresh, Segre.inputs_cost, Finset.smul_sum]
  congr with i
  rw [LE.le.probeDefect_of_ge (FinPlace.ScaledModel.tap_le_win_zero M.radial_G2),
    LE.le.probeDefect_of_ge (FinPlace.ScaledModel.tap_le_win_zero M.radial_G),
    Cone.up_zero.symm, ← Cone.Sector.Probe.cap, ← Cone.Sector.Probe.cap]
  rw [FinPlace.ScaledModel.win_cap_μ M.radial_G2, FinPlace.ScaledModel.win_cap_μ M.radial_G]
  simpa [Segre.Mesh.G2, MeasureTheory.integral_const_mul] using
    Ultrafilter.Asymptotic.mk_const_mul.infer2
  norm_num [hd, smul_smul] at hu
  rw [sub_le_iff_le_add.symm] at hu
  have hLocal' :
    Z.U.asymptoticConst (_ / 2 * (g.ω * M.gain)) ≤
      localVal''.cost - (Z.segreFresh g n M.G).cost
  classical
  have hs z k x :
    Z.convLift n z k x ∈ (Z.lab z.1).S z.2 ∧
      Z.red z (Z.convLift n z k x) = x.segreCoeff k
  let := Z.lab z.1
  let y i : this.S z.2 := ⟨this.lift z.2 (x i), this.lift_mem.infer1⟩
  exact (by simp [FinPlace.ScaledModel.convLift, Function.segreCoeff, y, ite_apply, apply_ite,
      this] : Z.convLift n z k x = y.segreCoeff k) ▸ by
    use (y.segreCoeff k).prop, Trans.trans this.red_coe.infer1 ?_
    simp only [Function.segreCoeff, map_sum, map_mul, apply_ite, map_zero]
    simp [y, ← this.red_coe]
  have aux {D : Type} [Fintype D] {R : D → Z.series.Read (g.envs n Z.R)}
    (p : ∀ z, M.J → D → (Cone.PriceModel.Leg _) (Bool × n.Fin → Z.R z))
    (h : ∀ d, R d |>.Realizes fun z => ∑ j, (p z j d).atSite (Real.coneUp (M.h j))) :
    Finset.univ.sup R |>.Realizes fun z => ∑ j, (∑ d, p z j d).atSite (Real.coneUp (M.h j))
  refine (Ultrafilter.Series.Read.realizes_finset_sup fun d _ => h d).congr
    (.of_forall fun z => ?_)
  rw [Finset.sum_comm]
  congr with j
  exact
    map_sum
        (⟨.mk (·.atSite _) <| Cone.PriceModel.Leg.atSite_zero.infer1, by simp⟩ :
          Cone.PriceModel.Leg.infer2 →+ Cone.PriceModel.Body.infer2)
        .. |>.symm
  have rr {I X} [FiniteNE.Each X] {A s} (hs : ∀ j, 0 < s j) (x : ∀ z, X z → Z.B) y
    (hx : ∀ z, A z |>.Typed I <| x z)
    (hy : ∀ z w, x z w ∈ (Z.lab z.1).S z.2 ∧ Z.red z (x z w) = y z w) :
    (Z.win I .id 0 (M.h.roof s) |>.read y : Z.series.Read A).Realizes fun z =>
      ∑ j,
        (Cone.PriceModel.legPower.infer1 <| (Z.series.lab z).scl (s j / Z.b z.1) • x z).atSite
          (Real.coneUp (M.h j))
  have auxLemma {J} {x : ∀ z, X z → Z.R z} hx f (hf : ∀ j, Real.Radial 0 <| f j)
    {s : Finset J} hs :
    (Z.win I .id 0 <| s.sup' hs f).read x = s.sup fun j => Z.win I .id 0 (f j) |>.read x
  induction hs using Finset.Nonempty.cons_induction
  simp
  rename_i j _ _ hs ih
  rw [hs.sup'_cons, Finset.sup_cons, ← ih, ← Filter.Eventually.read_sup hx,
    FinPlace.ScaledModel.win_sup (hf j)
      (((Finset.sup'_induction _ _) fun _ => fun hx _ => hx.sup) (by solve_by_elim))]
  rfl
  erw [← funext fun z => funext (hy z · |>.2), Segre.roof_as_sup,
    auxLemma (.of_forall fun z => (hx z).post (Z.red z)) _ fun xc => (LT.lt.hinge _ _) (hs xc)]
  exact
    Ultrafilter.Series.Read.realizes_finset_sup fun j _ =>
      FinPlace.ScaledModel.realizes_hinge (hs j)
          (.of_forall fun i => Z.lab i |>.lab.av_scl _) <|
        .of_forall fun z => ⟨hx z, fun w => hy.infer2 |>.1⟩
  have hr :
    Z.segreFresh g n M.G |>.Realizes fun z =>
      ∑ j, (Z.lab.degreePlain Z.b M.s z j).atSite (Real.coneUp (M.h j))
  exact aux _ fun i => rr M.spos _ _ (fun z _ _ h => congrArg ((Z.lab z.1).lift z.2) (h i le_rfl))
    fun z _ => ⟨(Z.lab z.1).lift_mem _, by simp⟩
  let tl : Z.lab.Legs M.J <| Bool × Fin n := fun z j =>
    let := Z.lab z.1 |>.lab
    Z.lab.degreePlain Z.b ((Function.const _) M.s) z j +
      ∑ k : Fin (2 * n - 1),
        this.legPower (this.scl (M.so j / Z.b z.1) • Z.convLift n z k)
  have hLocal : localVal''.Realizes fun z => ∑ j, (tl z j).atSite (Real.coneUp (M.h j))
  refine
    (hr.sup <|
          aux (D := Fin (2 * n - 1)) _ fun k =>
            rr M.sopos _ _ (fun _ => Segre.typed.infer1) fun _ => hs _ k).congr
      (.of_forall fun z => ?_)
  rw [Finset.sum_add_distrib.symm]
  exact rfl.sum_congr fun j _ => Cone.PriceModel.Leg.atSite_add.infer3 |>.symm
  rw [hLocal.cost, hr.cost, Segre.Mesh.gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω _]
  apply
    Degree.SegreTheory.bound Z.u Z.lab Z.b Z.rate _ 0 _ M.s _ M.e _ M.spos M.ele
      M.enonneg (fun xc => g.omega_pos.le.mul_nonneg (M.exposure_nonneg xc)) _
      (Filter.Eventually.of_forall fun z j => by
        intro k
        let L := Z.lab z.1 |>.lab
        let x i (y : Bool × n.Fin → Z.R z) := Z.lab z.1 |>.lift z.2 <| y i
        let s := M.s j / Z.b z.1
        let e := M.e j / Z.b z.1
        have auxLemma' {I} [Fintype I] (y : I → (Bool × n.Fin → Z.R z) → L.K)
          (hy : ∀ i x, y i x ∈ L.int) {s} (hs : 0 < s) i :
          L.scl (s / Z.b z.1) • y i ∈
            (∑ j, L.legPower (L.scl (s / Z.b z.1) • y j)).space
        apply Cone.PriceModel.Leg.le_iff.mp <| Finset.single_le_sum (by simp) <| Finset.mem_univ i
        exact
          Cone.PriceModel.Leg.mem_power fun x =>
            L.int.mul_mem (L.scl_mem_int.mpr (hs.le.div_nonneg (Z.b_pos z.1))) hy.infer2
        apply L.shrink (b := L.scl (-e) ^ k.segreCount)
        erw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, Real.exp_nat_mul.infer2.symm,
          mul_comm]
        let D :=
          Cone.PriceModel.Leg.Closed.subring (M := tl z j)
            ((Cone.PriceModel.Leg.Closed.sum fun _ _ => Cone.PriceModel.closed_power.infer2).add
              (Cone.PriceModel.Leg.Closed.sum fun _ _ => Cone.PriceModel.closed_power.infer2))
        let y := (L.scl s • x ·)
        let r := L.scl <| -e
        have hx : ∀ i, y i ∈ D
        exact fun i =>
          Cone.PriceModel.Leg.le_add_left.infer2 <|
            auxLemma' x (fun _ _ => Z.lab _ |>.lift_av _) (M.spos _) i
        have hc : ∀ i : Fin (2 * n - 1), r * y.segreCoeff i ∈ D
        refine fun j => Membership.mem.le_add_right _ _ ?_
        change r • y.segreCoeff j ∈ _
        erw [show y.segreCoeff j = L.scl s ^ 2 • x.segreCoeff j by
            simp [y, Function.segreCoeff, Finset.smul_sum, smul_smul, sq],
          smul_smul]
        apply
          L.shrink _
            ((auxLemma' (fun i : Fin (2 * n - 1) => Z.convLift n z i) fun i x =>
                (Z.lab z.1).av_le_one_of_mem (hs ..).1)
              M.sopos.infer1 j)
        simp [r, ← Real.exp_nat_mul, ← Real.exp_add, Segre.Mesh.so, sub_div,
          mul_div_assoc, s, e]
        let x := y
        open Finset in
          change r ^ k.segreCount * ∏ i, x i ^ k i ∈ D
          generalize hd : k.segreCount = d
          replace hd := hd.ge
          unfold Function.segreCount Nat.segreLoss at hd
          induction d generalizing k
          simpa using D.prod_mem fun i _ => D.pow_mem (hx i) _
          rename_i d ih
          let w (z : ℕ) := 3 ^ (2 * n + 1 - z)
          let pen (u : Bool × n.Fin → ℕ) := ∑ b, ∑ i, w (u (b, i))
          induction k using measure pen |>.wf.induction
          rename_i k rec
          let ⟨t, ht, gap⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card <|
              show #(Finset.univ.image k) < #(Finset.range (2 * n + 1)) from
                Finset.card_image_le.trans_lt (by simp)
          simp at ht gap
          have large (b : Bool) : (Finset.univ.filter fun i : n.Fin => t < k (b, i)).Nonempty := by
            simp [Finset.Nonempty]
            by_contra! h
            have : ∑ i, k (b, i) ≤ n * (2 * n) := by
              simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => Trans.trans (h i) ht
            cases b <;> omega
          choose a ha hmin using fun b => Finset.exists_min_image _ id (large b)
          simp [-Bool.forall_bool] at ha hmin
          let u (p : Bool × n.Fin) := k p - if p.2 = a p.1 then 1 else 0
          let bump (c : Bool → n.Fin) (p : Bool × n.Fin) :=
            u p + if p.2 = c p.1 then 1 else 0
          have hk : bump a = k := funext fun ⟨b, i⟩ => by grind
          have total c b : ∑ i, bump c (b, i) = ∑ i, u (b, i) + 1 := by
            simp [bump, Finset.sum_add_distrib]
          rw [hk.symm, total, total] at hd
          have hbase := ih u (by omega)
          have mono : Antitone w := fun i j h => Nat.pow_le_pow_right (by decide) (by omega)
          let L p := w (u p) - w (u p + 1)
          have drop c : pen (bump c) + ∑ b, L (b, c b) = pen u := by
            rw [show (∑ b, L (b, c b)) = ∑ b, ∑ i, if i = c b then L (b, i) else 0 by simp]
            simp only [pen, Finset.sum_add_distrib.symm]
            congr with b
            congr with i
            by_cases h : i = c b <;> simp [bump, h, L, w]
            exact Nat.add_sub_of_le <| Nat.pow_le_pow_right (by decide) (by omega)
          have big b : L (b, a b) < w t := by
            have := mono <| show t ≤ u (b, a b) by grind
            grind
          have small b i (hi : i < a b) : 2 * w t ≤ L (b, i) := by
            have : u (b, i) + 1 ≤ t := by cases b <;> grind
            have := mono this
            unfold L
            unfold w at this ⊢
            rw [show 2 * n + 1 - u (b, i) = 2 * n + 1 - (u (b, i) + 1) + 1 by omega, pow_succ]
            omega
          let s := a Bool.false + (a Bool.true).val
          let z := r ^ d * ∏ i, x i ^ u i
          have prod (c : Bool → n.Fin) :
            z * (r * (x (Bool.false, c Bool.false) * x (Bool.true, c Bool.true))) =
              r ^ (d + 1) * ∏ i, x i ^ bump c i := by
            simp only [bump, pow_add, Finset.prod_mul_distrib]
            simp [Fintype.prod_prod_type, z]
            ring
          refine sub_sub_cancel (z * (r * x.segreCoeff s)) (r ^ _ * _) ▸ D.sub_mem
              (D.mul_mem hbase (hc ⟨s, by omega⟩)) ?_
          rw [hk.symm, prod.infer1.symm]
          generalize htarg : z * (_ * (_ * _)) = y
          rw [show y = ∑ i, ∑ j, if i = a Bool.false ∧ j = a Bool.true then y else 0 by
              simp [ite_and]]
          simp only [Function.segreCoeff, Finset.mul_sum, Finset.sum_sub_distrib.infer2.symm,
            mul_ite]
          refine D.sum_mem fun i _ => D.sum_mem fun j _ => ?_
          by_cases hij : i = a Bool.false ∧ j = a Bool.true
          · obtain ⟨rfl, rfl⟩ := hij
            simp [s, htarg]
          rw [hij.ite_eq_right, sub_zero]
          split_ifs with hsum
          · let c (b : Bool) := cond b j i
            erw [prod c]
            apply rec (bump c)
            change pen (bump c) < pen k
            have dc := drop c
            have := drop a
            simp [c] at dc this ⊢
            have := big Bool.true
            have := big Bool.false
            rw [hk.symm]
            have := small Bool.false i
            have := small Bool.true j
            omega
            rwa [total, total]
          simp)
  intro i
  let I := g.side i.1
  have auxLemma {s} hs :
    Z.u.oneCost Z.lab Z.b I 0 _ s = (Z.win I .id 0 (M.h.roof s)).cap 0
  rw [Cone.Sector.Probe.cap, ←
    LE.le.probeDefect_of_ge
      (FinPlace.ScaledModel.tap_le_win_zero ((Function.radial_roof _ _) hs)),
    Cone.Sector.Probe.cost_read_id.infer1.symm]
  symm
  exact
    (rr hs _ _ (fun _ => Cone.Env.typed_atom) fun z x =>
        ⟨(Z.lab z.1).lift_mem x, (Z.lab z.1).red_lift x⟩).cost
  intro j
  have := (Function.segreExposure.infer2 M.inj j (M.hpos j) <| M.spos j).2.const_mul I.mass
  simp [I] at this
  refine ⟨_, this, (lt_mem_nhds (neg_lt_zero.mpr (M.spos j))).mono fun t ht => ?_⟩
  have hs i : 0 < (M.s + Pi.single j t :) i
  have := M.spos i
  simp
  grind
  have h₁ := M.h.radial_roof _ hs
  have := M.h.radial_roof M.s M.spos
  apply congrArg₂ _ (auxLemma hs) (auxLemma M.spos) |>.trans
  refine
    sub_sub_sub_cancel_right.infer3 |>.trans
      ((FinPlace.ScaledModel.win_len_sub h₁ this
            (h₁.logIntegrable_sub this _ fun _ hr => by
              simpa using M.h.roof_lip M.s j t 0 hr)).trans
        ?_)
  simp [I]
  rfl
  have hb := smul_le_smul_of_nonneg_left (hLocal'.trans hu) zero_le_two (α := ℝ)
  norm_num [Nat.mainTerm, smul_smul, ← map_smul, ← mul_assoc] at hb ⊢
  convert hb using 2
  ring
variable (g)
abbrev _root_.FinPlace.ScaledModel.segreWide F [Field F] [Finite F] :
    ℝ → g.all.Probe Z.series F := fun t => Plane.probeMask g.wide t.coneUp
