-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
noncomputable section
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {ι} {u : Ultrafilter ι} {L : u.Series} (p : Nat.Primes) {K : Type} [Field K]
section
variable (I)
section
variable {m n : ℕ} (h : m ∣ n)
def _root_.Dvd.dvd.jetsReduce : n.ModO K →+* m.ModO K := by
  apply m.modO.modOLift
  obtain ⟨_, rfl⟩ := h
  simp
theorem _root_.Jets.reduce_modO (x : 𝓞 K) : Dvd.dvd.jetsReduce h (n.modO x) = m.modO x :=
  rfl
theorem _root_.Dvd.dvd.surj_reduce : Function.Surjective <| h.jetsReduce (K := K) := fun y => by
  obtain ⟨x, rfl⟩ := y.modO_surjective
  exact .intro _ <| Jets.reduce_modO.infer2
def _root_.Dvd.dvd.jetsDown : ι → n.ModO K →+ m.ModO K := fun _ => h.jetsReduce.toAddMonoidHom
theorem _root_.Jets.down_modO (i : ι) (x : 𝓞 K) : Dvd.dvd.jetsDown h i (n.modO x) = m.modO x :=
  rfl
end
def _root_.Nat.Primes.jetsThreshold :=
  Real.log p.val / p.val ^ I
theorem _root_.Nat.Primes.jetsThreshold_pos : 0 < Nat.Primes.jetsThreshold p I :=
  div_pos Nat.prime_log_pos.infer1 <| pow_pos (one_pos.trans (Nat.prime_one_lt p)) I
theorem _root_.Jets.threshold_zero : Nat.Primes.jetsThreshold p 0 = Real.log p.val := by
  simp [Nat.Primes.jetsThreshold]
variable [NumberField K] {b} {P : p.Prism K} {g : Nat.Primes.Budget.Strip b}
  (T : L.Frame P b) (m d : ℕ) {p}
theorem _root_.Ultrafilter.Series.Frame.kill_teich_p_pow (hl : g.Low <| d * p.jetsThreshold m) :
    T.C.star (P.teich m p.val ^ d) (T.F I g) = ⊥ := by
  rw [T.F_bot.infer1.symm, hl.tilt_eq_bot.symm]
  let : p.jetsSlot K := (m, Classical.ofNonempty)
  have he :=
    P.ev_teich m this.2 _ <| by
      rw [«Local».norm_p p]
      exact inv_le_one_of_one_le₀ Nat.prime_one_lt.infer1.le
  rw [Ultrafilter.Coeff.star,
    T.teich I this (pow_mem P.isTeich_teich.infer2 _) _ fun _ => g.tilt_apply P.w_nonneg.infer2,
    P.w_pow,
    (by rw [Nat.Primes.Prism.w, he, «Local».norm_p, Real.log_inv, neg_neg]; rfl :
      P.w .. = Nat.Primes.jetsThreshold.infer2)]
  intro h0
  have := congrArg (P.ev this) h0
  rw [map_zero, map_pow, he] at this
  simp_all [p.prop.ne_zero]
variable {m D t}
section
variable (hl : g.Low (p.jetsThreshold m))
include hl
theorem _root_.Ultrafilter.Series.Frame.kill_p_sub_xi :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  simpa [P.xi_def] using T.kill_teich_p_pow.infer2 1 (by simpa)
end
theorem _root_.Ultrafilter.Series.Frame.nilp (hm : m ≤ b.shifts) g :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  let ⟨d, hd, he, hdvd⟩ := b.enough
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine
    le_bot_iff.mp <|
      Trans.trans (T.C.star_sum.infer1 _ _) (Finset.sup_le fun i _ => le_bot_iff.mpr ?_)
  rcases le_or_gt d i with hi | hi
  apply
    T.C.kill_dvd <|
      T.kill_teich_p_pow I m d <|
        by
        refine fun _ hr => g.low hr |>.trans ?_
        rw [Nat.Primes.jetsThreshold, mul_div_assoc.infer3.symm,
          le_div_iff₀' <| pow_pos (Nat.cast_pos.mpr p.prop.pos) m]
        exact
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Nat.prime_one_lt.infer1.le hm)
              b.pos.le |>.trans
            he
  exact
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ((pow_dvd_pow.infer1 hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  apply T.C.kill_dvd
  apply T.C.star_zero_of
  filter_upwards [T.compatible _] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, Nat.ModO.cast_self, map_zero] at h
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have : p.val ^ i ∣ b.n.choose i
  rcases Nat.eq_zero_or_pos i with rfl | h
  simp
  rw [← mul_dvd_mul_iff_right <| Nat.choose_ne_zero h, Nat.choose_mul h]; simp
  exact
    dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow p.val (by omega)) (Nat.dvd_factorial h hi.le)).trans hdvd) _
  norm_cast
  rw [← pow_sub_mul_pow.infer1 <| hi.le.trans hd]
  gcongr
theorem _root_.Ultrafilter.Series.Frame.lit_xi_pow (hd : p.Period D) (hf : g.Flat D t)
    (hl : g.Low (p.jetsThreshold m)) i j (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      t.bProbeTap.pull (Dvd.dvd.jetsDown (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  rw [← T.C.star_congr (T.C.kill_dvd
      (T.kill_p_sub_xi I hl) sub_dvd_pow_sub_pow.infer3), Nat.cast_pow.infer2.symm, ← map_natCast
      P.of, T.lit_star]
  erw [T.saturate I _ hd hf]
  let := pow_dvd_pow p.val (by omega : j ≤ b.n)
  have hk (x : Nat.ModO K (p.val ^ b.n)) :
    Nat.modO _ (p.val ^ i : ℕ) * x = 0 ↔ this.jetsReduce x = 0
  obtain ⟨y, rfl⟩ := x.modO_surjective
  rw [map_mul.infer3.symm, Jets.reduce_modO, Beal.modO_eq_zero, Beal.modO_eq_zero, h, pow_add,
    Nat.cast_mul, mul_dvd_mul_iff_left <| by simp [p.property.ne_zero]]
  exact Ultrafilter.Series.BProbe.eq_semantic fun W x hx => by
    simp only [Ultrafilter.Series.BProbe.has_pull, hf.1.raw_tap, hx,
      Ultrafilter.Series.World.has_tap, hx.typed.map, true_and]
    use fun ha => ha.of_factors (.of_forall fun _ _ _ => ?_), fun ha =>
      ha.of_factors (.of_forall fun _ _ _ => ?_)
    all_goals simp only [AddMonoidHom.eq_iff]
    exact hk.infer1.mp
    exact hk.infer1.mpr
variable (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.loss_xi g :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  have hb := Nat.le_of_succ_le b.big
  rw [Ultrafilter.Coeff.loss, T.cap_F, sub_eq_iff_comm, mul_assoc.infer3.symm,
      sub_mul.infer3.symm, eq_comm]
  apply
    T.saturation I (A := fun g => T.C.star ..) (Jets.Curved.pull (T.interp_F I) _)
      (fun g => T.stable_F I _ _) _ _ (p.jetsThreshold_pos m) ..
  simp [T.F_sup, T.C.star_sup]
  intro g
  rw [T.C.cap_star, T.cap_F, sub_mul, mul_assoc]
  apply sub_le_sub_left
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b.n : ℝ))
  rw [T.cap_F.infer2.symm, ← T.C.loss_of_kill <| T.nilp I hm g]
  exact T.C.loss_pow (T.stable_F I g) ..
  intro g D t hd hf hl
  have := T.lit_xi_pow I hd hf hl 1 (b.n - 1) (by omega)
  simp at this
  apply le_trans.infer1 <| Ultrafilter.Series.BProbe.cap_pull_le T.lit _
  rw [this, Ultrafilter.Series.BProbe.cap_pull, hf.1.cap_tap, Nat.ModO.card, hf.area, hd.len]
  simp [hb.cast_sub]
  linarith
  exact Filter.Eventually.of_forall fun _ => Dvd.dvd.surj_reduce (pow_dvd_pow _ (by omega))
theorem _root_.Ultrafilter.Series.Frame.full g : T.C.Full (P.xi m) b.n <| T.F I g :=
    ⟨T.stable_F.infer2, T.nilp.infer1 hm g, by rw [T.loss_xi I hm, Ultrafilter.Series.Frame.cap_F]⟩
end
variable [NumberField K] {b} {P : p.Prism K} (T : L.Frame P b) (I m j) {s t g p} (j₁)
def _root_.Ultrafilter.Series.Frame.block g :=
  T.C.star (P.xi m ^ (b.n - j)) <| T.F I g
section
theorem _root_.Ultrafilter.Series.Frame.stable_block g : T.block I m j g |>.Stable :=
  T.C.stable_star T.stable_F.infer2 _
theorem _root_.Ultrafilter.Series.Frame.block_le g : T.block I m j g ≤ T.F I g :=
  T.stable_F.infer3
theorem _root_.Ultrafilter.Series.Frame.block_mono : Monotone (T.block I m j) :=
    fun _ _ h => T.C.star_mono.infer1 <| T.F_mono.infer1 h
theorem _root_.Ultrafilter.Series.Frame.block_one_le_two :
    T.block I m 1 j ≤ T.block I m 2 j :=
  T.C.star_anti T.stable_F.infer2 <| pow_dvd_pow.infer1 (by omega)
theorem _root_.Ultrafilter.Series.Frame.cancel_block :
    T.C.star (P.xi m) (T.block I m 2 j) = T.block I m 1 j := by
  rw [Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul, pow_succ.infer2.symm]
  congr
  have := b.big
  omega
theorem _root_.Ultrafilter.Series.Frame.block_teich s {z} (hz : P.isTeich z) (hn : z ≠ 0) g :
    T.C.star z ((T.block I m j) g) = T.block I m j (g.tilt (P.w s z)) := by
  grind [Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star_swap, Ultrafilter.Coeff.star,
    T.teich I s hz hn fun _ => g.tilt_apply P.w_nonneg.infer2]
variable {m j}
section
variable (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.block_eq_ker (hj : j ≤ b.n) g :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  T.full.infer1 hm g |>.ker_pow hj |>.symm
theorem _root_.Ultrafilter.Series.Frame.kill_block (hj : j ≤ 2) g :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  simp [T.block_eq_ker.infer1 hm <| hj.trans b.big]
theorem _root_.Ultrafilter.Series.Frame.cap_block (hj : j ≤ b.n) g :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [T.block_eq_ker I hm hj, Ultrafilter.Coeff.cap_ker, T.full I hm g |>.loss_pow_eq hj,
    T.loss_xi I hm]
end
theorem _root_.Ultrafilter.Series.Frame.lit_block (hd : p.Period s) (hf : g.Flat s t)
    (hl : g.Low (p.jetsThreshold m)) (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit =
      t.bProbeTap.pull (Dvd.dvd.jetsDown (hj.pow_dvd_pow p.val)) :=
  T.lit_xi_pow.infer1 hd hf hl _ _ hj.sub_add_cancel.symm
variable {I}
theorem _root_.Ultrafilter.Series.Frame.cost_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : Nat.ModO K (p.val ^ j) → _) (hy : ∀ x, Nat.modO _ (y x) = x) (hs : g.Simple) {A} (ha : A
        ≤ T.block I m j g) : (A.pull T.lit |>.read fun _ x => Nat.modO _ <| y x).cost
        = u.bProbeScale I A.cap := by
  rw [Ultrafilter.Series.BProbe.read_pull]
  apply ha.cost_read_eq_of_le
  have : Jets.Curved (T.block I m j) := Jets.Curved.pull T.interp_F.infer1 _
  rw [T.cap_block I hm hj, mul_assoc.infer3.symm]
  apply (this.cost_sat.infer2 (p.jetsThreshold_pos m)) _ _ hs
  intro
  rw [mul_assoc, ← T.cap_block I hm hj]
  apply Ultrafilter.Series.BProbe.cost_read_le
  intro f D t hd hf hl
  have e (i : ι) : (fun x => (Dvd.dvd.jetsDown (hj.pow_dvd_pow p.val)) i _) = id :=
    funext fun x => Trans.trans Jets.down_modO.infer3 (hy x)
  rw [Ultrafilter.Series.BProbe.read_pull.infer3.symm, T.lit_block I hd hf hl hj,
    Ultrafilter.Series.BProbe.read_pull, funext e, Ultrafilter.Series.BProbe.cost_read_id,
    hf.1.cap_tap, Nat.ModO.card, hf.area, hd.len]
  apply le_of_eq
  simp
  ring
theorem _root_.Ultrafilter.Series.Frame.cap_lit :
    g.Simple → j ≤ T.F I g → (j.pull T.lit).cap = j.cap := fun hs ha => by
      choose y hy using Nat.ModO.modO_surjective (K := K)
      have :=
        T.cost_tile Nat.zero_le.infer1 le_rfl y hy hs <| by simpa [Ultrafilter.Series.Frame.block]
      simp only [hy] at this
      exact
        Ultrafilter.scale_inj.infer2 <| Ultrafilter.Series.BProbe.cost_read_id.infer1
            |>.symm.trans this
end
def _root_.Ultrafilter.Series.Frame.jet s j g :=
  T.C.star (P.coeta s ^ j) <| T.block I s.1 j g
theorem _root_.Ultrafilter.Series.Frame.stable_jet g : T.jet I j j₁ g |>.Stable :=
  T.C.stable_star T.stable_block.infer2.infer2 _
theorem _root_.Ultrafilter.Series.Frame.jet_le_block g :
    T.jet I j j₁ g ≤ T.block I j.1 j₁ g :=
  T.stable_block.infer1 _ _ _ _
theorem _root_.Ultrafilter.Series.Frame.jet_le g : T.jet I j j₁ g ≤ T.F I g :=
  Trans.trans (T.jet_le_block.infer2 _ _) (T.block_le.infer2 _ _)
theorem _root_.Ultrafilter.Series.Frame.jet_bot : T.jet I j j₁ ⊥ = ⊥ := by
  simp [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block]
theorem _root_.Ultrafilter.Series.Frame.jet_mono : Monotone (T.jet I j j₁) :=
    fun _ _ h => T.C.star_mono.infer1 <| T.block_mono.infer3 h
theorem _root_.Ultrafilter.Series.Frame.ceil_jet j (hc : g.Ceil t) :
    (T.jet I j₁ j g).Ceil t :=
  T.ceil_F.infer2 hc |>.of_le (T.jet_le.infer2 _ _)
theorem _root_.Ultrafilter.Series.Frame.jet_cool j g :
    0 ≤ t → (T.jet I j₁ j g).cool t = T.jet I j₁ j (g.cool t) := by
  exact fun ht => by
    simp [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star,
    Ultrafilter.Series.BProbe.cool_pull, T.cool_F.infer1 ht fun _ _ => g.cool_apply ht _]
theorem _root_.Ultrafilter.Series.Frame.cancel :
    T.C.star (P.eta j) ((T.jet I j 2) j₁) = T.jet I j 1 j₁ := by
  rw [Ultrafilter.Series.Frame.jet, ← Ultrafilter.Coeff.star_mul, sq, mul_assoc, P.coeta_mul,
    mul_comm, Ultrafilter.Coeff.star_mul, Ultrafilter.Series.Frame.cancel_block,
    Ultrafilter.Series.Frame.jet, pow_one]
theorem _root_.Ultrafilter.Series.Frame.one_le_two : T.jet I j 1 j₁ ≤ T.jet I j 2 j₁ := by
  rw [← Ultrafilter.Series.Frame.cancel]
  exact (T.stable_jet I) _ _ _ _
theorem _root_.Ultrafilter.Series.Frame.jet_teich {z} (hz : P.isTeich z) (hn : z ≠ 0) g :
    T.C.star z ((T.jet I j j₁) g) = T.jet I j j₁ (g.tilt (P.w j z)) := by
  grind [Ultrafilter.Series.Frame.jet, Ultrafilter.Coeff.star_swap, T.block_teich]
variable {j}
theorem _root_.Ultrafilter.Series.Frame.jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul]
  rcases T.full I hs g, hj.trans b.big with ⟨h, hi⟩
  rw [Ultrafilter.Coeff.star_mul, ← h.ker_pow hi]
  refine
    LE.le.eq_of_cap_le
      (T.C.le_ker.mpr
        ⟨Trans.trans (T.C.star_mono.infer1 T.C.ker_le.infer2) h.stable.infer1, ?_⟩)
      ?_
  simp [← Ultrafilter.Coeff.star_mul, mul_pow.infer3.symm, P.coeta_mul]
  have := h.loss_mul_eq_of_dvd b.big (P.coeta_mul s).dvd_of_eq
  simp_all [Ultrafilter.Coeff.cap_star, Ultrafilter.Coeff.cap_ker, le_sub_iff_add_le',
    P.coeta_mul, h.loss_pow_eq hi, mul_add]
  exact
    add_le_add
        (Trans.trans (Ultrafilter.Series.BProbe.pull_loss_mono _ T.C.ker_le.infer2)
          (T.C.loss_pow h.stable ..)) <|
      T.C.loss_pow h.stable ..
theorem _root_.Ultrafilter.Series.Frame.kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by simp [T.jet_eq_ker.infer1 hs hj]
theorem _root_.Ultrafilter.Series.Frame.one_eq_ker (hs : s.1 ≤ b.shifts) g :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by grind [T.jet_eq_ker]
theorem _root_.Ultrafilter.Series.Frame.one_eq_ghost (hs : s.1 ≤ b.shifts) g :
    T.jet I s 1 g = T.ghost s I g := by
  rw [T.one_eq_ker I hs]
  symm
  let ⟨m, σ⟩ := s
  change m ≤ b.shifts at hs
  have le τ : _ ≤ T.C.ker (P.eta (m, τ)) _ :=
    T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs ..⟩
  refine
    LE.le.eq_of_cap_le (le σ)
      (Finset.sum_eq_sum_iff_of_le (fun τ _ => LE.le.cap_mono <| le τ) ?_ σ Finset.mem_univ.infer1)
  simp [T.cap_ghost I (s := (m, _)) hs, Ultrafilter.Coeff.cap_ker, ← T.loss_xi I hs,
    P.xi_eq_prod, Embeddings.card]
  have hd := (P.xi_eq_prod m).symm.dvd
  revert hd
  induction (Finset.univ : Finset (K →+* ℂ_[p])) using Finset.cons_induction_on
  simp
  rename_i ih
  intro hd
  rw [Finset.prod_cons] at hd ⊢
  rw [Finset.sum_cons, T.full I hs g |>.loss_mul_eq_of_dvd b.big hd, ih hd.dvd_of_mul_left_dvd]
theorem _root_.Ultrafilter.Series.Frame.kill_one (hs : s.1 ≤ b.shifts) g :
    T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by simp [T.one_eq_ker.infer1 hs]
theorem _root_.Ultrafilter.Series.Frame.cap_one (hs : s.1 ≤ b.shifts) g :
    (T.jet I s 1 g).cap = g.area := by rw [T.one_eq_ghost.infer1 hs, T.cap_ghost.infer1 hs]
theorem _root_.Ultrafilter.Series.Frame.cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ t) :
    (T.jet I s 1 t ⊔ T.jet I s 2 g).cap = t.area + g.area := by
  grind [T.C.cap_ker_sup (T.one_eq_ker.infer1 hs t) <|
      Trans.trans (T.jet_le _ _ _ _) (T.F_mono I hg),
  Ultrafilter.Series.Frame.cancel, T.cap_one]
theorem _root_.Ultrafilter.Series.Frame.cap_two (hs : s.1 ≤ b.shifts) g :
    (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed.infer1 hs le_rfl, sup_eq_right.mpr T.one_le_two.infer3]
theorem _root_.Ultrafilter.Series.Frame.cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  simp [by simpa using T.kill_jet I hs ((by positivity) : 0 ≤ 2)]
  simp [T.cap_one I hs]
  exact T.cap_two I hs g
theorem _root_.Ultrafilter.Series.Frame.one_scalar (hs : s.1 ≤ b.shifts) {a} (ha : P.ev s a ≠ 0)
    g : T.C.star a ((T.jet I s 1) g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let := P.teich s.1 <| P.ev s a
  have : P.ev s this = _ := P.ev_teich.infer1 s.2 _ P.norm_ev_le_one.infer2
  rw [T.C.star_congr <|
      T.C.kill_dvd (T.kill_jet I hs (of_decide_eq_true rfl) g) <| by
        rw [pow_one, ← P.ker, map_sub, this, sub_self],
    T.jet_teich.infer3 P.isTeich_teich.infer2 (by grind)]
  unfold Nat.Primes.Prism.w
  rw [this]
theorem _root_.Ultrafilter.Series.Frame.le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a}
    (ha : P.ev s a ≠ 0) g :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a ((T.jet I s j) g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  simpa using Ultrafilter.Series.BProbe.cap_nonneg.infer1
  simp
  simp
  conv_rhs => rw [T.C.cap_add.infer2.symm, Ultrafilter.Coeff.star_swap,
      Ultrafilter.Series.Frame.cancel]
  rw [two_mul]
  refine
    le_rfl.add_le_add
      (LE.le.cap_mono (T.C.le_ker.mpr ⟨T.C.star_mono _ T.one_le_two.infer3, ?_⟩))
  simp [Ultrafilter.Coeff.star_swap, T.kill_one I hs]
variable {j : ℕ} {f g : b.Strip} {D α} {S : Finset α} {σ a}
def _root_.Nat.Primes.Budget.Strip.High (g : b.Strip) D t :=
  g.On D ∧ ∀ r ∈ D, t ≤ r * g r
theorem _root_.Nat.Primes.Budget.Strip.High.mono (h : g.High D t) {v} : v ≤ t → g.High D v :=
  fun hle => .intro h.1 fun r hr => hle.trans <| h.2 r hr
theorem _root_.Nat.Primes.Budget.Strip.On.area_eq (h : g.On D) :
    g.area = ∫ r in D, g r ∂Profile.logHaar :=
  MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h |>.symm
section
variable (P)
def _root_.Nat.Primes.Prism.charge (j : ℕ) S (σ : α → _) a :=
  j * ∑ i ∈ S, P.w (σ i) a
theorem _root_.Nat.Primes.Prism.charge_nonneg j S (σ : α → _) a : 0 ≤ P.charge j S σ a :=
  mul_nonneg Nat.cast_nonneg.infer1 (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)
variable [LinearOrder α]
def _root_.Nat.Primes.Prism.contacts S (σ : α → _) :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))
theorem _root_.Nat.Primes.Prism.contacts_nonneg S (σ : α → _) : 0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..
theorem _root_.Nat.Primes.Prism.contacts_empty (σ : α → _) : P.contacts ∅ σ = 0 :=
  rfl
end
def _root_.Ultrafilter.Series.Frame.joint j (S : Finset α) (σ : α → _) g :=
  S.sup fun i => T.jet I (σ i) j g
theorem _root_.Ultrafilter.Series.Frame.joint_le j S (σ : α → _) g :
    T.joint I j S σ g ≤ T.F I g :=
  Finset.sup_le fun _ _ => T.jet_le _ _ _ _
theorem _root_.Ultrafilter.Series.Frame.loss_joint_of :
    (∀ i ∈ S, (σ i |>.1) ≤ b.shifts) →
      1 ≤ j →
        j ≤ 2 →
          0 ≤ t →
            (∀ g,
                g.High D t →
                  (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t) →
              (∀ i ∈ S, P.ev (σ i) a ≠ 0) →
                g.High D (t + (P.charge j S σ) a) →
                  T.C.loss a ((T.joint I j S) σ g) = D.width * P.charge j S σ a := by
  intro hs hj₀ hj ht «cap» ha hg
  let ⟨z, c, ⟨hz, ⟨hn, hw, hd⟩⟩⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) :=
    Trans.trans (pow_dvd_pow_of_dvd (hi.dvd_prod_of_mem fun i => P.eta <| σ i) j) hd
  have eq i hi : P.ev (σ i) z = P.ev (σ i) (a * c)
  rw [sub_eq_zero.symm, map_sub.infer3.symm, P.ker]
  exact Trans.trans (dvd_pow_self _ (Nat.ne_of_gt hj₀)) (dvd i hi)
  have hc i hi := by
    have := eq i hi
    simpa [this, ha i hi] using P.teich_ne hz hn (σ i)
  have eqc i hi : P.w (σ i) a + P.w (σ i) c = P.charge ..
  simpa [Nat.Primes.Prism.charge, Nat.Primes.Prism.w, eq i hi, Real.log_mul, ha i hi, hc i hi,
    add_div, add_comm] using hw (σ i)
  have := rfl.sum_congr (s₁ := S) eqc
  simp [Finset.sum_add_distrib] at this
  have st : T.joint I j S σ g |>.Stable := fun c =>
    Trans.trans Ultrafilter.Series.BProbe.pull_finset_sup.infer3
      (Finset.sup_mono_fun fun i _ => (T.stable_jet I) _ _ _ _)
  have star :
    T.C.star (a * c) (T.joint I j S σ g) = T.joint I j S σ (g.tilt (P.charge ..))
  refine Trans.trans (Ultrafilter.Series.BProbe.pull_finset_sup ..) (rfl.sup_congr fun i hi => ?_)
  refine
    Eq.trans (T.C.star_congr (T.C.kill_dvd (T.kill_jet I (hs i hi) hj g) (dvd i hi))).symm
      ?_
  rw [T.jet_teich I _ _ hz hn, hw]
  rfl
  let l := P.charge j S σ <| a
  have := P.charge_nonneg j S σ a
  have area t := by
    simpa [← hg.1.area_eq, ← (hg.1.of_le (g.tilt_le t)).area_eq] using
      (g.integral.integrableOn (s := D) |>.integral_sub (g.tilt t).integral.integrableOn).symm
  symm
  refine
    (le_antisymm
        (le_of_add_le_add_right
          (Eq.trans_le ?_ <|
            Trans.trans (T.C.loss_mul st a c)
              (le_rfl.add_le_add <| show _ ≤ D.width * (P.charge j S σ) c from ?_))))
      ?_
  have tilt r hr :=
    Trans.trans (g.tilt_apply this (D.mem_pos hr))
      (max_eq_right
        (sub_nonneg.mpr
          ((D.mem_pos hr).div_le_iff₀'.mpr (Trans.trans ht.le_add_of_nonneg_left (hg.2 r hr)))))
  have ar : g.area - (g.tilt l).area = l * D.width
  rw [area, D.integral_inv.symm, MeasureTheory.integral_const_mul.infer2.symm]
  exact D.measurableSet.setIntegral_congr_fun fun r hr => by rw
      [tilt r hr, sub_sub_cancel, div_eq_mul_inv]
  rw [Ultrafilter.Coeff.loss, star, «cap» _ (hg.mono this.le_add_of_nonneg_right),
    «cap» _ <| by
      refine ⟨hg.1.of_le g.tilt_le.infer1, fun r hr => ?_⟩
      rw [tilt r hr, mul_sub, (D.mem_pos hr).ne'.mul_div_cancel₀ _, le_sub_iff_add_le]
      exact hg.2 r hr]
  grind [Nat.Primes.Prism.charge]
  all_goals
    rw [Nat.Primes.Prism.charge, Finset.mul_sum, Finset.mul_sum, Ultrafilter.Coeff.loss, ←
      LE.le.bProbeDefect_of_ge (T.C.star_le st _), Ultrafilter.Series.Frame.joint,
      Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_finset_sup]
    refine Trans.trans Finset.defect_finset_sup.infer3 (Finset.sum_le_sum fun i hi => ?_)
    erw [LE.le.bProbeDefect_of_ge (T.C.star_le (T.stable_jet I _ _ _) _)]
    specialize hs i hi
    rw [T.cap_jet I hs hj]
    apply sub_le_sub_left (T.le_cap_star_jet I hs hj (by solve_by_elim) g) _ |>.trans
    rw [mul_sub.infer3.symm, mul_comm D.width, mul_assoc]
    gcongr
    rw [area, D.integral_inv.symm, MeasureTheory.integral_const_mul.infer2.symm]
    apply
      D.measurableSet.setIntegral_mono_on (g.integral.sub (g.tilt _).integral).integrableOn
        D.integrable_inv.const_mul.infer1
    intro r hr
    rw [Pi.sub_apply, g.tilt_apply P.w_nonneg.infer2 (D.mem_pos hr)]
    grind
variable [LinearOrder α]
attribute [simp] Jets.reduce_modO Jets.down_modO Jets.threshold_zero
  Ultrafilter.Series.Frame.jet_bot Nat.Primes.Prism.contacts_empty
theorem _root_.Ultrafilter.Series.Frame.cap_joint :
    (∀ i ∈ S, (σ i |>.1) ≤ b.shifts) →
      Set.InjOn σ S →
        1 ≤ j →
          j ≤ 2 →
            g.High D (j ^ 2 * P.contacts S σ) →
              (T.joint I j S σ g).cap =
                j * (S.card * g.area) - D.width * (j ^ 2 * P.contacts S σ) := by
  intro hs inj hj₀ hj hg
  induction S using Finset.induction_on_min generalizing g
  simp [Ultrafilter.Series.Frame.joint]
  rename_i x S hx ih
  rcases (lt_irrefl.infer1 <| hx x ·), S.subset_insert x with ⟨hne, sub⟩
  rcases S.mem_insert_self x, fun i hi => hs i <| sub hi with ⟨this, shifts⟩
  have ih' := fun g => @ih g shifts (inj.mono sub)
  rw [(by
      simp only [Nat.Primes.Prism.contacts, Nat.Primes.Prism.charge, P.w_pow, ← Finset.mul_sum,
        ← mul_assoc, ← sq, ← mul_add]
      congr 1
      rw [Finset.sum_insert hne, (by grind : (insert x S).filter _ = ∅), Finset.sum_empty,
        zero_add, Finset.sum_add_distrib.symm]
      refine rfl.sum_congr fun i hi => ?_
      rw [Finset.filter_insert, ite_eq_left <| hx i hi, Finset.sum_insert (by grind), add_comm] :
      j ^ 2 * P.contacts (Insert.insert x S) σ =
        j ^ 2 * P.contacts S σ + P.charge j S σ (P.eta (σ x) ^ j))] at hg ⊢
  let := hs x this
  rw [show T.joint .. = _ ⊔ T.joint I j S σ g from Finset.sup_insert,
    T.C.cap_ker_sup (T.jet_eq_ker I this hj g) (T.joint_le.infer1 _ _ _ _),
    T.cap_jet I this hj, Ultrafilter.Coeff.cap_star,
    T.loss_joint_of I shifts hj₀ hj (mul_nonneg sq_nonneg.infer1 P.contacts_nonneg.infer2) ih'
      fun i hi => by
        rw [map_pow]
        exact pow_ne_zero.infer1 <| P.ev_eta_ne fun he =>
          (hx i hi).ne (inj (S.mem_insert_self x) (sub hi) he.symm)
      hg,
    ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    Finset.card_insert_of_notMem hne]
  grind
end
section
variable {ι} {u : Ultrafilter ι} {L : u.Series} {p K} [Field K] [NumberField K]
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {c : Beal.Cut} {W : L.World} {X Y} [FiniteGroups X] [FiniteGroups Y] {P₁ Q}
  {F : L.BProbe c.J Y} {x : W.Val X} {x'}
def _root_.Ultrafilter.Series.World.SuppliesAtCut (W : L.World) (c : Beal.Cut)
    (P : L.BProbe c.J X) x :=
  W.Has (P.raw.focus c.I 0) x
theorem _root_.Ultrafilter.Series.World.supplies_full {P : L.BProbe Q X} :
    W.SuppliesAtCut Q.cutFull P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus Q 0) x ↔ _
  simp
section
variable (hx : W.SuppliesAtCut c P₁ x)
include hx
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.mono :
    Q ≤ P₁ → W.SuppliesAtCut c Q x := fun h =>
  Ultrafilter.Series.World.Has.mono hx <| c.le.focus_mono h
def _root_.Ultrafilter.Series.World.SuppliesAtCut.add (hx' : W.SuppliesAtCut c P₁ x') :=
  Ultrafilter.Series.World.Has.add hx hx'
end
theorem _root_.Ultrafilter.Series.World.supplies_bot :
    W.SuppliesAtCut c ⊥ x ↔ W.Has (Plane.probeTap 0 : c.I.Probe L X) x := by
  simp [Ultrafilter.Series.World.SuppliesAtCut, c.le.focus_tap]
theorem _root_.Ultrafilter.Series.World.supplies_pull :
    W.SuppliesAtCut c (F.pull Q) x ↔
      W.SuppliesAtCut c ⊥ x ∧ W.SuppliesAtCut c F fun i w => Q i (x i w) := by
  rw [Ultrafilter.Series.World.supplies_bot, Ultrafilter.Series.World.SuppliesAtCut,
    Ultrafilter.Series.BProbe.raw_pull, ← Cone.Sector.Probe.pull_focus _ _ _ c.le,
    Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.SuppliesAtCut]
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.image :
    W.SuppliesAtCut c (F.pull Q) x →
      W.SuppliesAtCut c F fun i w => Q i (x i w) :=
  fun hx => Ultrafilter.Series.World.supplies_pull.mp hx
theorem _root_.Ultrafilter.Series.World.supplies_sup :
    W.SuppliesAtCut c (P₁ ⊔ Q) x ↔
      W.SuppliesAtCut c P₁ x ∧ W.SuppliesAtCut c Q x :=
  by simp [Ultrafilter.Series.World.SuppliesAtCut, Cone.Sector.Probe.focus_sup _ _ _ c.le]
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.supplies_finset_sup {S : Finset Q}
    (hx : W.SuppliesAtCut c ⊥ x) :
    W.SuppliesAtCut c (S.sup x') x ↔ ∀ i ∈ S, W.SuppliesAtCut c (x' i) x := by
  induction S using Finset.induction_on
  all_goals simp_all [Ultrafilter.Series.World.supplies_sup]
abbrev _root_.Angle.jetsOutput : Angle → Beal.Cut := fun a => .mk a.all a.mid a.mid_le
variable {b} {P : Nat.Primes.Prism p K} (T : L.Frame P b) {s f g k a}
  {W₁ : L.World} {x₁ y : W₁.Val T.X}
def _root_.Ultrafilter.Series.Frame.etaVal (W : L.World) : p.jetsSlot K → W.Val T.X :=
  fun s i _ => T.C.rep (P.eta s) i
def _root_.Ultrafilter.Series.Frame.supply_eta {A}
    (hx : W₁.SuppliesAtCut f (T.C.star (P.eta s) A) x₁) :=
  hx.image
theorem _root_.Ultrafilter.Series.Frame.correct (hs : s.1 ≤ b.shifts) (hx : W₁.Has
    (T.jet g s 1 f).raw x₁) : ∃ x' e,
          W₁.Has (T.F g f).raw x' ∧
            W₁.Has (Plane.probeTap 0 : g.Probe L _) e ∧ x₁ = x' + T.etaVal W₁ s * e := by
  rw [T.one_eq_ker.infer1 hs] at hx
  exact (Ultrafilter.Series.World.has_transfer.mp hx).elim fun e ⟨h, hx⟩ =>
    .intro _ <| .intro e ⟨hx, h, sub_add_cancel.infer2 |>.symm⟩
theorem _root_.Ultrafilter.Series.Frame.gate_F :
    a.Gate f g k →
      W₁.Has (T.F a.left f).raw x₁ →
        W₁.Has (T.F a.right g).raw y →
          W₁.SuppliesAtCut (Angle.jetsOutput a) (T.F a.mid k) (x₁ * y) :=
  T.gate.infer1
theorem _root_.Ultrafilter.Series.Frame.mul_expand {d x' y' e z} :
    x₁ = x' + d * e → y = y' + d * z → x₁ * y = x' * y' + d * (e * y + x' * z) :=
  by grind
theorem _root_.Ultrafilter.Series.Frame.gate_one :
    s.1 ≤ b.shifts →
      a.Gate f g k →
        W₁.Has (T.jet a.left s 1 f).raw x₁ →
          W₁.Has (T.jet a.right s 1 g).raw y →
            W₁.SuppliesAtCut (Angle.jetsOutput a) (T.jet a.mid s 1 k) (x₁ * y) :=
                fun hs h hx hy => by
              let ⟨x', e, ⟨hx', he, ex⟩⟩ := T.correct hs hx
              let ⟨y', z, ⟨hy', hz, ey⟩⟩ := T.correct hs hy
              rw [T.mul_expand ex ey]
              refine T.gate_F h hx' hy' |>.mono (T.jet_le _ _ _ _) |>.add (T.supply_eta ?_)
              rw [T.kill_one.infer1 hs]
              have hh := hy.mono Ultrafilter.Series.BProbe.floor.infer1
              have := hx'.mono Ultrafilter.Series.BProbe.floor.infer1
              exact
                Ultrafilter.Series.World.SuppliesAtCut.add
                  (Ultrafilter.Series.World.supplies_bot.mpr
                    (Ultrafilter.Series.World.has_tap.mpr
                      ⟨(he.typed.mono a.left_le).mul (hh.typed.mono a.right_le),
                        Ultrafilter.Series.World.has_tap.mp he |>.2.mul
                          (Ultrafilter.Series.World.has_tap.mp hh)⟩))
                  (Ultrafilter.Series.World.supplies_bot.mpr
                    (Ultrafilter.Series.World.has_tap.mpr
                      ⟨(this.typed.mono a.left_le).mul (hz.typed.mono a.right_le),
                        Ultrafilter.Series.World.has_tap.mp this |>.2.mul
                          (Ultrafilter.Series.World.has_tap.mp hz)⟩))
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {α : Type*} {S : Finset α} {I} {b : Nat.Primes.Budget p} {P : p.Prism K}
  (T : L.Frame P b) {m j} (hu : ‖(NumberField.discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts)
  (hj₀ : 1 ≤ j) (hj : j ≤ 2)
noncomputable instance : DistribLattice b.Strip := ⟨fun _ _ _ _ => le_sup_inf⟩
include hu hm hj₀ hj
theorem _root_.Ultrafilter.Series.Frame.additive_unram I g :
    ((T.joint I j Finset.univ fun σ => (m, σ)) g).cap = ∑ σ, (T.jet I (m, σ) j g).cap := by
  let : LinearOrder <| K →+* ℂ_[p] := IsWellOrder.linearOrder WellOrderingRel
  let ⟨D, hd⟩ := g.exists_on
  have : (P.contacts Finset.univ fun σ => (m, σ)) = 0
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
  rw [Nat.Primes.Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ)]
  simp
  rw [T.cap_joint I (by omega)
      (show Function.Injective.infer1 from fun _ _ => congrArg Prod.snd).injOn hj₀ hj,
    this, MulZeroClass.mul_zero, MulZeroClass.mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ←
    Finset.sum_const]
  exact rfl.sum_congr fun σ _ => T.cap_jet I hm hj g |>.symm
  simp_all
  use hd, fun r hr => mul_nonneg (D.mem_pos hr) g.nonneg.infer1
theorem _root_.Ultrafilter.Series.Frame.joint_unram I g :
    T.joint I j Finset.univ (fun σ => (m, σ)) g = T.block I m j g := LE.le.eq_of_cap_le
        (Finset.sup_le fun σ _ => T.jet_le_block.infer3.infer1) (by simp
        [T.additive_unram hu hm hj₀ hj, T.cap_block I hm <| hj.trans b.big,
        T.cap_jet I (s := (m, _)) hm hj, NumberField.Embeddings.card, mul_left_comm])
theorem _root_.Ultrafilter.Series.Frame.additive_slots (σ : α → K →+* ℂ_[p]) (g : α → b.Strip)
    (A : α → _) (hle : ∀ i ∈ S, A i ≤ T.jet I (m, σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  let F j := S.filter (σ · = j)
  have : Finset.univ.biUnion F = S :=
    Finset.biUnion_filter_eq_of_maps_to fun i _ => Finset.mem_univ.infer1
  rw [this.symm, Finset.sup_biUnion, this, ← S.sum_fiberwise σ]
  let := fun z => T.jet I (m, z) j (S.sup g)
  have hle' z : (F z).sup A ≤ this z
  exact Finset.sup_le fun i hi => by
    let ⟨hi2, rfl⟩ := Finset.mem_filter.mp hi
    exact Trans.trans (hle i hi2) (T.jet_mono I _ _ hi2.le_sup)
  trans ∑ z, ((F z).sup A).cap
  apply le_antisymm
  simpa using Finset.univ.defect_finset_sup (fun z => (F z).sup A) fun _ => ⊥
  rw [← sub_le_sub_iff_left]
  calc
    _ ≤ (Finset.univ.sup this).defect _ := le_sup_left.cap_mono.sub_le_sub_right _
    _ ≤ _ := Finset.defect_finset_sup.infer3
    _ = _ := by
      erw [T.additive_unram hu hm hj₀ hj, Finset.sum_sub_distrib.infer2.symm]
      exact rfl.sum_congr fun i hi => LE.le.bProbeDefect_of_ge (hle' i)
  congr with z
  have hd : (F z : Set α).Pairwise fun i k => Disjoint (g i) (g k)
  grind [Set.Pairwise]
  change _ = ∑ i ∈ F z, (A i).cap
  refine (F z).induction_on' (by simp) fun i s hi hs h ih => ?_
  rw [h.sum_insert, Finset.sup_insert,
    T.cap_split I (Finset.disjoint_sup_right.mpr fun a ha => hd hi (hs ha) (by grind))
      (Trans.trans (hle i (Finset.mem_filter.mp hi)) (T.jet_le _ _ _ _))
      (Finset.sup_le fun a ha =>
        Trans.trans (Trans.trans (hle a (Finset.mem_filter.mp (hs ha))) (T.jet_le _ _ _ _))
          (T.F_mono I ha.le_sup)),
    ih]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ} {L : v.ScaledModel κ}
  {P : v.resPrime.Prism K} {b} {W : L.series.World} {T : L.series.Frame P b} {x y}
  (v₁ : FinPlace K)
def _root_.FinPlace.jetsEmb : Gal(K/ℚ) → K →+* ℂ_[v₁.resPrime] := fun τ =>
  (Algebra.algebraMap ..).comp (v₁.embedding.comp τ.symm.toRingHom)
theorem _root_.Jets.emb_apply τ x : FinPlace.jetsEmb v₁ τ x = v₁.embedding (τ⁻¹ x) :=
  rfl
def _root_.Ultrafilter.Series.Frame.Realized (F : L.series.Frame P b) :=
  ∀ {n},
    n ≤ b.shifts →
      ∀ τ g {W} c x,
        W.Typed c.I x →
          W.At 0 x →
            (W.Has ((F.ghost (n, v.jetsEmb τ) c.J g).raw.focus c.I 0)
                (fun i w => F.literal i ((Nat.modO _) (x i w))) ↔
              L.RealizesProfile W c (fun ξ₁ => g (ξ₁ / (κ * v.resPrime.val ^ n))) (τ⁻¹ • x))
def _root_.FinPlace.Available P :=
  ∀ {κ} (L : v₁.ScaledModel κ), 0 < κ → ∀ b, ∃ F : L.series.Frame P b, F.Realized
def _root_.Jets.Lower K [Field K] [NumberField K] :=
  ∀ v : FinPlace K, ∃ P, v.Available P
theorem _root_.Jets.exists_budget p E s n :
    ∃ b : Nat.Primes.Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt <| _ * Max.max .. / Real.log p.val

  rw [div_lt_iff₀ <| Nat.prime_log_pos p] at hd
  use ⟨_, one_pos.lt_max_of_lt_right, s, _, ?_, d, ?_, hd.le, dvd_mul_right.infer1 (2 + n + d)⟩,
    le_max_left.infer2, le_rfl
  all_goals
    apply
      le_trans.infer1
        (Nat.le_mul_of_pos_left.infer1 (mul_pos p.prop.pos.pow_pos.infer1 d.factorial_pos))
    omega
structure _root_.Ultrafilter.Series.Frame.Ready (T : L.series.Frame P b) where
  pos : 0 < κ
  real : T.Realized
theorem _root_.FinPlace.ScaledModel.jetsAvailable (h : v.Available P) (L : v.ScaledModel κ)
    (hk : 0 < κ) E s n :
    ∃ (b : v.resPrime.Budget) (T : L.series.Frame P b),
      T.Ready ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b⟩ := Jets.exists_budget ..
  let := h L hk b
  tauto
variable (v)
theorem _root_.FinPlace.emb_norm τ x : ‖FinPlace.jetsEmb v τ x‖ = v.abv (τ⁻¹ x) := by
  simp [Jets.emb_apply]
theorem _root_.FinPlace.discr_norm : ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using v.emb_norm 1 discr.infer1
theorem _root_.FinPlace.emb_inj : v.jetsEmb.Injective := fun σ τ h => by
  rw [inv_inj.symm]
  ext x
  exact (v.jetsEmb 1).injective <| DFunLike.congr_fun h x
def _root_.FinPlace.emb_surj [IsGalois ℚ K] :=
    (Fintype.bijective_iff_injective_and_card.infer1.mpr ⟨v.emb_inj, by rw
    [Embeddings.card, Nat.card_eq_fintype_card.symm, IsGalois.card_aut_eq_finrank]⟩).surjective
variable {c A v} (T)
def _root_.Ultrafilter.Series.Frame.global i :=
  (T.literal i).comp Nat.modO.infer1
def _root_.Ultrafilter.Series.Frame.push (W : L.series.World) :
    W.Val (𝓞 K) →+* W.Val T.X
    where
  toFun x i w := T.global i <| x i w
  map_zero' := funext fun i => funext fun _ => map_zero.infer1
  map_one' := funext fun i => funext fun _ => map_one.infer1
  map_mul' _ _ := funext fun i => funext fun _ => map_mul.infer3
  map_add' _ _ := funext fun i => funext fun _ => map_add ..
theorem _root_.Ultrafilter.Series.Frame.push_smul x a :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul T.global.infer1 ..
variable {T}
theorem _root_.NumberField.RingOfIntegers.supply_smul (h : A.Stable)
    (hx : W.SuppliesAtCut c A (T.push W x)) (a : 𝓞 K) :
    W.SuppliesAtCut c A <| T.push W <| a • x := by
  rw [Ultrafilter.Series.Frame.push_smul]
  exact (hx.mono h.infer1).image
theorem _root_.Ultrafilter.Series.World.Known.supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x) (hx :
    W.SuppliesAtCut c A (T.push W x)) : W.SuppliesAtCut c (A.pull T.lit) fun i w => Nat.modO _
    <| x i w := Ultrafilter.Series.World.supplies_pull.mpr
    ⟨Ultrafilter.Series.World.supplies_bot.mpr
        (Ultrafilter.Series.World.has_tap.mpr <| .intro ht.map.infer1 hf.map.infer1),
      hx⟩
def _root_.FinPlace.jetsFreq (κ : ℝ) m :=
  κ * v₁.resPrime.val ^ m
theorem _root_.Jets.freq_zero : v.jetsFreq κ 0 = κ := by simp [FinPlace.jetsFreq]
section
variable (hk : 0 < κ)
include hk
theorem _root_.LT.lt.freq_pos {m} : 0 < v.jetsFreq κ m :=
  hk.mul_pos ((pow_pos (one_pos.trans Nat.prime_one_lt.infer1)) _)
theorem _root_.LT.lt.scaled_win m (g : b.Strip) : Function.Window 0 (g <| · / v.jetsFreq κ m) :=
  by simpa [div_eq_inv_mul, Function.comp_def] using g.win.dilate (inv_pos.mpr hk.freq_pos)
end
section
variable (h : T.Ready) {m τ g f} [Profiles] (hm : m ≤ b.shifts)
include h
include hm
theorem _root_.Ultrafilter.Series.Frame.Ready.of_realizesProfile :
    L.RealizesProfile W c f (τ⁻¹ • x) →
      f.Window 0 →
        (∀ r, 0 < r → g r ≤ f (v.jetsFreq κ m * r)) →
          W.SuppliesAtCut c ((T.jet c.J (m, v.jetsEmb τ) 1) g) (T.push W x) := by
  intro hx hw le
  rw [T.one_eq_ghost c.J hm]
  exact ((h.real hm) _ _) _ _ hx.untwist.1 hx.untwist.2 |>.mpr
      <| hx.mono hw.toRadial h.pos.scaled_win.infer2.toRadial <| fun r hr => (le _
      (hr.div_pos h.pos.freq_pos)).trans (by rw [h.pos.freq_pos.ne'.mul_div_cancel₀])
theorem _root_.Ultrafilter.Series.Frame.Ready.realizesProfile_iff τ (hf : f.Window 0)
    (eq : ∀ r, 0 < r → g r = f (v.jetsFreq κ m * r)) :
    L.RealizesProfile W c f (τ⁻¹ • x) ↔
      W.Typed c.I x ∧
        W.At 0 x ∧ W.SuppliesAtCut c ((T.jet c.J (m, v.jetsEmb τ) 1) g) (T.push W x) := by
  use fun hx => ⟨hx.untwist.1, hx.untwist.2, h.of_realizesProfile hm hx hf <| by simp_all⟩
  intro ⟨ht, ha, hx⟩
  rw [T.one_eq_ghost c.J hm] at hx
  exact ((h.real hm) _ _) _ _ ht ha hx |>.mono h.pos.scaled_win.infer2.toRadial hf.toRadial fun r
      hr => by erw [eq.infer1
    (hr.div_pos h.pos.freq_pos), h.pos.freq_pos.ne'.mul_div_cancel₀]
end
variable {q t l u : ℝ} {D} {a : Angle} {p} {b₁ : Nat.Primes.Budget p} {g₁ f₁ f' : b₁.Strip}
  (a₁ : Angle)
def _root_.Nat.Primes.Budget.Strip.Wants (g : b₁.Strip) q (D : Band) t :=
  g.Ceil t ∧ ∀ r, 0 < r → q * r ∉ D → g r = 0
def _root_.Nat.Primes.Budget.stripLeaf (b : p.Budget) (hq : 0 < q) (a : Angle) D t :=
  b.stripClip _ (((a.leaf D).window_up 0 t).dilate hq)
theorem _root_.Angle.stripRatio_pos : 0 < (1 - a₁.η) / 2 := by linarith [a₁.small]
def _root_.Angle.Lit (f : b₁.Strip) q (D : Band) t :=
  ∀ {r r'},
    0 < r →
      q * r ∈ D →
        r' ∈ Set.Icc (((1 - a₁.η) / 2) * r) ((1 + a₁.η) / 2 * r) →
          Min.min (r * (((1 - a₁.η) / 2) * t)) b₁.energy ≤ r' * f r'
theorem _root_.LE.le.lit_leaf (hq : 0 < q) : 0 ≤ t → a.Lit (b₁.stripLeaf hq a D t) q D t := by
  intro ht r r' hr hd h
  have := Trans.trans (a.stripRatio_pos.mul_pos hr) h.1
  simpa [Function.comp_apply, Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip,
    ite_eq_left this,
    (a.leaf D).up_of_mem _ _ <| by
        constructor
        exact
          Trans.trans (hd.1.mul_le_mul_of_nonneg_left a.stripRatio_pos.le)
            (Trans.trans mul_left_comm.infer3 (h.1.mul_le_mul_of_nonneg_left hq.le))
        apply (h.2.mul_le_mul_of_nonneg_left hq.le).trans_lt
        simpa [mul_left_comm] using hd.2.mul_lt_mul_of_pos_left <| by linarith [a.pos],
    ht.max_eq_right, mul_min_of_nonneg.infer2 this.le, this.ne'.mul_div_cancel₀, mul_left_comm r,
    mul_assoc.infer3.symm] using min_le_min (h.1.mul_le_mul_of_nonneg_right ht) le_rfl
theorem _root_.Nat.Primes.Budget.Strip.Wants.gate :
    g₁.Wants q D t →
      t ≤ (1 - a.η) / 2 * (l + u) → a.Lit f₁ q D l → a.Lit f' q D u → a.Gate f₁ f' g₁ :=
          fun hg ht hl hu r₁ r₂ r hr _ h₁ h₂ => by
        have n₁ : 0 ≤ r₁ * f₁ r₁ :=
          mul_nonneg ((a.stripRatio_pos.mul_pos hr).trans_le h₁.1) f₁.nonneg.infer1
        have : 0 ≤ r₂ * f' r₂ := mul_nonneg ((a.stripRatio_pos.mul_pos hr).trans_le h₂.1)
            f'.nonneg.infer1
        by_cases hd : q * r ∈ D
        have := mul_le_mul_of_nonneg_left ((hg.1 r hr).trans ht) hr.le
        grind [hl hr hd h₁, hu hr hd h₂, g₁.low hr]
        simpa [hg.2 r hr hd] using n₁.add_nonneg this
section
variable [Profiles] (h : T.Ready) {m} {τ : Gal(K/ℚ)} {g : b.Strip}
include h
theorem _root_.Ultrafilter.Series.Frame.Ready.leaf {I} :
    m ≤ b.shifts →
      L.RealizesProfile W (Cone.Sector.cutFull I) ((a.leaf D).up 0 t) (τ⁻¹ • x) →
        W.Has
          (T.jet I (m, FinPlace.jetsEmb v τ) 1 <|
              Nat.Primes.Budget.stripLeaf b (LT.lt.freq_pos (v := v) (m := m) h.pos) a D t).raw
          (T.push W x) :=
  fun hm hx =>
  Ultrafilter.Series.World.supplies_full.mp <|
    h.of_realizesProfile hm hx (a.leaf D |>.window_up ..) fun r hr => by
      grind [Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip]
theorem _root_.Ultrafilter.Series.Frame.Ready.mul_two : m ≤ b.shifts →
    (L.RealizesProfile W a.left.cutFull ((a.leaf D).up 0 l) <| τ⁻¹ • x) →
    (L.RealizesProfile W a.right.cutFull ((a.leaf D).up 0 u) <| τ⁻¹ • y) → 0 ≤ l → 0 ≤ u → g.Wants
    (v.jetsFreq κ m) D t → t ≤ (1 - a.η) / 2 * Min.min l u → W.SuppliesAtCut a.cut ((T.jet a.mid
    (m, v.jetsEmb τ) 2) g) (T.push W (x * y)) :=
  by
  intro hm hx hy hl hu hg ht
  simp_all [mul_min_of_nonneg _ _ a.stripRatio_pos.le]
  have : a.Lit ⊥ _ D 0
  intro
  simp
  let hy := h.leaf hm hy
  let ⟨x', e, ⟨hx', he, ex⟩⟩ := T.correct hm (h.leaf hm hx)
  let ⟨y', z, ⟨hy', hz, ey⟩⟩ := T.correct hm hy
  refine
    T.mul_expand ex ey ▸
      ((T.gate_F (hg.gate (by linarith) hl.lit_leaf.infer1 this) hx' <| by
                simpa using hy'.mono Ultrafilter.Series.BProbe.floor.infer1).mono
            ((T.jet_le _ _) _ _)).add
        (T.supply_eta ?_)
  rw [Ultrafilter.Series.Frame.cancel]
  refine
    (T.gate_one hm (hg.gate (by linarith) this hu.lit_leaf.infer1) (by simp_all) hy).add
      (T.gate_F (hg.gate (by linarith) hl.lit_leaf.infer1 this) hx' ?_ |>.mono
        (T.jet_le _ _ _ _))
  simp_all
theorem _root_.Ultrafilter.Series.Frame.Ready.feeds (hm : m ≤ b.shifts) {c s} :
    L.Feeds W c s t x →
      g.Wants (v.jetsFreq κ m) s.band t →
        W.SuppliesAtCut c ((T.jet c.J (m, v.jetsEmb s.σ) 2) g) (T.push W x) := fun hx hg => by
          induction hx with
          | @exact c _ _ _ hx =>
            exact
              (hx.send_exact (T.global · |>.toAddMonoidHom)).mono
                (c.le.focus_mono (T.ceil_jet _ _ _ hg.1))
          | add _ _ ih jh => simp_all; exact ih.add jh
          | smul _ z ih => exact z.supply_smul (T.stable_jet _ _ _ _) (ih hg)
          | @mul a s t u x y ht hx
            hy =>
            have := le_trans (mul_nonneg (by norm_num) hg.1.nonneg) ht
            apply h.mul_two hm hx hy this this hg
            simp
            nlinarith [a.small]
end
variable {f}
theorem _root_.LE.le.supply_of_cool {B t} :
    0 ≤ t →
      W.HasTapMod c t 0 x →
        W.SuppliesAtCut c B (T.push W x) →
          A.cool t ≤ B.cool t → W.SuppliesAtCut c A (T.push W x) := fun ht basal hx hle => by
            apply
              c.le.focus_mono
                (le_sup_left.trans
                  (by rwa [← A.shift_cool ht, ← B.shift_cool ht,
                      Cone.Sector.Probe.shift_le_shift_iff] :
                    _ ≤ B.raw ⊔ _))
            simp [Cone.Sector.Probe.focus_sup _ _ _ c.le]
            use hx, basal.send_exact (T.global · |>.toAddMonoidHom)
theorem _root_.FinPlace.ScaledModel.frame_one (av : v.Available P) (L : v.ScaledModel κ) (hk : 0
    < κ) (hf : Function.Window 0 f) : ∃ (b : v.resPrime.Budget) (T : L.series.Frame P b) (g :
    b.Strip),
          T.Ready ∧ 1 ≤ b.shifts ∧ ∀ r, 0 < r → g r = f (v.jetsFreq κ 1 * r) := by
  have := hf.dilate <| hk.freq_pos (v := v) (m := 1)
  let ⟨M, hM⟩ := this.bdd
  let ⟨u, high⟩ := this.band.upper
  obtain ⟨b, T, hr, he, hs⟩ := L.jetsAvailable av hk _ 1 0
  use b, T, b.stripClip.infer1 this, hr, hs, fun r h => ?_
  simp only [Nat.Primes.Budget.stripClip, h]
  apply min_eq_left <| h.le_div_iff₀'.mpr ?_
  by_contra! hgt
  have hu := high <| .intro h (b.pos.trans hgt).ne'.right_ne_zero_of_mul
  exact hgt.not_ge <| Trans.trans (mul_le_mul hu (hM _ h) (this.le h) (h.le.trans hu)) he
theorem _root_.Jets.freq_step κ r :
    v₁.resPrime.val * (v₁.jetsFreq κ 0 * r) = v₁.jetsFreq κ 1 * r := by grind [FinPlace.jetsFreq]
theorem _root_.LT.lt.step_threshold :
    0 < κ → v.jetsFreq κ 1 * c * A ≤ κ * q → c * A ≤ q / v.resPrime.val := by
  intro hk h
  simpa [le_div_iff₀' NumberTheory.prime_pos.infer1] using hk.le_of_mul_le_mul_left <| by rwa
      [FinPlace.jetsFreq, pow_one, mul_assoc, mul_assoc] at h
variable [IsGalois ℚ K]
def _root_.FinPlace.jetsTwist (v : FinPlace K) τ :=
  τ * v.bealFrob⁻¹
theorem _root_.Ultrafilter.Series.Frame.jet_twist (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    I τ {j} (hj : j ≤ 2) {g} : (g.Low <| j * v.resPrime.jetsThreshold 1) → T.jet I (1, v.jetsEmb
        (v.jetsTwist τ)) 1 g ≤ T.jet I (0, v.jetsEmb τ) j g :=
  by
  intro low
  have : ∀ x : 𝓞 K, v.abv (v.bealFrob x - x ^ v.resPrime.val) < 1
  let ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - x ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  use σ, fun x => (v.abv_lt_one_iff <| σ • x - x ^ v.resPrime.val).mpr ?_
  have h := hσ x
  rwa [v.under_int, Int.card_ideal_quot] at h
  rw [T.jet_eq_ker I Nat.zero_le.infer1 hj]
  refine T.C.le_ker.mpr ⟨T.jet_le _ _ _ _, ?_⟩
  rw [T.one_scalar I hs <| by simpa using pow_ne_zero.infer1 (P.ev_eta_ne (by simp)),
    P.w_pow,
    (by
      rw [Nat.Primes.Prism.w,
        P.contact_frob (v.discr_norm.trans hu) 0 _ _ <|
          fun x => by
            simpa using!
            (v.emb_norm 1 (v.bealFrob _ - _ ^ v.resPrime.val)).trans_lt (this (τ⁻¹ • x)),
        «Local».norm_p, Real.log_inv, neg_neg]
      rfl : P.w .. = Nat.Primes.jetsThreshold.infer2),
    low.tilt_eq_bot, Ultrafilter.Series.Frame.jet_bot]
variable [Profiles]
theorem _root_.Jets.Lower.realizesProfile_frob_iff (lower : Jets.Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hf : Function.Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile W c (fun ξ₁ => f (v.resPrime.val * ξ₁)) x ↔
      L.RealizesProfile W c f (FinPlace.bealFrob v • x) := by
  let ⟨P, av⟩ := lower v
  let ⟨b, T, ⟨g, ⟨h, hs, hg⟩⟩⟩ := FinPlace.ScaledModel.frame_one av L hk hf
  have twist :=
    T.jet_twist hu hs c.J 1 (j := 1) (of_decide_eq_true rfl) <|
      fun r hr => by
        rw [hg.infer1 hr, Nat.cast_one, one_mul, Nat.Primes.jetsThreshold, pow_one]
        exact hk.step_threshold <| low.infer1 <| mul_pos hk.freq_pos hr
  have :=
    h.realizesProfile_iff (c := c) (x := x) Nat.zero_le.infer1 1
        (hf.dilate (NumberTheory.prime_pos v.resPrime)) <|
      fun r hr => by rw [Function.comp_apply, Jets.freq_step, hg.infer1 hr]
  rw [← twist.eq_of_cap_le (by rw [T.cap_one c.J Nat.zero_le.infer1, T.cap_one c.J hs]), ←
    h.realizesProfile_iff hs _ hf hg] at this
  simpa [FinPlace.jetsTwist, Function.comp_def, one_smul Gal(K/ℚ) x] using! this
end
  -- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
open NumberField TensorProduct
variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]
def _root_.Jets.Over :=
  A ⊗[ℤ] 𝓞 K
deriving CommRing
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B) {n : ℕ}
  (hn : (n : A) = 0) {K A}
def _root_.Jets.Over.l : A →+* Jets.Over K A :=
  Algebra.algebraMap A <| A ⊗[ℤ] _
def _root_.Jets.Over.r : 𝓞 K →+* Jets.Over K A :=
  Algebra.TensorProduct.includeRight.toRingHom
abbrev _root_.Jets.Over.Ix (K : Type) [Field K] [NumberField K] :=
  Fin <| Module.finrank ℚ K
def _root_.Jets.Over.basis K [Field K] [NumberField K] : Module.Basis (Jets.Over.Ix K) ℤ <| 𝓞 K :=
  Module.finBasis .. |>.reindex (finCongr (RingOfIntegers.rank K))
def _root_.Jets.Over.equiv : Jets.Over K A ≃+ (Jets.Over.Ix K → A) :=
  Jets.Over.basis K |>.baseChange A |>.equivFun.toAddEquiv
def _root_.Jets.Over.Ix.overProj (i : Jets.Over.Ix K) :=
  (Pi.evalAddMonoidHom A i).comp Jets.Over.equiv.toAddMonoidHom
instance [Finite A] : Finite (Jets.Over K A) :=
  Finite.of_equiv.infer1 Jets.Over.equiv.symm.toEquiv
lemma _root_.Jets.Over.proj_l_mul i a (x : Jets.Over K A) :
    Jets.Over.Ix.overProj i (Jets.Over.l a * x) = a * Jets.Over.Ix.overProj i x := by
  unfold Jets.Over at x
  change (Jets.Over.basis K |>.baseChange A).repr (Algebra.algebraMap.infer2 a * x) i = _
  rw [_root_.Algebra.smul_def.infer2.symm, map_smul]
  rfl
lemma _root_.Jets.Over.sum (x : Jets.Over K A) :
    ∑ i, Jets.Over.l (i.overProj x) * Jets.Over.r (Jets.Over.basis K i) = x := by
  refine
    Eq.trans (rfl.sum_congr fun i _ => ?_) <| Jets.Over.basis.infer1 |>.baseChange A |>.sum_repr x
  simp
  exact (_root_.Algebra.smul_def.infer1 <| 1 ⊗ₜ[ℤ] _).symm
lemma _root_.Jets.Over.proj_mul_left i (x : Jets.Over K A) y :
    i.overProj (x * y) =
      ∑ j, j.overProj y * Jets.Over.Ix.overProj i (x * Jets.Over.r (Jets.Over.basis K j)) := by
  conv_lhs => rw [y.sum.symm, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, Jets.Over.proj_l_mul]
def _root_.RingHom.overPair : A ⊗[ℤ] 𝓞 K →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ => Commute.all.infer2).toRingHom
lemma _root_.Jets.Over.pair_l x : f.overPair g (Algebra.algebraMap A _ x) = f x := by
  change _ * g 1 = _
  simp
lemma _root_.Jets.Over.pair_r x : f.overPair g (Algebra.TensorProduct.includeRight x) = g x := by
  change _ * g x = _
  simp
def _root_.Eq.overLiteral : n.ModO K →+* Jets.Over K A := Jets.Over.r.modOLift <| by simp
    [← map_natCast Jets.Over.l, hn]
end
noncomputable section
variable {p K} [Field K] [NumberField K]
section
open NumberField
abbrev _root_.Nat.Primes.Branch (p : Nat.Primes) (K : Type) [Field K] :=
  K →+* ℂ_[p]
variable (σ : Nat.Primes.Branch p K)
lemma _root_.Nat.Primes.Branch.branch_norm (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  simpa only [← Nat.abv_ofHom p] using RingHom.ofHom .. |>.val.abv_le_one x
def _root_.Nat.Primes.Branch.restriction : 𝓞 K →+* ℂ_[p] :=
  σ.comp (Algebra.algebraMap ..)
variable (p K) in
def _root_.Nat.Primes.arithBasis : Module.Basis (p.Branch K) ℤ (𝓞 K) :=
  Module.finBasis .. |>.reindex
    (Fintype.equivFinOfCardEq <| by simp [RingOfIntegers.rank, NumberField.Embeddings.card]).symm
variable (p K) in
def _root_.Nat.Primes.evaluation :=
  Matrix.of fun σ τ : p.Branch K => σ (p.arithBasis K τ)
section
variable [DecidableEq (p.Branch K)]
lemma _root_.Nat.Primes.Fontaine.branch_det : (p.evaluation K).det ^ 2 = discr K := by
  have :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ _
      ((Nat.Primes.arithBasis ..).localizationLocalization ℚ nonZeroDivisors.infer1 K)
      (RingHom.equivRatAlgHom K ℂ_[p])
  simp [Algebra.discr_localizationLocalization, discr_eq_discr] at this
  rw [Matrix.det_transpose.infer1.symm, this]
  congr
  simp
  rfl
lemma _root_.Nat.Primes.Fontaine.branch_det_ne : (p.evaluation K).det ≠ 0 := fun _ => by
  have : (p.evaluation K).det ^ 2 = 0 := by simp_all
  rw [Nat.Primes.Fontaine.branch_det] at this
  exact discr_ne_zero K <| by simp_all
end
lemma _root_.Eq.unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1) {σ τ : p.Branch K}
    (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  let : Matrix.infer2 p.OC := fun i j =>
    .mk _ <| Nat.Primes.Branch.branch_norm i (p.arithBasis K j)
  by_contra hn
  apply ((by
            rw [«Local».isUnit_iff_norm, ← sq_eq_sq₀ norm_nonneg.infer1 zero_le_one, one_pow]
            change ‖Algebra.algebraMap.infer1 ℂ_[p] <| this.det‖ ^ 2 = 1
            rw [RingHom.map_det, norm_pow.infer2.symm]
            exact Trans.trans (congrArg.infer1 Nat.Primes.Fontaine.branch_det) hd :
            IsUnit this.det).map IsLocalRing.residue.infer1).ne_zero
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hn <| funext fun j => ?_
  change IsLocalRing.residue _ _ = IsLocalRing.residue _ _
  rw [sub_eq_zero.symm, map_sub.infer3.symm, IsLocalRing.residue_eq_zero_iff,
    «Local».mem_maximalIdeal_iff_norm]
  tauto
open TensorProduct
variable (F : p.Fontaine)
variable (K) in
abbrev _root_.Nat.Primes.Fontaine.R :=
  F.A ⊗[ℤ] 𝓞 K
variable (K) in
def _root_.Nat.Primes.Fontaine.incl :=
  Algebra.algebraMap F.A <| F.R K
variable (K) in
def _root_.Nat.Primes.Fontaine.const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom
def _root_.Nat.Primes.Fontaine.ev : ℕ → p.Branch K → F.R K →+* ℂ_[p] := fun s σ =>
  RingHom.overPair (F.atShift s) σ.restriction
lemma _root_.Nat.Primes.Fontaine.ev_incl s σ x : F.ev s σ (F.incl K x) = F.atShift s x :=
  Jets.Over.pair_l ..
lemma _root_.Nat.Primes.Fontaine.ev_const s σ x : F.ev s σ (F.const K x) = σ x :=
  Jets.Over.pair_r ..
variable (s) (σ₁ : p.Branch K)
lemma _root_.Nat.Primes.Fontaine.norm_ev_le x : ‖F.ev s σ₁ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn
  rename_i a b
  change ‖_ * σ₁ b‖ ≤ 1
  simp
  exact mul_le_one₀ F.norm_atShift_le.infer2 norm_nonneg.infer1 Nat.Primes.Branch.branch_norm.infer2
  rename_i hx hy
  simpa using Trans.trans IsUltrametricDist.norm_add_le_max.infer2 (hx.max_le hy)
lemma _root_.Nat.Primes.Fontaine.norm_ev_le_of_dvd {x y} :
    x ∣ y → ‖F.ev s σ₁ y‖ ≤ ‖F.ev s σ₁ x‖ := by
  rintro ⟨_, rfl⟩
  simp [mul_le_of_le_one_right.infer1 F.norm_ev_le.infer3]
variable (K) in
def _root_.Nat.Primes.Fontaine.basis : Module.Basis (p.Branch K) F.A (F.R K) :=
  Nat.Primes.arithBasis .. |>.baseChange F.A
lemma _root_.Nat.Primes.Fontaine.basis_apply τ :
    F.basis K τ = F.const K (p.arithBasis K τ) :=
  Module.Basis.baseChange_apply ..
open Matrix
lemma _root_.Nat.Primes.Fontaine.ev_repr x :
    p.evaluation K *ᵥ fun j => F.atShift s <| F.basis K |>.repr x j =
      (F.ev s · x) := by
  funext
  conv_rhs => rw [← F.basis K |>.sum_repr x, map_sum]
  exact rfl.sum_congr fun j _ => by
    rw [_root_.Algebra.smul_def.infer1 <| F.basis K j]
    change _ = F.ev.infer2 (F.incl K _ * _)
    rw [map_mul, Nat.Primes.Fontaine.ev_incl, Nat.Primes.Fontaine.basis_apply,
      Nat.Primes.Fontaine.ev_const, mul_comm]
    rfl
variable (x : F.R K)
attribute [simp] Jets.freq_zero Nat.Primes.Fontaine.ev_incl Nat.Primes.Fontaine.ev_const
lemma _root_.Nat.Primes.Fontaine.shift_norm :
    F.atShift s (Algebra.norm F.A x) = ∏ σ, F.ev s σ x := by
  let := Algebra.leftMulMatrix (F.basis K) x
  rw [Algebra.norm_eq_matrix_det <| F.basis K, RingHom.map_det]
  apply mul_left_cancel₀ <| Nat.Primes.Fontaine.branch_det_ne (K := K)
  rw [Matrix.det_mul.infer2.symm,
    (by
      ext σ τ
      simp
      simpa [Matrix.mul_apply, this, Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct,
        Nat.Primes.Fontaine.basis_apply, Nat.Primes.evaluation] using
        F.ev_repr s (x * F.basis K τ) σ :
      Nat.Primes.evaluation p K * F.atShift.infer1.mapMatrix this =
        Matrix.diagonal.infer1 * Nat.Primes.evaluation p K),
    Matrix.det_mul, Matrix.det_diagonal, mul_comm]
variable (K) in
def _root_.Nat.Primes.Fontaine.xi :=
  F.incl K <| F.ξ s
def _root_.Nat.Primes.Fontaine.norm_ev_xi_succ σ :
    ‖F.ev (s + 1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.ev_incl, F.norm_succ_ξ]
lemma _root_.Nat.Primes.Fontaine.xi_dvd (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x :=
    F.basis K |>.sum_repr x ▸ Finset.dvd_sum fun τ _ => by
  rw [_root_.Algebra.smul_def.infer1 <| F.basis K τ]
  apply dvd_mul_of_dvd_left
  apply map_dvd
  exact
    F.dvd_of_atShift
      ((Matrix.mulVec_injective_of_det_ne_zero Nat.Primes.Fontaine.branch_det_ne <|
            by
            rw [F.ev_repr, Matrix.mulVec_zero]
            exact funext h :
          (fun j => F.atShift s _) = 0)
        τ)
lemma _root_.Nat.Primes.Fontaine.kernel_prod_bound {s} {σ : p.Branch K} {x} (h : F.ev s σ x = 0) :
    ∏ τ, ‖F.ev (s + 1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z, hz⟩ : _ ∣ Algebra.norm F.A x
  apply F.dvd_of_atShift
  rw [F.shift_norm]
  exact h.prod_eq_zero Finset.mem_univ.infer1
  simpa [norm_prod.infer2.symm, ← F.shift_norm, hz, Nat.Primes.Fontaine.norm_succ_ξ] using
      mul_le_of_le_one_right norm_nonneg.infer1 F.norm_atShift_le.infer2
end
open NumberField
def _root_.Nat.Primes.Branch.Match (σ τ : Nat.Primes.Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1
def _root_.Nat.Primes.Branch.Match.overlap {σ τ υ : Nat.Primes.Branch p K} (ht : σ.Match τ)
    (hu : σ.Match υ) x :=
  Trans.trans (sub_add_sub_cancel.infer2 (υ x) ▸ IsUltrametricDist.norm_add_le_max ..)
    (max_lt (ht x) <| Trans.trans norm_sub_rev.infer2 (hu x))
variable (σ : Nat.Primes.Branch p K) (F : p.Fontaine) (s : ℕ) (σ₁ τ : p.Branch K)
abbrev _root_.Nat.Primes.Branch.fontaineV :=
  (σ.ofHom p).val
def _root_.Nat.Primes.Fontaine.test x :=
  F.const K x - F.incl K (F.br s (σ₁ x))
lemma _root_.Nat.Primes.Fontaine.ev_test x : F.ev s τ (F.test s σ₁ x) = τ x - σ₁ x := by
  simp [Nat.Primes.Fontaine.test, F.br_spec.infer1 Nat.Primes.Branch.branch_norm.infer2]
lemma _root_.Nat.Primes.Fontaine.ev_succ_test x :
    F.ev (s + 1) τ (F.test s σ₁ x) = τ x - σ₁ x ^ p.val := by
  simp [Nat.Primes.Fontaine.test, F.br_succ.infer1 Nat.Primes.Branch.branch_norm.infer2]
variable [IsGalois ℚ K]
variable (K) in
lemma _root_.Nat.Primes.Fontaine.factor s :
    ∃ e : _ → _, F.xi K s = ∏ σ₁, e σ₁ ∧ ∀ σ₁, F.ev s σ₁ (e σ₁) = 0 := by
  have aux (σ₁ : p.Branch K) :
    ∃ x, F.ev s σ₁ x = 0 ∧ ∏ τ, ‖F.ev (s + 1) τ x‖ = ‖(p.val : ℂ_[p])‖
  have place {τ} (h : σ₁.Match τ) : σ₁.fontaineV = τ.fontaineV
  exact IsDedekindDomain.HeightOneSpectrum.ext
      <| Ideal.IsMaximal.eq_of_le inferInstance τ.fontaineV.isPrime.ne_top fun x hx => by
    simp [FinPlace.abv_lt_one_iff.infer2.symm] at hx ⊢
    exact
      Trans.trans (sub_add_cancel (τ x) _ ▸ IsUltrametricDist.norm_add_le_max.infer2)
        (max_lt (h x) <| by simpa using hx.pow_lt_one₀ norm_nonneg.infer1 p.prop.ne_zero)
  have sep (T : Finset { τ // ¬σ₁.Match τ }) :
    ∃ x,
      F.ev s σ₁ x = 0 ∧
        (∀ τ ∈ T, F.ev (s + 1) τ x = 1) ∧
          ∀ υ, σ₁.Match υ → ‖F.ev (s + 1) υ x‖ = σ₁.fontaineV.step⁻¹
  induction T using Finset.induction_on
  let ⟨y, hy⟩ := σ₁.fontaineV.valuation_exists_uniformizer' K
  have hy : ‖σ₁ y‖ = σ₁.fontaineV.step⁻¹
  rwa [← Nat.abv_ofHom p, zpow_neg_one.infer1.symm, FinPlace.abv_eq_step_zpow_iff]
  use F.test s σ₁ y, by rw [Nat.Primes.Fontaine.ev_test, sub_self]
  simp
  intro υ hu
  rw [Nat.Primes.Fontaine.ev_succ_test, LT.lt.norm_sub_of_lt] <;>
      simp only [← Nat.abv_ofHom p, ← place hu] <;>
    simp [hy]
  simpa using inv_pow_lt_inv_pow_of_lt σ₁.fontaineV.one_lt_step p.prop.one_lt
  rename_i τ _ _ ih
  let ⟨x, hx, hxT, hxm⟩ := ih
  obtain ⟨y, hy⟩ := by simpa [Nat.Primes.Branch.Match] using τ.property
  rw [← F.ev_succ_test s] at hy
  let := F.test s σ₁ y * F.incl K (F.br (s + 1) (F.ev (s + 1) τ (F.test s σ₁ y))⁻¹)
  let ⟨n, hn, hp'⟩ :=
    Filter.eventually_gt_atTop 0 |>.and
        (by
          refine Filter.eventually_all.mpr fun υ => Filter.eventually_all.mpr fun hu => ?_
          apply
            tendsto_pow_atTop_nhds_zero_of_lt_one norm_nonneg.infer1 ?«_».eventually
              (gt_mem_nhds (inv_pos.mpr σ₁.fontaineV.step_pos))
          apply (F.norm_ev_le_of_dvd _ _ dvd_mul_right.infer2).trans_lt
          rw [Nat.Primes.Fontaine.ev_succ_test]
          tauto :
          ∀ᶠ n in Filter.atTop,
            ∀ υ, σ₁.Match υ → ‖F.ev (s + 1) υ this‖ ^ n < σ₁.fontaineV.step⁻¹) |>.exists
  have hyt : F.ev (s + 1) τ (this ^ n) = 1
  rw [map_pow, map_mul, Nat.Primes.Fontaine.ev_incl,
    F.br_spec.infer1 <| by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hy,
    mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]
  refine ⟨x - (x - 1) * this ^ n, by simp [hx, this, Nat.Primes.Fontaine.ev_test, hn.ne'], ?_, ?_⟩
  simp_all
  intro υ hu
  rw [map_sub, LT.lt.norm_sub_of_lt, hxm _ hu]
  refine hxm _ hu ▸ (F.norm_ev_le_of_dvd _ _ dvd_mul_left.infer2).trans_lt ?_
  simpa using hp' υ hu
  obtain ⟨x, hx, hxt, hxm⟩ := sep Finset.univ
  use x, hx, F.kernel_prod_bound hx |>.antisymm ?_
  rw [←
    (by
      rw [inv_pow, FinPlace.step_pow_e, «Local».norm_p, Nat.Primes.Branch.fontaineV,
        RingHom.ofHom .. |>.property] :
      σ₁.fontaineV.step⁻¹ ^ σ₁.fontaineV.e = ‖_‖),
    ← Fintype.prod_subtype_mul_prod_subtype <| σ₁.Match]
  let := { τ // σ₁.Match τ }
  simp [hxt, fun τ : this => hxm τ τ.property]
  apply inv_pow_le_inv_pow_of_le σ₁.fontaineV.one_lt_step.le
  rw [Nat.card_eq_fintype_card.symm]
  rcases isEmpty_or_nonempty this with h | ⟨⟨τ, ht⟩⟩
  simp
  let := τ.toAlgebra
  let e := RingHom.equivRatAlgHom.infer2.trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  let := τ.fontaineV
  rw [place ht, ←
    (by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (this.asIdeal.under ℤ),
        Ideal.ramificationIdxIn_eq_ramificationIdx _ this.asIdeal Gal(K/ℚ)]
      rfl : Nat.card (this.asIdeal.inertia Gal(K/ℚ)) = this.e)]
  refine Nat.card_le_card_of_injective (fun υ => ⟨e υ.val, ?_⟩) ?_
  refine fun x => (?_ : _ ∈ this.asIdeal)
  rw [FinPlace.abv_lt_one_iff.infer2.symm, Nat.abv_ofHom]
  exact by simpa [he] using υ.property.overlap ht x
  exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  choose e he hp using aux
  obtain ⟨u, hu⟩ :=
    F.xi_dvd s _ fun σ₁ => by
      rw [map_prod]
      exact (he σ₁).prod_eq_zero Finset.mem_univ.infer1
  have := congrArg (fun x => ∏ τ, ‖F.ev (s + 1) τ x‖) hu
  simp [Finset.prod_comm, hp, Nat.Primes.Fontaine.norm_ev_xi_succ,
    Finset.prod_mul_distrib] at this
  have := mul_eq_left₀ p.normP_pos.pow_pos.infer1.ne' this.symm
  rw [norm_prod.infer2.symm, F.shift_norm.infer2.symm] at this
  have := by simpa using F.unit this |>.map (F.frob s).symm
  rw [Algebra.norm_apply, LinearMap.isUnit_iff_isUnit_det.infer1.symm,
    Module.End.isUnit_iff] at this
  let ⟨z, hz⟩ := this.2 1
  change u * z = 1 at hz
  refine
    ⟨fun σ₁ => e σ₁ * if σ₁ = Classical.ofNonempty then z else 1, ?_, fun σ₁ => by
      rw [map_mul, he, MulZeroClass.zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', hz, mul_one]
end
noncomputable section
open NumberField
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} (Z : v.ScaledModel κ)
  (b : v.resPrime.Budget)
  (s) (τ : Gal(K/ℚ))
abbrev _root_.FinPlace.ScaledModel.buildT n j :=
  Nat.wittW v.resPrime.val n <| Nat.Red v.resPrime.val <| Z.R j
abbrev _root_.FinPlace.ScaledModel.buildX j :=
  Jets.Over K (Z.buildT b.n j)
abbrev _root_.FinPlace.ScaledModel.buildQ j :=
  Nat.Red (v.resPrime.val ^ b.n) <| Z.R j
lemma _root_.Jets.Build.t_cast n j : ((v.resPrime.val ^ n :) : Z.buildT n j) = 0 := by
  ext j
  simp [Nat.Red.cast_self.slot_p_pow, j.isLt.ne.ite_eq_right]
def _root_.FinPlace.ScaledModel.buildLit j :
    Nat.ModO K (v.resPrime.val ^ b.n) →+* Z.buildX b j :=
  Eq.overLiteral (Jets.Build.t_cast ..)
lemma _root_.Jets.Build.lit_modO j x : Z.buildLit b j (Nat.modO _ x) = Jets.Over.r x :=
  rfl
def _root_.FinPlace.ScaledModel.buildLate j : Z.buildT b.n j →+* Z.buildQ b j :=
  LE.le.wLate <| show b.n ≤ 2 * b.n + s + 1 by omega
def _root_.FinPlace.ScaledModel.buildBranch j : 𝓞 K →+* Z.buildQ b j :=
  (Nat.redMk.infer1).comp ((Z.glob j).comp ((MulSemiringAction.toRingHom _ _) τ⁻¹))
def _root_.FinPlace.ScaledModel.buildListen j : Z.buildX b j →+* Z.buildQ b j :=
  RingHom.overPair (Z.buildLate b s j) (Z.buildBranch b τ j)
variable (j x)
@[simp]
lemma _root_.Jets.Build.listen_l :
    Z.buildListen b s τ j (Jets.Over.l x) = Z.buildLate b s j x :=
  Jets.Over.pair_l ..
@[simp]
lemma _root_.Jets.Build.listen_r :
    Z.buildListen b s τ j (Jets.Over.r x) = Z.buildBranch b τ j x :=
  Jets.Over.pair_r ..
