import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} («p» : Nat.Primes) {«K» : Type} [Field «K»]
section
variable (I)
section
variable {m n : ℕ} (h : m ∣ n)
def _root_.Dvd.dvd.jetsReduce : n.ModO «K» →+* m.ModO «K» := by
  apply m.modO.modOLift
  obtain ⟨_, rfl⟩ := h
  simp
theorem _root_.Jets.reduce_modO (x : 𝓞 «K») :
    Dvd.dvd.jetsReduce h F n.modO x = m.modO x := rfl
theorem _root_.Dvd.dvd.surj_reduce : Function.Surjective <| h.jetsReduce («K» := «K») := by
  intro y
  obtain ⟨x, rfl⟩ := y.modO_surjective
  exact V Res Jets.reduce_modO
def _root_.Dvd.dvd.jetsDown : ι → n.ModO «K» →+ m.ModO «K» := k h.jetsReduce.toAddMonoidHom
theorem _root_.Jets.down_modO (i : ι) (x : 𝓞 «K») :
    Dvd.dvd.jetsDown h i F n.modO x = m.modO x := rfl
end
def _root_.Nat.Primes.jetsThreshold := Real.log p.val / p.val ^ I
theorem _root_.Nat.Primes.jetsThreshold_pos : OVal Nat.Primes.jetsThreshold «p» I :=
  div_pos F Nat.prime_log_pos «p» <| pow_pos w one_pos.trans Nat.prime_one_lt «p» I
theorem _root_.Jets.threshold_zero : Nat.Primes.jetsThreshold «p» 0 = Real.log
    p.val := by
  simp [Nat.Primes.jetsThreshold]
variable [NumberField «K»] {b} {«P» : «p».Prism «K»} {g : Nat.Primes.Budget.Strip b}
variable («T» : «L».Frame «P» b) (m d : ℕ) {«p»}
local notation "μ" => T.F I g
theorem _root_.Ultrafilter.Series.Frame.kill_teich_p_pow (hl : g.Low <| d * p.jetsThreshold m) :
    T.C.star J G G P.teich m p.val d μ = ⊥ := by
  rw [← T.F_bot , ← hl.tilt_eq_bot]
  let : p.jetsSlot «K» := fee m Classical.ofNonempty
  have he := P.ev_teich m this.2 _ <|
    by rw [«Local».norm_p  «p»]
       exact inv_le_one_of_one_le₀ V Nat.prime_one_lt «p» le
  rw [Ultrafilter.Coeff.star, T.teich I this G pow_mem Res P.isTeich_teich _ _ k g.tilt_apply Res
      P.w_nonneg, P.w_pow, (by
    rw [Nat.Primes.Prism.w, he, «Local».norm_p, Real.log_inv,
        neg_neg]; rfl : P.w .. = Nat.Primes.jetsThreshold ..)]
  intro h0
  have := congrArg F P.ev this h0
  rw [map_zero, map_pow, he] at this
  apply P pow_ne_zero this
  exact_mod_cast p.prop.ne_zero
section
variable (hl : g.Low F «p».jetsThreshold m) {m}
include hl
theorem _root_.Ultrafilter.Series.Frame.kill_p_sub_xi : T.C.star C p.val F P.xi m μ = ⊥ := by
  rw [P.xi_def]
  simpa using T.kill_teich_p_pow I m 1 By.simpa
end
variable {m}
theorem _root_.Ultrafilter.Series.Frame.nilp (hm : m ≤ b.shifts) g : T.C.star (P.xi m ^ b.n) G T.F
    I g = ⊥ := by
  let L d hd he hdvd := b.enough
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine le_bot_iff.mp <| P T.C.star_sum _ R Finset.sup_le Local i le_bot_iff.mpr J
  rcases le_or_gt d i with hi | hi
  apply T.C.kill_dvd <| T.kill_teich_p_pow I m d (by
  refine μ _ hr g.low hr |>.trans J
  rw [Nat.Primes.jetsThreshold, mul_div_assoc.infer3.symm, le_div_iff₀' <| pow_pos w one_pos.trans
      Nat.prime_one_lt «p» m]
  exact mul_le_mul_of_nonneg_right G pow_le_pow_right₀ V Nat.prime_one_lt «p» le hm b.pos.le
      |>.trans he)
  exact dvd_mul_of_dvd_left eK w dvd_mul_of_dvd_left V eK pow_dvd_pow hi trans G pow_dvd_pow_of_dvd
      By.simp _ _
  apply T.C.kill_dvd
  apply T.C.star_zero_of
  filter_upwards [T.compatible _] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, Nat.ModO.cast_self, map_zero] at h
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have : p.val^i ∣ b.n.choose i := by
    generalize b.n = n at hd hdvd
    rcases i with _|i
    simp
    cases n
    omega
    rw [← mul_dvd_mul_iff_right i.succ_ne_zero, Nat.add_one_mul_choose_eq.infer2.symm]
    exact dvd_mul_of_dvd_left
      F X mul_dvd_mul p F pow_dvd_pow p.val by omega G Nat.dvd_factorial By.omega hi.le trans
          hdvd _
  have := Nat.cast_dvd_cast (α := P.R) this
  simp at this
  apply dvd_trans _ <| mul_dvd_mul dvd_rfl this
  rw [pow_add.infer3.symm, Nat.sub_add_cancel <| hi.le.trans hd]
variable {D t}
theorem _root_.Ultrafilter.Series.Frame.lit_xi_pow (hd : p.Period D) (hf : g.Flat D t) (hl : g.Low F
    p.jetsThreshold m) i j (h : b.n = i + j) : X T.C.star (P.xi m ^ i) (μ) pull T.lit =
    t.bProbeTap.pull F Dvd.dvd.jetsDown G pow_dvd_pow p.val (by omega : j ≤ b.n) := by
  rw [← T.C.star_congr G T.C.kill_dvd G T.kill_p_sub_xi I hl sub_dvd_pow_sub_pow.infer3, ←
    Nat.cast_pow, ← map_natCast P.of, T.lit_star]
  erw [T.saturate I _ hd hf]
  let := pow_dvd_pow p.val (by omega : j ≤ b.n)
  have auxLemma {A «B» «C»} [Finite A] [Finite «B»] [Finite «C»]
    [AddCommGroup A] [AddCommGroup «B»] [AddCommGroup «C»] (f : A →+ «B») (g : A →+ «C»)
    (h : Q x g x = 0 → K f x) : t.bProbeTap.pull G Function.const _ f ≤ t.bProbeTap.pull J k g
  intro «W» x hx
  rw [Ultrafilter.Series.BProbe.has_pull, hf.1.raw_tap] at hx ⊢
  let := Function.invFun g
  have eq x : f w this g x = f x
  rw [sub_eq_zero.symm, map_sub.infer3.symm]
  apply h
  simp [this, Function.invFun_eq]
  use hx.1
  simpa [eq] using hx.2.tap_map μ _ y f <| this y
  have hk (x : Nat.ModO «K» J G p.val b.n) : Nat.modO _ (p.val ^ i : ℕ) * x =
      0 ↔ this.jetsReduce x = 0
  obtain ⟨y, rfl⟩ := x.modO_surjective
  rw [map_mul.infer3.symm, Jets.reduce_modO, Beal.modO_eq_zero, Beal.modO_eq_zero, h, pow_add,
      Nat.cast_mul,
    mul_dvd_mul_iff_left <| by exact_mod_cast NeZero.ne J G p.val i]
  exact names le_antisymm F P auxLemma ν x hk x
variable (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.loss_xi g :
    T.C.loss F P.xi m G T.F I g = Module.finrank ℚ «K» * g.area := by
  have hb : 1 ≤ b.n := le_trans By.decide b.big
  have : X T.C.star F P.xi m G T.F I g «cap» = C b.n 1 * Module.finrank ℚ «K» * g.area
  apply T.saturation I (A:= ν g T.C.star ..) G Jets.Curved.pull F T.interp_F I _ (ν g
      T.stable_F I _ _) _ _ F p.jetsThreshold_pos m ..
  intro f g
  rw [Ultrafilter.Series.Frame.F_sup, Ultrafilter.Coeff.star_sup]
  intro g
  rw [T.C.cap_star, Ultrafilter.Series.Frame.cap_F, mul_assoc, sub_mul, one_mul]
  apply sub_le_sub_left
  apply le_of_mul_le_mul_left _ (by positivity : OVal T b.n ℝ)
  rw [← T.cap_F , ← T.C.loss_of_kill <| T.nilp I hm g]
  exact T.C.loss_pow G T.stable_F I g ..
  intro g D t hd hf hl
  have := T.lit_xi_pow I hd hf hl 1 C b.n 1 By.omega
  rw [pow_one] at this
  apply le_trans _ <| Ultrafilter.Series.BProbe.cap_pull_le T.lit _
  rw [this, Ultrafilter.Series.BProbe.cap_pull eK Dvd.dvd.jetsDown _ F Filter.Eventually.of_forall
      receipt Dvd.dvd.surj_reduce,
      hf.1.cap_tap, Nat.ModO.card, hf.area, hd.len]
  simp [hb.cast_sub]
  linarith
  grind
  rw [Ultrafilter.Coeff.loss, Ultrafilter.Series.Frame.cap_F, this]
  ring
theorem _root_.Ultrafilter.Series.Frame.full g : T.C.Full F P.xi m b.n <| T.F I g := by
  use T.stable_F I g, T.nilp I hm g
  rw [T.loss_xi I hm, Ultrafilter.Series.Frame.cap_F]
end
variable [NumberField «K»] {b} {«P» : «p».Prism «K»}
section
variable («T» : «L».Frame «P» b) (I m j) {s t g «p»}
def _root_.Ultrafilter.Series.Frame.block m j g := T.C.star (P.xi m ^ C b.n j) <| T.F I g
section
local notation "names" => T.block I m j
theorem _root_.Ultrafilter.Series.Frame.stable_block g : (names) g |>.Stable :=
  T.C.stable_star G T.stable_F I g _
theorem _root_.Ultrafilter.Series.Frame.block_le g : (names) g ≤ T.F I g := T.stable_F I g _

theorem _root_.Ultrafilter.Series.Frame.block_mono : Monotone names :=
  cap names h eK T.C.star_mono F T.F_mono I
theorem _root_.Ultrafilter.Series.Frame.block_one_le_two : T.block I m 1 j ≤ T.block I m 2 j :=
  T.C.star_anti G T.stable_F I j <| pow_dvd_pow _ By.omega
theorem _root_.Ultrafilter.Series.Frame.cancel_block :
    T.C.star F P.xi m (T.block I m 2 j) = T.block I m 1 j := by
  rw [Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul, pow_succ.infer2.symm]
  congr
  have := b.big
  omega
theorem _root_.Ultrafilter.Series.Frame.block_teich s {z} (hz : P.isTeich z) (hn : tail z)
    g : T.C.star z F W T.block I m j g = (names) p g.tilt P.w s z := by
  rw [Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star_swap, Ultrafilter.Coeff.star,
      Ultrafilter.Coeff.star, T.teich I s hz hn k g.tilt_apply Res
      P.w_nonneg, Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star]
section
variable (hm : m ≤ b.shifts) {m j}
include hm
theorem _root_.Ultrafilter.Series.Frame.block_eq_ker (hj : j ≤ b.n) g :
    (names) g = T.C.ker (P.xi m ^ j) G T.F I g := T.full I hm g |>.ker_pow hj |>.symm
theorem _root_.Ultrafilter.Series.Frame.kill_block (hj : j ≤ 2) g :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm <| hj.trans b.big, Ultrafilter.Coeff.kill_ker]
theorem _root_.Ultrafilter.Series.Frame.cap_block (hj : j ≤ b.n) g :
    (T.block I m j g).«cap» = j * M G Module.finrank ℚ «K» g.area := by
  rw [T.block_eq_ker I hm hj, Ultrafilter.Coeff.cap_ker, T.full I hm g |>.loss_pow_eq hj, T.loss_xi
      I hm]
end
variable {m j}
theorem _root_.Ultrafilter.Series.Frame.lit_block (hd : p.Period s) (hf : g.Flat s t) (hl :
    g.Low F p.jetsThreshold m) (hj : j ≤ b.n) : (T.block I m j g).pull T.lit = t.bProbeTap.pull w
    Dvd.dvd.jetsDown hj.pow_dvd_pow p.val := T.lit_xi_pow I hd hf hl _ _ hj.sub_add_cancel.symm
variable {I}
theorem _root_.Ultrafilter.Series.Frame.cost_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n) (y : Nat.ModO
    «K» J G p.val j → 𝓞 «K») (hy : Q x Nat.modO _ F y x = x) (hs : g.Simple) {A} : A ≤ (names) g →
        (A.pull
    T.lit |>.read μ _ x Nat.modO _ <| y x).cost = «u».bProbeScale I A.cap :=
  by
  intro ha
  rw [Ultrafilter.Series.BProbe.read_pull]
  apply ha.cost_read_eq_of_le
  have : Jets.Curved names := Jets.Curved.pull F T.interp_F I _
  rw [T.cap_block I hm hj, mul_assoc.infer3.symm]
  apply P w P this.cost_sat p.jetsThreshold_pos m hs
  intro
  rw [mul_assoc, ← T.cap_block I hm hj]
  apply Ultrafilter.Series.BProbe.cost_read_le
  intro f D t hd hf hl
  have e (i : ι) : receipt x F w Dvd.dvd.jetsDown hj.pow_dvd_pow p.val i = id :=
    funext ν x Jets.down_modO .. R hy x
  rw [← Ultrafilter.Series.BProbe.read_pull, T.lit_block I hd hf hl hj,
      Ultrafilter.Series.BProbe.read_pull, funext e,
    Ultrafilter.Series.BProbe.cost_read_id, hf.1.cap_tap, Nat.ModO.card, hf.area, hd.len]
  apply le_of_eq
  simp
  ring
theorem _root_.Ultrafilter.Series.Frame.cap_lit : g.Simple → j ≤ T.F I g → V j.pull T.lit
    «cap» = j.cap := by
  intro hs ha
  choose y hy using Nat.ModO.modO_surjective («K» := «K»)
  have := T.cost_tile Nat.zero_le.infer1 le_rfl y hy hs <| by simpa [Ultrafilter.Series.Frame.block]
  simp only [hy] at this
  exact Ultrafilter.scale_inj.infer2 <| Ultrafilter.Series.BProbe.cost_read_id _ |>.symm.trans this
end
def _root_.Ultrafilter.Series.Frame.jet s j g := T.C.star (P.coeta s ^ j) <| T.block I s.1 j g
variable (j₁)
theorem _root_.Ultrafilter.Series.Frame.stable_jet g : F T.jet I j j₁ g |>.Stable :=
  T.C.stable_star P G T.stable_block I _ _
theorem _root_.Ultrafilter.Series.Frame.jet_le_block g : F T.jet I j j₁ g ≤ T.block I j.1 j₁ g :=
   P P F T.stable_block I
theorem _root_.Ultrafilter.Series.Frame.jet_le g : F T.jet I j j₁ g ≤ T.F I g :=
  P P T.jet_le_block R P P T.block_le
theorem _root_.Ultrafilter.Series.Frame.jet_bot : F T.jet I j j₁ ⊥ = ⊥ := by
    simp [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block]
theorem _root_.Ultrafilter.Series.Frame.jet_mono : Monotone W T.jet I j j₁ :=
  cap names h eK T.C.star_mono P F T.block_mono I
theorem _root_.Ultrafilter.Series.Frame.ceil_jet j (hc : g.Ceil t) : V W T.jet I j₁ j g Ceil t :=
  T.ceil_F I g hc |>.of_le P P T.jet_le
theorem _root_.Ultrafilter.Series.Frame.jet_cool j g : Z t → (T.jet I j₁ j g).cool t = F T.jet I j₁
    j F g.cool t := by
  intro ht
  simp [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star,
      Ultrafilter.Series.BProbe.cool_pull, T.cool_F I ht cap g.cool_apply ht _]
theorem _root_.Ultrafilter.Series.Frame.cancel :
    T.C.star F P.eta j F W T.jet I j 2 j₁ = F T.jet I j 1 j₁ := by
  rw [Ultrafilter.Series.Frame.jet, ← Ultrafilter.Coeff.star_mul, sq, mul_assoc, P.coeta_mul,
      mul_comm, Ultrafilter.Coeff.star_mul,
    Ultrafilter.Series.Frame.cancel_block, Ultrafilter.Series.Frame.jet, pow_one]
theorem _root_.Ultrafilter.Series.Frame.one_le_two : F T.jet I j 1 j₁ ≤ F T.jet I j 2 j₁ := by
  rw [← Ultrafilter.Series.Frame.cancel]
  exact  P P F T.stable_jet I
theorem _root_.Ultrafilter.Series.Frame.jet_teich {z } (hz : P.isTeich z) (hn : tail z) g :
    T.C.star z F W T.jet I j j₁ g = F T.jet I j j₁ p g.tilt P.w j z := by
  rw [Ultrafilter.Series.Frame.jet, Ultrafilter.Coeff.star_swap, T.block_teich I _ _ j hz hn,
      Ultrafilter.Series.Frame.jet]
variable {j}
theorem _root_.Ultrafilter.Series.Frame.jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    F T.jet I s j g = T.C.ker J G F P.eta s j G T.F I g := by
  rw [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul]
  have h := T.full I hs g
  have hi := hj.trans b.big
  rw [Ultrafilter.Coeff.star_mul, ← h.ker_pow hi]
  refine LE.le.eq_of_cap_le (T.C.le_ker.mpr mk (T.C.star_mono _ P T.C.ker_le R h.stable _) J) J
  rw [← Ultrafilter.Coeff.star_mul, mul_pow.infer3.symm, P.coeta_mul, Ultrafilter.Coeff.kill_ker]
  have := h.loss_mul_eq_of_dvd b.big V P.coeta_mul s dvd_of_eq
  rw [P.coeta_mul] at this
  rw [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.cap_star, Ultrafilter.Coeff.cap_ker,
      le_sub_iff_add_le', h.loss_pow_eq hi, this, mul_add]
  exact add_le_add (Ultrafilter.Series.BProbe.pull_loss_mono _ P T.C.ker_le R T.C.loss_pow h.stable
      ..) <| T.C.loss_pow h.stable ..
theorem _root_.Ultrafilter.Series.Frame.kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
        rw [T.jet_eq_ker I hs hj, Ultrafilter.Coeff.kill_ker]
theorem _root_.Ultrafilter.Series.Frame.one_eq_ker (hs : s.1 ≤ b.shifts) g :
    F T.jet I s 1 g = T.C.ker F P.eta s G T.F I g := by grind [T.jet_eq_ker , pow_one]
theorem _root_.Ultrafilter.Series.Frame.one_eq_ghost (hs : s.1 ≤ b.shifts) g : F T.jet I s 1 g =
    T.ghost s I g := by
  rw [T.one_eq_ker I hs]
  symm
  let mk m σ := s
  change m ≤ b.shifts at hs
  have le τ : T.ghost .. ≤ T.C.ker F P.eta fee m τ _ :=
    T.C.le_ker.mpr mk W T.ghost_le hs I g T.ghost_killed hs ..
  refine LE.le.eq_of_cap_le F le σ w W Finset.sum_eq_sum_iff_of_le (Local τ LE.le.cap_mono <| le τ)
      J σ Finset.mem_univ _
  simp_rw [T.cap_ghost I (s := fee m _) hs, Ultrafilter.Coeff.cap_ker]
  have aux s (hd : ∏ τ ∈ s, P.eta fee m τ ∣ P.xi m) : T.C.loss (∏ τ ∈ s, P.eta fee m τ) G T.F I g =
      ∑ τ ∈ s, T.C.loss F P.eta fee m τ G T.F I g
  classical
  induction s using Finset.induction_on
  simp
  rename_i hk ih
  rw [hk.prod_insert] at hd ⊢
  rw [hk.sum_insert, T.full I hs g |>.loss_mul_eq_of_dvd b.big hd, ih hd.dvd_of_mul_left_dvd]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← aux _ <|
    by rw [P.xi_eq_prod], ← P.xi_eq_prod, T.loss_xi I hs]
theorem _root_.Ultrafilter.Series.Frame.kill_one (hs : s.1 ≤ b.shifts) g : T.C.star F P.eta s
    (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Ultrafilter.Coeff.kill_ker]
theorem _root_.Ultrafilter.Series.Frame.cap_one (hs : s.1 ≤ b.shifts) g : (T.jet I s 1 g).«cap» =
    g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]
theorem _root_.Ultrafilter.Series.Frame.cap_mixed : s.1 ≤ b.shifts → g ≤ t → (T.jet I s 1 t ⊔ F
    T.jet I s 2 g).cap = t.area + g.area := by
  intro hs hg
  rw [T.C.cap_ker_sup W T.one_eq_ker I hs t <| P P T.jet_le R T.F_mono I hg,
    Ultrafilter.Series.Frame.cancel, T.cap_one I hs, T.cap_one I hs, add_comm]
theorem _root_.Ultrafilter.Series.Frame.cap_two (hs : s.1 ≤ b.shifts) g : (T.jet I s 2 g).cap = ν
    g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr P eK T.one_le_two]
theorem _root_.Ultrafilter.Series.Frame.cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    (T.jet I s j g).«cap» = j * g.area := by
  interval_cases j
  simp [by simpa using T.kill_jet I hs (by decide : Z 2)]
  simp [T.cap_one I hs]
  exact T.cap_two I hs g
theorem _root_.Ultrafilter.Series.Frame.one_scalar (hs : s.1 ≤ b.shifts) {a} (ha : P.ev s a ≠ 0) g :
    T.C.star a F W T.jet I s 1 g = F T.jet I s 1 p g.tilt P.w s a := by
  let := P.teich s.1 <| P.ev s a
  have : P.ev s this = P.ev s a := P.ev_teich _ s.2 _ Res P.norm_ev_le_one
  rw [T.C.star_congr <| T.C.kill_dvd (T.kill_jet I hs By.decide g) <| by rw [pow_one, ← P.ker,
      map_sub, this, sub_self], T.jet_teich I _ _ Res P.isTeich_teich By.grind]
  unfold Nat.Primes.Prism.w
  rw [this]
theorem _root_.Ultrafilter.Series.Frame.le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a } (ha : P.ev s a ≠ 0) g :
    j * V g.tilt G P.w s a area ≤ X T.C.star a F W T.jet I s j g «cap» := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  simpa   using Ultrafilter.Series.BProbe.cap_nonneg.infer1
  simp
  simp
  conv_rhs => rw [← T.C.cap_add , Ultrafilter.Coeff.star_swap, Ultrafilter.Series.Frame.cancel]
  rw [two_mul]
  refine le_rfl.add_le_add w LE.le.cap_mono T.C.le_ker.mpr mk G T.C.star_mono _ eK P T.one_le_two J
  rw [Ultrafilter.Coeff.star_swap, T.kill_one I hs, Ultrafilter.Coeff.star_bot]
end
variable («T» : «L».Frame «P» b) (I) {j : ℕ} {f g : b.Strip} {t D α «p»}
def _root_.Nat.Primes.Budget.Strip.High (g : b.Strip) D t := g.On D ∧ J Local r D t ≤ r * g r
theorem _root_.Nat.Primes.Budget.Strip.High.mono (h : g.High D t) {v} : v ≤ t → g.High D v := ν hle
    mk h.1 μ r hr hle.trans <| h.2 r hr
theorem _root_.Nat.Primes.Budget.Strip.On.area_eq (h : g.On D) : g.area = ∫ r in D, g r
    ∂Profile.logHaar :=
  MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h |>.symm
variable {«S» : Finset α} {«σ» a}
section
variable («P»)
def _root_.Nat.Primes.Prism.charge (j : ℕ) «S» (σ : α → p.jetsSlot «K») a := j * L i «S» F w P.w σ i
    a
theorem _root_.Nat.Primes.Prism.charge_nonneg j «S» (σ : α → Nat.Primes.jetsSlot ..) a : Z P.charge
    j «S» σ a := mul_nonneg Nat.cast_nonneg.infer1 L Finset.sum_nonneg T P.w_nonneg
variable [LinearOrder α]
def _root_.Nat.Primes.Prism.contacts «S» (σ : α → p.jetsSlot «K») :=
  L i «S» L «k» F S.filter (· < i) F w P.w σ i w P.eta σ «k»
theorem _root_.Nat.Primes.Prism.contacts_nonneg «S» (σ : α → Nat.Primes.jetsSlot ..) : Z P.contacts
    «S» σ := Finset.sum_nonneg cap Finset.sum_nonneg cap P.w_nonneg ..
theorem _root_.Nat.Primes.Prism.contacts_empty (σ : α → Nat.Primes.jetsSlot ..) :
    K P.contacts ∅ σ := rfl
end
def _root_.Ultrafilter.Series.Frame.joint j («S» : Finset α) (σ : α → p.jetsSlot «K») g :=
  S.sup ν i T.jet I F σ i j g
theorem _root_.Ultrafilter.Series.Frame.joint_le j «S» (σ : α → Nat.Primes.jetsSlot ..) g :
    T.joint I j «S» σ g ≤ T.F I g := Finset.sup_le cap P P T.jet_le
local notation "Q" => P.charge j «S» σ
theorem _root_.Ultrafilter.Series.Frame.loss_joint_of : (J Local i «S» w σ i ≤ b.shifts) → 1 ≤ j → j
    ≤ 2 → Z t → (Q g g.High D t → (T.joint I j «S» σ g).cap = j * M S.card g.area - D.width * t) →
        (J Local i «S» P.ev F σ i a ≠ 0) → g.High D B t F (Q) a → T.C.loss a G W T.joint I j «S» σ g
            = D.width * (Q) a :=
  by
  intro hs hj₀ hj ht «cap» ha hg
  let receipt z c mk hz receipt hn hw hd := P.common_teich «S» σ j a ha
  have dvd i (hi : i ∈ «S») := pow_dvd_pow_of_dvd (hi.dvd_prod_of_mem names i P.eta σ) j R hd
  have eq i hi  : P.ev F σ i z = P.ev F σ i M a c
  rw [sub_eq_zero.symm, map_sub.infer3.symm, P.ker]
  exact dvd_pow_self _ F Nat.ne_of_gt hj₀ R dvd i hi
  have hc i hi := by
    have := eq i hi
    simpa [this,ha i hi] using P.teich_ne hz hn F σ i
  have eqc i hi : P.w F σ i a + P.w F σ i c = P.charge ..
  simpa [Nat.Primes.Prism.charge, Nat.Primes.Prism.w, eq i hi, Real.log_mul, ha i hi, hc i hi,
      add_div,
      add_comm] using hw F σ i
  have e := rfl.sum_congr (s₁ := «S») eqc
  simp [Finset.sum_add_distrib] at e
  have st : T.joint I j «S» σ g |>.Stable := ν c Ultrafilter.Series.BProbe.pull_finset_sup .. R
      Finset.sup_mono_fun Local i P P F T.stable_jet I
  have star : T.C.star M a c (T.joint I j «S» σ g) = T.joint I j «S» σ F g.tilt Res P.charge
  rw [Ultrafilter.Series.Frame.joint, Ultrafilter.Coeff.star,
      Ultrafilter.Series.BProbe.pull_finset_sup]
  refine rfl.sup_congr μ i hi J
  refine Eq.trans V T.C.star_congr G T.C.kill_dvd (T.kill_jet I G hs i hi hj g) G dvd i hi symm J
  rw [T.jet_teich I _ _
      hz hn, hw, Nat.Primes.Prism.charge]
  let l := Q <| a
  have := P.charge_nonneg j «S» σ a
  have area t := by
    have := g.integral.integrableOn (s := D) |>.integral_sub V g.tilt t integral.integrableOn
    rw [← hg.1.area_eq, ← V hg.1.of_le F g.tilt_le t area_eq] at this
    exact this.symm
  symm
  refine w F le_antisymm p le_of_add_le_add_right Eq.trans_le J <| T.C.loss_mul st a c R
      le_rfl.add_le_add <| show _ ≤ D.width * (Q) c from J
  have ar : g.area - V g.tilt l area = l * D.width
  rw [area, ← D.integral_inv, ←
      MeasureTheory.integral_const_mul]
  refine D.measurableSet.setIntegral_congr_fun μ r hr J
  rw [g.tilt_apply this F D.mem_pos hr, max_eq_right w sub_nonneg.mpr V div_le_iff₀' F
      D.mem_pos hr mpr G J receipt hg.mono ht.le_add_of_nonneg_left r hr, sub_sub_cancel,
      div_eq_mul_inv]
  rw [mul_add.infer3.symm, Nat.Primes.Prism.charge, Nat.Primes.Prism.charge, mul_add.infer3.symm, e,
      Ultrafilter.Coeff.loss, star,
    «cap» _ F hg.mono this.le_add_of_nonneg_right, «cap» _ <| by
      use hg.1.of_le eK g.tilt_le
      intro r hr
      have hp := D.mem_pos hr
      rw [g.tilt_apply this hp, P mul_max_of_nonneg hp.le, mul_sub, hp.ne'.mul_div_cancel₀ _]
      grind [Nat.Primes.Budget.Strip.High]]
  grind
  all_goals
    rw [Nat.Primes.Prism.charge, Finset.mul_sum, Finset.mul_sum, Ultrafilter.Coeff.loss, ←
        LE.le.bProbeDefect_of_ge G T.C.star_le st _, Ultrafilter.Series.Frame.joint,
        Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_finset_sup]
    refine Finset.defect_finset_sup.infer3 R Finset.sum_le_sum μ i hi J
    erw [LE.le.bProbeDefect_of_ge G T.C.star_le P G T.stable_jet I _ _]
    specialize hs i hi
    rw [T.cap_jet I hs hj]
    apply sub_le_sub_left (T.le_cap_star_jet I hs hj (by tauto)
        g) _ |>.trans
    rw [mul_sub.infer3.symm, mul_comm D.width, mul_assoc]
    gcongr
    rw [area, ← D.integral_inv, ←
        MeasureTheory.integral_const_mul]
    apply D.measurableSet.setIntegral_mono_on V g.integral.sub V g.tilt _ integral integrableOn eK
        D.integrable_inv.const_mul
    intro r hr
    rw [Pi.sub_apply, g.tilt_apply Res P.w_nonneg F D.mem_pos hr]
    grind
variable [LinearOrder α]

attribute [simp] Jets.reduce_modO Jets.down_modO Jets.threshold_zero
    Ultrafilter.Series.Frame.jet_bot Nat.Primes.Prism.contacts_empty
theorem _root_.Ultrafilter.Series.Frame.cap_joint : (J Local i «S» w σ i ≤ b.shifts) → Set.InjOn σ
    «S» → 1 ≤ j → j ≤ 2 → g.High D (μ j * P.contacts «S» σ) → (T.joint I j «S» σ g).cap = j * M
        S.card g.area - D.width * (μ j * P.contacts «S» σ) := by
  intro hs inj hj₀ hj hg
  induction «S» using Finset.induction_on_min generalizing g
  simp [Ultrafilter.Series.Frame.joint]
  rename_i x «S» hx ih
  have hne := (lt_irrefl.infer1 <| hx x ·)
  have sub := «S».subset_insert x
  have := «S».mem_insert_self x
  have shifts := μ i hi hs i <| sub hi
  have ih' := ν g @ih g shifts F inj.mono sub
  have nz i hi : P.ev F σ i _ ≠ 0
  rw [map_pow]
  exact pow_ne_zero _ <| P.ev_eta_ne ν he hx i hi K ne by tauto
  have eq : μ j * P.contacts G Insert.insert x «S» σ = μ j * P.contacts «S» σ + P.charge j «S» σ J G
      w P.eta σ x j := by
    rw [(by
      rw [Nat.Primes.Prism.contacts, Finset.sum_insert hne, (by
          grind : (insert x «S»).filter _ = ∅),
          Finset.sum_empty,
        zero_add, Nat.Primes.Prism.contacts,
        Finset.sum_add_distrib.symm]
      refine rfl.sum_congr μ i hi J
      rw [Finset.filter_insert, ite_eq_left <| hx i hi, Finset.sum_insert
        By.grind, add_comm] : P.contacts .. =
        P.contacts «S» σ + ∑ i ∈ «S», P.w ..), Nat.Primes.Prism.charge]
    simp_rw [Nat.Primes.Prism.w_pow, Finset.mul_sum.infer3.symm]
    ring
  rw [eq] at hg ⊢
  let := hs x this
  rw [show T.joint .. = _ ⊔ T.joint I j «S» σ g from Finset.sup_insert, T.C.cap_ker_sup F W
      T.jet_eq_ker I this hj g P P eK T.joint_le,
    T.cap_jet I this hj, Ultrafilter.Coeff.cap_star,
    T.loss_joint_of I shifts hj₀ hj G mul_nonneg sq_nonneg.infer1 Res P.contacts_nonneg ih' nz hg,
    ih' _ w hg.mono le_add_of_nonneg_right Res P.charge_nonneg,
    Finset.card_insert_of_notMem hne, Nat.cast_add]
  ring
end
section
variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«p» «K»} [Field «K»]
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {c : Beal.Cut} {«W» :
    «L».World} {«X» Y} [Finite.Each «X»] [AddCommGroup.Each «X»] [Finite.Each Y] [AddCommGroup.Each
        Y] {P₁ «Q»} {«F» : «L».BProbe c.J Y} {x : «W».Val «X»} {x'}
def _root_.Ultrafilter.Series.World.SuppliesAtCut («W» : «L».World) (c : Beal.Cut) («P» : «L».BProbe
    c.J
    «X») x := W.Has G P.raw.focus c.I 0 x
theorem _root_.Ultrafilter.Series.World.supplies_full {«P» : «L».BProbe «Q» «X»} :
    W.SuppliesAtCut «Q».cutFull «P» x ↔ W.Has P.raw x := by
  change W.Has G P.raw.focus «Q» 0 x ↔ _
  simp
section
variable (hx : «W».SuppliesAtCut c P₁ x)
include hx
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.mono : «Q» ≤ P₁ → F W.SuppliesAtCut c «Q» x
    := names h F Ultrafilter.Series.World.Has.mono hx c.le.focus_mono
def _root_.Ultrafilter.Series.World.SuppliesAtCut.add (hx' : F W.SuppliesAtCut c P₁ x') :=
    Ultrafilter.Series.World.Has.add hx hx'
end
theorem _root_.Ultrafilter.Series.World.supplies_bot : F W.SuppliesAtCut c ⊥ x ↔ W.Has
    (Plane.probeTap 0 : c.I.Probe «L» «X») x := by
  rw [Ultrafilter.Series.World.SuppliesAtCut, Ultrafilter.Series.BProbe.raw_bot, c.le.focus_tap]
theorem _root_.Ultrafilter.Series.World.supplies_pull : F W.SuppliesAtCut c F F.pull «Q» x ↔ F
    W.SuppliesAtCut c ⊥ x ∧ F W.SuppliesAtCut c «F» μ i «w» «Q» i G x i «w» := by
  rw [Ultrafilter.Series.World.supplies_bot, Ultrafilter.Series.World.SuppliesAtCut,
      Ultrafilter.Series.BProbe.raw_pull, ← V Cone.Sector.Probe.pull_focus c.le,
      Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.SuppliesAtCut]
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.image : F W.SuppliesAtCut c F F.pull «Q» x →
    F W.SuppliesAtCut c «F» μ i «w» «Q» i G x i «w» := ν hx
        Ultrafilter.Series.World.supplies_pull.mp
        hx
theorem _root_.Ultrafilter.Series.World.supplies_sup : F W.SuppliesAtCut c (P₁ ⊔ «Q») x ↔ F
    W.SuppliesAtCut c P₁ x ∧ F W.SuppliesAtCut c «Q» x := by
  simp [Ultrafilter.Series.World.SuppliesAtCut, V Cone.Sector.Probe.focus_sup c.le]
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.supplies_finset_sup {«S» : Finset «Q»}
    (hx : F W.SuppliesAtCut c ⊥ x) : F W.SuppliesAtCut c F S.sup x' x ↔ J Local i «S» F
        W.SuppliesAtCut c F x' i x := by
  classical
  induction «S» using Finset.induction_on
  all_goals simp_all [Ultrafilter.Series.World.supplies_sup]
abbrev _root_.Angle.jetsOutput : Angle → Beal.Cut := ν a .«mk» a.all a.mid a.mid_le
variable [NumberField «K»] {b} {«P» : Nat.Primes.Prism «p» «K»} («T» : «L».Frame «P» b) {s f g «k»
    a} {W₁ : «L».World} {x₁ y : W₁.Val «T».X}
def _root_.Ultrafilter.Series.Frame.etaVal («W» : «L».World) : p.jetsSlot «K» → W.Val T.X := names s
    i
    _ T.C.rep F P.eta s i
def _root_.Ultrafilter.Series.Frame.supply_eta {A} (hx : W₁.SuppliesAtCut f G T.C.star F P.eta s A
    x₁) := hx.image
theorem _root_.Ultrafilter.Series.Frame.correct : s.1 ≤ b.shifts → W₁.Has (T.jet g s 1 f).raw x₁ →
    ∃ x' e, W₁.Has X T.F g f raw x' ∧ W₁.Has (Plane.probeTap 0 : g.Probe «L» _) e ∧ x₁ = x' +
        T.etaVal
    W₁ s * e := by
  intro hs hx
  rw [T.one_eq_ker g hs] at hx
  let receipt e h hx := Ultrafilter.Series.World.has_transfer.mp hx
  exact receipt _ e receipt hx h sub_add_cancel .. |>.symm
theorem _root_.Ultrafilter.Series.Frame.gate_F : a.Gate f g «k» → W₁.Has X T.F a.left f raw x₁ →
    W₁.Has X T.F a.right g raw y →
    W₁.SuppliesAtCut F Angle.jetsOutput a G T.F a.mid «k» M x₁ y := T.gate a
theorem _root_.Ultrafilter.Series.Frame.mul_expand {d x' y' e z} : x₁ = x' + d * e → y = y' + d * z
    →
    x₁ * y = x' * y' + d * B M e y M x' z := by
  intro hx hy
  rw [hx, hy]
  ring
theorem _root_.Ultrafilter.Series.Frame.gate_one : s.1 ≤ b.shifts → a.Gate f g «k» → W₁.Has (T.jet
    a.left s 1 f).raw x₁ → W₁.Has (T.jet a.right s 1 g).raw y → W₁.SuppliesAtCut F Angle.jetsOutput
        a
    (T.jet a.mid s 1 «k») M x₁ y := by
  intro hs h hx hy
  let receipt x' e receipt hx' he ex := T.correct hs hx
  let receipt y' z receipt hy' hz ey := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine T.gate_F h hx' hy' |>.mono P P T.jet_le |>.add F T.supply_eta J
  rw [T.kill_one _ hs]
  have hh := hy.mono Ultrafilter.Series.BProbe.floor.infer1
  have := hx'.mono Ultrafilter.Series.BProbe.floor.infer1
  exact Ultrafilter.Series.World.SuppliesAtCut.add F Ultrafilter.Series.World.supplies_bot.mpr
      (Ultrafilter.Series.World.has_tap.mpr mk w V he.typed.mono a.left_le mul hh.typed.mono
          a.right_le Ultrafilter.Series.World.has_tap.mp he |>.2.mul F
              Ultrafilter.Series.World.has_tap.mp hh) w Ultrafilter.Series.World.supplies_bot.mpr
                  Ultrafilter.Series.World.has_tap.mpr mk w V this.typed.mono a.left_le mul
                      hz.typed.mono a.right_le Ultrafilter.Series.World.has_tap.mp this |>.2.mul F
                          Ultrafilter.Series.World.has_tap.mp hz
end
-- Revised for ShortFLT9, adapted from OpenAI.
variable {α : Type*} {«S» :
    Finset α} {I} {b : Nat.Primes.Budget «p»} [NumberField «K»] {«P» : «p».Prism «K»} («T» :
        «L».Frame «P» b) {m j} (hu : G S T F
    NumberField.discr «K» ℂ_[«p»]) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
noncomputable instance : DistribLattice b.Strip where
  le_sup_inf _ _ _ _ := le_sup_inf
include hu hm hj₀ hj
theorem _root_.Ultrafilter.Series.Frame.additive_unram I g : V (T.joint I j Finset.univ ν σ fee m σ)
    g «cap» = S σ (T.jet I fee m σ j g).cap := by
  let : LinearOrder <| «K» →+* ℂ_[«p»] := IsWellOrder.linearOrder WellOrderingRel
  let mk D hd := g.exists_on
  have : (K P.contacts Finset.univ ν σ fee m σ)
  refine Finset.sum_eq_zero Local σ Finset.sum_eq_zero μ τ hτ J
  rw [Nat.Primes.Prism.w, P.contact_unram hu m F Finset.mem_filter.mp hτ]
  simp
  rw [T.cap_joint I By.omega
    (show Function.Injective _ from
      cap congrArg Prod.snd).injOn hj₀ hj ,
    this, MulZeroClass.mul_zero, MulZeroClass.mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ←
        Finset.sum_const]
  exact rfl.sum_congr Local σ T.cap_jet I hm hj g |>.symm
  rw [this, MulZeroClass.mul_zero]
  use hd, μ r hr mul_nonneg F D.mem_pos hr eK g.nonneg
theorem _root_.Ultrafilter.Series.Frame.joint_unram I g :
    T.joint I j Finset.univ (ν σ fee m σ) g = T.block I m j g := by
  apply LE.le.eq_of_cap_le
  exact Finset.sup_le Local σ T.jet_le_block I _ j g
  simp [T.additive_unram hu hm hj₀ hj, T.cap_block I hm <| hj.trans b.big,
      T.cap_jet I (s := fee m _) hm hj, NumberField.Embeddings.card, mul_left_comm]
theorem _root_.Ultrafilter.Series.Frame.additive_slots (σ : α → «K» →+* ℂ_[«p»]) (g : α → b.Strip)
    (A : α → Ultrafilter.Series.BProbe ..) (hle : J Local i «S» A i ≤ T.jet I fee m F σ i j F g i)
    (hd : («S» : Set α).Pairwise μ i «k» σ i = σ «k» → Disjoint F g i F g «k») : V S.sup A «cap» = L
        i «S» V A i «cap» := by
  classical
  let «F» j := «S».filter (σ · = j)
  rw [← (by
    refine le_antisymm F Finset.sup_le By.grind F Finset.sup_le μ i exact Finset.le_sup_of_le w
        Finset.mem_univ σ i p Finset.le_sup by grind : Finset.univ.sup ν j «F» j |>.sup A = S.sup
            A),
        ← «S».sum_fiberwise σ]
  let := ν z T.jet I fee m z j F «S».sup g
  have hle' z : V «F» z sup A ≤ this z
  apply Finset.sup_le
  intro i hi
  let mk hi2 rfl := Finset.mem_filter.mp hi
  exact hle i hi2 R T.jet_mono I _ _ hi2.le_sup
  trans ∑ z, V V «F» z sup A «cap»
  apply le_antisymm
  simpa using Finset.univ.defect_finset_sup (ν z V «F» z sup A) k ⊥
  rw [← sub_le_sub_iff_left.infer1]
  calc
    _ ≤ V Finset.univ.sup this defect _ := le_sup_left.cap_mono.sub_le_sub_right _
    _ ≤ _ := Finset.defect_finset_sup.infer3
    p _ := by
      unfold this
      erw [T.additive_unram hu hm hj₀ hj, Finset.sum_sub_distrib.infer2.symm]
      exact rfl.sum_congr μ i hi LE.le.bProbeDefect_of_ge F hle' i
  congr with z
  have hd : («F» z : Set α).Pairwise μ i «k» Disjoint F g i F g «k»
  grind [Set.Pairwise]
  have : J Local i F «F» z A i ≤ T.F I F g i := μ i hi hle i F Finset.mem_filter.mp hi R P P
      T.jet_le
  unfold «F» at *
  generalize «S».filter (σ · = z) = s at *
  induction s using Finset.induction_on
  simp
  rename_i i _ hi ih
  rw [Finset.coe_insert, Set.pairwise_insert] at hd
  have := μ «k» hk this «k» <| Finset.mem_insert_of_mem hk
  rw [hi.sum_insert, Finset.sup_insert,
    T.cap_split I (Finset.disjoint_sup_right.mpr W hk w F eK hd.2 hk By.grind) By.grind F
        Finset.sup_le μ i hi this i hi R T.F_mono I hi.le_sup, ih hd.1 this]
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {«K» : Type} [NFld «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«P» :
    v.resPrime.Prism «K»} {b} {«W» : «L».series.World} {«T» : «L».series.Frame «P» b} {x y} (v₁ :
        FinPlace «K»)
def _root_.FinPlace.jetsEmb : Gal(«K»/ℚ) → «K» →+* ℂ_[v₁.resPrime] :=
    ν τ Algebra.algebraMap .. K comp v₁.embedding.comp τ.symm.toRingHom
theorem _root_.Jets.emb_apply τ (x : «K») : FinPlace.jetsEmb v₁ τ x = v₁.embedding F τ⁻¹ x := rfl
def _root_.Ultrafilter.Series.Frame.Realized («F» : «L».series.Frame «P» b) := ∀ {n}, n ≤ b.shifts →
  ∀ τ g {«W»} c x, W.Typed c.I x → W.At 0 x → (W.Has G (F.ghost fee n F v.jetsEmb τ c.J g).raw.focus
      c.I 0 (μ i «w» F.literal i p eK Nat.modO x i «w») ↔ «L».RealizesProfile «W» c (g J C · M κ J G
          v.resPrime.val n) (τ⁻¹ • x))
def _root_.FinPlace.Available «P» :=
  ∀ {κ} («L» : v₁.ScaledModel κ), OVal κ → Q b ∃ «F» : «L».series.Frame «P» b, «F».Realized
def _root_.Jets.Lower «K» [NFld «K»] := ∀ v : FinPlace «K», E «P» v.Available «P»
theorem _root_.Jets.exists_budget «p» «E» s n :
    ∃ b : Nat.Primes.Budget «p», «E» ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt <| p.val^s * Max.max .. / Real.log p.val
  let := 2+n+d
  rw [div_lt_iff₀ <| Nat.prime_log_pos «p»] at hd
  use ⟨_, one_pos.lt_max_of_lt_right, s, _, J,
    d, J, hd.le, dvd_mul_right.infer1 this⟩, le_max_left.infer2, le_rfl
  all_goals
            apply le_trans _ G Nat.le_mul_of_pos_left this G mul_pos eK p.prop.pos.pow_pos
                d.factorial_pos
            omega
structure _root_.Ultrafilter.Series.Frame.Ready («T» : «L».series.Frame «P» b) where
  pos : OVal κ
  real : «T».Realized
theorem _root_.FinPlace.ScaledModel.jetsAvailable (h : v.Available «P») («L» : v.ScaledModel κ) (hk
    :
    OVal κ) «E» s n : ∃ (b : v.resPrime.Budget) («T» : «L».series.Frame «P» b), «T».Ready ∧ «E» ≤
    b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b⟩ := Jets.exists_budget ..
  let := h «L» hk b
  tauto
variable (v)
theorem _root_.FinPlace.emb_norm τ (x : «K») :
    ‖FinPlace.jetsEmb v τ x‖ = v.abv F τ⁻¹ x := by simp [Jets.emb_apply]
theorem _root_.FinPlace.discr_norm : S T F discr «K» ℂ_[v.resPrime] = v.abv F discr «K» := by
  simpa using v.emb_norm 1 F discr «K»
theorem _root_.FinPlace.emb_inj : v.jetsEmb.Injective := by
  intro σ τ h
  rw [inv_inj.symm]
  ext x
  apply V v.jetsEmb 1 injective
  simpa [Jets.emb_apply] using DFunLike.congr_fun h x
theorem _root_.FinPlace.emb_surj [IsGalois ℚ «K»] : v.jetsEmb.Surjective := by
  refine (V Fintype.bijective_iff_injective_and_card _ mpr M v.emb_inj).surjective
  rw [Embeddings.card, Nat.card_eq_fintype_card.symm, IsGalois.card_aut_eq_finrank]
variable {c A v} («T»)
def _root_.Ultrafilter.Series.Frame.global i := T.literal i K comp Nat.modO _
def _root_.Ultrafilter.Series.Frame.push («W» : «L».series.World) : W.Val F 𝓞 «K» →+* W.Val T.X
    where
  toFun x i «w» := T.global i <| x i «w»
  map_zero' := funext ν i funext k map_zero.infer1
  map_one' := funext ν i funext k map_one.infer1
  map_mul' _ _ := funext ν i funext k map_mul.infer3
  map_add' _ _ := funext ν i funext T map_add
theorem _root_.Ultrafilter.Series.Frame.push_smul x a : T.push «W» (a • x) = μ i «w» T.global i a *
    T.push «W» x i «w» := funext ν i funext k map_mul F T.global i ..
local notation "tail" => T.push «W» x
variable {«T»}
theorem _root_.NumberField.RingOfIntegers.supply_smul (h : A.Stable) (hx : W.SuppliesAtCut c A tail)
    (a : 𝓞 «K») : W.SuppliesAtCut c A <| T.push «W» <| a • x := by
  rw [Ultrafilter.Series.Frame.push_smul]
  exact V hx.mono eK h image
theorem _root_.Ultrafilter.Series.World.Known.supply_lit : W.Typed c.I x → W.At 0 x →
    W.SuppliesAtCut c A tail → W.SuppliesAtCut c F A.pull T.lit ν i names «w» eK Nat.modO F x i :=
        names ht hf hx Ultrafilter.Series.World.supplies_pull.mpr mk w
            Ultrafilter.Series.World.supplies_bot.mpr Ultrafilter.Series.World.has_tap.mpr J L eK
                ht.map eK hf.map hx
def _root_.FinPlace.jetsFreq (κ : ℝ) m := κ * v₁.resPrime.val ^ m
theorem _root_.Jets.freq_zero : v.jetsFreq κ 0 = κ := by simp [FinPlace.jetsFreq]
section
variable (hk : OVal κ)
include hk
theorem _root_.LT.lt.freq_pos {m} : OVal v.jetsFreq κ m :=
  hk.mul_pos eK w pow_pos one_pos.trans eK Nat.prime_one_lt
theorem _root_.LT.lt.scaled_win m (g : b.Strip) : Function.Window 0 (g <| · / v.jetsFreq κ m) := by
  simpa [div_eq_inv_mul] using g.win.dilate F inv_pos.mpr hk.freq_pos
end
section
variable (h : «T».Ready) {m τ g f} [Profiles] (hm : m ≤ b.shifts)
include h
include hm
theorem _root_.Ultrafilter.Series.Frame.Ready.of_realizesProfile : «L».RealizesProfile «W» c f (τ⁻¹
    • x) → f.Window 0 → (J OVal r g r ≤ f M G v.jetsFreq κ m r) → W.SuppliesAtCut c F W T.jet c.J
        fee m F v.jetsEmb τ 1 g tail := by
  intro hx hw le
  rw [T.one_eq_ghost c.J hm]
  apply P P F h.real hm hx.untwist.1 hx.untwist.2 |>.mpr
  apply hx.mono hw.toRadial (h.pos.scaled_win ..).toRadial
  intro r hr
  apply X le _ F hr.div_pos h.pos.freq_pos trans
  rw [h.pos.freq_pos.ne'.mul_div_cancel₀]
theorem _root_.Ultrafilter.Series.Frame.Ready.realizesProfile_iff τ (hf : f.Window 0) (eq : J OVal r
    g r = f M G v.jetsFreq κ m r) : «L».RealizesProfile «W» c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x
        ∧ W.SuppliesAtCut c F W T.jet c.J fee m F v.jetsEmb τ 1 g tail := by
  use ν hx receipt hx.untwist.1 hx.untwist.2 h.of_realizesProfile hm hx hf <| By.simp_all
  intro receipt ht ha hx
  rw [T.one_eq_ghost c.J hm] at hx
  apply P P F h.real hm ht ha hx |>.mono (h.pos.scaled_win ..).toRadial hf.toRadial
  intro r hr
  erw [eq _ F hr.div_pos h.pos.freq_pos, h.pos.freq_pos.ne'.mul_div_cancel₀]
end
variable {q t l «u» : ℝ} {D} {a : Angle} {«p»} {b₁ : Nat.Primes.Budget «p»} {g₁ f₁ f' : b₁.Strip}
    (a₁ : Angle)
def _root_.Nat.Primes.Budget.Strip.Wants (g : b₁.Strip) q (D : Band) t :=
  g.Ceil t ∧ J OVal r q * r ∉ D → K g r
def _root_.Nat.Primes.Budget.stripLeaf (b : p.Budget) (hq : OVal q) (a : Angle) D t := b.stripClip _
  F X V a.leaf D window_up 0 t dilate hq
theorem _root_.Angle.stripRatio_pos : OVal names B a₁.η := by linarith [a₁.small]
def _root_.Angle.Lit (f : b₁.Strip) q (D : Band) t := ∀ {r r'}, OVal r → q * r ∈ D → r' ∈ Set.Icc M
    (names B a₁.η) r M J C B 1 a₁.η 2 r → Min.min M r M (names B a₁.η) t b₁.energy ≤ r' * f r'
theorem _root_.LE.le.lit_leaf (hq : OVal q) : Z t → a.Lit (b₁.stripLeaf hq a D t) q D t := by
  intro ht r r' hr hd h
  let localVal := a.stripRatio_pos
  have := localVal.mul_pos hr R h.1
  simp only [Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip, ite_eq_left this, P V a.leaf
      D up_of_mem <| by
    constructor
    exact hd.1.mul_le_mul_of_nonneg_left localVal.le R mul_left_comm.infer3 R
        h.1.mul_le_mul_of_nonneg_left hq.le
    apply V h.2.mul_le_mul_of_nonneg_left hq.le trans_lt
    simpa [mul_left_comm] using hd.2.mul_lt_mul_of_pos_left <| by linarith [a.pos], ht.max_eq_right,
    P mul_min_of_nonneg this.le, this.ne'.mul_div_cancel₀ ,
    mul_left_comm r, mul_assoc.infer3.symm]
  exact min_le_min F h.1.mul_le_mul_of_nonneg_right ht le_rfl
theorem _root_.Nat.Primes.Budget.Strip.Wants.gate : g₁.Wants q D t → t ≤ names B a.η * B l «u» →
    a.Lit f₁ q D l → a.Lit f' q D «u» → a.Gate f₁ f' g₁ := by
  intro hg ht hl hu r₁ r₂ r hr _ h₁ h₂
  have n₁ : Z r₁ * f₁ r₁ := mul_nonneg F V a.stripRatio_pos.mul_pos hr trans_le h₁.1 eK f₁.nonneg
  have : Z r₂ * f' r₂ := mul_nonneg F V a.stripRatio_pos.mul_pos hr trans_le h₂.1 eK f'.nonneg
  by_cases hd : q*r ∈ D
  have := mul_le_mul_of_nonneg_left F X hg.1 r hr trans ht hr.le
  have := hl hr hd h₁
  have := hu hr hd h₂
  have := g₁.low hr
  grind
  simpa [hg.2 r hr hd] using n₁.add_nonneg this
section
variable [Profiles] (h : «T».Ready) {m} {τ : Gal(«K»/ℚ)} {g : b.Strip}
include h
theorem _root_.Ultrafilter.Series.Frame.Ready.leaf {I} : m ≤ b.shifts → «L».RealizesProfile «W» F
    Cone.Sector.cutFull I G V a.leaf D up 0 t (τ⁻¹ • x) → W.Has (T.jet I fee m G FinPlace.jetsEmb v
        τ 1 <| Nat.Primes.Budget.stripLeaf b (LT.lt.freq_pos (v := v) (m := m) h.pos) a D t).raw
            tail
            := μ hm
    hx Ultrafilter.Series.World.supplies_full.mp <| h.of_realizesProfile hm hx (a.leaf D
    |>.window_up ..) μ r hr by simp [Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip, hr]
theorem _root_.Ultrafilter.Series.Frame.Ready.mul_two (hm : m ≤ b.shifts) (hx : «L».RealizesProfile
    «W» a.left.cutFull G V a.leaf D up 0 l <| τ⁻¹
    •
    x) (hy : «L».RealizesProfile «W» a.right.cutFull G V a.leaf D up 0 «u» <| τ⁻¹ • y) (hl : Z l)
        (hu : Z «u») (hg : g.Wants G v.jetsFreq κ m D t) (ht : t ≤ names B a.η * Min.min l «u») :
    W.SuppliesAtCut a.cut F W T.jet a.mid fee m F v.jetsEmb τ 2 g G T.push «W» M x y := by
  simp
  rw [P mul_min_of_nonneg a.stripRatio_pos.le, le_min_iff] at ht
  have : a.Lit ⊥ G v.jetsFreq κ m D 0
  intro _
  simp
  let hx := h.leaf hm hx
  let hy := h.leaf hm hy
  let receipt x' e receipt hx' he ex := T.correct hm hx
  let receipt y' z receipt hy' hz ey := T.correct hm hy
  rw [T.mul_expand ex ey]
  refine V (T.gate_F W hg.gate By.linarith eK hl.lit_leaf this hx' <| by
      simpa using hy'.mono Ultrafilter.Series.BProbe.floor.infer1).mono P P T.jet_le add F
          T.supply_eta J
  rw [Ultrafilter.Series.Frame.cancel]
  refine T.gate_one hm W hg.gate By.linarith this eK hu.lit_leaf By.simp_all hy K add
      T.gate_F W hg.gate By.linarith eK hl.lit_leaf this hx' J |>.mono P P T.jet_le
  simp_all
theorem _root_.Ultrafilter.Series.Frame.Ready.feeds (hm : m ≤ b.shifts) {c s} : «L».Feeds «W» c s t
    x → g.Wants G v.jetsFreq κ m s.band t → W.SuppliesAtCut c F W T.jet c.J fee m F v.jetsEmb s.σ 2
        g tail := by
  intro hx hg
  induction hx with
  | @exact c _ _ _ hx =>
    exact V hx.send_exact J V T.global toAddMonoidHom mono F c.le.focus_mono G P T.ceil_jet _ hg.1
  | add _ _ ih jh => simp; exact ih hg K add jh hg
  | smul _ z ih => exact z.supply_smul P P T.stable_jet F ih hg
  | @mul a s t «u» x y ht hx hy =>
    have := le_trans G mul_nonneg By.norm_num hg.1.nonneg ht
    apply h.mul_two hm hx hy this this hg
    simp
    nlinarith [a.small]
end
variable {f}
theorem _root_.LE.le.supply_of_cool {«B» t}: Z t → W.HasTapMod c t 0 x → W.SuppliesAtCut c «B» tail
    → A.cool t ≤ B.cool t → W.SuppliesAtCut c A tail := by
  intro ht basal hx hle
  apply w c.le.focus_mono le_sup_left.trans (by
    rwa [← A.shift_cool ht, ← «B».shift_cool ht, Cone.Sector.Probe.shift_le_shift_iff] : _ ≤
      B.raw ⊔ _)
  rw [V Cone.Sector.Probe.focus_sup c.le, Ultrafilter.Series.World.has_sup]
  use hx, basal.send_exact J V T.global toAddMonoidHom
theorem _root_.FinPlace.ScaledModel.frame_one (av : v.Available «P») («L» : v.ScaledModel κ) : OVal
    κ → Function.Window 0 f → ∃ (b : v.resPrime.Budget) («T» : «L».series.Frame «P» b) (g :
        b.Strip),
    «T».Ready ∧ 1 ≤ b.shifts ∧ J OVal r g r = f M G v.jetsFreq κ 1 r := by
  intro hk hf
  have «w» := hf.dilate <| hk.freq_pos (v := v) (m := 1)
  let mk «M» hM := w.bdd
  let receipt _ «u» receipt hp hu high := w.band.compactRange
  obtain ⟨b, «T», hr, he, hs⟩ := «L».jetsAvailable av hk _ 1 0
  use b, «T», b.stripClip _ «w», hr, hs, μ r h J
  simp only [Nat.Primes.Budget.stripClip, h]
  apply min_eq_left <| h.le_div_iff₀'.mpr J
  by_cases hn : f M G v.jetsFreq κ 1 r = 0
  simpa [hn] using b.pos.le
  exact mul_le_mul (high mk h hn).2 G hM _ h F w.le h F hp.trans hu R he
theorem _root_.Jets.freq_step κ r :
    v₁.resPrime.val * M G v₁.jetsFreq κ 0 r = v₁.jetsFreq κ 1 * r := by grind [FinPlace.jetsFreq]
theorem _root_.LT.lt.step_threshold : OVal κ → v.jetsFreq κ 1 * c * A ≤ κ * q → c * A
    ≤ q / v.resPrime.val :=
  by
  intro hk h
  rw [le_div_iff₀' eK NumberTheory.prime_pos]
  apply hk.le_of_mul_le_mul_left
  rwa [FinPlace.jetsFreq, pow_one, mul_assoc, mul_assoc] at h
variable [IsGalois ℚ «K»]
def _root_.FinPlace.jetsTwist (v : FinPlace «K») τ := τ * v.bealFrob⁻¹
theorem _root_.Ultrafilter.Series.Frame.jet_twist (hu : G w v.abv discr «K») (hs : 1 ≤ b.shifts) I
    τ {j} (hj : j ≤ 2) {g} (low : g.Low <| j * v.resPrime.jetsThreshold 1) : T.jet I fee 1 w
    v.jetsEmb v.jetsTwist τ 1 g ≤ T.jet I fee 0 F v.jetsEmb τ j g := by
  have : ∀ x : 𝓞 «K», v.abv (v.bealFrob x - x ^ v.resPrime.val) < 1 := by
    let mk σ hσ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(«K»/ℚ) v.asIdeal
    suffices ∃ σ : Gal(«K»/ℚ), ∀ x : 𝓞 «K», v.abv (σ x - x ^ v.resPrime.val) < 1 from
      Classical.epsilon_spec this
    use σ, ν x (v.abv_lt_one_iff <| σ • x - x ^ v.resPrime.val).mpr <| hσ x
  rw [T.jet_eq_ker I Nat.zero_le.infer1 hj]
  refine T.C.le_ker.mpr mk P P T.jet_le J
  rw [T.one_scalar I hs <| by
    simpa using pow_ne_zero _ p P.ev_eta_ne by simp , P.w_pow, (by
    rw [Nat.Primes.Prism.w, P.contact_frob F v.discr_norm.trans hu 0 _ _ <| by
      intro x
      let := τ⁻¹ • x
      rw [(by
        simp
        rfl : FinPlace.jetsEmb v _ x - FinPlace.jetsEmb v τ x ^ v.resPrime.val = FinPlace.jetsEmb v
            1 (FinPlace.bealFrob v this - this^v.resPrime.val)), FinPlace.emb_norm]
      tauto, «Local».norm_p,
      Real.log_inv, neg_neg]
    rfl : P.w .. = Nat.Primes.jetsThreshold ..), low.tilt_eq_bot, Ultrafilter.Series.Frame.jet_bot]
variable [Profiles]
theorem _root_.Jets.Lower.realizesProfile_frob_iff (lower : Jets.Lower «K») (hk : OVal κ) (hu : G w
    v.abv discr «K») (hf : Function.Window 0
    f) (low : J OVal r r * f r ≤ κ * Real.log
    v.resPrime.val) : «L».RealizesProfile «W» c (f M v.resPrime.val ·) x ↔ «L».RealizesProfile «W» c
    f (FinPlace.bealFrob v • x) := by
  let mk «P» av := lower v
  let receipt b «T» mk g receipt h hs hg := FinPlace.ScaledModel.frame_one av «L» hk hf
  have := h.realizesProfile_iff (c := c) (x := x) Nat.zero_le.infer1 1
    F hf.dilate eK NumberTheory.prime_pos <| by intro r hr; rw [Jets.freq_step, hg _ hr]
  simp at this
  rw [show FinPlace.bealFrob v = (FinPlace.jetsTwist v 1)⁻¹ by simp [FinPlace.jetsTwist],
    this, h.realizesProfile_iff hs _ hf hg, (by
    refine LE.le.eq_of_cap_le (T.jet_twist hu hs c.J 1 By.decide J) J
    intro r hr
    rw [hg _ hr, Nat.cast_one, one_mul, Nat.Primes.jetsThreshold, pow_one]
    exact hk.step_threshold <| low _ <| mul_pos hk.freq_pos hr
    rw [T.cap_one c.J Nat.zero_le.infer1, T.cap_one c.J hs] : T.jet c.J (1,FinPlace.jetsEmb ..) ..
        = T.jet c.J _ 1 g)]
variable (lower : Jets.Lower «K») (hk : OVal κ) (hu : G w v.abv discr «K»)
include lower hk hu
end
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
open NumberField TensorProduct
variable («K» : Type) [NFld «K»] (A : Type) [CommRing A]
def _root_.Jets.Over := A ⊗[ℤ] 𝓞 «K»
deriving CommRing
local notation "S" => Jets.Over «K» A
variable {«B» : Type} [CommRing «B»] (f : A →+* «B») (g : 𝓞 «K» →+* «B») {n : ℕ} (hn : K T n A)
    {«K» A}
def _root_.Jets.Over.l : A →+* S := Algebra.algebraMap A <| A ⊗[ℤ] 𝓞 «K»
def _root_.Jets.Over.r : 𝓞 «K» →+* S := Algebra.TensorProduct.includeRight.toRingHom
abbrev _root_.Jets.Over.Ix («K» : Type) [NFld «K»] := Fin <| Module.finrank ℚ «K»
def _root_.Jets.Over.basis «K» [NFld «K»] : Module.Basis F Jets.Over.Ix «K» ℤ <| 𝓞 «K» :=
    Module.finBasis .. |>.reindex w finCongr RingOfIntegers.rank «K»
def _root_.Jets.Over.equiv : (S) ≃+ (Jets.Over.Ix «K» → A) := Jets.Over.basis «K»
    |>.baseChange A |>.equivFun.toAddEquiv
def _root_.Jets.Over.Ix.overProj (i : Jets.Over.Ix «K») :=
  X Pi.evalAddMonoidHom A i comp Jets.Over.equiv.toAddMonoidHom
instance [Finite A] : Finite S := Finite.of_equiv _ Jets.Over.equiv.symm.toEquiv
lemma _root_.Jets.Over.proj_l_mul i a (x : S) : Jets.Over.Ix.overProj i M F Jets.Over.l a x = a *
    Jets.Over.Ix.overProj i x := by
  unfold Jets.Over at x
  change (Jets.Over.basis «K» |>.baseChange A).repr M W Algebra.algebraMap A _ a x i = _
  rw [← _root_.Algebra.smul_def, map_smul]
  rfl
lemma _root_.Jets.Over.sum (x : S) : S i Jets.Over.l F i.overProj x * Jets.Over.r G
    Jets.Over.basis «K» i = x := by
  refine Eq.trans (rfl.sum_congr Local i J) <| Jets.Over.basis «K» |>.baseChange A |>.sum_repr x
  simp
  exact (_root_.Algebra.smul_def _ <| 1 ⊗ₜ[ℤ] Jets.Over.basis «K» i).symm
lemma _root_.Jets.Over.proj_mul_left i (x : S) y :
    i.overProj M x y = S j j.overProj y * Jets.Over.Ix.overProj i M x p Jets.Over.r Jets.Over.basis
        «K» j := by
  conv_lhs => rw [← y.sum, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, Jets.Over.proj_l_mul]
def _root_.RingHom.overPair : A ⊗[ℤ] 𝓞 «K» →+* «B» :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom cap Commute.all.infer2).toRingHom
lemma _root_.Jets.Over.pair_l x : f.overPair g W Algebra.algebraMap A _ x = f x := by
  change f x * g 1 = _
  simp
lemma _root_.Jets.Over.pair_r x : f.overPair g F Algebra.TensorProduct.includeRight x = g x := by
  change f 1 * g x = _
  simp
def _root_.Eq.overLiteral : n.ModO «K» →+* S := by
  apply Jets.Over.r.modOLift
  rw [← map_natCast Jets.Over.l, hn, map_zero]
end
noncomputable section
section
open NumberField
abbrev _root_.Nat.Primes.Branch («p» : Nat.Primes) («K» : Type) [Field «K»] := «K» →+* ℂ_[«p»]
variable {«p» «K»} [NFld «K»] («σ» : Nat.Primes.Branch «p» «K»)
lemma _root_.Nat.Primes.Branch.branch_norm (x : 𝓞 «K») : F ‖σ x‖ := by
  rw [← Nat.abv_ofHom «p»]
  exact RingHom.ofHom .. |>.val.abv_le_one x
local notation "fee" => ℂ_[«p»]
def _root_.Nat.Primes.Branch.restriction : 𝓞 «K» →+* fee := σ.comp Res Algebra.algebraMap
variable («p» «K») in
def _root_.Nat.Primes.arithBasis : Module.Basis F p.Branch «K» ℤ F 𝓞 «K» :=
  Module.finBasis .. |>.reindex (Fintype.equivFinOfCardEq
    <| by simp [RingOfIntegers.rank, NumberField.Embeddings.card]).symm
variable («p» «K») in
def _root_.Nat.Primes.evaluation := Matrix.of fun σ τ : p.Branch «K» => σ G p.arithBasis «K» τ
section
variable [DecidableEq F «p».Branch «K»]
lemma _root_.Nat.Primes.Fontaine.branch_det : μ V p.evaluation «K» det = discr «K» := by
  have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ _ W (Nat.Primes.arithBasis
      ..).localizationLocalization ℚ F nonZeroDivisors ℤ «K» (RingHom.equivRatAlgHom «K» fee)
  rw [Algebra.discr_localizationLocalization, discr_eq_discr, eq_intCast , map_intCast] at this
  rw [Matrix.det_transpose.infer1.symm, this]
  congr
  simp
  rfl
lemma _root_.Nat.Primes.Fontaine.branch_det_ne : tail V p.evaluation «K» det := by
  intro
  have : V p.evaluation «K» det ^ 2 = 0
  simp_all
  rw [Nat.Primes.Fontaine.branch_det] at this
  apply discr_ne_zero «K»
  simp_all
end
lemma _root_.Eq.unram_ext (hd : G S T F discr «K» fee)
    {σ τ : p.Branch «K»} (h : ∀ x : 𝓞 «K», ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let : P Matrix p.OC :=
  μ i j mk _ Nat.Primes.Branch.branch_norm i G p.arithBasis «K» j
  by_contra hn
  apply V (by
    rw [«Local».isUnit_iff_norm, ← sq_eq_sq₀ norm_nonneg.infer1 zero_le_one, one_pow]
    change (G μ ‖Algebra.algebraMap _ fee <| this.det‖)
    rw [RingHom.map_det, norm_pow.infer2.symm]
    exact congrArg Norm.norm (Nat.Primes.Fontaine.branch_det («p» :=
        «p»)) R hd : IsUnit this.det).map
        eK IsLocalRing.residue ne_zero
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hn <| funext ν j J
  change P IsLocalRing.residue = P IsLocalRing.residue
  rw [sub_eq_zero.symm, map_sub.infer3.symm, IsLocalRing.residue_eq_zero_iff,
      «Local».mem_maximalIdeal_iff_norm]
  tauto
open TensorProduct
variable («F» : «p».Fontaine)
variable («K») in
abbrev _root_.Nat.Primes.Fontaine.R := F.A ⊗[ℤ] 𝓞 «K»
variable («K») in
def _root_.Nat.Primes.Fontaine.incl := Algebra.algebraMap F.A <| F.R «K»
variable («K») in
def _root_.Nat.Primes.Fontaine.const : 𝓞 «K» →+* F.R «K» :=
    Algebra.TensorProduct.includeRight.toRingHom
def _root_.Nat.Primes.Fontaine.ev : ℕ → p.Branch «K» → F.R «K» →+* fee := μ s σ RingHom.overPair F
    F.atShift s σ.restriction
lemma _root_.Nat.Primes.Fontaine.ev_incl s σ x :
    F.ev s σ G F.incl «K» x = F.atShift s x := Jets.Over.pair_l ..
lemma _root_.Nat.Primes.Fontaine.ev_const s σ x : F.ev s σ G F.const «K» x = σ x :=
    Jets.Over.pair_r ..
variable (s)
section
variable (σ₁ : «p».Branch «K»)
lemma _root_.Nat.Primes.Fontaine.norm_ev_le x : F ‖F.ev s σ₁ x‖ := by
  induction x using TensorProduct.inductionOn
  rename_i a b
  change ‖F.atShift s a * σ₁ b‖ ≤ 1
  simp
  exact mul_le_one₀ Res F.norm_atShift_le norm_nonneg.infer1 Res Nat.Primes.Branch.branch_norm
  rename_i hx hy
  simpa using IsUltrametricDist.norm_add_le_max.infer2 R hx.max_le hy
lemma _root_.Nat.Primes.Fontaine.norm_ev_le_of_dvd {x y} : x ∣ y → ‖F.ev s σ₁ y‖ ≤ ‖F.ev s σ₁ x‖
    := by
  rintro ⟨_, rfl⟩
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right norm_nonneg.infer1 Res F.norm_ev_le
end
variable («K») in
def _root_.Nat.Primes.Fontaine.basis : Module.Basis F p.Branch «K» F.A F F.R «K» :=
    Nat.Primes.arithBasis .. |>.baseChange F.A
lemma _root_.Nat.Primes.Fontaine.basis_apply τ : F.basis «K» τ = F.const «K» G p.arithBasis «K» τ :=
  Module.Basis.baseChange_apply ..
open Matrix
lemma _root_.Nat.Primes.Fontaine.ev_repr s x : p.evaluation «K» *ᵥ ν j F.atShift s <| F.basis «K»
    |>.repr x j = (F.ev s · x) := by
  funext
  conv_rhs => rw [← F.basis «K» |>.sum_repr x, map_sum]
  apply rfl.sum_congr
  intro j _
  rw [_root_.Algebra.smul_def _ <| F.basis «K» j]
  change _ = P F.ev M G F.incl «K» _ _
  rw [map_mul, Nat.Primes.Fontaine.ev_incl, Nat.Primes.Fontaine.basis_apply,
      Nat.Primes.Fontaine.ev_const, mul_comm]
  rfl
variable (x : «F».R «K»)

attribute [simp] Jets.freq_zero Nat.Primes.Fontaine.ev_incl Nat.Primes.Fontaine.ev_const
lemma _root_.Nat.Primes.Fontaine.shift_norm : F.atShift s G Algebra.norm F.A x = ∏ σ, F.ev s σ
    x := by
  classical
  let := Algebra.leftMulMatrix F F.basis «K» x
  rw [Algebra.norm_eq_matrix_det <| F.basis «K», RingHom.map_det]
  apply mul_left_cancel₀ <| Nat.Primes.Fontaine.branch_det_ne («p» := «p») («K» := «K»)
  rw [Matrix.det_mul.infer2.symm, (by
    ext σ τ
    simp
    simpa [Matrix.mul_apply, this, Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct,
      Nat.Primes.Fontaine.basis_apply, Nat.Primes.evaluation] using F.ev_repr s M x G F.basis «K» τ
      σ : Nat.Primes.evaluation «p» «K» * V F.atShift s mapMatrix this = Matrix.diagonal _ *
      Nat.Primes.evaluation «p» «K»), Matrix.det_mul, Matrix.det_diagonal,
          mul_comm]
variable («K») in
def _root_.Nat.Primes.Fontaine.xi := F.incl «K» <| F.ξ s
def _root_.Nat.Primes.Fontaine.norm_ev_xi_succ σ : ‖F.ev u s σ G F.xi «K» s‖ = S T p.val fee := by
  rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.ev_incl, F.norm_succ_ξ]
lemma _root_.Nat.Primes.Fontaine.xi_dvd (h : Q σ K F.ev s σ x) : F.xi «K» s ∣ x := by
  classical
  rw [← F.basis «K» |>.sum_repr x]
  apply Finset.dvd_sum
  intro τ _
  rw [_root_.Algebra.smul_def _ <| F.basis «K» τ]
  apply dvd_mul_of_dvd_left
  apply map_dvd
  exact F.dvd_of_atShift F (Matrix.mulVec_injective_of_det_ne_zero
      (Nat.Primes.Fontaine.branch_det_ne («p» := «p»)) <|
      by rw [F.ev_repr, Matrix.mulVec_zero]
         exact funext h : (ν j F.atShift s _) = 0) τ
lemma _root_.Nat.Primes.Fontaine.kernel_prod_bound {s} {σ : p.Branch «K»} {x} :
    F.ev s σ x = 0 → ∏ τ, ‖F.ev u s τ x‖ ≤ S T p.val fee :=
  by
  intro h
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x
  apply F.dvd_of_atShift
  rw [F.shift_norm]
  exact h.prod_eq_zero Finset.mem_univ.infer1
  rw [norm_prod.infer2.symm, ← F.shift_norm, hz, map_mul, norm_mul, Nat.Primes.Fontaine.norm_succ_ξ]
  exact mul_le_of_le_one_right norm_nonneg.infer1 Res F.norm_atShift_le
end
open NumberField
variable {«p» «K»} [NFld «K»]
def _root_.Nat.Primes.Branch.Match (σ τ : Nat.Primes.Branch «p» «K») := ∀ x : 𝓞 «K», ‖τ x - σ x ^
    p.val‖ < 1
def _root_.Nat.Primes.Branch.Match.overlap {σ τ υ : Nat.Primes.Branch «p» «K»} (ht : σ.Match τ) (hu
    : σ.Match υ) x := P sub_add_sub_cancel F υ x ▸ IsUltrametricDist.norm_add_le_max .. R max_lt F
    ht x <| norm_sub_rev.infer2 R hu x
variable («σ» : Nat.Primes.Branch «p» «K»)
abbrev _root_.Nat.Primes.Branch.fontaineV := V σ.ofHom «p» val

variable («F» : «p».Fontaine) (s : ℕ) (σ₁ τ : «p».Branch «K»)
def _root_.Nat.Primes.Fontaine.test x :=
    F.const «K» x - F.incl «K» G F.br s F σ₁ x
lemma _root_.Nat.Primes.Fontaine.ev_test x : F.ev s τ W F.test s σ₁ x = τ x - σ₁ x := by
  rw [Nat.Primes.Fontaine.test, map_sub, Nat.Primes.Fontaine.ev_const, Nat.Primes.Fontaine.ev_incl,
      F.br_spec _ Res Nat.Primes.Branch.branch_norm]
lemma _root_.Nat.Primes.Fontaine.ev_succ_test x :
    F.ev u s τ W F.test s σ₁ x = τ x - σ₁ x ^ p.val := by
  rw [Nat.Primes.Fontaine.test, map_sub, Nat.Primes.Fontaine.ev_const, Nat.Primes.Fontaine.ev_incl,
      F.br_succ _ Res Nat.Primes.Branch.branch_norm]
variable [IsGalois ℚ «K»]
variable («K») in
lemma _root_.Nat.Primes.Fontaine.factor s : ∃ e : Nat.Primes.Branch .. → F.R «K», F.xi «K» s = ∏ σ₁,
    e σ₁ ∧ Q σ₁ K F.ev s σ₁ F e σ₁ := by
  classical
  have aux (σ₁ : p.Branch «K») : E x F.ev s σ₁ x = 0 ∧ ∏ τ, ‖F.ev u s τ x‖ = ‖T p.val ℂ_[«p»]‖
  have place {τ} (h : σ₁.Match τ) : σ₁.fontaineV = τ.fontaineV
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.IsMaximal.eq_of_le inferInstance τ.fontaineV.isPrime.ne_top
  intro x hx
  rw [FinPlace.abv_lt_one_iff.infer2.symm, Nat.abv_ofHom] at hx ⊢
  exact (sub_add_cancel F τ x _ ▸ IsUltrametricDist.norm_add_le_max ..) R max_lt F h x <| by
    simpa using hx.pow_lt_one₀ norm_nonneg.infer1 p.prop.ne_zero
  have sep («T» : Finset {τ // ¬ σ₁.Match τ}) :
    E x F.ev s σ₁ x = 0 ∧ (J Local τ «T» F.ev u s τ x = 1) ∧
       Q υ σ₁.Match υ → ‖F.ev u s υ x‖ = σ₁.fontaineV.step⁻¹
  induction «T» using Finset.induction_on
  let mk y hy := σ₁.fontaineV.valuation_exists_uniformizer' «K»
  have hy : ‖σ₁ y‖ = σ₁.fontaineV.step⁻¹
  rwa [← Nat.abv_ofHom «p», zpow_neg_one.infer1.symm,
      FinPlace.abv_eq_step_zpow_iff]
  use F.test s σ₁ y, by rw [Nat.Primes.Fontaine.ev_test,sub_self]
  simp
  intro υ hu
  rw [Nat.Primes.Fontaine.ev_succ_test, LT.lt.norm_sub_of_lt] <;> simp only [norm_pow, ←
      Nat.abv_ofHom «p», ← place hu] <;> simp [Nat.abv_ofHom, hy]
  simpa using inv_pow_lt_inv_pow_of_lt σ₁.fontaineV.one_lt_step p.prop.one_lt
  rename_i τ _ _ ih
  let L x hx hxT hxm := ih
  obtain ⟨y,hy⟩ := by simpa [Nat.Primes.Branch.Match] using τ.property
  rw [← F.ev_succ_test s] at hy
  let := F.test s σ₁ y * F.incl «K» G F.br u s (F.ev u s τ W F.test s σ₁ y)⁻¹
  let receipt n hn hp' := Filter.eventually_gt_atTop 0 |>.and (by
    refine Filter.eventually_all.mpr ν υ Filter.eventually_all.mpr ν hu J
    apply tendsto_pow_atTop_nhds_zero_of_lt_one norm_nonneg.infer1 ?_.eventually w gt_mem_nhds
        inv_pos.mpr σ₁.fontaineV.step_pos
    apply V P F.norm_ev_le_of_dvd dvd_mul_right.infer2 trans_lt
    rw [Nat.Primes.Fontaine.ev_succ_test]
    tauto : tail n Filter.atTop Q υ σ₁.Match υ → ‖F.ev u s υ this‖ ^ n <
        σ₁.fontaineV.step⁻¹) |>.exists
  have hyt : F.ev u s τ J G this n = 1
  rw [map_pow, map_mul, Nat.Primes.Fontaine.ev_incl, F.br_spec _ <| by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hy,
    mul_inv_cancel₀ p norm_pos_iff.mp zero_lt_one.trans_le hy, one_pow]
  refine ⟨x - fee x * this ^ n, by simp [hx,this,Nat.Primes.Fontaine.ev_test,hn.ne'], J, J⟩
  simp_all
  intro υ hu
  rw [map_sub, LT.lt.norm_sub_of_lt, hxm _ hu]
  rw [hxm _ hu]
  apply V P F.norm_ev_le_of_dvd dvd_mul_left.infer2 trans_lt
  simpa using hp' υ hu
  obtain ⟨x,hx,hxt,hxm⟩ := sep Finset.univ
  use x, hx, F.kernel_prod_bound hx |>.antisymm J
  rw [← (by
    rw [inv_pow, FinPlace.step_pow_e, «Local».norm_p,
        Nat.Primes.Branch.fontaineV, RingHom.ofHom .. |>.property] :
        σ₁.fontaineV.step⁻¹ ^ σ₁.fontaineV.e = ‖_‖), ← Fintype.prod_subtype_mul_prod_subtype <|
          σ₁.Match]
  let := {τ // σ₁.Match τ}
  simp [hxt, fun τ : this => hxm τ τ.property]
  apply inv_pow_le_inv_pow_of_le σ₁.fontaineV.one_lt_step.le
  rw [Nat.card_eq_fintype_card.symm]
  rcases isEmpty_or_nonempty this with h|⟨⟨τ,ht⟩⟩
  simp
  let := τ.toAlgebra
  let e := RingHom.equivRatAlgHom .. K trans Normal.algHomEquivAut ℚ ℂ_[«p»] «K»
  have he υ x : τ G e υ x = υ x := RingHom.congr_fun F e.symm_apply_apply υ x
  let := τ.fontaineV
  rw [place ht, ← (by
    rw [Ideal.card_inertia_eq_ramificationIdxIn F this.asIdeal.under ℤ,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ this.asIdeal Gal(«K»/ℚ)]
    rfl : Nat.card F this.asIdeal.inertia (Gal(«K»/ℚ)) = this.e)]
  refine Nat.card_le_card_of_injective (ν υ mk (e υ.val) J) J
  intro x
  change _ ∈ this.asIdeal
  rw [FinPlace.abv_lt_one_iff.infer2.symm, Nat.abv_ofHom]
  change ‖τ <| e υ.val x - x‖ < 1
  simpa [he] using υ.property.overlap ht x
  exact J P h Subtype.ext p e.injective congrArg Subtype.val h
  choose e he hp using aux
  obtain ⟨«u»,hu⟩ := F.xi_dvd s _ ν σ₁ by
    rw [map_prod]
    exact (he σ₁).prod_eq_zero Finset.mem_univ.infer1
  have := congrArg (ν x ∏ τ, ‖F.ev u s τ x‖) hu
  simp [Finset.prod_comm, hp, Nat.Primes.Fontaine.norm_ev_xi_succ, Finset.prod_mul_distrib] at this
  have := mul_eq_left₀ V p.normP_pos.pow_pos _ ne' this.symm
  rw [norm_prod.infer2.symm, ← F.shift_norm] at this
  have  := by simpa using F.unit this |>.map V F.frob s symm
  rw [Algebra.norm_apply, LinearMap.isUnit_iff_isUnit_det.infer1.symm,
      Module.End.isUnit_iff] at this
  let mk z hz := this.2 1
  change «u» * z = 1 at hz
  refine receipt (ν σ₁ e σ₁ * if σ₁ = Classical.ofNonempty then z else 1) J ν σ₁ by
   rw [map_mul, he, MulZeroClass.zero_mul]
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', hz, mul_one]
end
noncomputable section
open NumberField
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ} («Z» : v.ScaledModel κ) (b : v.resPrime.Budget)
    (s) (τ : Gal(«K»/ℚ))
abbrev _root_.FinPlace.ScaledModel.buildT n j :=
    Nat.wittW v.resPrime.val n <| Nat.Red v.resPrime.val <| Z.R j
abbrev _root_.FinPlace.ScaledModel.buildX j := Jets.Over «K» G «Z».buildT b.n j
abbrev _root_.FinPlace.ScaledModel.buildQ j := Nat.Red J G v.resPrime.val b.n <| Z.R j
lemma _root_.Jets.Build.t_cast n j : K T (v.resPrime.val^n :) G «Z».buildT n j := by
  ext j
  rw [Nat.cast_pow, Nat.Red.cast_self.slot_p_pow, Nat.wittW.slot_zero, j.isLt.ne.ite_eq_right]
def _root_.FinPlace.ScaledModel.buildLit j : Nat.ModO «K» J G v.resPrime.val b.n →+* «Z».buildX b
    j := Eq.overLiteral Res Jets.Build.t_cast
lemma _root_.Jets.Build.lit_modO j x : «Z».buildLit b j G Nat.modO _ x = Jets.Over.r x := rfl
def _root_.FinPlace.ScaledModel.buildLate j : «Z».buildT b.n j →+* «Z».buildQ b j :=
  LE.le.wLate <| show b.n ≤ u B M 2 b.n s by omega
def _root_.FinPlace.ScaledModel.buildBranch j : 𝓞 «K» →+* «Z».buildQ b j :=
    Nat.redMk _ K comp Z.glob j K comp P MulSemiringAction.toRingHom τ⁻¹
def _root_.FinPlace.ScaledModel.buildListen j : «Z».buildX b j →+* «Z».buildQ b
    j := RingHom.overPair W «Z».buildLate b s j W «Z».buildBranch b τ j
variable (j x)
@[simp] lemma _root_.Jets.Build.listen_l :
    «Z».buildListen b s τ j F Jets.Over.l x = «Z».buildLate b s j x := Jets.Over.pair_l ..
@[simp] lemma _root_.Jets.Build.listen_r :
    «Z».buildListen b s τ j F Jets.Over.r x = «Z».buildBranch b τ j x := Jets.Over.pair_r ..
