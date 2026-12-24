import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField
variable {ι } {«u» : Ultrafilter ι} {L : «u».Series}
  {«p» : Nat.Primes} {«K» : Type} [Field «K»]
section
/-! ## Reduction -/

variable {I}
section Reduction
variable {m n : ℕ}
variable (h : m ∣ n)
/-- Residue ring reduction. -/
def _root_.Dvd.dvd.jetsReduce : n.ModO «K» →+* m.ModO «K» := by
  apply m.modO.modOLift
  obtain ⟨_, rfl⟩ := h; simp
@[simp] theorem _root_.Jets.reduce_modO h (x : 𝓞 «K») :
    Dvd.dvd.jetsReduce h F n.modO x = m.modO x := rfl
theorem _root_.Dvd.dvd.surj_reduce : Function.Surjective <| h.jetsReduce («K» := «K») := by
  intro y
  obtain ⟨x, rfl⟩ := y.modO_surjective
  exact mk _ Jets.reduce_modO ..

def _root_.Dvd.dvd.jetsDown : ι → n.ModO «K» →+ m.ModO «K» := k h.jetsReduce.toAddMonoidHom
@[simp] theorem _root_.Jets.down_modO h (i : ι) (x : 𝓞 «K») :
    Dvd.dvd.jetsDown h i F n.modO x = m.modO x := rfl

variable {t}
  [NumberField «K»]
end Reduction

/-! ## Teichmüller term -/

section
variable («p» )
def _root_.Nat.Primes.jetsThreshold m   := Real.log p.val / p.val ^ m
end
theorem _root_.Nat.Primes.jetsThreshold_pos «p» m : OVal Nat.Primes.jetsThreshold «p» m :=
  div_pos F Nat.prime_log_pos «p» <| pow_pos w one_pos.trans Nat.prime_one_lt «p» m
@[simp] theorem _root_.Jets.threshold_zero «p» : Nat.Primes.jetsThreshold «p» 0 = Real.log p.val :=
    by
  simp [Nat.Primes.jetsThreshold]

variable [NumberField «K»] {b } {«P» : p.Prism «K»} {g : Nat.Primes.Budget.Strip b}
section
variable («T» : L.Frame «P» b) (I)
variable (m d : ℕ)

theorem _root_.Ultrafilter.Series.Frame.kill_teich_p_pow (hl : g.Low <| d * p.jetsThreshold m) :
    T.C.star (P.teich m p.val^d) G T.F I g = ⊥ := by
  rw [← T.F_bot I, ← hl.tilt_eq_bot]
  let : p.jetsSlot «K» := fee m Classical.ofNonempty
  have he  :=
    P.ev_teich m this.2 _ <|
        by rw [«Local».norm_p («p» :=
        «p»)]; exact inv_le_one_of_one_le₀ V Nat.prime_one_lt «p» le
  rw [Ultrafilter.Coeff.star, T.teich I this G pow_mem Res P.isTeich_teich _ _ k g.tilt_apply Res
      P.w_nonneg,
      P.w_pow, (by
    rw [Nat.Primes.Prism.w, he, «Local».norm_p, Real.log_inv,
        neg_neg]; rfl : P.w .. = Nat.Primes.jetsThreshold ..)]
  intro h0
  have := congrArg F P.ev this h0
  rw [map_zero, map_pow, he] at this
  apply P pow_ne_zero this
  exact_mod_cast p.prop.ne_zero

variable {m }
section
variable (hl : g.Low F p.jetsThreshold m)
include hl
theorem _root_.Ultrafilter.Series.Frame.kill_p_sub_xi : T.C.star C p.val F P.xi m G T.F I g = ⊥ :=
    by
  rw [P.xi_def]
  simpa using T.kill_teich_p_pow I m 1 <| by simpa

end

/-! ## Nilpotence -/

theorem _root_.Ultrafilter.Series.Frame.nilp (hm : m ≤ b.shifts) g : T.C.star (P.xi m ^ b.n) G T.F
    I g = ⊥ := by
  let mk d receipt hd he hdvd := b.enough
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine le_bot_iff.mp <| P T.C.star_sum _ R Finset.sup_le Local i le_bot_iff.mpr J
  rcases le_or_gt d i with hi | hi
  apply T.C.kill_dvd <| T.kill_teich_p_pow I m d (by
  refine μ _ hr g.low hr |>.trans J
  rw [Nat.Primes.jetsThreshold, ← mul_div_assoc, le_div_iff₀' <| pow_pos w one_pos.trans
      Nat.prime_one_lt «p» m]
  exact mul_le_mul_of_nonneg_right G pow_le_pow_right₀ V Nat.prime_one_lt «p» le hm b.pos.le
      |>.trans
      he)
  exact dvd_mul_of_dvd_left G dvd_mul_of_dvd_left F X pow_dvd_pow _ hi trans G pow_dvd_pow_of_dvd
      (by simp) _ _ _
  apply T.C.kill_dvd
  apply T.C.star_zero_of
  filter_upwards [T.compatible _] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, Nat.ModO.cast_self, map_zero] at h
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have : p.val^i ∣ b.n.choose i := by
    generalize b.n = n at hd hdvd ⊢
    rcases i with _|i
    simp
    cases n
    omega
    rw [← mul_dvd_mul_iff_right i.succ_ne_zero, ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      F X mul_dvd_mul p F pow_dvd_pow p.val by omega G Nat.dvd_factorial (by omega) hi.le trans
          hdvd _
  have := Nat.cast_dvd_cast (α := P.R) this
  simp at this
  apply dvd_trans _ <| mul_dvd_mul dvd_rfl this
  rw [← pow_add, Nat.sub_add_cancel <| hi.le.trans hd]

/-! ## Full rank -/

variable {D t}
theorem _root_.Ultrafilter.Series.Frame.lit_xi_pow (hd : p.Period D) (hf : g.Flat D t) (hl : g.Low
    F p.jetsThreshold m)
    i j (h : b.n = i + j) :
    X T.C.star (P.xi m ^ i) G T.F I g pull T.lit =
      t.bProbeTap.pull F Dvd.dvd.jetsDown G pow_dvd_pow p.val (by omega : j ≤ b.n) := by
  rw [← T.C.star_congr G T.C.kill_dvd G T.kill_p_sub_xi I hl Res sub_dvd_pow_sub_pow, ←
    Nat.cast_pow, ← map_natCast P.of, T.lit_star]
  erw [T.saturate I _ hd hf]
  let := pow_dvd_pow p.val (by omega : j ≤ b.n)
  have auxLemma {A «B» «C» } [Finite A] [Finite «B»] [Finite «C»]
    [AddCommGroup A] [AddCommGroup «B»] [AddCommGroup «C»] (f : A →+ «B») (g : A →+ «C»)
    (h : Q x g x = 0 → f x = 0) :
    t.bProbeTap.pull G Function.const _ f ≤
      t.bProbeTap.pull J k g
  intro «W» x hx
  rw [Ultrafilter.Series.BProbe.has_pull, hf.1.raw_tap] at hx ⊢
  let := Function.invFun g
  have eq x : f w this g x = f x
  rw [← sub_eq_zero, ← map_sub]
  apply h
  simp [this, Function.invFun_eq]
  use hx.1
  simpa  [eq] using hx.2.tap_map μ _ y f <| this y
  have hk (x : Nat.ModO «K» J G p.val b.n) : Nat.modO _ (p.val ^ i : ℕ) * x =
      0 ↔ this.jetsReduce x = 0
  obtain ⟨y, rfl⟩ := x.modO_surjective
  rw [← map_mul, Jets.reduce_modO, Beal.modO_eq_zero, Beal.modO_eq_zero, h, pow_add, Nat.cast_mul,
    mul_dvd_mul_iff_left <| by exact_mod_cast NeZero.ne J G p.val i]
  exact le_antisymm (P auxLemma ν x hk x) F P auxLemma ν x hk x
variable (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.loss_xi g :
    T.C.loss F P.xi m G T.F I g = Module.finrank ℚ «K» * g.area := by
  have hb : 1 ≤ b.n := le_trans (by decide) b.big
  have auxLemma g :
    X T.C.star F P.xi m G T.F I g «cap» =
      C b.n 1 * Module.finrank ℚ «K» * g.area
  apply T.saturation I (A:= ν g T.C.star ..) G Jets.Curved.pull F T.interp_F I _ (ν g T.C.star_le G
      T.stable_F I _ _) _ _ F p.jetsThreshold_pos m ..
  intro f g
  rw [Ultrafilter.Series.Frame.F_sup, Ultrafilter.Coeff.star_sup]
  intro g
  rw [T.C.cap_star, Ultrafilter.Series.Frame.cap_F, mul_assoc, sub_mul, one_mul]
  apply sub_le_sub_left
  apply le_of_mul_le_mul_left _ (by positivity : OVal T b.n ℝ)
  rw [← T.cap_F I, ← T.C.loss_of_kill <| T.nilp I hm g]
  exact T.C.loss_pow G T.stable_F I g ..
  intro g D t hd hf hl
  have := T.lit_xi_pow I hd hf hl 1 C b.n 1 <| by omega
  rw [pow_one] at this
  apply le_trans _ <| Ultrafilter.Series.BProbe.cap_pull_le T.lit _
  rw [this, Ultrafilter.Series.BProbe.cap_pull eK Dvd.dvd.jetsDown _ <|
      Filter.Eventually.of_forall k Dvd.dvd.surj_reduce _,
      hf.1.cap_tap, Nat.ModO.card, hf.area,
    hd.len]
  simp [Real.log_pow,hb.cast_sub]
  linarith
  grind
  rw [Ultrafilter.Coeff.loss, Ultrafilter.Series.Frame.cap_F, auxLemma ]
  ring

theorem _root_.Ultrafilter.Series.Frame.full g : T.C.Full F P.xi m b.n <| T.F I g :=
  by
  use T.stable_F I g, T.nilp I hm g
  rw [T.loss_xi I hm, Ultrafilter.Series.Frame.cap_F]

/-! ## Each branch contributes -/

end
end

section
variable [NumberField «K»] {b} {«P» : p.Prism «K»}
  («T» : L.Frame «P» b) (I)
  {m j s f g t}
/-! ## Blocks -/

/-- Frame probe for a whole shifted ξ to depth j. -/
def _root_.Ultrafilter.Series.Frame.block m j g   := T.C.star (P.xi m ^ C b.n j) <| T.F I g
section
variable (m j)
theorem _root_.Ultrafilter.Series.Frame.stable_block g : T.block I m j g |>.Stable :=
  T.C.stable_star G T.stable_F I g _
theorem _root_.Ultrafilter.Series.Frame.block_le g : T.block I m j g ≤ T.F I g :=
  T.C.star_le G T.stable_F I g _
@[simp] theorem _root_.Ultrafilter.Series.Frame.block_bot : T.block I m j ⊥ = ⊥ := by
    simp [Ultrafilter.Series.Frame.block]
theorem _root_.Ultrafilter.Series.Frame.block_mono : Monotone <| T.block I m j :=
  J P h T.C.star_mono _ <| T.F_mono I h
theorem _root_.Ultrafilter.Series.Frame.block_one_le_two m g : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti G T.stable_F I g <| pow_dvd_pow _ <| by omega
theorem _root_.Ultrafilter.Series.Frame.cancel_block m g :
    T.C.star F P.xi m (T.block I m 2 g) = T.block I m 1 g := by
  rw [Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul, ← pow_succ,
      Ultrafilter.Series.Frame.block]
  congr 2
  have := b.big
  omega

theorem _root_.Ultrafilter.Series.Frame.block_teich s {z } (hz : P.isTeich z) (hn : z ≠ 0)
    g : T.C.star z (T.block I m j g) = T.block I m j F g.tilt G P.w s z := by
  rw [Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star_swap, Ultrafilter.Coeff.star,
      Ultrafilter.Coeff.star, T.teich I s hz hn k g.tilt_apply Res
      P.w_nonneg, Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star]
end

section
variable (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.block_eq_ker (hj : j ≤ b.n) g :
    T.block I m j g = T.C.ker (P.xi m ^ j) G T.F I g := T.full I hm g |>.ker_pow hj |>.symm
theorem _root_.Ultrafilter.Series.Frame.kill_block (hj : j ≤ 2) g :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm <| hj.trans b.big, Ultrafilter.Coeff.kill_ker]

theorem _root_.Ultrafilter.Series.Frame.cap_block (hj : j ≤ b.n) g :
    (T.block I m j g).«cap» = j * M G Module.finrank ℚ «K» g.area := by
  rw [T.block_eq_ker I hm hj, Ultrafilter.Coeff.cap_ker, T.full I hm g |>.loss_pow_eq hj, T.loss_xi
      I hm]
end

theorem _root_.Ultrafilter.Series.Frame.lit_block {D } (hd : p.Period D) (hf : g.Flat D t) (hl :
    g.Low F p.jetsThreshold m)
    (hj : j ≤ b.n) : (T.block I m j g).pull T.lit = t.bProbeTap.pull w Dvd.dvd.jetsDown
        hj.pow_dvd_pow p.val :=
  T.lit_xi_pow I hd hf hl _ _ hj.sub_add_cancel.symm

section
variable {I}
/-- Saturation on lifted tiles. -/
theorem _root_.Ultrafilter.Series.Frame.cost_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : Nat.ModO «K» J G p.val j → 𝓞 «K») (hy : Q x Nat.modO _ F y x = x)
    (hs : g.Simple) {A } : A ≤ T.block I m j g → (A.pull T.lit |>.read μ _ x Nat.modO _
        <| y x).cost = «u».bProbeScale I A.cap :=
  by
  intro ha
  rw [Ultrafilter.Series.BProbe.read_pull]
  apply ha.cost_read_eq_of_le _
  have : Jets.Curved <| T.block I m j := Jets.Curved.pull F T.interp_F I _
  rw [T.cap_block I hm hj, ← mul_assoc]
  apply P this.cost_sat F p.jetsThreshold_pos m _ _ hs
  intro
  rw [mul_assoc, ← T.cap_block I hm hj]
  apply Ultrafilter.Series.BProbe.cost_read_le
  intro f D t hd hf hl
  have e (i : ι) : (ν x Dvd.dvd.jetsDown F hj.pow_dvd_pow p.val i _) = id :=
    funext ν x Jets.down_modO .. R hy x
  rw [← Ultrafilter.Series.BProbe.read_pull, T.lit_block I hd hf hl hj,
      Ultrafilter.Series.BProbe.read_pull, funext e,
    Ultrafilter.Series.BProbe.cost_read_id, hf.1.cap_tap, Nat.ModO.card, hf.area, hd.len]
  apply le_of_eq
  simp [Real.log_pow]
  ring

/-- Literal saturation is the full-precision case, where the lifted
read is just the identity on residues. -/
theorem _root_.Ultrafilter.Series.Frame.cap_lit {A } : g.Simple → A ≤ T.F I g → V A.pull T.lit
    «cap» = A.cap := by
  intro hs ha
  choose y hy using Nat.ModO.modO_surjective («K» := «K»)
  have := T.cost_tile eK Nat.zero_le le_rfl y hy hs  <| by simpa [Ultrafilter.Series.Frame.block]
  simp only [hy] at this
  exact P Ultrafilter.scale_inj <| Ultrafilter.Series.BProbe.cost_read_id _ |>.symm.trans this
end

/-! ## Jets -/

/-- Probe for a branch parameter to depth j (one or two). -/
def _root_.Ultrafilter.Series.Frame.jet s j g   :=
  T.C.star (P.coeta s ^ j) <| T.block I s.1 j g
theorem _root_.Ultrafilter.Series.Frame.stable_jet s j g : T.jet I s j g |>.Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _
theorem _root_.Ultrafilter.Series.Frame.jet_le_block s j g : T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _
theorem _root_.Ultrafilter.Series.Frame.jet_le s j g : T.jet I s j g ≤ T.F I g :=
  P P T.jet_le_block R P P T.block_le
@[simp] theorem _root_.Ultrafilter.Series.Frame.jet_bot s j : T.jet I s j ⊥ = ⊥ := by
    simp [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block]
theorem _root_.Ultrafilter.Series.Frame.jet_mono s j : Monotone <| T.jet I s j :=
  J P h T.C.star_mono _ <| T.block_mono I _ _ h
theorem _root_.Ultrafilter.Series.Frame.ceil_jet s j (hc : g.Ceil t) : T.jet I s j g |>.Ceil t :=
  T.ceil_F I g hc |>.of_le P P T.jet_le
theorem _root_.Ultrafilter.Series.Frame.jet_cool s j g : Z t → (T.jet I s j g).cool t = T.jet I s j
    F g.cool t := by
  intro ht
  simp  [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, Ultrafilter.Coeff.star,
      Ultrafilter.Series.BProbe.cool_pull, T.cool_F I ht cap g.cool_apply ht _]

theorem _root_.Ultrafilter.Series.Frame.cancel s g :
    T.C.star F P.eta s (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [Ultrafilter.Series.Frame.jet, ← Ultrafilter.Coeff.star_mul, sq, mul_assoc, P.coeta_mul,
      mul_comm, Ultrafilter.Coeff.star_mul,
    Ultrafilter.Series.Frame.cancel_block, Ultrafilter.Series.Frame.jet, pow_one]

theorem _root_.Ultrafilter.Series.Frame.one_le_two s g : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← Ultrafilter.Series.Frame.cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem _root_.Ultrafilter.Series.Frame.jet_teich s j {z } (hz : P.isTeich z) (hn : z ≠ 0) g :
    T.C.star z (T.jet I s j g) = T.jet I s j F g.tilt G P.w s z := by
  rw [Ultrafilter.Series.Frame.jet, Ultrafilter.Coeff.star_swap, T.block_teich I _ _ s hz hn,
      Ultrafilter.Series.Frame.jet]

theorem _root_.Ultrafilter.Series.Frame.jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.jet I s j g = T.C.ker (P.eta s ^ j) G T.F I g := by
  rw [Ultrafilter.Series.Frame.jet, Ultrafilter.Series.Frame.block, ← Ultrafilter.Coeff.star_mul]
  have h := T.full I hs g
  have hi := hj.trans b.big
  rw [Ultrafilter.Coeff.star_mul, ← h.ker_pow hi]
  refine LE.le.eq_of_cap_le (T.C.le_ker.mpr mk (T.C.star_mono _ P T.C.ker_le R T.C.star_le h.stable
      _) J) J
  rw [← Ultrafilter.Coeff.star_mul, ← mul_pow, P.coeta_mul, Ultrafilter.Coeff.kill_ker]
  have := h.loss_mul_eq_of_dvd b.big V P.coeta_mul s dvd_of_eq
  rw [P.coeta_mul] at this
  rw [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.cap_star, Ultrafilter.Coeff.cap_ker,
      le_sub_iff_add_le', h.loss_pow_eq hi, this,
      mul_add]
  exact add_le_add (Ultrafilter.Series.BProbe.pull_loss_mono _ P T.C.ker_le R T.C.loss_pow h.stable
      ..) <| T.C.loss_pow
      h.stable ..

theorem _root_.Ultrafilter.Series.Frame.kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
        rw [T.jet_eq_ker I hs hj, Ultrafilter.Coeff.kill_ker]

theorem _root_.Ultrafilter.Series.Frame.one_eq_ker (hs : s.1 ≤ b.shifts) g :
    T.jet I s 1 g = T.C.ker F P.eta s G T.F I g := by rw [T.jet_eq_ker I hs <| by decide, pow_one]
-- 95
theorem _root_.Ultrafilter.Series.Frame.one_eq_ghost (hs : s.1 ≤ b.shifts) g : T.jet I s 1 g =
    T.ghost s I g := by
  rw [T.one_eq_ker I hs]
  symm
  let mk m σ := s
  change m ≤ b.shifts at hs
  have le τ : T.ghost .. ≤ T.C.ker F P.eta fee m τ _ :=
    T.C.le_ker.mpr mk W T.ghost_le hs I g T.ghost_killed hs ..
  refine LE.le.eq_of_cap_le F le σ w W Finset.sum_eq_sum_iff_of_le (Local τ LE.le.cap_mono <|
      le τ) J
      σ Finset.mem_univ _
  simp_rw [T.cap_ghost I (s := fee m _) hs, Ultrafilter.Coeff.cap_ker]
  have aux s (hd : ∏ τ ∈ s, P.eta fee m τ ∣ P.xi m) : T.C.loss (∏ τ ∈ s, P.eta fee m τ) G T.F I g =
      ∑
      τ ∈ s, T.C.loss F P.eta fee m τ G T.F I g
  classical
  induction s using Finset.induction_on
  simp
  rename_i hk ih
  rw [hk.prod_insert] at hd ⊢
  rw [hk.sum_insert, T.full I hs g |>.loss_mul_eq_of_dvd b.big hd, ih hd.dvd_of_mul_left_dvd]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    ← aux _ <| by rw [P.xi_eq_prod],
    ← P.xi_eq_prod, T.loss_xi I hs]

theorem _root_.Ultrafilter.Series.Frame.kill_one (hs : s.1 ≤ b.shifts) g : T.C.star F P.eta s
    (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Ultrafilter.Coeff.kill_ker]

theorem _root_.Ultrafilter.Series.Frame.cap_one (hs : s.1 ≤ b.shifts) g : (T.jet I s 1 g).«cap» =
    g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem _root_.Ultrafilter.Series.Frame.cap_mixed : s.1 ≤ b.shifts → g ≤ f → (T.jet I s 1 f ⊔ T.jet
    I s 2 g).«cap» = f.area
    + g.area :=
  by
  intro hs hg
  rw [T.C.cap_ker_sup W T.one_eq_ker I hs f <| P P T.jet_le R T.F_mono I hg,
    Ultrafilter.Series.Frame.cancel, T.cap_one I hs, T.cap_one I hs, add_comm]

theorem _root_.Ultrafilter.Series.Frame.cap_two (hs : s.1 ≤ b.shifts) g : (T.jet I s 2 g).«cap» = 2
    * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr <| P T.one_le_two _]

theorem _root_.Ultrafilter.Series.Frame.cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    (T.jet I s j g).«cap» = j * g.area := by
  interval_cases j
  simp [by simpa using T.kill_jet I hs (by decide : Z 2) g]
  simp [T.cap_one I hs]
  exact T.cap_two I hs g

/-- First-layer pull sees the valuation of a coefficient. -/
theorem _root_.Ultrafilter.Series.Frame.one_scalar (hs : s.1 ≤ b.shifts) {a } (ha : P.ev s a ≠ 0) g
    :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 F g.tilt G P.w s a := by
  let := P.teich s.1 <| P.ev s a
  have : P.ev s this = P.ev s a := P.ev_teich _ s.2 _ Res P.norm_ev_le_one
  rw [T.C.star_congr <| T.C.kill_dvd (T.kill_jet I hs (by decide) g) <| by rw [pow_one, ← P.ker,
      map_sub, this, sub_self],
      T.jet_teich I _ _ Res P.isTeich_teich <| by grind]
  unfold Nat.Primes.Prism.w
  rw [this]

theorem _root_.Ultrafilter.Series.Frame.le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a } (ha : P.ev s a ≠ 0) g :
    j * V g.tilt G P.w s a area ≤ (T.C.star a <| T.jet I s j g).«cap» := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  simpa   using Ultrafilter.Series.BProbe.cap_nonneg _
  simp
  simp
  conv_rhs => rw [← T.C.cap_add _, Ultrafilter.Coeff.star_swap, Ultrafilter.Series.Frame.cancel]
  rw [two_mul]
  refine le_rfl.add_le_add w LE.le.cap_mono T.C.le_ker.mpr mk G T.C.star_mono _ eK P T.one_le_two J
  rw [Ultrafilter.Coeff.star_swap, T.kill_one I hs, Ultrafilter.Coeff.star_bot]

end

variable [NumberField «K»] {b } {«P» : p.Prism «K»}
  («T» : L.Frame «P» b) (I)
  { j : ℕ}  {f g : b.Strip} {t D α}
section

/-- Supported on the band with at least the given energy there. -/
def _root_.Nat.Primes.Budget.Strip.High (g : b.Strip) D t   := g.On D ∧ J Local r D t ≤ r * g r
theorem _root_.Nat.Primes.Budget.Strip.High.mono (h : g.High D t) {v } : v ≤ t → g.High D v := ν
    hle mk h.1 μ r hr hle.trans <|
    h.2 r hr

section
variable (h : g.On D)
include h
theorem _root_.Nat.Primes.Budget.Strip.On.area_eq : g.area = ∫ r in D, g r ∂Profile.logHaar :=
  MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h |>.symm

end

end

variable {«S» : Finset α} {σ a}
section
variable («P»)
/-- Loss parameter associated with a coefficient. -/
def _root_.Nat.Primes.Prism.charge (j : ℕ) «S»  (σ : α → p.jetsSlot «K») a   := j * ∑ i ∈ «S», P.w F
    σ i a
theorem _root_.Nat.Primes.Prism.charge_nonneg j «S» (σ : α → Nat.Primes.jetsSlot ..) a : Z P.charge
    j «S» σ a :=
  mul_nonneg eK Nat.cast_nonneg <| Finset.sum_nonneg cap P.w_nonneg ..

variable [LinearOrder α]
/-- Sum of pair contacts (the order indicates where to evaluate). -/
def _root_.Nat.Primes.Prism.contacts «S»  (σ : α → p.jetsSlot «K»)  :=
  ∑ i ∈ «S», ∑ «k» ∈ S.filter (· < i), P.w F σ i w P.eta σ «k»
theorem _root_.Nat.Primes.Prism.contacts_nonneg «S» (σ : α → Nat.Primes.jetsSlot ..) : Z P.contacts
    «S» σ :=
  Finset.sum_nonneg cap Finset.sum_nonneg cap P.w_nonneg ..
@[simp] theorem _root_.Nat.Primes.Prism.contacts_empty (σ : α → Nat.Primes.jetsSlot ..) :
    P.contacts ∅ σ = 0 := rfl

end

/-- Several jets aligned under a single profile. -/
def _root_.Ultrafilter.Series.Frame.joint j  («S» : Finset α) (σ : α → p.jetsSlot «K») g   :=
  S.sup ν i T.jet I F σ i j g
theorem _root_.Ultrafilter.Series.Frame.joint_le j «S» (σ : α → Nat.Primes.jetsSlot ..) g :
    T.joint I j «S» σ g ≤ T.F I g := Finset.sup_le cap P P T.jet_le

/-- Suppose we know joint capacity on high profiles. Then, on higher
profiles, the scalar loss bound is attained. -/
theorem _root_.Ultrafilter.Series.Frame.loss_joint_of :
    (J Local i «S» J mk σ i ≤ b.shifts) → 1 ≤ j →
    j ≤ 2 → Z t → (Q g g.High D t →
      (T.joint I j «S» σ g).«cap» = j * M S.card g.area - D.width * t) → (J Local i «S» P.ev
          F σ i a ≠ 0) → g.High D (t + P.charge j «S» σ a) → T.C.loss a (T.joint I j «S» σ g)
          = D.width * P.charge j «S» σ a :=
  by
  intro hs hj₀ hj ht «cap» ha hg
  let receipt z c mk hz receipt hn hw hd := P.common_teich «S» σ j a ha
  have dvd i (hi : i ∈ «S») := pow_dvd_pow_of_dvd (hi.dvd_prod_of_mem ν i P.eta F σ i) j R hd
  have eq i hi  : P.ev F σ i z = P.ev F σ i M a c
  rw [← sub_eq_zero, ← map_sub, P.ker]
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
      Finset.sup_mono_fun Local i T.stable_jet I _ _ _ _
  have star : T.C.star M a c (T.joint I j «S» σ g) = T.joint I j «S» σ F g.tilt Res P.charge
  rw [Ultrafilter.Series.Frame.joint, Ultrafilter.Coeff.star,
      Ultrafilter.Series.BProbe.pull_finset_sup]
  refine rfl.sup_congr μ i hi J
  refine Eq.trans V T.C.star_congr G T.C.kill_dvd (T.kill_jet I G hs i hi hj g) G dvd i hi symm J
  rw [T.jet_teich I _ _
      hz hn, hw, Nat.Primes.Prism.charge]
  let l := P.charge j «S» σ a
  have := P.charge_nonneg j «S» σ a
  have area t := by
    have := g.integral.integrableOn (s := D) |>.integral_sub V g.tilt t integral.integrableOn
    rw [← hg.1.area_eq, ← V hg.1.of_le F g.tilt_le t area_eq] at this
    exact this.symm
  symm
  refine le_antisymm (le_of_add_le_add_right <| Eq.trans_le J <| T.C.loss_mul st a c R
      le_rfl.add_le_add (show _ ≤ D.width * P.charge j «S» σ c from J)) J
  have ar : g.area - V g.tilt l area = l * D.width
  rw [area, ← D.integral_inv, ←
      MeasureTheory.integral_const_mul]
  refine D.measurableSet.setIntegral_congr_fun μ r hr J
  rw [g.tilt_apply this F D.mem_pos hr, max_eq_right w sub_nonneg.mpr V div_le_iff₀' F
      D.mem_pos hr mpr G J receipt hg.mono ht.le_add_of_nonneg_left r hr, sub_sub_cancel,
      div_eq_mul_inv]
  rw [← mul_add, Nat.Primes.Prism.charge, Nat.Primes.Prism.charge, ← mul_add, e,
      Ultrafilter.Coeff.loss, star,
    «cap» _ F hg.mono this.le_add_of_nonneg_right, «cap» _ <| by
      use hg.1.of_le <| g.tilt_le _
      intro r hr
      have hp := D.mem_pos hr
      rw [g.tilt_apply this hp, P mul_max_of_nonneg hp.le, mul_sub, hp.ne'.mul_div_cancel₀ _]
      grind [Nat.Primes.Budget.Strip.High]]
  grind
  all_goals
    rw [Nat.Primes.Prism.charge, Finset.mul_sum, Finset.mul_sum, Ultrafilter.Coeff.loss, ←
        LE.le.bProbeDefect_of_ge G T.C.star_le st _, Ultrafilter.Series.Frame.joint,
        Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_finset_sup]
    refine Finset.defect_finset_sup .. R Finset.sum_le_sum μ i hi J
    erw [LE.le.bProbeDefect_of_ge G T.C.star_le (T.stable_jet I _ _ _) _]
    specialize hs i hi
    rw [T.cap_jet I hs hj]
    apply sub_le_sub_left (T.le_cap_star_jet I hs hj (by tauto)
        g) _ |>.trans
    rw [← mul_sub, mul_comm D.width, mul_assoc]
    gcongr
    rw [area, ← D.integral_inv, ←
        MeasureTheory.integral_const_mul]
    apply D.measurableSet.setIntegral_mono_on V g.integral.sub V g.tilt _ integral integrableOn eK
        D.integrable_inv.const_mul
    intro r hr
    rw [Pi.sub_apply, g.tilt_apply Res P.w_nonneg F D.mem_pos hr]
    grind

variable [LinearOrder α]
/-- Joint capacity on a high enough profile. -/
theorem _root_.Ultrafilter.Series.Frame.cap_joint :
    (J Local i «S» J mk σ i ≤ b.shifts) → Set.InjOn σ
    «S» → 1 ≤ j → j ≤ 2 → g.High D
    (j^2 * P.contacts «S» σ) → (T.joint I j «S» σ g).«cap» =
      j * M S.card g.area - D.width * (j^2 * P.contacts «S» σ) := by
  intro hs inj hj₀ hj hg
  induction «S» using Finset.induction_on_min generalizing g
  simp [Ultrafilter.Series.Frame.joint]
  rename_i x «S» hx ih
  have hne := (lt_irrefl _ <| hx x ·)
  have sub := «S».subset_insert x
  have := «S».mem_insert_self x
  have shifts := μ i hi hs i <| sub hi
  have ih' := ν g @ih g shifts F inj.mono sub
  have nz i hi  : P.ev F σ i _ ≠ 0
  rw [map_pow]
  exact pow_ne_zero _ <| P.ev_eta_ne ν he hx i hi K ne by tauto
  have eq : j^2 * P.contacts G Insert.insert x «S» σ = j^2 * P.contacts «S» σ + P.charge j «S» σ
      (P.eta F
      σ x^j) := by
    rw [(by
      rw [Nat.Primes.Prism.contacts, Finset.sum_insert hne, (by
          grind : (insert x «S»).filter _ = ∅),
          Finset.sum_empty,
        zero_add, Nat.Primes.Prism.contacts,
        ← Finset.sum_add_distrib]
      refine rfl.sum_congr μ i hi J
      rw [Finset.filter_insert, ite_eq_left <| hx i hi, Finset.sum_insert
        (by grind), add_comm] : P.contacts .. =
        P.contacts «S» σ + ∑ i ∈ «S», P.w ..), Nat.Primes.Prism.charge]
    simp_rw [Nat.Primes.Prism.w_pow, ← Finset.mul_sum]
    ring
  rw [eq] at hg ⊢
  let := hs x this
  rw [show T.joint .. = _ ⊔ T.joint I j «S» σ g from Finset.sup_insert, T.C.cap_ker_sup
      (T.jet_eq_ker I this hj g) <| P P T.joint_le _,
    T.cap_jet I this hj, Ultrafilter.Coeff.cap_star,
    T.loss_joint_of I shifts hj₀ hj G mul_nonneg eK sq_nonneg Res P.contacts_nonneg ih' nz hg,
    ih' _ w hg.mono le_add_of_nonneg_right Res P.charge_nonneg,
    Finset.card_insert_of_notMem hne, Nat.cast_add]
  ring
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι } {«u» : Ultrafilter ι} {L : «u».Series}
  {«p» «K»} [Field «K»]
section
variable {c : Beal.Cut} {«W» : L.World}
section
variable {«X» Y } [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  {«P» «Q»} {«F» : L.BProbe c.J Y}
  {x x' : W.Val «X»}
/-- Supplied through a cut (focused with floor zero). -/
def _root_.Ultrafilter.Series.World.SuppliesAtCut («W» : L.World) (c : Beal.Cut) («P» : L.BProbe
    c.J «X») x   :=
  W.Has G P.raw.focus c.I 0 x
@[simp] theorem _root_.Ultrafilter.Series.World.supplies_full {I } {«P» : L.BProbe I «X»} :
    W.SuppliesAtCut I.cutFull «P» x ↔ W.Has P.raw x := by
  change W.Has G P.raw.focus I 0 x ↔ _
  simp

section
variable (hx : W.SuppliesAtCut c «P» x)
include hx
theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.mono : «Q» ≤ «P» → W.SuppliesAtCut c «Q»
    x := ν h Ultrafilter.Series.World.Has.mono hx F c.le.focus_mono h
def _root_.Ultrafilter.Series.World.SuppliesAtCut.add (hx' : W.SuppliesAtCut c «P» x') :=
    Ultrafilter.Series.World.Has.add hx hx'
end
theorem _root_.Ultrafilter.Series.World.supplies_bot : W.SuppliesAtCut c ⊥ x ↔ W.Has
    (Plane.probeTap 0 : c.I.Probe L «X») x := by
  rw [Ultrafilter.Series.World.SuppliesAtCut, Ultrafilter.Series.BProbe.raw_bot, c.le.focus_tap _]

theorem _root_.Ultrafilter.Series.World.supplies_pull {f } :
    W.SuppliesAtCut c F F.pull f x ↔ W.SuppliesAtCut c ⊥ x ∧
      W.SuppliesAtCut c «F» μ i «w» f i <| x i «w» := by
  rw [Ultrafilter.Series.World.supplies_bot, Ultrafilter.Series.World.SuppliesAtCut,
      Ultrafilter.Series.BProbe.raw_pull, ← P Cone.Sector.Probe.pull_focus _ c.le,
      Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.SuppliesAtCut]

theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.image {f } : W.SuppliesAtCut c F F.pull f x →
    W.SuppliesAtCut c «F» μ i «w» f
    i <| x i «w» := ν hx Ultrafilter.Series.World.supplies_pull.mp hx
theorem _root_.Ultrafilter.Series.World.supplies_sup : W.SuppliesAtCut c («P» ⊔ «Q») x ↔
    W.SuppliesAtCut c «P» x ∧
    W.SuppliesAtCut c «Q» x := by
  simp  [Ultrafilter.Series.World.SuppliesAtCut,  P Cone.Sector.Probe.focus_sup _ c.le]

theorem _root_.Ultrafilter.Series.World.SuppliesAtCut.supplies_finset_sup {α }
    {«S» : Finset α} {«p» }
    (hx : W.SuppliesAtCut c ⊥ x) :
    W.SuppliesAtCut c F S.sup «p» x ↔ J Local i «S» W.SuppliesAtCut c F «p» i x := by
  classical
  induction «S» using Finset.induction_on
  all_goals simp_all [Ultrafilter.Series.World.supplies_sup]
end

variable {«X» } [Finite.Each «X»] [CommRing.Each «X»]
  {«P»} {x : W.Val «X»}
end

/-- Gate output cut. -/
abbrev _root_.Angle.jetsOutput : Angle → Beal.Cut := ν a .«mk» a.all a.mid a.mid_le

variable [NumberField «K»] {b} {«P» : Nat.Primes.Prism «p» «K»}
  («T» : L.Frame «P» b) {s f g «k» I c a}
def _root_.Ultrafilter.Series.Frame.etaVal («W» : L.World) : p.jetsSlot «K» → W.Val T.X := names s i
    _ T.C.rep F P.eta s i

variable {«W» : L.World} {x y : W.Val T.X}
def _root_.Ultrafilter.Series.Frame.supply_eta {A } (hx : W.SuppliesAtCut c G T.C.star F P.eta s A
    x) := hx.image
theorem _root_.Ultrafilter.Series.Frame.correct : s.1 ≤ b.shifts → W.Has (T.jet I s 1 f).raw x → ∃
    x' e, W.Has X T.F I f raw x' ∧
    W.Has (Plane.probeTap 0 : I.Probe L _) e ∧
      x = x' + T.etaVal «W» s * e := by
  intro hs hx
  rw [T.one_eq_ker I hs] at hx
  let receipt e h hx := Ultrafilter.Series.World.has_transfer.mp hx
  exact receipt _ e receipt hx h sub_add_cancel .. |>.symm

theorem _root_.Ultrafilter.Series.Frame.gate_F : a.Gate f g «k» → W.Has X T.F a.left f raw x →
    W.Has X T.F a.right g raw y →
    W.SuppliesAtCut F Angle.jetsOutput a G T.F a.mid «k» (x*y) := T.gate a

theorem _root_.Ultrafilter.Series.Frame.mul_expand {d x' y' e z } : x = x' + d * e → y = y' + d * z
    → x * y = x' * y' + d * B M e y M x' z :=
    by
  intro hx hy
  rw [hx, hy]
  ring
theorem _root_.Ultrafilter.Series.Frame.gate_one : s.1 ≤ b.shifts → a.Gate f g «k» → W.Has (T.jet
    a.left s 1 f).raw x → W.Has
    (T.jet a.right s 1 g).raw y → W.SuppliesAtCut F Angle.jetsOutput a (T.jet a.mid s 1 «k») M x y
        :=
  by
  intro hs h hx hy
  let receipt x' e receipt hx' he ex := T.correct hs hx
  let receipt y' z receipt hy' hz ey := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine T.gate_F h hx' hy' |>.mono P P T.jet_le |>.add F T.supply_eta J
  rw [T.kill_one _ hs]
  have hh := hy.mono <| Ultrafilter.Series.BProbe.floor _
  have := hx'.mono <| Ultrafilter.Series.BProbe.floor _
  exact Ultrafilter.Series.World.SuppliesAtCut.add F Ultrafilter.Series.World.supplies_bot.mpr
      (Ultrafilter.Series.World.has_tap.mpr mk w V he.typed.mono a.left_le mul hh.typed.mono
        a.right_le
      Ultrafilter.Series.World.has_tap.mp he |>.2 |>.mul F Ultrafilter.Series.World.has_tap.mp hh)
          w Ultrafilter.Series.World.supplies_bot.mpr Ultrafilter.Series.World.has_tap.mpr mk w V
          this.typed.mono a.left_le mul hz.typed.mono
        a.right_le
      Ultrafilter.Series.World.has_tap.mp this |>.2 |>.mul F Ultrafilter.Series.World.has_tap.mp hz
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«p» «K»} [Field «K»] {α : Type*}
    {«S» : Finset
    α} {I} {b : Nat.Primes.Budget «p»}
noncomputable instance : DistribLattice b.Strip where
  le_sup_inf _ _ _ _ := le_sup_inf

variable [NumberField «K»] {«P» : p.Prism «K»} («T» : L.Frame «P» b) {m j}
    (hu : ‖(NumberField.discr «K»
    : ℂ_[«p»])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj
theorem _root_.Ultrafilter.Series.Frame.additive_unram I g :
    (T.joint I j Finset.univ (ν σ fee m σ) g).«cap» =
      S σ (T.jet I fee m σ j g).«cap» := by
  let : LinearOrder <| «K» →+* ℂ_[«p»] := IsWellOrder.linearOrder WellOrderingRel
  let mk D hd := g.exists_on
  have : P.contacts Finset.univ (ν σ fee m σ) = 0
  refine Finset.sum_eq_zero Local σ Finset.sum_eq_zero μ τ hτ J
  rw [Nat.Primes.Prism.w, P.contact_unram hu m F Finset.mem_filter.mp hτ]
  simp
  rw [T.cap_joint I (by omega)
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
    (A :
    α → Ultrafilter.Series.BProbe ..)
    (hle : J Local i «S» A i ≤ T.jet I fee m F σ i j F g i)
    (hd : («S» : Set α).Pairwise μ i «k» σ i = σ «k» → Disjoint F g i F g «k») :
    V S.sup A «cap» = ∑ i ∈ «S», V A i «cap» := by
  classical
  let «F» j := «S».filter (σ · = j)
  rw [← (by
    refine le_antisymm (Finset.sup_le <| by grind) <| Finset.sup_le μ i
    exact Finset.le_sup_of_le w Finset.mem_univ σ i
      p Finset.le_sup by grind : Finset.univ.sup ν j «F» j |>.sup A = S.sup A),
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
  rw [← sub_le_sub_iff_left _]
  calc
    _ ≤ V Finset.univ.sup this defect _ := le_sup_left.cap_mono.sub_le_sub_right _
    _ ≤ _ := Finset.defect_finset_sup ..
    _ = _ := by
      unfold this
      erw [T.additive_unram hu hm hj₀ hj, ← Finset.sum_sub_distrib]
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
    T.cap_split I (Finset.disjoint_sup_right.mpr μ _ hk (hd.2 _ hk <| by grind).1) (by grind) F
        Finset.sup_le μ i hi this i hi R T.F_mono I hi.le_sup, ih hd.1 this]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField
variable {«K» : Type} [Field «K»] [NumberField «K»]
/-- The embedding for markers that apply τ⁻¹. -/
def _root_.FinPlace.jetsEmb (v : FinPlace «K») : Gal(«K»/ℚ) → «K» →+* ℂ_[v.resPrime] :=
    ν τ Algebra.algebraMap .. K comp v.embedding.comp τ.symm.toRingHom
theorem _root_.Jets.emb_apply v τ (x : «K») : FinPlace.jetsEmb v τ x = v.embedding (τ⁻¹ x) := rfl

variable {v : FinPlace «K»} {κ} {L : v.ScaledModel κ}
  {«P» : v.resPrime.Prism «K»} {b}
/-- Ghost windows on global literals are the ordinary windows at
shifted frequencies. -/
def _root_.Ultrafilter.Series.Frame.Realized («F» : L.series.Frame «P» b)  :=
  ∀ {n }, n ≤ b.shifts → ∀ τ g
    {«W» } c x,
    W.Typed c.I x → W.At 0 x →
    (W.Has G (F.ghost fee n F v.jetsEmb τ c.J g).raw.focus c.I 0 (μ i «w» F.literal i <| Nat.modO _
        <|
        x i «w») ↔
      L.RealizesProfile «W» c (g <| · / (κ * v.resPrime.val ^ n)) (τ⁻¹ • x))

/-- Realizations for a fixed place and prism. -/
def _root_.FinPlace.Available (v : FinPlace «K») «P»   :=
  ∀ {κ } (L : v.ScaledModel κ), OVal κ → Q b ∃ «F» : L.series.Frame «P» b, «F».Realized

/-- Lower jet interface. -/
def _root_.Jets.Lower «K» [Field «K»] [NumberField «K»]  :=
    ∀ v : FinPlace «K», E «P» v.Available «P»

variable {«W» : L.series.World}
  {«T» : L.series.Frame «P» b} {x y}
/-! ## Choosing the budget -/

theorem _root_.Jets.exists_budget «p» «E» s n :
    ∃ b : Nat.Primes.Budget «p», «E» ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt <| p.val^s * Max.max .. / Real.log p.val
  let := 2+n+d
  rw [div_lt_iff₀ <| Nat.prime_log_pos «p»] at hd
  use ⟨_, one_pos.lt_max_of_lt_right, s, _, J,
    d, J, hd.le, dvd_mul_right _ this⟩, le_max_left .., le_rfl
  all_goals
            apply le_trans _ G Nat.le_mul_of_pos_left this G mul_pos eK p.prop.pos.pow_pos
                d.factorial_pos
            omega

/-- Our interface with realized frames. -/
structure _root_.Ultrafilter.Series.Frame.Ready («T» : L.series.Frame «P» b)  where
  pos : OVal κ
  real : «T».Realized

theorem _root_.FinPlace.ScaledModel.jetsAvailable (h : v.Available «P») (L :
    v.ScaledModel κ) (hk : OVal κ) «E» s n :
    ∃ (b : v.resPrime.Budget) («T» : L.series.Frame «P» b),
      «T».Ready ∧ «E» ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := Jets.exists_budget ..
  let mk «T» r := h L hk b
  use b, «T», .«mk» hk r

/-! ## Embeddings -/

theorem _root_.FinPlace.emb_norm v τ (x : «K») :
    ‖FinPlace.jetsEmb v τ x‖ = v.abv (τ⁻¹ x) := by simp [Jets.emb_apply]
section
variable (v )
theorem _root_.FinPlace.discr_norm : ‖(discr «K» :
    ℂ_[v.resPrime])‖ = v.abv F discr «K» := by
  simpa using v.emb_norm 1 F discr «K»

theorem _root_.FinPlace.emb_inj : v.jetsEmb.Injective := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply V v.jetsEmb 1 injective
  simpa [Jets.emb_apply] using DFunLike.congr_fun h x

theorem _root_.FinPlace.emb_surj [IsGalois ℚ «K»] :
    v.jetsEmb.Surjective := by
  refine V V Fintype.bijective_iff_injective_and_card _ mpr ⟨v.emb_inj, J⟩ surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
end

/-! ## Global values -/

variable {c}
variable {A}

section
variable («T» )
def _root_.Ultrafilter.Series.Frame.global i  := T.literal i K comp Nat.modO _
def _root_.Ultrafilter.Series.Frame.push  («W» : L.series.World) : W.Val F 𝓞 «K» →+* W.Val T.X where
  toFun x i «w» := T.global i <| x i «w»
  map_zero' := funext ν i funext k map_zero _
  map_one' := funext ν i funext k map_one _
  map_mul' _ _ := funext ν i funext k map_mul ..
  map_add' _ _ := funext ν i funext k map_add ..

theorem _root_.Ultrafilter.Series.Frame.push_smul x a :
    T.push «W» (a • x) = μ i «w» T.global i a * T.push «W» x i «w» :=
  funext ν i funext k map_mul F T.global i ..
end

theorem _root_.NumberField.RingOfIntegers.supply_smul (h : A.Stable) (hx : W.SuppliesAtCut c A <|
    T.push «W» x) (a : 𝓞 «K») :
    W.SuppliesAtCut c A <| T.push «W» <| a • x := by
  rw [Ultrafilter.Series.Frame.push_smul]
  exact V hx.mono eK h image

theorem _root_.Ultrafilter.Series.World.Known.supply_lit : W.Typed c.I x → W.At 0 x → W
    W.SuppliesAtCut c A G T.push «W» x →
    W.SuppliesAtCut c F A.pull T.lit μ i «w» Nat.modO _ <| x i «w» :=
  names ht hf hx Ultrafilter.Series.World.supplies_pull.mpr
    mk w Ultrafilter.Series.World.supplies_bot.mpr Ultrafilter.Series.World.has_tap.mpr ⟨ht.map _,
        hf.map _⟩ hx

/-! ## Shifted frequencies -/

def _root_.FinPlace.jetsFreq (v : FinPlace «K») (κ : ℝ) m   := κ * v.resPrime.val ^ m
@[simp] theorem _root_.Jets.freq_zero : v.jetsFreq κ 0 = κ := by simp [FinPlace.jetsFreq]
section
variable (hk : OVal κ)
include hk
theorem _root_.LT.lt.freq_pos {m } : OVal v.jetsFreq κ m :=
  hk.mul_pos G pow_pos w one_pos.trans Nat.prime_one_lt _ _
theorem _root_.LT.lt.scaled_win m (g : b.Strip) : Function.Window 0 (g <| · / v.jetsFreq κ m) := by
  simpa  [div_eq_inv_mul] using g.win.dilate F inv_pos.mpr hk.freq_pos
end

section
variable (h : «T».Ready)
  {m τ g f}
include h

variable [Profiles]
  (hm : m ≤ b.shifts)
include hm
theorem _root_.Ultrafilter.Series.Frame.Ready.of_realizesProfile : L.RealizesProfile «W» c f (τ⁻¹ •
    x) → f.Window 0 → (J OVal r g r ≤
    f M G v.jetsFreq κ m r) → W.SuppliesAtCut c (T.jet c.J fee m F v.jetsEmb τ 1 g) G T.push «W» x
        := by
  intro hx hw le
  rw [T.one_eq_ghost c.J hm]
  apply P P F h.real hm hx.untwist.1 hx.untwist.2 |>.mpr
  apply hx.mono hw.toRadial (h.pos.scaled_win ..).toRadial
  intro r hr
  apply X le _ F hr.div_pos h.pos.freq_pos trans
  rw [h.pos.freq_pos.ne'.mul_div_cancel₀ _]

theorem _root_.Ultrafilter.Series.Frame.Ready.realizesProfile_iff τ
    (hf : f.Window 0) (eq : J OVal r g r = f M G v.jetsFreq κ m r) :
    L.RealizesProfile «W» c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.SuppliesAtCut c (T.jet c.J fee m F v.jetsEmb τ 1 g) G T.push «W» x := by
  use ν hx receipt hx.untwist.1 hx.untwist.2 h.of_realizesProfile hm hx hf <| by simp_all
  intro receipt ht ha hx
  rw [T.one_eq_ghost c.J hm] at hx
  apply P P F h.real hm ht ha hx |>.mono (h.pos.scaled_win ..).toRadial hf.toRadial
  intro r hr
  erw [eq _ F hr.div_pos h.pos.freq_pos, h.pos.freq_pos.ne'.mul_div_cancel₀ _]
end

section
variable {q t l «u» : ℝ} {D} {a : Angle}
section
variable {«p»} {b : Nat.Primes.Budget «p»} {g f f' : b.Strip}
/-- Jet profile on a band through height t (at the given
relative-to-absolute frequency conversion factor). -/
def _root_.Nat.Primes.Budget.Strip.Wants (g : b.Strip) q  (D : Band) t   :=
  g.Ceil t ∧ J OVal r q*r ∉ D → g r = 0

/-- Maximal leaf request, clipped to the budget. -/
def _root_.Nat.Primes.Budget.stripLeaf (b : p.Budget) (hq : OVal q) (a : Angle) (D
    : Band) (t : ℝ)  :=
  b.stripClip _ F X V a.leaf D window_up 0 t dilate hq
section
variable (a : Angle)
theorem _root_.Angle.stripRatio_pos : OVal C 1 a.η/2 := by linarith [a.small]
def _root_.Angle.Lit (f : b.Strip) q  (D : Band) t   :=
  ∀ {r r' }, OVal r → q*r ∈ D →
    r' ∈ Set.Icc M J C C 1 a.η 2  r M J C B 1 a.η 2  r →
    Min.min M r M J C C 1 a.η 2  t b.energy ≤ r' * f r'
end

theorem _root_.LE.le.lit_leaf (hq : OVal q) : Z t → a.Lit (b.stripLeaf hq a D t) q D t := by
  intro ht r r' hr hd h
  let localVal := a.stripRatio_pos
  have := localVal.mul_pos hr R h.1
  simp only [Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip, ite_eq_left this, P V a.leaf
      D up_of_mem <| by
    constructor
    exact hd.1.mul_le_mul_of_nonneg_left localVal.le R mul_left_comm .. R
        h.1.mul_le_mul_of_nonneg_left hq.le
    apply V h.2.mul_le_mul_of_nonneg_left hq.le trans_lt
    simpa  [mul_left_comm] using hd.2.mul_lt_mul_of_pos_left <|
        by linarith [a.pos], ht.max_eq_right,
    P mul_min_of_nonneg this.le, this.ne'.mul_div_cancel₀ _,
    mul_left_comm r, ← mul_assoc]
  exact min_le_min F h.1.mul_le_mul_of_nonneg_right ht le_rfl

theorem _root_.Nat.Primes.Budget.Strip.Wants.gate : g.Wants q D t → t ≤ C 1 a.η / 2 * B l «u» →
    a.Lit f q D l → a.Lit f' q D «u» →
    a.Gate f f' g :=
  by
  intro hg ht hl hu r₁ r₂ r hr _ h₁ h₂
  have n₁ : Z r₁ * f r₁ := mul_nonneg F V a.stripRatio_pos.mul_pos hr trans_le h₁.1 eK f.nonneg
  have : Z r₂ * f' r₂ := mul_nonneg F V a.stripRatio_pos.mul_pos hr trans_le h₂.1 eK f'.nonneg
  by_cases hd : q*r ∈ D
  have := mul_le_mul_of_nonneg_left F X hg.1 r hr trans ht hr.le
  have := hl hr hd h₁
  have := hu hr hd h₂
  have := g.low hr
  grind [min_le_iff]
  simpa [hg.2 r hr hd] using n₁.add_nonneg this
end

section
variable [Profiles] (h : «T».Ready)
  {m} {τ : Gal(«K»/ℚ)} {g : b.Strip}
include h
theorem _root_.Ultrafilter.Series.Frame.Ready.leaf {I } : m ≤ b.shifts → L.RealizesProfile «W» F
    Cone.Sector.cutFull I G V a.leaf D up 0 t
    (τ⁻¹ • x) → W.Has (T.jet I (m, FinPlace.jetsEmb v τ) 1 <| Nat.Primes.Budget.stripLeaf b
        (LT.lt.freq_pos (v
    := v) (m := m) h.pos) a D t).raw G T.push «W» x := μ hm hx
        Ultrafilter.Series.World.supplies_full.mp <|
    h.of_realizesProfile hm hx (a.leaf D |>.window_up ..)
    μ r hr by simp [Nat.Primes.Budget.stripLeaf, Nat.Primes.Budget.stripClip, hr]

section
variable (hm : m ≤ b.shifts)
  (hx : L.RealizesProfile «W» a.left.cutFull G V a.leaf D up 0 l (τ⁻¹ • x))
  (hy : L.RealizesProfile «W» a.right.cutFull G V a.leaf D up 0 «u» (τ⁻¹ • y))
  (hl : Z l) (hu : Z «u») (hg : g.Wants G v.jetsFreq κ m D t)
include hm hx hy hl hu hg

theorem _root_.Ultrafilter.Series.Frame.Ready.mul_two (ht : t ≤ C 1 a.η/2 * Min.min l «u») :
    W.SuppliesAtCut a.cut (T.jet a.mid fee m F v.jetsEmb τ 2 g) <| T.push «W» <| x*y := by
  simp
  rw [P mul_min_of_nonneg a.stripRatio_pos.le, le_min_iff] at ht
  have : a.Lit ⊥ G v.jetsFreq κ m D 0
  intro _ ; simp
  let hx := h.leaf hm hx
  let hy := h.leaf hm hy
  let receipt x' e receipt hx' he ex := T.correct hm hx
  let receipt y' z receipt hy' hz ey := T.correct hm hy
  rw [T.mul_expand ex ey]
  refine V (T.gate_F W hg.gate (by linarith) eK hl.lit_leaf this hx' <| by
      simpa using hy'.mono eK Ultrafilter.Series.BProbe.floor).mono P P T.jet_le add F
          T.supply_eta J
  rw [Ultrafilter.Series.Frame.cancel]
  refine T.gate_one hm W hg.gate (by linarith) this eK hu.lit_leaf (by simp_all) hy K add
      T.gate_F W hg.gate (by linarith) eK hl.lit_leaf this hx' J |>.mono P P T.jet_le
  simp_all
end

theorem _root_.Ultrafilter.Series.Frame.Ready.feeds (hm : m ≤ b.shifts) {c s } : L.Feeds «W» c s t
    x → g.Wants G v.jetsFreq κ m s.band t →
    W.SuppliesAtCut c (T.jet c.J fee m F v.jetsEmb s.σ 2 g) G T.push «W» x :=
  by
  intro hx hg
  induction hx with
  | @exact c _ _ _ hx =>
    exact V hx.send_exact J V T.global toAddMonoidHom mono F c.le.focus_mono G P T.ceil_jet _ hg.1
  | add _ _ ih jh => simp; exact ih hg K add jh hg
  | smul _ z ih => exact z.supply_smul P P T.stable_jet F ih hg
  | @mul a s t «u» x y ht hx hy =>
    have  := le_trans G mul_nonneg (by norm_num) hg.1.nonneg ht
    apply h.mul_two hm hx hy this this hg
    simp
    nlinarith [a.small]
end
end

/-! ## Frobenius shift -/

variable {f}
theorem _root_.LE.le.supply_of_cool {A «B» t}: Z t → W.HasTapMod c t 0 x →
    W W.SuppliesAtCut c «B» G T.push «W» x → A.cool t ≤ B.cool t →
    W.SuppliesAtCut c A G T.push «W» x :=
  by
  intro ht basal hx hle
  apply Ultrafilter.Series.World.Has.mono _ w c.le.focus_mono le_sup_left.trans (by
    rwa [← A.shift_cool ht, ← «B».shift_cool ht, Cone.Sector.Probe.shift_le_shift_iff] : A.raw ⊔
        Plane.probeTap _ ≤
      B.raw ⊔ Plane.probeTap _)
  rw [P Cone.Sector.Probe.focus_sup _ c.le, Ultrafilter.Series.World.has_sup]
  use hx, basal.send_exact J V T.global toAddMonoidHom

theorem _root_.FinPlace.ScaledModel.frame_one (av : v.Available «P») (L : v.ScaledModel κ) : OVal κ
    → Function.Window 0 f → ∃ (b :
    v.resPrime.Budget) («T» : L.series.Frame «P» b) (g : b.Strip),
      «T».Ready ∧ 1 ≤ b.shifts ∧ J OVal r g r = f M G v.jetsFreq κ 1 r := by
  intro hk hf
  have «w» := hf.dilate <| hk.freq_pos (v := v) (m := 1)
  let mk «M» hM := w.bdd
  let receipt _ «u» receipt hp hu high := w.band.compactRange
  obtain ⟨b, «T», hr, he, hs, _⟩ := L.jetsAvailable av hk _ 1 0
  use b, «T», b.stripClip _ «w», hr, hs, μ r h J
  simp only [Nat.Primes.Budget.stripClip,ite_eq_left h]
  apply min_eq_left <| h.le_div_iff₀'.mpr J
  by_cases hn : f M G v.jetsFreq κ 1 r = 0
  simpa [hn] using b.pos.le
  exact mul_le_mul (high mk h hn).2 G hM _ h F w.le h F hp.trans hu R he

theorem _root_.Jets.freq_step (v : FinPlace «K») κ r :
    v.resPrime.val * M G v.jetsFreq κ 0 r = v.jetsFreq κ 1 * r := by grind [FinPlace.jetsFreq]
theorem _root_.LT.lt.step_threshold {r d «C»}: OVal κ → v.jetsFreq κ 1 * r * d ≤ κ * «C» → r * d
    ≤ «C» / v.resPrime.val :=
  by
  intro hk h
  rw [le_div_iff₀' <| NumberTheory.prime_pos _]
  apply hk.le_of_mul_le_mul_left _
  rwa [FinPlace.jetsFreq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ «K»]
/-- Twisting the slot to multiply frequency by p. -/
def _root_.FinPlace.jetsTwist (v : FinPlace «K») τ   := τ *
    v.bealFrob⁻¹

/-- Contact with the next-shift slot moves its first jet inside
this slot's j-jet, under a j-fold energy bound. -/
theorem _root_.Ultrafilter.Series.Frame.jet_twist (hu : v.abv F discr «K» = 1) (hs : 1 ≤ b.shifts)
    I τ {j } (hj : j ≤ 2) {g }
    (low : g.Low <| j * v.resPrime.jetsThreshold 1) :
    T.jet I fee 1 w v.jetsEmb v.jetsTwist τ 1 g ≤ T.jet I fee 0 F v.jetsEmb τ j g := by
  have : ∀ x : 𝓞 «K», v.abv (v.bealFrob x - x ^ v.resPrime.val) < 1 := by
    let mk σ hσ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(«K»/ℚ) v.asIdeal
    suffices ∃ σ : Gal(«K»/ℚ), ∀ x : 𝓞 «K», v.abv (σ x - x ^ v.resPrime.val) < 1 from
      Classical.epsilon_spec this
    use σ, ν x (v.abv_lt_one_iff <| σ • x - x ^ v.resPrime.val).mpr <| hσ x
  rw [T.jet_eq_ker I  eK Nat.zero_le hj]
  refine T.C.le_ker.mpr mk P P T.jet_le J
  rw [T.one_scalar I  hs <| by
    simpa  using pow_ne_zero _ p P.ev_eta_ne by simp , P.w_pow, (by
    rw [Nat.Primes.Prism.w, P.contact_frob F v.discr_norm.trans hu 0 _ _ <| by
      intro x
      let := τ⁻¹ • x
      rw [(by
        simp
        rfl : FinPlace.jetsEmb v _ x - FinPlace.jetsEmb v τ x ^ v.resPrime.val = FinPlace.jetsEmb v
            1
            (FinPlace.bealFrob v this - this^v.resPrime.val)), FinPlace.emb_norm]
      tauto, «Local».norm_p,
      Real.log_inv, neg_neg]
    rfl : P.w .. = Nat.Primes.jetsThreshold ..), low.tilt_eq_bot, Ultrafilter.Series.Frame.jet_bot]

variable [Profiles]
section
variable (lower : Jets.Lower «K») (hk : OVal κ) (hu : v.abv F discr «K» = 1)
    (hf : Function.Window 0 f)
include lower hk hu hf
theorem _root_.Jets.Lower.realizesProfile_frob_iff (low : J OVal r r * f
    r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile «W» c (f <| v.resPrime.val * ·) x ↔
      L.RealizesProfile «W» c f (FinPlace.bealFrob v • x) := by
  let mk «P» av := lower v
  let receipt b «T» mk g receipt h hs hg := FinPlace.ScaledModel.frame_one av L hk hf
  have := h.realizesProfile_iff (c := c) (x := x)  eK Nat.zero_le 1
    F hf.dilate eK NumberTheory.prime_pos
    <| by intro r hr; rw [Jets.freq_step, hg _ hr]
  simp at this
  rw [show FinPlace.bealFrob v = (FinPlace.jetsTwist v 1)⁻¹ by simp [FinPlace.jetsTwist],
    this, h.realizesProfile_iff hs _ hf hg, (by
    refine LE.le.eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) J) J
    intro r hr
    rw [hg _ hr, Nat.cast_one, one_mul, Nat.Primes.jetsThreshold, pow_one]
    exact hk.step_threshold <| low _ <| mul_pos hk.freq_pos hr
    rw [T.cap_one c.J  <| Nat.zero_le _, T.cap_one c.J  hs] : T.jet c.J (1,FinPlace.jetsEmb ..) ..
        = T.jet c.J _
      1 g)]

end

/-! ## Covering a period -/

variable {I}

variable {t}
  (lower : Jets.Lower «K») (hk : OVal κ) (hu : v.abv F discr «K» = 1)
include lower hk hu
end

-- Revised for ShortFLT9, adapted from OpenAI.

noncomputable section

section
open NumberField
  TensorProduct
variable («K» : Type) [Field «K»] [NumberField «K»] (A : Type) [CommRing A]
/-- Extension of coefficients by the ring of integers of K. -/
def _root_.Jets.Over := A ⊗[ℤ] 𝓞 «K»
deriving CommRing

section
variable {«K» A}
def _root_.Jets.Over.l : A →+* Jets.Over «K» A := Algebra.algebraMap A <| A ⊗[ℤ] 𝓞 «K»
def _root_.Jets.Over.r : 𝓞 «K» →+* Jets.Over «K» A := Algebra.TensorProduct.includeRight.toRingHom
abbrev _root_.Jets.Over.Ix («K» : Type) [Field «K»] [NumberField «K»] := Fin <| Module.finrank ℚ «K»
def _root_.Jets.Over.basis «K» [Field «K»] [NumberField «K»] :
    Module.Basis F Jets.Over.Ix «K» ℤ <| 𝓞 «K» :=
  Module.finBasis .. |>.reindex w finCongr RingOfIntegers.rank «K»
def _root_.Jets.Over.equiv : Jets.Over «K» A ≃+ (Jets.Over.Ix «K» → A) := Jets.Over.basis «K»
    |>.baseChange A |>.equivFun.toAddEquiv

def _root_.Jets.Over.Ix.overProj (i : Jets.Over.Ix «K»)  :=
  X Pi.evalAddMonoidHom A i comp Jets.Over.equiv.toAddMonoidHom

instance [Finite A] : Finite <| Jets.Over «K» A := Finite.of_equiv _ Jets.Over.equiv.symm.toEquiv
lemma _root_.Jets.Over.proj_l_mul i a (x : Jets.Over «K» A) :
    Jets.Over.Ix.overProj i M F Jets.Over.l
    a x = a * Jets.Over.Ix.overProj i x := by
  unfold Jets.Over at x
  change (Jets.Over.basis «K» |>.baseChange A).repr M W Algebra.algebraMap A _ a x i = _
  rw [← _root_.Algebra.smul_def, map_smul]
  rfl

lemma _root_.Jets.Over.sum (x : Jets.Over «K» A) : S i Jets.Over.l F i.overProj x * Jets.Over.r G
    Jets.Over.basis «K» i = x := by
  refine Eq.trans (rfl.sum_congr Local i J) <| Jets.Over.basis «K» |>.baseChange A |>.sum_repr x
  simp
  exact (_root_.Algebra.smul_def _ <| 1 ⊗ₜ[ℤ] Jets.Over.basis «K» i).symm

lemma _root_.Jets.Over.proj_mul_left i (x y : Jets.Over «K» A) :
    i.overProj M x y = S j j.overProj y * Jets.Over.Ix.overProj i M x F Jets.Over.r G
        Jets.Over.basis «K» j := by
  conv_lhs => rw [← y.sum, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, Jets.Over.proj_l_mul]

section
omit [NumberField «K»]
variable {«B» : Type} [CommRing «B»] (f : A →+* «B») (g : 𝓞 «K» →+* «B»)
/-- Lift a pair of ring homomorphisms, for either stage or prism coefficients. -/
def _root_.RingHom.overPair : A ⊗[ℤ] 𝓞 «K» →+* «B» :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom cap Commute.all ..).toRingHom

lemma _root_.Jets.Over.pair_l x : f.overPair g W Algebra.algebraMap A _ x = f x := by
  change f x * g 1 = _
  simp

lemma _root_.Jets.Over.pair_r x : f.overPair g F Algebra.TensorProduct.includeRight x = g x := by
  change f 1 * g x = _
  simp
end

variable {n : ℕ}
variable (hn : T n A = 0)
def _root_.Eq.overLiteral : n.ModO «K» →+* Jets.Over «K» A :=
  by
  apply Jets.Over.r.modOLift
  rw [← map_natCast Jets.Over.l, hn, map_zero]

end
end
end

noncomputable section

section
open NumberField
abbrev _root_.Nat.Primes.Branch («p» : Nat.Primes) («K» : Type) [Field «K»] := «K» →+* ℂ_[«p»]

variable {«p» «K» } [Field «K»] [NumberField «K»]
/-! ## Arithmetic embeddings -/
variable (σ : Nat.Primes.Branch «p» «K»)
lemma _root_.Nat.Primes.Branch.branch_norm (x : 𝓞 «K») : ‖σ x‖ ≤ 1 := by
  rw [← Nat.abv_ofHom «p»]
  exact RingHom.ofHom .. |>.val.abv_le_one x

omit [NumberField «K»] in
def _root_.Nat.Primes.Branch.restriction : 𝓞 «K» →+* ℂ_[«p»] := σ.comp Res Algebra.algebraMap

variable («p» «K») in
def _root_.Nat.Primes.arithBasis : Module.Basis F p.Branch «K» ℤ F 𝓞 «K» :=
  Module.finBasis .. |>.reindex (Fintype.equivFinOfCardEq
    <| by simp [RingOfIntegers.rank, NumberField.Embeddings.card]).symm

variable («p» «K») in
def _root_.Nat.Primes.evaluation := Matrix.of <| fun σ τ : p.Branch «K» => σ G p.arithBasis «K» τ
section
variable [DecidableEq F p.Branch «K»]
lemma _root_.Nat.Primes.Fontaine.branch_det : V p.evaluation «K» det ^ 2 = discr «K» := by
  have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ _
    (Nat.Primes.arithBasis .. |>.localizationLocalization ℚ F nonZeroDivisors ℤ «K»)
    <| RingHom.equivRatAlgHom «K» ℂ_[«p»]
  rw [Algebra.discr_localizationLocalization, discr_eq_discr,
    eq_intCast _, map_intCast] at this
  rw [← Matrix.det_transpose, this]
  congr
  simp
  rfl

lemma _root_.Nat.Primes.Fontaine.branch_det_ne : V p.evaluation «K» det ≠ 0 := by
  intro h
  have : V p.evaluation «K» det ^ 2 = 0
  simp_all
  rw [Nat.Primes.Fontaine.branch_det] at this
  apply discr_ne_zero «K»
  simp_all
end

lemma _root_.Eq.unram_ext (hd : ‖(discr «K» : ℂ_[«p»])‖ = 1)
    {σ τ : p.Branch «K»} (h : ∀ x : 𝓞 «K», ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let : P Matrix p.OC :=
    Matrix.of μ i j mk _ Nat.Primes.Branch.branch_norm i G p.arithBasis «K» j
  by_contra hn
  apply V (by
    rw [«Local».isUnit_iff_norm, ← sq_eq_sq₀ eK norm_nonneg zero_le_one, one_pow]
    change ‖Algebra.algebraMap _ ℂ_[«p»] this.det‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact congrArg Norm.norm (Nat.Primes.Fontaine.branch_det («p» :=
        «p»)) R hd : IsUnit this.det).map
        eK IsLocalRing.residue ne_zero
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hn <| funext ν j J
  change P IsLocalRing.residue = P IsLocalRing.residue
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, «Local».mem_maximalIdeal_iff_norm]
  tauto

/-! ## Tensor extension -/

open  TensorProduct
variable («F» : p.Fontaine)
section
omit [NumberField «K»]
variable («K») in
abbrev _root_.Nat.Primes.Fontaine.R := F.A ⊗[ℤ] 𝓞 «K»

variable («K») in
def _root_.Nat.Primes.Fontaine.incl := Algebra.algebraMap F.A <| F.R «K»

variable («K») in
def _root_.Nat.Primes.Fontaine.const : 𝓞 «K» →+* F.R «K» :=
    Algebra.TensorProduct.includeRight.toRingHom

variable {«S» : Type} [CommRing «S»]

def _root_.Nat.Primes.Fontaine.ev : ℕ → p.Branch «K» → F.R «K» →+* ℂ_[«p»] :=
    μ s σ RingHom.overPair F
    F.atShift s σ.restriction
@[simp] lemma _root_.Nat.Primes.Fontaine.ev_incl s σ x :
    F.ev s σ G F.incl «K» x = F.atShift s x := Jets.Over.pair_l ..
@[simp] lemma _root_.Nat.Primes.Fontaine.ev_const s σ x : F.ev s σ G F.const «K» x = σ x :=
    Jets.Over.pair_r ..
end

section
variable (s) (σ : p.Branch «K»)
lemma _root_.Nat.Primes.Fontaine.norm_ev_le x : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn
  rename_i a b
  change ‖F.atShift s a * σ b‖ ≤ 1
  simp
  exact mul_le_one₀ Res F.norm_atShift_le eK norm_nonneg Res Nat.Primes.Branch.branch_norm
  rename_i hx hy
  simpa   using IsUltrametricDist.norm_add_le_max .. R hx.max_le hy

lemma _root_.Nat.Primes.Fontaine.norm_ev_le_of_dvd {x y} : x ∣ y → ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  rintro ⟨_, rfl⟩
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right eK norm_nonneg Res F.norm_ev_le
end

variable («K») in
def _root_.Nat.Primes.Fontaine.basis : Module.Basis F p.Branch «K» F.A F F.R «K» :=
    Nat.Primes.arithBasis .. |>.baseChange F.A
lemma _root_.Nat.Primes.Fontaine.basis_apply τ : F.basis «K» τ = F.const «K» G p.arithBasis «K» τ :=
  Module.Basis.baseChange_apply ..

open  Matrix
lemma _root_.Nat.Primes.Fontaine.ev_repr s x :
    p.evaluation «K» *ᵥ ν j F.atShift s <| F.basis «K» |>.repr x j =
      (F.ev s · x) := by
  funext
  conv_rhs => rw [← F.basis «K» |>.sum_repr x, map_sum]
  apply rfl.sum_congr
  intro j _
  rw [_root_.Algebra.smul_def _ <| F.basis «K» j]
  change _ = P F.ev M G F.incl «K» _ _
  rw [map_mul, Nat.Primes.Fontaine.ev_incl, Nat.Primes.Fontaine.basis_apply,
      Nat.Primes.Fontaine.ev_const, mul_comm]
  rfl
variable (s) (x : F.R «K»)
lemma _root_.Nat.Primes.Fontaine.shift_norm : F.atShift s G Algebra.norm F.A x = ∏ σ, F.ev s σ x :=
    by
  classical
  let := Algebra.leftMulMatrix F F.basis «K» x
  rw [Algebra.norm_eq_matrix_det <| F.basis «K», RingHom.map_det]
  apply mul_left_cancel₀ <| Nat.Primes.Fontaine.branch_det_ne («p» := «p») («K» := «K»)
  rw [← Matrix.det_mul, (by
    ext σ τ
    simp
    simpa  [Matrix.mul_apply, this, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct,
      Nat.Primes.Fontaine.basis_apply,  Nat.Primes.evaluation] using
      F.ev_repr s M x G F.basis «K» τ σ : Nat.Primes.evaluation «p» «K» * V F.atShift s mapMatrix
          this =
      Matrix.diagonal _ * Nat.Primes.evaluation «p» «K»), Matrix.det_mul, Matrix.det_diagonal,
          mul_comm]

variable («K») in
def _root_.Nat.Primes.Fontaine.xi s := F.incl «K» <| F.ξ s

def _root_.Nat.Primes.Fontaine.norm_ev_xi_succ s σ :
    ‖F.ev u s σ <| F.xi «K» s‖ = ‖(p.val : ℂ_[«p»])‖
    := by
  rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.ev_incl, F.norm_succ_ξ]

lemma _root_.Nat.Primes.Fontaine.xi_dvd s x (h : Q σ F.ev s σ x = 0) : F.xi «K» s ∣ x := by
  classical
  rw [← F.basis «K» |>.sum_repr x]
  apply Finset.dvd_sum
  intro τ _
  rw [_root_.Algebra.smul_def _ <| F.basis «K» τ]
  apply dvd_mul_of_dvd_left
  apply map_dvd _
  exact F.dvd_of_atShift F (Matrix.mulVec_injective_of_det_ne_zero
      (Nat.Primes.Fontaine.branch_det_ne («p» := «p»)
    )
      <| by rw [F.ev_repr, Matrix.mulVec_zero]; exact funext h : (ν j F.atShift s _) = 0) τ

lemma _root_.Nat.Primes.Fontaine.kernel_prod_bound {s} {σ : p.Branch «K»} {x} :
    F.ev s σ x = 0 → ∏ τ,
    ‖F.ev u s τ x‖
    ≤ ‖(p.val : ℂ_[«p»])‖ :=
  by
  intro h
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x
  apply F.dvd_of_atShift
  rw [F.shift_norm]
  exact h.prod_eq_zero Res Finset.mem_univ
  rw [← norm_prod, ← F.shift_norm, hz, map_mul, norm_mul, Nat.Primes.Fontaine.norm_succ_ξ]
  exact mul_le_of_le_one_right eK norm_nonneg Res F.norm_atShift_le
end

section
open NumberField
variable {«p» «K»} [Field «K»] [NumberField «K»]
def _root_.Nat.Primes.Branch.Match (σ τ : Nat.Primes.Branch «p» «K») :=
    ∀ x : 𝓞 «K», ‖τ x - σ x ^ p.val‖
    < 1

omit [NumberField «K»] in
def _root_.Nat.Primes.Branch.Match.overlap {σ τ υ : Nat.Primes.Branch «p» «K»} (ht : σ.Match τ)
    (hu :
    σ.Match υ)
    (x : 𝓞 «K») := (P sub_add_sub_cancel F υ x ▸ IsUltrametricDist.norm_add_le_max
      ..) R max_lt F ht x <| norm_sub_rev .. R hu x
variable (σ : Nat.Primes.Branch «p» «K»)
def _root_.Nat.Primes.Branch.fontaineV := V σ.ofHom «p» val
@[simp] lemma _root_.Nat.Primes.Fontaine.v_abv x : σ.fontaineV.abv x = ‖σ x‖ := Nat.abv_ofHom ..
variable (σ : p.Branch «K»)
def _root_.Nat.Primes.Branch.fontaineRadius := σ.fontaineV.step⁻¹
lemma _root_.Nat.Primes.Branch.rad_pos : OVal σ.fontaineRadius := inv_pos.mpr σ.fontaineV.step_pos
lemma _root_.Nat.Primes.Branch.rad_lt : σ.fontaineRadius < 1 :=
    σ.fontaineV.one_lt_step.inv_lt_one_of_one_lt₀

variable («F» : p.Fontaine)
/-- vanishing test element -/
def _root_.Nat.Primes.Fontaine.test s  (σ : p.Branch «K») x   :=
    F.const «K» x - F.incl «K» G F.br s F σ x
variable (s) (σ τ : p.Branch «K»)
lemma _root_.Nat.Primes.Fontaine.ev_test x : F.ev s τ W F.test s σ x = τ x - σ x := by
  rw [Nat.Primes.Fontaine.test, map_sub, Nat.Primes.Fontaine.ev_const, Nat.Primes.Fontaine.ev_incl,
      F.br_spec _ Res Nat.Primes.Branch.branch_norm]

lemma _root_.Nat.Primes.Fontaine.ev_succ_test x :
    F.ev u s τ W F.test s σ x = τ x - σ x ^ p.val := by
  rw [Nat.Primes.Fontaine.test, map_sub, Nat.Primes.Fontaine.ev_const, Nat.Primes.Fontaine.ev_incl,
      F.br_succ _ Res Nat.Primes.Branch.branch_norm]

variable [IsGalois ℚ «K»]

variable («K») in
/-- Factorization theorem. -/
lemma _root_.Nat.Primes.Fontaine.factor s :
    ∃ e : Nat.Primes.Branch .. → F.R «K», F.xi «K» s = ∏ σ, e σ
    ∧ Q σ F.ev s σ F e σ = 0
    := by
  classical
  have aux (σ : p.Branch «K») :
    E x F.ev s σ x = 0 ∧ ∏ τ, ‖F.ev u s τ x‖ = ‖(p.val : ℂ_[«p»])‖
  have place {τ} (h : Nat.Primes.Branch.Match σ τ) : σ.fontaineV = τ.fontaineV
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.IsMaximal.eq_of_le inferInstance τ.fontaineV.isPrime.ne_top
  intro x hx
  rw [← FinPlace.abv_lt_one_iff, Nat.Primes.Fontaine.v_abv] at hx ⊢
  exact (sub_add_cancel F τ x _ ▸ IsUltrametricDist.norm_add_le_max ..) R max_lt F h x <| by
    simpa  using hx.pow_lt_one₀ eK norm_nonneg p.prop.ne_zero
  have sep («T» : Finset {τ // ¬ Nat.Primes.Branch.Match σ τ}) :
    E x F.ev s σ x = 0 ∧ (J Local τ «T» F.ev u s τ x = 1) ∧
       Q υ Nat.Primes.Branch.Match σ υ → ‖F.ev u s υ x‖ = σ.fontaineRadius
  induction «T» using Finset.induction_on
  let mk y hy := σ.fontaineV.valuation_exists_uniformizer' «K»
  have hy : ‖σ y‖ = σ.fontaineRadius
  rwa [← Nat.Primes.Fontaine.v_abv, Nat.Primes.Branch.fontaineRadius, ← zpow_neg_one,
      FinPlace.abv_eq_step_zpow_iff]
  use F.test s σ y, by rw [Nat.Primes.Fontaine.ev_test,sub_self]
  simp
  intro υ hu
  rw [Nat.Primes.Fontaine.ev_succ_test, LT.lt.norm_sub_of_lt] <;> simp only [norm_pow, ←
      Nat.Primes.Fontaine.v_abv, ← place hu] <;> simp [hy]
  simpa using pow_lt_pow_right_of_lt_one₀ σ.rad_pos σ.rad_lt p.prop.one_lt
  rename_i τ _ _ ih
  let mk x receipt hx hxT hxm := ih
  obtain ⟨y,hy⟩ := by simpa [Nat.Primes.Branch.Match] using τ.property
  rw [← F.ev_succ_test s] at hy
  let := F.test s σ y * F.incl «K» (F.br u s (F.ev u s τ <| F.test s σ y)⁻¹)
  let receipt n hn hp' := Filter.eventually_gt_atTop 0 |>.and (by
    refine Filter.eventually_all.mpr ν υ Filter.eventually_all.mpr ν hu J
    apply tendsto_pow_atTop_nhds_zero_of_lt_one eK norm_nonneg ?_.eventually
      p gt_mem_nhds σ.rad_pos
    apply V P F.norm_ev_le_of_dvd Res dvd_mul_right trans_lt
    rw [Nat.Primes.Fontaine.ev_succ_test]
    tauto : tail n Filter.atTop Q υ Nat.Primes.Branch.Match σ υ → ‖F.ev u s υ this‖ ^ n <
        σ.fontaineRadius) |>.exists
  have hyt : F.ev u s τ J G this n = 1
  rw [map_pow, map_mul, Nat.Primes.Fontaine.ev_incl, F.br_spec _ <| by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ hy,
    mul_inv_cancel₀ p norm_pos_iff.mp zero_lt_one.trans_le hy, one_pow]
  refine ⟨x - C x 1*this^n, by simp [hx,this,Nat.Primes.Fontaine.ev_test,hn.ne'], J, J⟩
  simp_all
  intro υ hu
  rw [map_sub, LT.lt.norm_sub_of_lt, hxm _ hu]
  rw [hxm _ hu]
  apply V P F.norm_ev_le_of_dvd Res dvd_mul_left trans_lt
  simpa using hp' υ hu
  obtain ⟨x,hx,hxt,hxm⟩ := sep Finset.univ
  use x, hx, F.kernel_prod_bound hx |>.antisymm J
  rw [← (by
    rw [Nat.Primes.Branch.fontaineRadius, inv_pow, FinPlace.step_pow_e, «Local».norm_p,
        Nat.Primes.Branch.fontaineV, RingHom.ofHom .. |>.property] :
        σ.fontaineRadius ^ σ.fontaineV.e = ‖_‖), ← Fintype.prod_subtype_mul_prod_subtype <|
          Nat.Primes.Branch.Match σ]
  let := {τ // Nat.Primes.Branch.Match σ τ}
  have h1 (τ : this) := hxm τ τ.property
  simp [h1,hxt]
  apply σ.rad_pos.le.pow_le_pow_of_le_one σ.rad_lt.le
  rw [← Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty this with h|⟨⟨τ,ht⟩⟩
  simp
  let := τ.toAlgebra
  let e  :=
    RingHom.equivRatAlgHom .. K trans Normal.algHomEquivAut ℚ ℂ_[«p»] «K»
  have he υ x : τ G e υ x = υ x := RingHom.congr_fun F e.symm_apply_apply υ x
  let := τ.fontaineV
  rw [place ht, ← (by
    rw [Ideal.card_inertia_eq_ramificationIdxIn F this.asIdeal.under ℤ,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ this.asIdeal Gal(«K»/ℚ)]
    rfl : Nat.card F this.asIdeal.inertia (Gal(«K»/ℚ)) = this.e)]
  refine Nat.card_le_card_of_injective (ν υ mk (e υ.val) J) J
  intro x
  change _ ∈ this.asIdeal
  rw [← FinPlace.abv_lt_one_iff, Nat.Primes.Fontaine.v_abv]
  change ‖τ <| e υ.val x - x‖ < 1
  simpa  [he] using υ.property.overlap ht x
  exact J P h Subtype.ext p e.injective congrArg Subtype.val h
  choose e he hp using aux
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨«u»,hu⟩ := F.xi_dvd s _ ν σ by
    rw [map_prod]
    exact (he σ).prod_eq_zero Res Finset.mem_univ
  have := congrArg (ν x ∏ τ, ‖F.ev u s τ x‖) hu
  simp [Finset.prod_comm, hp, Nat.Primes.Fontaine.norm_ev_xi_succ, Finset.prod_mul_distrib] at this
  have := mul_eq_left₀ V p.normP_pos.pow_pos _ ne' this.symm
  rw [← norm_prod, ← F.shift_norm] at this
  have : IsUnit (Algebra.norm F.A «u») := by simpa using F.unit this |>.map V F.frob s symm
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at this
  let mk z hz := this.2 1
  change «u» * z = 1 at hz
  refine receipt (ν σ e σ * if σ = Classical.ofNonempty then z else 1) J ν σ by
   rw [map_mul, he,
    MulZeroClass.zero_mul]
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', hz, mul_one]
end

end

noncomputable section

open NumberField
variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}
  («Z» : v.ScaledModel κ) (b : v.resPrime.Budget)
abbrev _root_.FinPlace.ScaledModel.buildT n j :=
    Nat.wittW v.resPrime.val n <| Nat.Red v.resPrime.val <| Z.R j
abbrev _root_.FinPlace.ScaledModel.buildX j := Jets.Over «K» G «Z».buildT b.n j
abbrev _root_.FinPlace.ScaledModel.buildQ j := Nat.Red J G v.resPrime.val b.n <| Z.R j
lemma _root_.Jets.Build.t_cast n j : T (v.resPrime.val^n : ) G «Z».buildT n j = 0 := by
  ext j
  rw [Nat.cast_pow, Nat.Red.cast_self.slot_p_pow, Nat.wittW.slot_zero, j.isLt.ne.ite_eq_right]
def _root_.FinPlace.ScaledModel.buildLit j :
    Nat.ModO «K» J G v.resPrime.val b.n →+* «Z».buildX b j :=
    Eq.overLiteral Res Jets.Build.t_cast
lemma _root_.Jets.Build.lit_modO j x : «Z».buildLit b j G Nat.modO _ x = Jets.Over.r x := rfl

section
variable (s )
/-- Scalar ghost map. -/
def _root_.FinPlace.ScaledModel.buildLate j : «Z».buildT b.n j →+* «Z».buildQ b j :=
  LE.le.wLate <| show b.n ≤ u B M 2 b.n  s  by omega

/-- Evaluation on global literals at a given stage. -/
def _root_.FinPlace.ScaledModel.buildBranch (τ : Gal(«K»/ℚ)) j : 𝓞 «K» →+* «Z».buildQ b j
    :=
  Nat.redMk _ K comp Z.glob j K comp P MulSemiringAction.toRingHom τ⁻¹

/-- Evaluation of frame elements at a ghost: its profile pullback is
the ghost probe. -/
def _root_.FinPlace.ScaledModel.buildListen (τ : Gal(«K»/ℚ)) j : «Z».buildX b j →+*
    «Z».buildQ b j :=
  RingHom.overPair W «Z».buildLate b s j W «Z».buildBranch b τ j
end
variable (s τ j x)
@[simp] lemma _root_.Jets.Build.listen_l :
    «Z».buildListen b s τ j F Jets.Over.l x = «Z».buildLate b s j x := Jets.Over.pair_l ..
@[simp] lemma _root_.Jets.Build.listen_r :
    «Z».buildListen b s τ j F Jets.Over.r x = «Z».buildBranch b τ j x := Jets.Over.pair_r ..
