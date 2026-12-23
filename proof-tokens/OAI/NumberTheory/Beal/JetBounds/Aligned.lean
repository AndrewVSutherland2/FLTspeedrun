import OAI.NumberTheory.Transcendence.Arith.Local.Basic
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Curved
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
variable {p : Nat.Primes} {K : Type} [Field K]
section
/-! ## Reduction -/

variable {I}
section Reduction
variable {m n : ℕ}
section
variable (h : m ∣ n)
/-- Residue ring reduction. -/
def reduce : ModO K n →+* ModO K m := by
  apply ModO.lift <| modO m
  obtain ⟨_, rfl⟩ := h; simp
@[simp] theorem reduce_modO h (x : 𝓞 K) :
    reduce h G modO n x = modO m x := ModO.lift_modO ..
theorem surj_reduce : Function.Surjective <| reduce (K := K) h := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact mk _ reduce_modO ..

def down (_ : ι) : ModO K n →+ ModO K m := reduce h |>.toAddMonoidHom
@[simp] theorem down_modO h (i : ι) (x : 𝓞 K) :
    down h i G modO n x = modO m x := reduce_modO h x
theorem surj_down : ∀ᶠ (i : ι) in «u», Function.Surjective <| down (K := K) h i :=
  Eventually.of_forall k surj_reduce h
end

variable {t}

variable [NumberField K]
/-- Tapping through multiplication. -/
theorem tap_mul [NeZero m] [NeZero n] (ht : Z t) (hd : m ∣ n) c : n = c*m → V tap t pull
    (k .mulLeft <| modO n c) =
      (tap t |>.pull <| down hd : BProbe L I k ModO K n) := by
  have auxLemma {A «B» «C» } [Finite A] [Finite «B»] [Finite «C»]
    [AddCommGroup A] [AddCommGroup «B»] [AddCommGroup «C»] (ht : Z t) (f : A →+ «B») (g : A →+ «C»)
    (h : Q x g x = 0 → f x = 0) :
    V tap t pull G Function.const _ f ≤
      (tap t |>.pull k g : BProbe L I _)
  intro «W» x hx
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq x : f w r g x = f x
  rw [← sub_eq_zero, ← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]; exact Function.invFun_eq mk _ rfl
  use hx.1
  simpa  [eq] using tap_map hx.2 μ _ y f <| r y
  intro hc
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0
  obtain ⟨y, rfl⟩ := modO_surjective x
  rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
    mul_dvd_mul_iff_left <| by exact_mod_cast left_ne_zero_of_mul <| hc ▸ NeZero.ne n]
  exact le_antisymm (auxLemma ht _ _ (hk · |>.mpr))
    <| auxLemma ht _ _ (hk · |>.mp)
end Reduction

/-! ## Teichmüller term -/

section
variable (p : Nat.Primes)
def threshold (m : ℕ)  := Real.log p.val / p.val ^ m
end
theorem threshold_pos p m : OVal threshold p m :=
  div_pos F prime_log_pos p <| pow_pos w one_pos.trans prime_one_lt p m
@[simp] theorem threshold_zero p : threshold p 0 = Real.log p.val := by
  simp [threshold]

variable [NumberField K] {b : Budget p} {«P» : Prism p K} {g : Strip b}
namespace Frame
variable («T» : Frame L «P» b) (I)
section
variable (m d : ℕ)
theorem teich_p_pow g :
    T.C.star (P.teich m p.val^d) G T.F I g =
      T.F I F g.tilt M d G threshold p m := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he  :=
    P.ev_teich m s.2 _ <|
        by rw [Transcendence.Arith.Local.norm_p (p :=
        p)]; exact inv_le_one_of_one_le₀ V prime_one_lt p le
  rw [T.star_F I s G pow_mem Res P.isTeich_teich _ .., P.w_pow, (by
    rw [Prism.w, he, Transcendence.Arith.Local.norm_p, Real.log_inv,
        neg_neg]; rfl : P.w .. = threshold ..)]
  intro h0
  have := congrArg F P.ev s h0
  rw [map_zero, map_pow, he] at this
  apply pow_ne_zero _ _ this
  exact_mod_cast p.prop.ne_zero

theorem kill_teich_p_pow (hl : g.Low <| d * threshold p m) :
    T.C.star (P.teich m p.val^d) G T.F I g = ⊥ := by rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]
end

variable {m : ℕ}
section
variable (hl : g.Low <| threshold p m)
include hl
theorem kill_p_sub_xi : T.C.star C p.val F P.xi m G T.F I g = ⊥ := by
  rw [P.xi_def]
  simpa using T.kill_teich_p_pow I m 1 <| by simpa

theorem star_p {A } (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star F P.xi m A :=
  T.C.star_congr <| T.C.kill_down ha <| T.kill_p_sub_xi I hl
end

/-! ## Nilpotence -/

theorem dvd_choose {q d n i } : i < d → d ≤ n → q^ C d 1 * d.factorial ∣ n → q^i ∣ n.choose i := by
  intro hi hd h
  cases i with
  | zero => simp
  | succ i =>
    rcases n
    omega
    rw [← mul_dvd_mul_iff_right <| Nat.succ_ne_zero i, ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      F X mul_dvd_mul (pow_dvd_pow q <| by omega) G Nat.dvd_factorial (by omega) hi.le trans h _

theorem nilp (hm : m ≤ b.shifts) g : T.C.star (P.xi m ^ b.n) G T.F I g = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  apply T.C.kill_sum
  intro i _
  rcases le_or_gt d i with hi | hi
  apply T.C.kill_dvd <| T.kill_teich_p_pow I m d (by
  refine μ _ hr g.low hr |>.trans J
  rw [threshold, ← mul_div_assoc, le_div_iff₀' <| pow_pos w one_pos.trans prime_one_lt p m]
  exact mul_le_mul_of_nonneg_right G pow_le_pow_right₀ V prime_one_lt p le hm b.pos.le |>.trans he)
  exact dvd_mul_of_dvd_left G dvd_mul_of_dvd_left F X pow_dvd_pow _ hi trans G pow_dvd_pow_of_dvd
      (by simp) _ _ _
  apply T.C.kill_dvd
  apply T.C.star_zero_of
  filter_upwards [T.compatible _] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have hh := Nat.cast_dvd_cast (α := P.R) <| dvd_choose hi hd hdvd
  simp at hh
  apply dvd_trans _ <| mul_dvd_mul dvd_rfl hh
  rw [← pow_add, Nat.sub_add_cancel <| hi.le.trans hd]

/-! ## Full rank -/

variable {D t}
theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low <| threshold p m)
    i j (h : b.n = i + j) :
    X T.C.star (P.xi m ^ i) G T.F I g pull T.lit =
      V tap t pull F down G pow_dvd_pow p.val (by omega : j ≤ b.n) := by
  have he : (T.F ..).pull T.lit = tap t := T.saturate I _ hd hf
  rw [← T.C.star_congr <| T.C.kill_dvd G T.kill_p_sub_xi I hl <| sub_dvd_pow_sub_pow .., ←
    Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  apply tap_mul hf.1
  rw [h, pow_add]

section
variable (hm : m ≤ b.shifts)
include hm
theorem loss_xi g :
    T.C.loss F P.xi m G T.F I g = Module.finrank ℚ K * g.area := by
  have auxLemma (hm : m ≤ b.shifts) g :
    X T.C.star F P.xi m G T.F I g «cap» =
      C b.n 1 * Module.finrank ℚ K * g.area
  apply T.saturation I (A:= ν g T.C.star ..) G Curved.pull F T.interp_F I _
      (ν g T.C.star_le G T.stable_F I _ _) _ _ G threshold_pos p m ..
  intro f g
  rw [F_sup, Coeff.star_sup]
  intro g
  rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
  apply sub_le_sub_left
  have hb : OVal b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : T 0 ℝ < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill <| T.nilp I hm g]
  exact T.C.loss_pow G T.stable_F I g ..
  intro g D t hd hf hl
  have hb : 1 ≤ b.n := le_trans (by decide) b.big
  have he := T.lit_xi_pow I hd hf hl 1 C b.n 1 <| by omega
  rw [pow_one] at he
  apply le_trans _ <| cap_pull_le T.lit _
  rw [he, cap_pull _ _ <| surj_down _, cap_tap_prime K p _ hf.1, hf.area,
    hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]
  rw [Coeff.loss, cap_F, auxLemma hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full g : T.C.Full F P.xi m b.n <| T.F I g :=
  by
  use T.stable_F I g, T.nilp I hm g
  rw [T.loss_xi I hm, cap_F]
end

/-! ## Each branch contributes -/

end Frame
end

namespace Frame
variable [NumberField K] {b} {«P» : Prism p K}
variable («T» : Frame L «P» b) (I)
variable {m j s f g t}
/-! ## Blocks -/

/-- Frame probe for a whole shifted ξ to depth j. -/
def block (m j : ℕ) (g : Strip b)  := T.C.star (P.xi m ^ C b.n j) <| T.F I g
section
variable (m j)
theorem stable_block g : T.block I m j g |>.Stable :=
  T.C.stable_star G T.stable_F I g _
theorem block_le g : T.block I m j g ≤ T.F I g :=
  T.C.star_le G T.stable_F I g _
@[simp] theorem block_bot : T.block I m j ⊥ = ⊥ := by simp [block]
theorem block_mono : Monotone <| T.block I m j :=
  names _ _ h T.C.star_mono _ <| T.F_mono I h
theorem block_one_le_two m g : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti G T.stable_F I g <| pow_dvd_pow _ <| by omega
theorem cancel_block m g :
    T.C.star F P.xi m (T.block I m 2 g) = T.block I m 1 g := by
  rw [block, ← Coeff.star_mul, ← pow_succ, show u C b.n 2  = b.n-1 by have := b.big; omega, block]

theorem block_teich s {z } (hz : P.isTeich z) (hn : z ≠ 0)
    g : T.C.star z (T.block I m j g) = T.block I m j F g.tilt G P.w s z := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]
end

section
variable (hm : m ≤ b.shifts)
include hm
theorem block_eq_ker (hj : j ≤ b.n) g :
    T.block I m j g = T.C.ker (P.xi m ^ j) G T.F I g := T.full I hm g |>.ker_pow hj |>.symm
theorem kill_block (hj : j ≤ 2) g :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm <| hj.trans b.big, Coeff.kill_ker]

theorem cap_block (hj : j ≤ b.n) g :
    (T.block I m j g).«cap» = j * M G Module.finrank ℚ K g.area := by
  rw [T.block_eq_ker I hm hj, Coeff.cap_ker, T.full I hm g |>.loss_pow_eq hj, T.loss_xi I hm]
end

theorem lit_block {D } (hd : Period p D) (hf : g.Flat D t) (hl : g.Low <| threshold p m)
    (hj : j ≤ b.n) : (T.block I m j g).pull T.lit = V tap t pull F down G pow_dvd_pow p.val hj :=
  T.lit_xi_pow I hd hf hl _ _ V Nat.sub_add_cancel hj symm

section
variable {I}
/-- Saturation on lifted tiles. -/
theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : Q x modO _ F y x = x)
    (hs : g.Simple) {A } : A ≤ T.block I m j g → (A.pull T.lit |>.read μ _ x modO _
        <| y x).cost = scale «u» I A.cap :=
  by
  intro ha
  rw [read_pull]
  apply cost_read_eq_of_le _ ha
  have curved : Curved <| T.block I m j := Curved.pull F T.interp_F I _
  rw [T.cap_block I hm hj, ← mul_assoc]
  apply curved.cost_sat _ _ G threshold_pos p m _ _ hs
  intro
  simpa only [mul_assoc, ← T.cap_block I hm hj] using cost_read_le _ _
  intro f D t hd hf hl
  have e (i : ι) : (ν x down G pow_dvd_pow p.val hj i _) = id :=
    funext ν x down_modO .. |>.trans <| hy x
  rw [← read_pull, T.lit_block I hd hf hl hj, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, hf.area, hd.len, mul_assoc]

/-- Literal saturation is the full-precision case, where the lifted
read is just the identity on residues. -/
theorem cap_lit {A } : g.Simple → A ≤ T.F I g → V A.pull T.lit «cap» = A.cap := by
  intro hs ha
  choose y hy using modO_surjective (K := K)
  have he := T.cost_tile F Nat.zero_le _ le_rfl y hy hs  <| by simpa [block]
  simp only [hy] at he
  exact scale_inj _ _ <| cost_read_id _ |>.symm.trans he
end

/-! ## Jets -/

/-- Probe for a branch parameter to depth j (one or two). -/
def jet (s : Slot p K) (j : ℕ) (g : Strip b)  :=
  T.C.star (P.coeta s ^ j) <| T.block I s.1 j g
theorem stable_jet s j g : T.jet I s j g |>.Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _
theorem jet_le_block s j g : T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _
theorem jet_le s j g : T.jet I s j g ≤ T.F I g :=
  T.jet_le_block _ _ _ _ |>.trans <| T.block_le _ _ _ _
@[simp] theorem jet_bot s j : T.jet I s j ⊥ = ⊥ := by simp [jet]
theorem jet_mono s j : Monotone <| T.jet I s j :=
  names _ _ h T.C.star_mono _ <| T.block_mono I _ _ h
theorem ceil_jet s j (hc : g.Ceil t) : T.jet I s j g |>.Ceil t :=
  T.ceil_F I g hc |>.of_le <| T.jet_le _ _ _ _
theorem jet_cool s j g : Z t → (T.jet I s j g).cool t = T.jet I s j F g.cool t := by
  intro ht
  simp  [jet, block, Coeff.cool_star, T.F_cool I _ ht]

theorem cancel s g :
    T.C.star F P.eta s (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]

theorem one_le_two s g : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_teich s j {z } (hz : P.isTeich z) (hn : z ≠ 0) g :
    T.C.star z (T.jet I s j g) = T.jet I s j F g.tilt G P.w s z := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]

theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.jet I s j g = T.C.ker (P.eta s ^ j) G T.F I g := by
  rw [jet, block, ← Coeff.star_mul]
  exact (T.full I hs g |>.ker_factor b.big F hj.trans b.big <| P.coeta_mul s).symm

theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]
def star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c }
    (hd : P.eta s ^ j ∣ a - c) g := T.C.star_congr <| T.C.kill_dvd (T.kill_jet I hs hj g) hd

theorem one_eq_ker (hs : s.1 ≤ b.shifts) g :
    T.jet I s 1 g = T.C.ker F P.eta s G T.F I g := by rw [T.jet_eq_ker I hs <| by decide, pow_one]
theorem one_eq_ghost (hs : s.1 ≤ b.shifts) g : T.jet I s 1 g = T.ghost s I g := by
  have auxLemma (hs : s.1 ≤ b.shifts) g :
    T.ghost s I g = T.C.ker F P.eta s G T.F I g
  obtain ⟨m, σ⟩ := s
  change m ≤ b.shifts at hs
  have le τ : T.ghost .. ≤ T.C.ker F P.eta (m,τ) _ :=
    T.C.le_ker.mpr mk W T.ghost_le hs I g T.ghost_killed hs ..
  refine eq_of_cap_le F le σ ((Finset.sum_eq_sum_iff_of_le
    μ τ _ cap_mono <| le τ).mp J σ <| Finset.mem_univ _).ge
  simp_rw [T.cap_ghost I (s := (m,_)) hs, Coeff.cap_ker]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    ← T.full I  hs g |>.loss_prod_eq_of_dvd b.big _ _ <| by rw [P.xi_eq_prod],
    ← P.xi_eq_prod, T.loss_xi I hs]
  rw [T.one_eq_ker I hs, auxLemma hs]

theorem kill_one (hs : s.1 ≤ b.shifts) g : T.C.star F P.eta s (T.jet I s 1 g) = ⊥ := by
  rw [T.one_eq_ker I hs, Coeff.kill_ker]

theorem cap_one (hs : s.1 ≤ b.shifts) g : (T.jet I s 1 g).«cap» = g.area := by
  rw [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem cap_mixed : s.1 ≤ b.shifts → g ≤ f → (T.jet I s 1 f ⊔ T.jet I s 2 g).«cap» = f.area
    + g.area :=
  by
  intro hs hg
  rw [T.C.cap_ker_sup W T.one_eq_ker I hs f <| T.jet_le _ _ _ _ |>.trans <| T.F_mono I hg,
    cancel, T.cap_one I hs, T.cap_one I hs, add_comm]

theorem cap_two (hs : s.1 ≤ b.shifts) g : (T.jet I s 2 g).«cap» = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr <| T.one_le_two _ _ _]

theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) g :
    (T.jet I s j g).«cap» = j * g.area := by
  interval_cases j
  simp [by simpa using T.kill_jet I hs (by decide : Z 2) g]
  rw [T.cap_one I hs, Nat.cast_one, one_mul]
  rw [T.cap_two I hs, Nat.cast_ofNat]

/-- First-layer pull sees the valuation of a coefficient. -/
theorem one_scalar (hs : s.1 ≤ b.shifts) {a } (ha : P.ev s a ≠ 0) g :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 F g.tilt G P.w s a := by
  let z := P.teich s.1 <| P.ev s a
  have he : P.ev s z = P.ev s a := P.ev_teich _ s.2 _ <| P.norm_ev_le_one ..
  rw [T.star_congr I hs (by decide) <| by rw [pow_one, ← P.ker, map_sub, he, sub_self], T.jet_teich
    I _ _ Res P.isTeich_teich (ν h by
    apply ha
    rw [← he, h, map_zero] : z ≠ 0), (by rw [Prism.w, he, Prism.w] : P.w .. = P.w s a)]

theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a } (ha : P.ev s a ≠ 0) g :
    j * V g.tilt G P.w s a area ≤ (T.C.star a <| T.jet I s j g).«cap» := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  simpa   using cap_nonneg _
  simp
  simp
  conv_rhs => rw [← T.C.cap_add _, Coeff.star_swap, cancel]
  rw [two_mul]
  refine add_le_add le_rfl <| cap_mono <| T.C.le_ker.mpr mk G T.C.star_mono _ W T.one_le_two _ _ _ J
  rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a } (ha : ‖P.ev s a‖ = 1) g :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  apply eq_of_cap_le <| T.C.star_le (T.stable_jet I _ _ _) _
  apply le_trans _ <| T.le_cap_star_jet I hs hj (norm_ne_zero_iff.mp <| ha.symm ▸ one_ne_zero) g
  simp [T.cap_jet I hs hj, Prism.w, ha]
end Frame

variable [NumberField K] {b : Budget p} {«P» : Prism p K}
variable («T» : Frame L «P» b) (I)
variable {m j : ℕ} {s} {f g : Strip b} {t}
variable {D α}
namespace Strip
open Profile MeasureTheory
/-- Supported on the band with at least the given energy there. -/
def High (g : Strip b) (D : Band) (t : ℝ)  := g.On D ∧ Local r D t ≤ r * g r
theorem High.mono (h : g.High D t) {v } (hle : v ≤ t) : g.High D v :=
  mk h.1 μ r hr hle.trans <| h.2 r hr
theorem High.tilt {v } : G g.High D B v t → Z t → V g.tilt t High D v := by
  intro h ht
  use h.1.of_le <| g.tilt_le t
  intro r hr
  have hp := D.mem_pos hr
  rw [tilt_apply g ht hp, mul_max_of_nonneg _ _ hp.le, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact le_max_of_le_right <| le_sub_iff_add_le.mpr <| h.2 r hr

section
variable (h : g.On D)
include h
theorem On.area_eq : g.area = ∫ r in D, g r ∂logHaar :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h |>.symm
theorem On.area_sub (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  rw [h.area_eq, hf.area_eq, integral_sub g.integral.integrableOn f.integral.integrableOn]

theorem area_sub_tilt_le (ht : Z t) : g.area - V g.tilt t area ≤ t * D.width := by
  rw [h.area_sub <| h.of_le <| g.tilt_le t, ← D.integral_inv, ← integral_const_mul]
  apply setIntegral_mono_on V g.integral.sub V g.tilt t integral integrableOn
    F D.integrable_inv.const_mul _ D.measurableSet
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht <| D.mem_pos hr, sub_le_comm]
  exact le_max_right ..
end

theorem area_sub_tilt_eq : g.High D t → Z t → g.area - V g.tilt t area = t * D.width := by
  intro h ht
  rw [h.1.area_sub <| h.1.of_le <| g.tilt_le t, ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet μ r hr J
  rw [tilt_apply g ht <| D.mem_pos hr, max_eq_right <| sub_nonneg.mpr
    <| V div_le_iff₀' F D.mem_pos hr mpr <| h.2 r hr, sub_sub_cancel, div_eq_mul_inv]
end Strip

variable {«S» : Finset α} {σ a}
namespace Prism
variable («P»)
/-- Loss parameter associated with a coefficient. -/
def charge (j : ℕ) («S» : Finset α) (σ : α → Slot p K) (a : P.R)  := j * ∑ i ∈ «S», P.w F σ i a
theorem charge_nonneg j «S» (σ : α → Slot ..) a : Z P.charge j «S» σ a :=
  mul_nonneg F Nat.cast_nonneg _ <| Finset.sum_nonneg μ _ _ P.w_nonneg ..

variable [LinearOrder α]
/-- Sum of pair contacts (the order indicates where to evaluate). -/
def contacts («S» : Finset α) (σ : α → Slot p K)  :=
  ∑ i ∈ «S», ∑ «k» ∈ S.filter (· < i), P.w F σ i w P.eta σ «k»
theorem contacts_nonneg «S» (σ : α → Slot ..) : Z P.contacts «S» σ :=
  Finset.sum_nonneg μ _ _ Finset.sum_nonneg μ _ _ P.w_nonneg ..
@[simp] theorem contacts_empty (σ : α → Slot ..) : P.contacts ∅ σ = 0 := by simp [contacts]

theorem contacts_charge σ {x } (h : Local i «S» x < i) (j : ℕ) :
    j^2 * P.contacts G insert x «S» σ =
      j^2 * P.contacts «S» σ + P.charge j «S» σ (P.eta F σ x^j) := by
  let localVal := insert x «S»
  rw [(by
    have hx  := (lt_irrefl _ <| h x ·)
    rw [contacts, Finset.sum_insert hx, (by grind : localVal.filter _ = ∅), Finset.sum_empty,
      zero_add, contacts,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.filter_insert, ite_eq_left <| h i hi, Finset.sum_insert
      ν hm hx (Finset.mem_filter.mp hm).1, add_comm] : P.contacts localVal σ =
      P.contacts «S» σ + ∑ i ∈ «S», P.w F σ i w P.eta σ x), charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  rw [mul_add, sq, mul_assoc _ _ <| ∑ i ∈ «S», _]
end Prism

namespace Frame
/-- Several jets aligned under a single profile. -/
def joint (j : ℕ) («S» : Finset α) (σ : α → Slot p K) (g : Strip b)  :=
  S.sup ν i T.jet I F σ i j g
theorem joint_le j «S» (σ : α → Slot ..) g :
    T.joint I j «S» σ g ≤ T.F I g := Finset.sup_le μ _ _ T.jet_le _ _ _ _
theorem loss_joint_le : (Local i «S» (σ i).1 ≤ b.shifts) → j ≤ 2 → (Local i «S» P.ev F σ i a ≠ 0) →
    g.On D → T.C.loss a (T.joint I j «S» σ g) ≤ D.width * P.charge j «S» σ a :=
  by
  intro hs hj ha hg
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  refine T.C.loss_finset_sup «S» _ (μ _ _ T.stable_jet I _ _ _) a |>.trans
    <| Finset.sum_le_sum μ i hi J
  let localVal := hs i hi
  rw [Coeff.loss, T.cap_jet I localVal hj]
  apply sub_le_sub_left (T.le_cap_star_jet I localVal hj G ha i hi g) _ |>.trans
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left G Strip.area_sub_tilt_le hg Res P.w_nonneg <| Nat.cast_nonneg _

/-- Suppose we know joint capacity on high profiles. Then, on higher
profiles, the scalar loss bound is attained. -/
theorem loss_joint_of : (Local i «S» (σ i).1 ≤ b.shifts) → 1 ≤ j → j ≤ 2 → Z t → (Q g g.High D t →
      (T.joint I j «S» σ g).«cap» = j * M S.card g.area - D.width * t) → (Local i «S» P.ev
          F σ i a ≠ 0) → (g.High D <| t + P.charge j «S» σ a) → T.C.loss a (T.joint I j «S» σ g)
          = D.width * P.charge j «S» σ a :=
  by
  intro hs hj₀ hj ht «cap» ha hg
  obtain ⟨c, hc, eq, star⟩ : E c (Local i «S» P.ev F σ i c ≠ 0) ∧
    P.charge j «S» σ a + P.charge j «S» σ c = j * (S.card * P.charge j «S» σ a) ∧
    Q g T.C.star M a c (T.joint I j «S» σ g) =
      T.joint I j «S» σ (g.tilt <| P.charge j «S» σ a)
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich «S» σ j a ha
  have dvd i hi : P.eta F σ i ^ j ∣ z - a*c :=
    pow_dvd_pow_of_dvd G Finset.dvd_prod_of_mem (ν i P.eta _) hi j |>.trans hd
  have eq i (hi : i ∈ «S») : P.ev F σ i z = P.ev F σ i M a c
  rw [← sub_eq_zero, ← map_sub, P.ker]
  exact (dvd_pow_self _ <| by omega).trans <| dvd i hi
  have hc i (hi : i ∈ «S»)  := by
    have := P.teich_ne hz hn <| σ i
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  use c, hc
  constructor
  rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
    ← nsmul_eq_mul S.card, ← Finset.sum_const]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← P.w_mul G ha i hi <| hc i hi, Prism.w, ← eq i hi]
  exact hw _
  intro
  rw [joint, Coeff.star_finset_sup]
  apply Finset.sup_congr rfl
  intro i hi
  rw [← T.star_congr I G hs i hi hj <| dvd i hi, T.jet_teich I _ _ hz hn, hw, Prism.charge]
  have hn := P.charge_nonneg j «S» σ a
  apply T.loss_joint_le I hs hj ha hg.1 |>.antisymm
  apply le_of_add_le_add_right
  calc
    _ = T.C.loss _ Res T.joint := by
      rw [← mul_add, eq, Coeff.loss, star,
        «cap» _ <| hg.mono <| le_add_of_nonneg_right hn, «cap» _ <| hg.tilt hn,
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq w hg.mono le_add_of_nonneg_left ht hn]
      ring
    _ ≤ _ := (T.C.loss_mul (stable_finset_sup μ _ _ T.stable_jet I _ _ _) ..).trans
      <| add_le_add le_rfl <| T.loss_joint_le I hs hj hc hg.1

variable [LinearOrder α]
/-- Joint capacity on a high enough profile. -/
theorem cap_joint : (Local i «S» (σ i).1 ≤ b.shifts) → Set.InjOn σ «S» → 1 ≤ j → j ≤ 2 → (g.High D
    <| j^2 * P.contacts «S» σ) → (T.joint I j «S» σ g).«cap» =
      j * M S.card g.area - D.width * (j^2 * P.contacts «S» σ) := by
  intro hs inj hj₀ hj hg
  induction «S» using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x «S» hx ih =>
    have sub := Finset.subset_insert x «S»
    have mx := Finset.mem_insert_self x «S»
    have shifts := μ i hi hs i <| sub hi
    have ih' g := @ih g shifts <| inj.mono sub
    have nz i (hi : i ∈ «S») : P.ev F σ i (P.eta F σ x^j) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ <| P.ev_eta_ne ν he hx i hi |>.ne <| inj mx F sub hi he.symm
    rw [P.contacts_charge σ hx j] at hg ⊢
    have split : T.joint .. =
        T.jet I F σ x .. ⊔ T.joint I j «S» σ g := Finset.sup_insert
    let localVal := hs x mx
    rw [split, T.C.cap_ker_sup (T.jet_eq_ker I localVal hj g) <| T.joint_le _ _ _ _ _,
      T.cap_jet I localVal hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj G mul_nonneg F sq_nonneg _ Res P.contacts_nonneg ih' nz hg,
      ih' _ <| w hg.mono le_add_of_nonneg_right Res P.charge_nonneg,
      Finset.card_insert_of_notMem (lt_irrefl _ <| hx x ·), Nat.cast_add]
    ring

/-- Joint capacity including scalar pull. -/
theorem cap_star_joint : (Local i «S» (σ i).1 ≤ b.shifts) → Set.InjOn σ «S» → 1 ≤ j → j ≤ 2 →
    (Local i «S» P.ev F σ i a ≠ 0) → (g.High D <| j^2 * P.contacts «S» σ + P.charge j «S» σ a) →
    (T.C.star a <| T.joint I j «S» σ g).«cap» =
      j * M S.card g.area - D.width * (j^2 * P.contacts «S» σ + P.charge j «S» σ a) := by
  intro hs inj hj₀ hj ha hg
  rw [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj G mul_nonneg F sq_nonneg _ Res P.contacts_nonneg
    (k T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      <| w hg.mono le_add_of_nonneg_right Res P.charge_nonneg,
    mul_add, sub_add_eq_sub_sub]
