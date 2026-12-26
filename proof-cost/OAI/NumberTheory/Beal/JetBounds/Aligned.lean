module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.Curved

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

section

/-! ## Reduction -/

variable {I : Sector}
section Reduction

variable {m n : ℕ}

/-- Residue ring reduction. -/
def reduce (h : m ∣ n) : ModO K n →+* ModO K m := ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)

@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..

theorem surj_reduce (h : m ∣ n) : Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩

def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m := (reduce h).toAddMonoidHom

@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x

theorem surj_down (h : m ∣ n) : ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h

variable {t : ℝ}

theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩

variable [NumberField K]

/-- Tapping through multiplication. -/
theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n) (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)

end Reduction

/-! ## Teichmüller term -/

theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m

theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (log_prime_pos p) (pow_pos (one_pos.trans (prime_gt p)) m)

@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]

variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}

namespace Frame

variable (T : Frame L P b) (I)

theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  simp only [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this

theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]

variable {m : ℕ}

theorem kill_p_sub_xi (hl : g.Low (threshold p m)) : T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  simp only [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)

theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))

/-! ## Nilpotence -/

private theorem dvd_choose {q d n i : ℕ} (hi : i < d) (hd : d ≤ n) (h : q^(d-1) * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · exact False.elim (Nat.not_lt_zero _ (hi.trans_le hd))
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q (Nat.le_sub_one_of_lt hi))
        (Nat.dvd_factorial (Nat.succ_pos _) hi.le)).trans h) _

theorem nilp (hm : m ≤ b.shifts) (g : Strip b) : T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (prime_gt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hm) b.pos.le).trans he
  simp only [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · have hz : T.C.star ((p.val : P.R)^b.n) (T.F I g) = ⊥ := by
      apply T.C.star_zero_of
      filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
      rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h
    refine T.C.kill_dvd hz ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)

/-! ## Full rank -/

variable {D : Band} {t : ℝ}

theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (h ▸ Nat.le_add_left j i : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t := T.saturate I _ hd hf
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])

theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    apply sub_le_sub_left
    have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
    rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
    exact T.C.loss_pow (T.stable_F I g) _ _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (Nat.add_sub_of_le hb).symm
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  simp only [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full (hm : m ≤ b.shifts) (g : Strip b) : T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩

/-! ## Each branch contributes -/

variable {s : Slot p K}

/-- The ghost inclusions are equalities because summing their capacities
over the embeddings accounts for the entire loss of ξ. -/
theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) := by
  obtain ⟨m, σ⟩ := s
  change m ≤ b.shifts at hs
  have le (τ) : T.ghost (m,τ) I g ≤ T.C.ker (P.eta (m,τ)) (T.F I g) :=
    T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩
  refine eq_of_cap_le (le σ) ((Finset.sum_eq_sum_iff_of_le
    (fun τ _ => cap_mono (le τ))).mp ?_ σ (Finset.mem_univ _)).ge
  simp_rw [T.cap_ghost I (s := (m,_)) hs, Coeff.cap_ker]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd b.big _ _ (by rw [P.xi_eq_prod]),
    ← P.xi_eq_prod, T.loss_xi I hs]

end Frame

end

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

/-! ## Blocks -/

/-- Frame probe for a whole shifted ξ to depth j. -/
def block (m j : ℕ) (g : Strip b) : BProbe L I T.X := T.C.star (P.xi m ^ (b.n-j)) (T.F I g)

theorem stable_block (m j : ℕ) (g : Strip b) : (T.block I m j g).Stable :=
  T.C.stable_star (T.stable_F I g) _

theorem block_le (m j : ℕ) (g : Strip b) : T.block I m j g ≤ T.F I g :=
  T.C.star_le (T.stable_F I g) _

@[simp] theorem block_bot (m j : ℕ) : T.block I m j ⊥ = ⊥ := by simp [block]

theorem block_mono (m j : ℕ) : Monotone (T.block I m j) :=
  fun _ _ h => T.C.star_mono _ (T.F_mono I h)

theorem block_one_le_two (m : ℕ) (g : Strip b) : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (Nat.sub_le_sub_left (by decide) _))

theorem cancel_block (m : ℕ) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 2 g) = T.block I m 1 g := by
  have h : b.n-2+1 = b.n-1 := by
    rw [← Nat.sub_sub b.n 1 1, Nat.sub_add_cancel (Nat.le_sub_one_of_lt b.big)]
  rw [block, ← Coeff.star_mul, ← pow_succ, h, block]

theorem block_teich (m j : ℕ) (s : Slot p K) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0)
    (g : Strip b) : T.C.star z (T.block I m j g) = T.block I m j (g.tilt (P.w s z)) := by
  rw [block, Coeff.star_swap, T.star_F I s hz hn, block]

theorem block_eq_ker (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) := ((T.full I hm g).ker_pow hj).symm

theorem kill_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  simp only [T.block_eq_ker I hm (hj.trans b.big), Coeff.kill_ker]

theorem cap_block (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  simp only [T.block_eq_ker I hm hj, Coeff.cap_ker, (T.full I hm g).loss_pow_eq hj, T.loss_xi I hm]

theorem lit_block {D : Band} (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (hj : j ≤ b.n) : (T.block I m j g).pull T.lit = (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl _ _ (Nat.sub_add_cancel hj).symm

section
variable {I}

/-- Saturation on lifted tiles. -/
theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  rw [T.cap_block I hm hj, ← mul_assoc]
  refine curved.cost_sat _ _ (threshold_pos p m) ?_ ?_ hs
  · intro f
    simpa only [mul_assoc, ← T.cap_block I hm hj] using cost_read_le ..
  intro f D t hd hf hl
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hj) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl hj, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, hf.area, hd.len, mul_assoc]

/-- Literal saturation is the full-precision case, where the lifted
read is just the identity on residues. -/
theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap := by
  choose y hy using (modO_surjective (K := K) (n := p.val ^ b.n))
  have he := T.cost_tile (Nat.zero_le _) le_rfl y hy hs (A := A) (by simpa [block] using ha)
  simp only [hy] at he
  exact (scale_inj _ _) ((cost_read_id _).symm.trans he)

end

/-! ## Jets -/

/-- Probe for a branch parameter to depth j (one or two). -/
def jet (s : Slot p K) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.coeta s ^ j) (T.block I s.1 j g)

theorem stable_jet (s : Slot p K) (j : ℕ) (g : Strip b) : (T.jet I s j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _

theorem jet_le_block (s : Slot p K) (j : ℕ) (g : Strip b) : T.jet I s j g ≤ T.block I s.1 j g :=
  T.C.star_le (T.stable_block I _ _ _) _

theorem jet_le (s : Slot p K) (j : ℕ) (g : Strip b) : T.jet I s j g ≤ T.F I g :=
  (T.jet_le_block _ _ _ _).trans (T.block_le _ _ _ _)

@[simp] theorem jet_bot (s : Slot p K) (j : ℕ) : T.jet I s j ⊥ = ⊥ := by simp [jet]

theorem jet_mono (s : Slot p K) (j : ℕ) : Monotone (T.jet I s j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem ceil_jet (s : Slot p K) (j : ℕ) (hc : g.Ceil t) : (T.jet I s j g).Ceil t :=
  (T.ceil_F I g hc).of_le (T.jet_le _ _ _ _)

theorem jet_cool (s : Slot p K) (j : ℕ) (g : Strip b) (ht : 0 ≤ t) :
    (T.jet I s j g).cool t = T.jet I s j (g.cool t) := by
  simp only [jet, block, Coeff.cool_star, T.F_cool I _ ht]

theorem cancel (s : Slot p K) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s 2 g) = T.jet I s 1 g := by
  rw [jet, ← Coeff.star_mul, sq, mul_assoc, P.coeta_mul, mul_comm, Coeff.star_mul,
    cancel_block, jet, pow_one]

theorem one_le_two (s : Slot p K) (g : Strip b) : T.jet I s 1 g ≤ T.jet I s 2 g := by
  rw [← cancel]
  exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_teich (s : Slot p K) (j : ℕ) {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0) (g : Strip b) :
    T.C.star z (T.jet I s j g) = T.jet I s j (g.tilt (P.w s z)) := by
  rw [jet, Coeff.star_swap, T.block_teich I _ _ s hz hn, jet]

theorem jet_eq_ker (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [jet, block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor b.big (hj.trans b.big) (P.coeta_mul s)).symm

theorem kill_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by rw [T.jet_eq_ker I hs hj, Coeff.kill_ker]

theorem star_congr (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (T.kill_jet I hs hj g) hd)

theorem one_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.jet I s 1 g = T.C.ker (P.eta s) (T.F I g) := by rw [T.jet_eq_ker I hs (by decide), pow_one]

theorem one_eq_ghost (hs : s.1 ≤ b.shifts) (g : Strip b) : T.jet I s 1 g = T.ghost s I g := by
  simp only [T.one_eq_ker I hs, T.ghost_eq_ker I hs]

theorem kill_one (hs : s.1 ≤ b.shifts) (g : Strip b) : T.C.star (P.eta s) (T.jet I s 1 g) = ⊥ := by
  simp only [T.one_eq_ker I hs, Coeff.kill_ker]

theorem cap_one (hs : s.1 ≤ b.shifts) (g : Strip b) : (T.jet I s 1 g).cap = g.area := by
  simp only [T.one_eq_ghost I hs, T.cap_ghost I hs]

theorem cap_mixed (hs : s.1 ≤ b.shifts) (hg : g ≤ f) :
    (T.jet I s 1 f ⊔ T.jet I s 2 g).cap = f.area + g.area := by
  rw [T.C.cap_ker_sup (T.one_eq_ker I hs f) ((T.jet_le _ _ _ _).trans (T.F_mono I hg)),
    cancel, T.cap_one I hs, T.cap_one I hs, add_comm]

theorem cap_two (hs : s.1 ≤ b.shifts) (g : Strip b) : (T.jet I s 2 g).cap = 2 * g.area := by
  rw [two_mul, ← T.cap_mixed I hs le_rfl, sup_eq_right.mpr (T.one_le_two _ _ _)]

theorem cap_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  interval_cases j
  · have hz : T.jet I s 0 g = ⊥ := by simpa using T.kill_jet I hs (by decide : 0 ≤ 2) g
    simp [hz]
  · simp only [T.cap_one I hs, Nat.cast_one, one_mul]
  · simp only [T.cap_two I hs, Nat.cast_ofNat]

/-- First-layer pull sees the valuation of a coefficient. -/
theorem one_scalar (hs : s.1 ≤ b.shifts) {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    T.C.star a (T.jet I s 1 g) = T.jet I s 1 (g.tilt (P.w s a)) := by
  let z := P.teich s.1 (P.ev s a)
  have he : P.ev s z = P.ev s a := P.ev_teich _ s.2 _ (P.norm_ev_le_one ..)
  have hw : P.w s z = P.w s a := by rw [Prism.w, he, Prism.w]
  have hn : z ≠ 0 := fun h => ha (by rw [← he, h, map_zero])
  have hd : P.eta s ^ 1 ∣ a - z := by rw [pow_one, ← P.ker, map_sub, he, sub_self]
  rw [T.star_congr I hs (by decide) hd, T.jet_teich I _ _ (P.isTeich_teich ..) hn, hw]

theorem le_cap_star_jet (hs : s.1 ≤ b.shifts) (hj : j ≤ 2)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  interval_cases j
  · simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  · rw [Nat.cast_one, one_mul]
  · rw [Nat.cast_ofNat]
    conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel]
    rw [two_mul]
    refine add_le_add le_rfl (cap_mono (T.C.le_ker.mpr ⟨T.C.star_mono _ (T.one_le_two _ _ _), ?_⟩))
    rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]

theorem jet_unit (hs : s.1 ≤ b.shifts) (hj : j ≤ 2) {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (T.le_cap_star_jet I hs hj hn g)
  simp [T.cap_jet I hs hj, Prism.w, ha]

end Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}

namespace Strip
open Profile MeasureTheory

/-- Supported on the band with at least the given energy there. -/
def High (g : Strip b) (D : Band) (t : ℝ) : Prop := g.On D ∧ ∀ r ∈ D, t ≤ r * g r

theorem High.mono (h : g.High D t) {v : ℝ} (hle : v ≤ t) : g.High D v :=
  ⟨h.1, fun r hr => hle.trans (h.2 r hr)⟩

theorem High.tilt {v : ℝ} (h : g.High D (v+t)) (ht : 0 ≤ t) : (g.tilt t).High D v := by
  refine ⟨h.1.of_le (g.tilt_le t), fun r hr => ?_⟩
  have hp := D.mem_pos hr
  rw [tilt_apply g ht hp, mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact le_max_of_le_right (le_sub_iff_add_le.mpr (h.2 r hr))

theorem On.area_eq (h : g.On D) : g.area = ∫ r in D, g r ∂logHaar :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

theorem On.area_sub (h : g.On D) (hf : f.On D) :
    g.area - f.area = ∫ r in D, g r - f r ∂logHaar := by
  simp only [h.area_eq, hf.area_eq, integral_sub g.integral.integrableOn f.integral.integrableOn]

theorem area_sub_tilt_le (h : g.On D) (ht : 0 ≤ t) : g.area - (g.tilt t).area ≤ t * D.width := by
  rw [h.area_sub (h.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_mono_on (g.integral.sub (g.tilt t).integral).integrableOn
    (D.integrable_inv.const_mul _) D.measurableSet ?_
  intro r hr
  change g r - g.tilt t r ≤ _
  rw [tilt_apply g ht (D.mem_pos hr), ← div_eq_mul_inv, sub_le_comm]
  exact le_max_right ..

theorem area_sub_tilt_eq (h : g.High D t) (ht : 0 ≤ t) :
    g.area - (g.tilt t).area = t * D.width := by
  rw [h.1.area_sub (h.1.of_le (g.tilt_le t)), ← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  rw [tilt_apply g ht (D.mem_pos hr), max_eq_right (sub_nonneg.mpr
    ((div_le_iff₀' (D.mem_pos hr)).mpr (h.2 r hr))), sub_sub_cancel, div_eq_mul_inv]

end Strip

variable {S : Finset α} {σ : α → Slot p K} {a : P.R}

namespace Prism

variable (P)

/-- Loss parameter associated with a coefficient. -/
def charge (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : ℝ := j * ∑ i ∈ S, P.w (σ i) a

theorem charge_nonneg (j : ℕ) (S : Finset α) (σ : α → Slot p K) (a : P.R) : 0 ≤ P.charge j S σ a :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => P.w_nonneg ..)

variable [LinearOrder α]

/-- Sum of pair contacts (the order indicates where to evaluate). -/
def contacts (S : Finset α) (σ : α → Slot p K) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), P.w (σ i) (P.eta (σ k))

theorem contacts_nonneg (S : Finset α) (σ : α → Slot p K) : 0 ≤ P.contacts S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.w_nonneg ..

@[simp] theorem contacts_empty (σ : α → Slot p K) : P.contacts ∅ σ = 0 := by simp [contacts]

theorem contacts_insert (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) :
    P.contacts (insert x S) σ =
      P.contacts S σ + ∑ i ∈ S, P.w (σ i) (P.eta (σ x)) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl x)]
    exact Finset.filter_eq_empty_iff.mpr fun i hi => (h i hi).not_gt
  rw [contacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, contacts,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi), Finset.sum_insert
    (fun hm => hx (Finset.mem_filter.mp hm).1), add_comm]

theorem contacts_charge (σ : α → Slot p K) {x : α} (h : ∀ i ∈ S, x < i) (j : ℕ) :
    (j:ℝ)^2 * P.contacts (insert x S) σ =
      (j:ℝ)^2 * P.contacts S σ + P.charge j S σ (P.eta (σ x)^j) := by
  simp only [P.contacts_insert σ h, charge]
  simp_rw [w_pow, ← Finset.mul_sum]
  simp only [mul_add, sq, mul_assoc (j:ℝ) _ (∑ i ∈ S, _)]

end Prism

namespace Frame

/-- Several jets aligned under a single profile. -/
def joint (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) j g

theorem joint_le (j : ℕ) (S : Finset α) (σ : α → Slot p K) (g : Strip b) :
    T.joint I j S σ g ≤ T.F I g := Finset.sup_le fun _ _ => T.jet_le _ _ _ _

theorem loss_joint_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.joint I j S σ g) ≤ D.width * P.charge j S σ a := by
  rw [Prism.charge, Finset.mul_sum, Finset.mul_sum]
  refine (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => ?_)
  simp only [Coeff.loss, T.cap_jet I (hs i hi) hj]
  refine (sub_le_sub_left (T.le_cap_star_jet I (hs i hi) hj (ha i hi) g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..)) (Nat.cast_nonneg _)

/-- Clear a scalar simultaneously modulo every branch power. -/
theorem exists_complement (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      P.charge j S σ a + P.charge j S σ c = j * (S.card * P.charge j S σ a) ∧
      ∀ g, T.C.star (a*c) (T.joint I j S σ g) =
        T.joint I j S σ (g.tilt (P.charge j S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := P.common_teich S σ j a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ j ∣ z - a*c :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i => P.eta (σ i)) hi) j).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a*c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (Nat.ne_of_gt hj₀)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [Prism.charge, Prism.charge, ← mul_add, ← Finset.sum_add_distrib,
      ← nsmul_eq_mul S.card, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact hw _
  · intro g
    rw [joint, Coeff.star_finset_sup, joint]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← T.star_congr I (hs i hi) hj (dvd i hi), T.jet_teich I _ _ hz hn, hw, Prism.charge]

/-- Suppose we know joint capacity on high profiles. Then, on higher
profiles, the scalar loss bound is attained. -/
theorem loss_joint_of (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (T.joint I j S σ g).cap = j * (S.card * g.area) - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + P.charge j S σ a)) :
    T.C.loss a (T.joint I j S σ g) = D.width * P.charge j S σ a := by
  obtain ⟨c, hc, eq, star⟩ := T.exists_complement I hs hj₀ hj ha
  have hn := P.charge_nonneg j S σ a
  apply (T.loss_joint_le I hs hj ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * P.charge j S σ c)
  calc
    _ = T.C.loss (a*c) (T.joint I j S σ g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      rw [mul_left_comm D.width, mul_left_comm D.width, mul_comm D.width]
    _ ≤ _ := (T.C.loss_mul (stable_finset_sup fun _ _ => T.stable_jet I _ _ _) ..).trans
      (add_le_add le_rfl (T.loss_joint_le I hs hj hc hg.1))

variable [LinearOrder α]

/-- Joint capacity on a high enough profile. -/
theorem cap_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (hg : g.High D ((j:ℝ)^2 * P.contacts S σ)) :
    (T.joint I j S σ g).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ) := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [joint]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub)
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x)^j) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [P.contacts_charge σ hx j] at hg ⊢
    have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
    have split : T.joint I j (insert x S) σ g =
        T.jet I (σ x) j g ⊔ T.joint I j S σ g := Finset.sup_insert
    simp only [split, T.C.cap_ker_sup (T.jet_eq_ker I (hs x mx) hj g) (T.joint_le _ _ _ _ _),
      T.cap_jet I (hs x mx) hj, Coeff.cap_star,
      T.loss_joint_of I shifts hj₀ hj pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
      Finset.card_insert_of_notMem nx, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, mul_add, mul_add, ← sub_sub, sub_add_eq_add_sub, sub_add_eq_add_sub]

/-- Joint capacity including scalar pull. -/
theorem cap_star_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a)) :
    (T.C.star a (T.joint I j S σ g)).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a) := by
  have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
  simp only [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj pos
    (fun _ => T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    mul_add, sub_add_eq_sub_sub]

end Frame

end OAI.NumberTheory.Beal.Jets
