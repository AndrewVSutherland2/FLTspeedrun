module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.Optimization
public import OAI.NumberTheory.Beal.JetBounds.Cover

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

/-- Hot and cold coefficients in the row of the slot. -/
def hot (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K := (s.flag v).pivot (s.L (s.slot τ))

def cold (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K := (s.flag v).cross (s.L (s.slot τ))

/-- Slot in prism for frequency shift m. -/
def branch (v : FinPlace K) (m : ℕ) (τ : Gal(K/ℚ)) : Slot v.resPrime K := (m, emb v τ)

def Prism.AtLeast {p : Nat.Primes} (P : Prism p K) (x : P.R) (c : ℝ) : Prop :=
  P.isTeich x ∧ (x ≠ 0 → ∀ i, c ≤ P.w i x)

structure Clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d
  /-- Common pivot coefficient, after clearing once. -/
  a : P.R
  a_ne σ : P.ev (0,σ) a ≠ 0
  a_w σ : P.w (0,σ) a = (Z + s.δ v)
  /-- Clearing Teichmüller representative. -/
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z
  /-- Cleared slope jet t₀+ξ t₁. -/
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ (Z + (s.flag v).c)
  deriv : P.AtLeast t₁ (Z + (s.flag v).d)
  alpha τ : P.eta (branch v 0 τ) ^ 2 ∣ z^2 * P.of (hot s v τ) - a*z
  beta τ : P.eta (branch v 0 τ) ^ 2 ∣
    z^2 * P.of (cold s v τ) - a*(t₀ + P.xi 0 * t₁)

namespace Clearing
open Real

private def derivation {p : Nat.Primes} (P : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_mul x y

/-- Work in the common coordinates of the row. The hot coefficient is the
pivot r and the cold coefficient is the product of r and the slope x. -/
private theorem withRow (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) {Q : Prop}
    (step : ∀ r x : ℂ_[v.resPrime], r ≠ 0 → ‖r‖ ≤ 1 → -log ‖r‖ = s.δ v →
      ‖x‖ ≤ exp (-(s.flag v).c) → ‖P.D x‖ ≤ exp (-(s.flag v).d) →
      (∀ τ, emb v τ (hot s v τ) = r) →
      (∀ τ, emb v τ (cold s v τ) = r*x) → Q) : Q := by
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e (x : K) : ‖e x‖ = v.abv x := by simp [e, emb_apply]
  have ne : f.pivot y ≠ 0 := (s.fits v).1
  have k (τ) (i) : emb v τ (s.L (s.slot τ) i) = e (y i) := by simp [s.slot_eq, emb_apply, e, y]
  refine step (e (f.pivot y)) (e (f.slope y)) ((map_ne_zero e).mpr ne) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (derivation P)
  · simp [hot, Flag.pivot, k, f]
  · intro τ
    rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
    simp [cold, Flag.cross, k, f]

private theorem atLeast {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (0,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t c := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (0,σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  simpa only [Prism.w, pow_zero, div_one] using he

theorem exists_clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
    Nonempty (Clearing s v P) := by
  refine withRow s v P fun r x nr hr wr hx hdx er ex => ?_
  -- Choose y small enough to clear both derivative values simultaneously.
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    (lt_min (exp_pos (s.flag v).d) (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  have ⟨hys, hyr⟩ := le_min_iff.mp hy.le
  let Z := -log ‖y‖
  have hy' : ‖y‖ ≤ 1 := hyr.trans (div_le_self zero_le_one (by simp))
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : 0 ≤ Z + (s.flag v).d := neg_le_iff_add_nonneg'.mp hys
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ exp (-c)) : ‖y*a‖ ≤ exp (-(Z+c)) := by
    simpa only [norm_mul, neg_add, exp_add, ← ey] using mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 := (sm hdx).trans (exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  have hry : ‖y * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp.le).trans
      ((le_div_iff₀ (by positivity)).mp hyr)
  let z := P.teich 0 y
  have ez σ : P.ev (0,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich 0 r + P.xi 0 * P.teich 0 (y * P.D r)
  have ea σ : P.ev (0,σ) a = y*r := by
    have e : P.ev (0,σ) (P.xi 0) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv τ : P.eta (branch v 0 τ)^2 ∣ z * P.of (hot s v τ) - a := by
    have he : emb v τ (hot s v τ) = emb v τ (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v 0 τ) 1 _ r y hr hy' hry he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich 0 x
  let t₁ := P.teich 0 (y * P.D x)
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich 0 y
  refine ⟨⟨Z, neg_nonneg.mpr (log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ
    simp only [Prism.w, ea, norm_mul, log_mul hp.ne' (norm_ne_zero_iff.mpr nr),
      neg_add, wr, pow_zero, div_one, Z]
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (0,σ)]
    simp only [Prism.w, P.ev_teich _ _ _ hy', pow_zero, div_one, Z]
  · refine atLeast _ (P.teich_mul tz (P.isTeich_teich ..)) σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast _ (P.isTeich_teich ..) σ ?_
    simpa only [P.ev_teich _ _ _ hxy] using sm hdx
  · intro τ
    simpa [sq z, mul_assoc, mul_comm a, ← mul_sub] using dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    -- Multiply the slope congruence by z and substitute the cleared pivot a.
    let t := t₀ + P.xi 0 * t₁
    have h : P.eta (branch v 0 τ)^2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this

end Clearing

/-! ## Preliminaries -/

instance ample_neBot (p : Nat.Primes) : (ample p).NeBot :=
  comap_neBot fun _ h => by
    obtain ⟨⟨E, m, n⟩, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget p E m n
    exact ⟨b, h _ hb⟩

variable {I : Sector}

abbrev Budget.alphabet {p : Nat.Primes} (b : Budget p) (K : Type) [Field K] := ModO K (p.val ^ b.n)


/-! ## One band per place

The width ratio is at most two. Thus even at the prime two the whole band
fits into a single fundamental period. Only conjugates using the same row
can incur contact loss. -/

namespace Marker

def group (s : Input K) (i : s.Rows) : Finset Gal(K/ℚ) :=
  Finset.univ.filter (fun τ => s.slot τ = i)

theorem group_card [IsGalois ℚ K] :
    ∑ i, ((group s i).card : ℝ) = Module.finrank ℚ K := by
  simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
    Finset.sum_fiberwise Finset.univ s.slot (fun _ => (1:ℝ))

def collisions (s : Input K) (P : Prism v.resPrime K) (i : s.Rows) : ℝ :=
  letI : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (group s i) (branch v 0)

def loss (s : Input K) (P : Prism v.resPrime K) : ℝ := s.band.width * ∑ i, collisions s P i

theorem loss_nonneg (s : Input K) (P : Prism v.resPrime K) : 0 ≤ loss s P := by
  let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  exact mul_nonneg s.band.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (group s i) (branch v 0))

structure Active (s : Input K) (P : Prism v.resPrime K) (j : ℕ) (g : Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  flat : g.Flat (s.band.scale x hx) t
  high : ∀ i, g.High (s.band.scale x hx) ((j:ℝ)^2 * collisions s P i)

theorem eventually_active (s : Input K) (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      Active s P j (Strip.rect b (s.band.scale x hx) t) t x hx := by
  let D := s.band.scale x hx
  have h : ∀ᶠ t in atTop, ∀ i, (j:ℝ)^2 * collisions s P i / D.lo ≤ t :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  filter_upwards [ample_rect v.resPrime D ht] with b hf
  refine ⟨hf, fun i => ⟨hf.onBand, fun r hr => ?_⟩⟩
  rw [hf.of_mem hr]
  exact ((div_le_iff₀' D.pos).mp (h i)).trans (mul_le_mul_of_nonneg_right hr.1 ht)

end Marker

namespace Frame

open Marker

variable (T : Frame L P b)

def entry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)

def mark (s : Input K) (I : Sector) (j : ℕ) (g : Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  Finset.univ.sup fun τ => (T.jet I (branch v 0 τ) j g).pull (T.entry (s.slot τ))

theorem regroup (I : Sector) (j : ℕ) (g : Strip b) :
    T.mark s I j g =
      Finset.univ.sup fun i =>
        ((T.joint I j (group s i) (branch v 0) g).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  refine eq_of_forall_ge_iff fun Q => ?_
  simp only [mark, pull_pull, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, group, Finset.mem_filter, true_and]
  exact ⟨fun h _ τ e => e ▸ h τ, fun h τ => h _ τ rfl⟩

theorem cap_mark [IsGalois ℚ K] {j : ℕ} {g : Strip b} {t x : ℝ} {hx : 0 < x}
    (a : Active s P j g t x hx) (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.mark s I j g).cap =
      (j:ℝ) * Module.finrank ℚ K * s.band.len * t - ((j:ℝ)^2 / x) * loss s P := by
  have simple : g.Simple := by
    apply a.flat.onBand.simple
    have hp : (2:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    change x * s.band.hi ≤ _ * (x * s.band.lo)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (Spectral.band_narrow.trans (mul_le_mul_of_nonneg_right hp s.band.pos.le)) hx.le
  let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  have inj : Function.Injective (branch v 0) := fun _ _ h => emb_inj v (congrArg Prod.snd h)
  have cap (i : s.Rows) := T.cap_joint I (S := group s i) (σ := branch v 0)
    (fun _ _ => Nat.zero_le _) inj.injOn hj₀ hj (a.high i)
  rw [regroup, cap_tuple]
  simp_rw [T.cap_lit simple (T.joint_le _ _ _ _ _), cap, a.flat.area, Band.len_scale,
    Band.width_scale]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, group_card,
    ← Finset.mul_sum, ← Finset.mul_sum, loss]
  unfold collisions
  ring

end Frame

end OAI.NumberTheory.Beal.Jets
