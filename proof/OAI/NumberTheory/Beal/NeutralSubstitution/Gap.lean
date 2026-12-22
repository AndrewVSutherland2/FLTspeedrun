module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.NeutralSubstitution.Balance

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.SectorTap.Tile
import OAI.NumberTheory.Transcendence.Arith.Place.Product

public noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

section

section

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

private lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

lemma tapped_conj (σ : Gal(K/ℚ)) {y : W.Val (fun _ => 𝓞 K)} {t : ℝ}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map (fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩)

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
@[expose] def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Row K)
    (y : Fin 2 → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clearRow χ).d)))
    (fun j ω => ∑ i, (clearRow χ).num i * y i j ω)

variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K} [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ) (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    simp only [clear_eq, hy, Finset.mul_sum, d, mul_assoc]
  intro i _ hai r hr h
  have hd := (mul_ne_zero_iff.mp hai).1
  have ha := (mul_ne_zero_iff.mp hai).2
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    rw [neg_add_rev, mul_add, add_div, ← add_assoc, add_le_add_iff_right, mul_neg, neg_div,
      ← sub_eq_add_neg, le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hr,
      add_mul, div_mul_cancel₀ _ hr.ne']
    exact hle i ha r hD
  simp [D.lid_of_notMem _ _ _ hD] at h

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) : RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..)
      (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  refine (add_le_of_nonpos_right ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))
  exact h.elim (fun e => by simp [e]) fun hv =>
    mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (hv i))

lemma RealizesRow.of_flag {F : Flag} (hk : 0 < κ) (σ : Gal(K/ℚ)) (hy : ∀ i : Fin 2,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω))
    (h : (flagBox F D).Contains v χ) : RealizesRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRow.of_linearCombination _ a _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _) ?_ ?_
  · intro j ω
    have e (z : ℤ) : σ • (z : 𝓞 K) = z := by
      exact RingOfIntegers.ext (by change σ ((z : 𝓞 K) : K) = _; simp)
    -- The endomorphism fixes the integer matrix. Compose by interchanging the sums.
    simp [flagBox, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      e, mul_assoc, -Fin.sum_univ_two]
    rw [Finset.sum_comm]
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) ((D.scale κ hk).pos.le.trans hr.1))
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp only [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  rw [add_mul, mul_comm _ r]
  refine add_le_add le_rfl (hlog.trans ?_)
  split_ifs
  · rw [← mul_assoc, mul_comm _ r]
    exact mul_le_mul_of_nonneg_right hr.1 hw
  · rw [neg_mul, mul_neg, neg_mul, ← mul_assoc, mul_comm _ r]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hr.2.le hw)

/-- At zero temperature, realization on a basis of rows gives realization on each coordinate. -/
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis (Fin 2) K (Row K))
    (hy : ∀ i, RealizesRow W c D t (b i) y) (k : Fin 2) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => a i / (clearRow (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l : Fin 2, (Pi.single k 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : Row K) l := by
        simpa using congrFun (b.sum_repr (Pi.single k 1)) l
      rw [← ha, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc ..
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ((clearRow (b i)).d : K) ≠ 0 := by exact_mod_cast (clearRow (b i)).ne
      rw [clear_eq, ← Finset.mul_sum]
      rw [← mul_assoc, div_mul_cancel₀ _ hd]

end

/-! ### The cost of denominator places -/

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : Input K} {D : Band}

/-- Shift a two-layer feed up the Frobenius ladder; obtain a boost
worth two denominators. -/
private lemma two_layer [IsGalois ℚ K] [JetAPI K] (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {I : Band} (hp : v.resPrime ∈ denominators I D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)} (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hlow := mul_pos hk (mul_pos zero_lt_two (prime_log_pos v.resPrime))
  refine JetAPI.feeds_frob hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)),
        add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ (prime_pos v.resPrime)]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      simpa only [ha] using le_trans (by field_simp; exact le_rfl) (cooling_budget hδ hp hm)
    · simpa [Band.lid_of_notMem _ _ _ _ h] using ht0.trans (((I.scale κ hk).window_up ..).le hr)

lemma RealizesRow.of_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (hp : v.resPrime ∈ denominators s.band D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y : Fin 2 → W.Val (fun _ => 𝓞 K)} (hy : ∀ k, W.HasTapMod c (a*t) 0 (y k))
    (hx : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (a*(t + δ))
      (fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω))
    {χ : Row K} (h : Loose s frob v χ) : RealizesRow W c (D.scale κ hk) (a*t) χ (σ • y) := by
  let x : W.Val (fun _ => 𝓞 K) := fun j ω => ∑ i, s.L (s.slot (frob v)) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val))
  have hwin : L.RealizesProfile W c g x := by
    let τ := σ⁻¹ * frob v
    have e : frob v * τ⁻¹ = σ := by simp [τ]
    have el (i) : σ • s.L (s.slot τ) i = s.L (s.slot (frob v)) i := by
      apply RingOfIntegers.ext
      change σ (s.L (s.slot τ) i) = _
      simp_all [s.slot_eq, τ]
    have hgot := two_layer hk hu hp hδ ht ha (hx τ)
      (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
    rw [← mul_smul, e] at hgot
    exact hgot.congr (.of_forall (fun j => funext (fun ω => by simp [x, el])))
  obtain ⟨b, e, bounds⟩ := h
  have hb := bounds.1
  have he := bounds.2.1
  have heq := bounds.2.2
  refine RealizesRow.of_linearCombination (ι := Option (Fin 2))
    (fun i => i.elim x (σ • y)) (fun i => i.elim b e)
    (fun i => i.elim g (fun _ => (D.scale κ hk).up 0 (a*t))) ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · exact Band.window_lid ..
    · exact Band.window_up ..
  · rintro (_ | i)
    · exact hwin
    · exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _
  · intro j ω
    rw [Fintype.sum_option]
    -- Split off the single Frobenius row and leave the two errors as a sum.
    simp [x, heq, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, -Fin.sum_univ_two]
  · rintro (_ | i) hi r hr
    · change _ + κ * log (v.abv b) ≤ g r * r
      have hr0 := (D.scale κ hk).pos.trans_le hr.1
      dsimp [g]
      rw [Band.lid_of_mem _ _ _ _ hr]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
      rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos hi)).mpr hb) hk.le)
    · simp only [Option.elim, Band.up_of_mem _ _ _ hr]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (log_nonpos (v.abv.nonneg _) (he i)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hr.1; exact le_max_right ..)

end

section

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ} {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private abbrev play {n : ℕ} : ModO K n → 𝓞 K := ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

private def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) : Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K] (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hκ⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => t * (D i).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self i)).trans (le_max_right ..))⟩
  have hk := hκ.1
  have low := hκ.2
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  refine (P.W_transfer v hk).le (.const _) (.cost _) fun L => ?_
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    exact mul_assoc ..
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  simpa [play] using (JetAPI.covers hk hu ht hc low ((sees_tile hx.assigns).mp hx))

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

/-- Coverage of a signal through windows by a test, in one lab. -/
@[expose] def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · -- Subtract the first signal from the sum to recover the tile.
    refine Read.le_iff.mpr fun W x hx => ?_
    have h := World.sees_sup.mp hx
    have ht := (World.sees_left.mp h.1).2
    have hs := ((World.sees_tapMod (sum_typed c hf n)).mp h.2).2
    have hy := (World.assigns_prod.mp hx.assigns).2
    refine World.sees_right.mpr ⟨hx.assigns, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · -- Conversely, subtract a tap of the tile to recover a tap of the signal.
    refine Read.le_iff.mpr fun W x hx => ?_
    have h := World.sees_sup.mp hx
    have h₁ := World.sees_sup.mp h.1
    have ht := (World.sees_left.mp h₁.1).2
    have hs := ((World.sees_tapMod (sum_typed c hf n)).mp h₁.2).2
    have hy := ((World.sees_tapMod (Env.typed_atom.mono c.le)).mp
      (World.sees_right.mp h.2).2).2
    refine World.sees_left.mpr ⟨hx.assigns, ?_⟩
    rw [Test.read_add, World.sees_sup, Test.read_tap]
    exact ⟨ht, Tap.sees_read.mpr ⟨ht.assigns,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩⟩

/-- Adding a tap is cheap under window coverage. -/
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : System K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by
    rw [← add_assoc, add_right_comm _ cap] at this
    exact le_of_add_le_add_right ((add_le_add le_rfl lo).trans this)
  refine P.C_transfer.le (.add (.cost _) (.cost _)) (.add (.cost T) (.const _)) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end

/-! ### Transmission through the auxiliary rows -/

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ) {v : FinPlace K}

section

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

@[expose] def signal (x : W.Val (fun _ => X)) (j : J) (k : Fin 2) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

attribute [local simp] Test.read_sum World.sees_finset_sup Tap.sees_read Win.sees_read
private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp [Signals.taps, ha]; rfl

private lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp [Signals.taps, Test.tap, Cmd.read, ha]; rfl

private lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : Flag) :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j (i : Fin 2), W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun n ω => ∑ k, (F.mat i k : 𝓞 K) * signal Y x j k n ω) := by
  simp [Signals.flagTaps, signal, ha]

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp [ha]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (Y.t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star a hd hk).read L) x) (i : Fin m) (j : J) (σ : Gal(K/ℚ)) (k : Fin 2) :
    L.RealizesProfile W Y.cut (((a.D i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ i) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k

variable [Profiles] (P : System K) (T : Test K A)

lemma discount (hT : T.Pure) :
    P.C.cost ((T + Y.star a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, Y.star_discount]
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.flagTaps (s.flag v)) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_flag hk σ ((sees_flag Y hx.assigns _).mp hx j) (((a.admits i k).fin v).flag hv)

lemma plain (hv : v ∉ S) (hi : ∀ i, v.resPrime ∉ denominators s.band (a.D i)) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) (.inr (((a.admits i k).fin v).integral hv (hi i)))

lemma cooled [IsGalois ℚ K] [JetAPI K] (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps 0).scale r).Pure := by
    rw [Test.Pure, Test.all_scale, Test.all_add]
    exact ⟨hT, (Y.only_taps 0).pure⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add, Test.read_add] at h
  rw [map_add, Test.read_add]
  have hh := World.sees_sup.mp h
  refine World.sees_sup.mpr ⟨hh.1, ?_⟩
  simp only [Signals.star, map_sum, Test.win, Test.scale_run]
  refine (sees_aux Y a hd hk hx.assigns (fun j => r * Y.t j)).mpr fun i k j σ => ?_
  have hy := (sees_taps_scale Y hx.assigns r).mp hh.2 j
  have hfin := (a.admits i k).fin v
  by_cases hi : v.resPrime ∈ denominators s.band (a.D i)
  · obtain ⟨⟨hu, hsupp⟩, he⟩ := hs i hi
    exact RealizesRow.of_loose hk hu hi hδ (ht j) he σ hy
      (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) (hfin.loose hv)
  exact RealizesRow.of_taps σ hy (.inr (hfin.integral hv hi))

end

/-! ### Cost of the neutral taps -/

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩

omit [Finite X] [Nonempty X] in
private lemma tap_induction (Q : Test K A → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q (Test.tap (Y.arg j k) (Y.t j)))
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q (Y.taps 0) := by
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht j k

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
  (s S) (P : System K)

private lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  refine tap_induction Y (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + t) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val) ?_ ?_ ?_
  · intro ε hε
    exact ⟨0, fun p _ _ a T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos p).le)⟩
  · intro j k ε hε
    obtain ⟨R, hR⟩ := increment Y.cut P (Y.arg j k).typed (ht j) hε
    obtain ⟨B, hB⟩ := good_place (K := K)
    refine ⟨max R B, fun p hp m a T => ?_⟩
    obtain ⟨v, rfl, hu⟩ := hB p (le_trans (le_max_right ..) hp)
    refine hR hu (le_trans (le_max_left ..) hp) (a.cover.scale hk) (T + Y.star a hd hk) ?_
    intro L W x hx σ i
    rw [Test.read_add, World.sees_sup] at hx
    exact extract Y a hd hk hx.2 i j σ k
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp m a T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    refine h₂.trans ((add_le_add h₁ le_rfl).trans ?_)
    rw [add_assoc, ← add_div, add_halves]

lemma gap (T : Test K A) (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val → ∀ {m} (a : Aux s frob S d p m),
      (P.C.cost (T + Y.taps 0) - P.C.cost (T + Y.star a hd hk)) * log p.val ≤ ε := by
  obtain ⟨R, hR⟩ := total Y s S hd hk P ht ε hε
  refine ⟨R, fun p hp m a => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR p hp a T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end OAI.NumberTheory.Beal.NeutralSubstitution
