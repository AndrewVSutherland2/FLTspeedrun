-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance
import OAI.NumberTheory.Beal.WindowPrice.LocalLaws
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
section
section
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ∑ i, (clearRow χ).num i * y i = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

lemma tapped_conj (σ : Gal(K/ℚ)) {y : W.Val fun _ => 𝓞 K} {t }
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 <| σ • y :=
  hy.map fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : Row K)
    (y : Fin 2 → W.Val fun _ => 𝓞 K)  :=
  L.RealizesProfile W c (D.lid 0 t <| κ * -log (v.abv (clearRow χ).d))
    fun j ω => ∑ i, (clearRow χ).num i * y i j ω

variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K} [L.WindowLaws]
lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val _)
    (a : ι → K) (f : ι → ℝ → ℝ) (hf : ∀ i, Window 0 <| f i)
    (hx : ∀ i, L.RealizesProfile W c (f i) <| x i)
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv <| a i) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  intro j ω
  simp only [clear_eq, hy, Finset.mul_sum, d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  rw [D.lid_of_mem _ _ _ hD] at h ⊢
  rw [max_eq_right ((lt_max_iff.mp h).resolve_left <| lt_irrefl _).le,
    map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
  field_simp
  linarith [hle i ha r hD]
  simp [D.lid_of_notMem _ _ _ hD] at h

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 <| y k)
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) : RealizesRow W c D t χ <| σ • y := by
  apply RealizesRow.of_linearCombination _ χ _ (fun _ => D.window_up ..) (fun i =>
    ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ <| hy i) _) fun _ _ => rfl
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  refine (add_le_of_nonpos_right ?_).trans
    <| mul_le_mul_of_nonneg_right (le_max_right ..) <| D.pos.le.trans hr.1
  apply h.elim _ fun hv =>
    mul_nonpos_of_nonneg_of_nonpos L.nonneg <| log_nonpos (v.abv.nonneg _) <| hv i
  intro e
  simp [e]

lemma RealizesRow.of_flag {F } hk (σ : Gal(K/ℚ)) (hy : ∀ i ,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω)
    (h : (flagBox F D).Contains v χ) : RealizesRow W c (D.scale κ hk) t χ <| σ • y := by
  obtain ⟨a, ha, rfl⟩ := h
  apply RealizesRow.of_linearCombination _ a _ (fun i => (D.scale ..).window_up ..) fun i =>
    ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ <| hy i) _
  intro j ω
  have e (z : ℤ) : σ • (z : 𝓞 K) = z
  apply RingOfIntegers.ext
  change σ z = _; simp
  simp [flagBox, Fin.sum_univ_two, e]
  ring!
  intro i hai r hr
  rw [(D.scale ..).up_of_mem _ _ hr]
  apply le_trans _ <| mul_le_mul_of_nonneg_right (le_max_right ..) <| (D.scale ..).pos.le.trans hr.1
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp <| v.abv.pos hai).mpr <| ha i) hk.le
  simp  [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split_ifs at hlog ⊢
  linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]

/-- At zero temperature, realization on a basis of rows gives realization on each coordinate. -/
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis (Fin 2) K _)
    (hy : ∀ i, RealizesRow W c D t (b i) y) k :
    L.RealizesProfile W c (D.up 0 t) <| y k := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  let a i := b.repr (Pi.single k 1) i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => a i / (clearRow <| b i).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial <| by simp
  intro j ω
  calc
    _ = ∑ l , (Pi.single k 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      apply Finset.sum_congr rfl
      intro l _
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : Row K) l
      simpa using congrFun (b.sum_repr _) l
      grind [Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have hd : ((clearRow <| b i).d : K) ≠ 0
      exact_mod_cast (clearRow <| b i).ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp
end

/-! ### The cost of denominator places -/

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : Input K} {D : Band}

/-- Shift a two-layer feed up the Frobenius ladder; obtain a boost
worth two denominators. -/
lemma two_layer [IsGalois ℚ K] [JetAPI K] hk (hu : v.abv (discr K) = 1)
    {I } (hp : v.resPrime ∈ denominators I D)
    {a t δ } (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ } {x } (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) <| κ * (2 * log v.resPrime.val))
      <| frob v • τ⁻¹ • x := by
  have ha0  := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hlow := mul_pos hk <| mul_pos zero_lt_two <| prime_log_pos v.resPrime
  apply JetAPI.feeds_frob hk hu ((D.scale ..).window_lid ..) ht0 (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hδ.le) ha0.le) _ _ hx hb
  intro r hr
  by_cases h : r ∈ D.scale κ hk
  rw [Band.lid_of_mem _ _ _ _ h, max_eq_right <| add_nonneg ht0 <| div_nonneg hlow.le hr.le,
    add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
  exact Band.lid_of_notMem _ _ _ _ h ▸ (mul_nonpos_of_nonneg_of_nonpos hr.le <| sub_nonpos.mpr
    ht0).trans hlow.le
  intro r hr
  by_cases h : v.resPrime.val * r ∈ D.scale κ hk
  have hm := (Band.mem_scale ..).mp h
  rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ <| by
    rw [Band.mem_scale, ← Band.mul_mem_scale ..]
    exact denominators_band hp <| by rwa [← mul_div_assoc], mul_add]
  refine max_le_max ht0 <| add_le_add le_rfl ?_
  simpa  [ha] using le_trans (by field_simp; rfl) <| cooling_budget hδ hp hm
  simpa [Band.lid_of_notMem _ _ _ _ h] using ht0.trans <| ((I.scale ..).window_up ..).le hr

lemma RealizesRow.of_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    hk (hu : v.abv (discr K) = 1) (hp : v.resPrime ∈ denominators s.band D)
    {a t δ } (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y } (hy : ∀ k, W.HasTapMod c (a*t) 0 <| y k)
    (hx : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (a*(t + δ))
      fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω)
    {χ } (h : Loose s frob v χ) : RealizesRow W c (D.scale κ hk) (a*t) χ <| σ • y := by
  let x  := fun j ω => ∑ i, s.L (s.slot <| frob v) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) <| κ * (2 * log v.resPrime.val)
  obtain ⟨b, e, hb, he, heq⟩ := h
  apply RealizesRow.of_linearCombination (ι := Option _) (fun i => i.elim x <| σ • y) (fun i =>
    i.elim ..) fun i => i.elim g fun _ => (D.scale κ hk).up 0 _
  rintro (_ | i)
  exact Band.window_lid ..
  exact Band.window_up ..
  rintro (_ | i)
  let τ := σ⁻¹ * frob v
  have el i : σ • s.L (s.slot τ) i = s.L (s.slot <| frob v) i
  apply RingOfIntegers.ext
  change σ (s.L ..) = _
  simp_all [s.slot_eq, τ]
  have hgot := two_layer hk hu hp hδ ht ha (hx τ)
    <| World.hasTapMod_pointwise_sum fun i _ => (hy i).mul_left _
  rw [← mul_smul, (by simp [τ] : frob v * τ⁻¹ = σ)] at hgot
  exact hgot.congr <| .of_forall fun j => by
    apply funext
    simp [x, el]
  exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ <| hy i) _
  intro j ω
  simp [x, heq]
  ring!
  rintro (_ | i) hi r hr
  have hr0 := (D.scale ..).pos.trans_le hr.1
  dsimp [g]
  rw [Band.lid_of_mem _ _ _ _ hr]
  apply le_trans _ <| mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le
  rw [add_mul, div_mul_cancel₀ _ hr0.ne']
  exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp <| v.abv.pos hi).mpr hb) hk.le
  simp only [Option.elim, Band.up_of_mem _ _ _ hr]
  apply (add_le_of_nonpos_right <| mul_nonpos_of_nonneg_of_nonpos hk.le
    <| log_nonpos (v.abv.nonneg _) <| he i).trans
  gcongr; exact (D.scale ..).pos.le.trans hr.1; exact le_max_right ..
end

section
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
lemma refocus {W } {c } {g } {x }
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  use ht, hx.floor
  rw [ScaledModel.view_full, ← L.view_res ]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

abbrev play {n } : ModO K n → 𝓞 K := ModO.rep <| RingOfIntegers.basis K

variable {ι : Type} [Fintype ι]
def tile I (t : ℝ) (D : ι → Band) n : Test K <| Env.atom I <| ModO K n :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]
lemma sees_tile {W } {x }
    (ha : W.Assigns (fun _ => Env.atom I _) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) <| σ • fun j ω => play <| x j ω := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker ..) rfl, Band.lid_zero]
  rfl

lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K] (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => t * (D i).hi / log v.resPrime.val).bddAbove
  use max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
    (div_le_iff₀ <| prime_log_pos _).mp <| (hM <| Set.mem_range_self i).trans <| le_max_right ..
  apply le_trans _ <| P.dom v hk <| by simp [tile, Test.Pure, Win.marker]
  apply (P.W_transfer v hk).le (.const _) <| .cost _
  intro L
  rw [← Asymptotic.const_le , (by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring : I.mass * t * Module.finrank .. * log v.resPrime.val =
      I.mass * t * log (Nat.card <| ModO K v.resPrime.val)), L.const_testPrice, ←
        Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono <| Read.le_iff.mpr fun W x hx => ?_
  rw [World.sees_tap]
  use hx.assigns
  simpa  using JetAPI.covers hk hu ht hc low <| (sees_tile hx.assigns).mp hx

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

/-- Coverage of a signal through windows by a test, in one lab. -/
def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A)  :=
  ∀ W x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) <| σ • fun j ω => f <| x j ω

omit [Finite X] [Nonempty X] in
lemma sum_typed (hf : A.Typed c.I f) n :
    (A.prod <| Env.atom c.J <| ModO K n).Typed c.I fun x => f x.1 + play x.2 := by
  intro x y h
  simp  [hf h.1, h.2 c.le]

lemma decouple [L.WindowLaws] hf (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J <| ModO K n) ⊔
        Read.tapMod c t 0 fun x => f x.1 + play x.2).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  intro W x
  rw [World.sees_sup, World.sees_left, World.sees_tapMod <| sum_typed c hf n, World.sees_right]
  rintro ⟨⟨ha, ht⟩, -, hs⟩
  have hy := (World.assigns_prod.mp ha).2
  use ha, (sees_tile hy).mpr fun σ i => ?_
  apply refocus _ <| (World.assigns_atom.mp hy).1.map fun _ y => σ • play y
  exact ((ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) _).sub <| hw W _ ht σ i).congr
    <| .of_forall fun j => funext fun ω => by simp
  intro W x
  rw [World.sees_sup, World.sees_sup, World.sees_left,
    World.sees_tapMod <| sum_typed c hf n, World.sees_right,
    World.sees_tapMod <| Env.typed_atom.mono c.le, World.sees_left, Test.read_add,
    World.sees_sup, Test.read_tap, Tap.sees_read]
  rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
  exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
    (hs.sub hy).congr <| .of_forall fun j => funext fun ω => by simp⟩

/-- Adding a tap is cheap under window coverage. -/
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : System K) hf (ht : 0 ≤ t) {ε } (hε : 0 < ε) :
    ∃ R , ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι } [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε
  use N, fun {v} hu hv {ι} _ {D} hc T hw => ?_
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost _ := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ..) + P.C.cost (tile ..)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  apply P.C_transfer.le (.add (.cost _) <| .cost _) <| .add (.cost T) <| .const _
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  apply (decouple c hf <| hw L).trans
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ (by exact_mod_cast hv.trans <| log_le_self (prime_pos _).le : ) L.series).sup_left <|
      (T.read L).left _).cost
end

/-! ### Transmission through the auxiliary rows -/

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ) {v : FinPlace K}

section
section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}
def signal (x : W.Val fun _ => X) (j : J) (k : Fin 2) : W.Val fun _ => 𝓞 K :=
  fun n ω => Y.y j (x n ω) k
attribute [local simp] Test.read_sum World.sees_finset_sup Tap.sees_read Win.sees_read
lemma sees_taps (ha : W.Assigns (fun _ => A) x) d :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 <| signal Y x j k := by
  simp [Signals.taps, ha]; rfl

lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) r :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 <| signal Y x j k := by
  simp [Signals.taps, Test.tap, Cmd.read, ha]; rfl

lemma sees_flag (ha : W.Assigns (fun _ => A) x) F :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j i, W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        fun n ω => ∑ k, (F.mat i k : 𝓞 K) * signal Y x j k n ω := by
  simp [Signals.flagTaps, signal, ha]

lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i k)
        <| (σ : Gal(K/ℚ)) • signal Y x j := by
  simp [ha]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (Y.t j) (a.χ i k)
        <| (σ : Gal(K/ℚ)) • signal Y x j := sees_aux Y a hd hk ha _
end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W } {x }
    (hx : W.Sees ((Y.star a hd hk).read L) x) i j (σ : Gal(K/ℚ)) k :
    L.RealizesProfile W Y.cut (((a.D i).scale κ hk).up 0 <| Y.t j) <| σ • signal Y x j k :=
  realizesProfile_of_basis rfl _ (fun l => (sees_star Y a hd hk hx.assigns).mp hx ..) k

variable [Profiles] (P : System K) (T : Test K A)
lemma discount (hT : T.Pure) :
    P.C.cost ((T + Y.star a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, Y.star_discount]
  apply P.C_transfer.cost_le
  intro 
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr fun W x hx => ?_
  exact (sees_aux Y a hd hk hx.assigns _).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) <| .inl rfl

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.flagTaps (s.flag v)) := by
  apply (P.W_transfer v hk).cost_le
  intro 
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr fun W x hx => ?_
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_flag hk σ ((sees_flag Y hx.assigns _).mp hx j) <| ((a.admits ..).fin v).flag hv

lemma plain (hv : v ∉ S) (hi : ∀ i, v.resPrime ∉ denominators s.band (a.D i)) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  apply (P.W_transfer v hk).cost_le
  intro 
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr fun W x hx => ?_
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) <| .inr <| ((a.admits ..).fin v).integral hv <| hi i

lemma cooled [IsGalois ℚ K] [JetAPI K] (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r } (hδ : 0 < δ) (hr : r ∈ Set.Icc 0 1)
    (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  apply add_le_add _ le_rfl
  apply le_trans _ <| P.dom v hk <| by
    simp
    use hT, (Y.only_taps 0).pure
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  simp at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [Signals.star, map_sum, Test.win, Test.scale_run]
  apply (sees_aux Y a hd hk hx.assigns _).mpr
  intro i k j σ
  have hy := (sees_taps_scale Y hx.assigns r).mp h₂ j
  have hfin := (a.admits i k).fin v
  by_cases hi : v.resPrime ∈ denominators s.band (a.D i)
  obtain ⟨⟨hu, hsupp⟩, he⟩ := hs i hi
  exact RealizesRow.of_loose hk hu hi hδ (ht j) he σ hy
    (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) <| hfin.loose hv
  exact RealizesRow.of_taps σ hy <| .inr <| hfin.integral hv hi
end

/-! ### Cost of the neutral taps -/

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp <| Place.eventually_one <| Int.cast_ne_zero.mpr <| discr_ne_zero K
lemma good_place :
    ∃ R , ∀ p , R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp <| discr_unit (K := K)).image
    fun v => log v.resPrime.val).bddAbove
  use b+1
  intro p hp
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) <| some p
  contradiction
  obtain rfl  := Option.some.inj he
  use v, rfl, of_not_not fun hv => (lt_add_one b).not_ge <| hp.trans <| hb ⟨v, hv, rfl⟩

omit [Finite X] [Nonempty X] in
lemma tap_induction (Q : Test .. → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q <| Test.tap (Y.arg j k) <| Y.t j)
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q <| Y.taps 0 := by
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht ..

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
  (s S) (P : System K)

lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε , 0 < ε → ∃ R , ∀ p, R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) T,
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  apply tap_induction Y fun t =>
    ∀ ε , 0 < ε → ∃ R , ∀ p, R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) T,
      P.C.cost (T + Y.star a .. + t) ≤
        P.C.cost (T + Y.star a ..) + ε / log p.val
  intro ε hε
  use 0
  intro p _ _ a T
  rw [add_zero]; exact le_add_of_nonneg_right <| div_nonneg hε.le (prime_log_pos p).le
  intro j k ε hε
  obtain ⟨R, hR⟩ := increment Y.cut P (Y.arg ..).typed (ht j) hε
  obtain ⟨B, hB⟩ := good_place (K := K)
  use max R B
  intro p hp m a T
  obtain ⟨v, rfl, hu⟩ := hB p <| le_trans (le_max_right ..) hp
  apply hR hu (le_trans (le_max_left ..) hp) (a.cover.scale hk) _
  intro L W x hx σ i
  simp at hx
  exact extract Y a hd hk hx.2 ..
  intro x y hx hy ε hε
  obtain ⟨R, hx⟩ := hx _ <| half_pos hε
  obtain ⟨R', hy⟩ := hy _ <| half_pos hε
  use max R R'
  intro p hp m a T
  have h₂ := hy p (le_trans (le_max_right ..) hp) a <| T+x
  grind

lemma gap T (ht : ∀ j, 0 ≤ Y.t j) {ε } (hε : 0 < ε) :
    ∃ R , ∀ p, R ≤ log p.val → ∀ {m} (a : Aux s frob S d p m),
      (P.C.cost (T + Y.taps 0) - P.C.cost (T + Y.star a hd hk)) * log p.val ≤ ε := by
  obtain ⟨R, hR⟩ := total Y s S hd hk P ht ε hε
  use R, fun p hp m a => (le_div_iff₀ <| prime_log_pos p).mp ?_
  rw [sub_le_iff_le_add']
  apply le_trans _ <| hR p hp ..
  apply P.C_transfer.cost_mono
  gcongr; exact le_self_add
end OAI.NumberTheory.Beal.NeutralSubstitution
