import OAI.M117
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.WindowPrice.LocalLaws
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Cone ProbeCalculus WindowPrice
    Profile Spectral
section
variable {K } [Field K] [NumberField K]
section
section
variable {v : FinPlace K} {κ} {L : ScaledModel v κ}
  {«W» : World L.series} {c}

lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    S i V clearRow χ num i * y i = V clearRow χ d * S i χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

def tapped_conj (σ : Gal(K/ℚ)) {y : W.Val k 𝓞 K} {t }
    (hy : W.HasTapMod c t 0 y) := hy.map k ⟨⟨(σ • ·), smul_zero _⟩, smul_add _⟩

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
def RealizesRow («W» : World L.series) c  (D : Band) t  (χ : Row K)
    (y : Fin 2 → W.Val k 𝓞 K)  :=
  L.RealizesProfile «W» c (D.lid 0 t <| κ * -log F v.abv V clearRow χ d)
    μ j ω S i V clearRow χ num i * y i j ω
variable {y D t} {χ : Row K} [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val _)
    (a : ι → K) (f : ι → ℝ → ℝ) (hf : Q i Window 0 <| f i)
    (hx : Q i L.RealizesProfile «W» c F f i <| x i)
    (hy : R j ω S «k» χ «k» * y «k» j ω = S i a i * x i j ω)
    (hle : Q i a i ≠ 0 → Local r D t * r + κ * log w v.abv a i ≤ f i r * r) :
    RealizesRow «W» c D t χ y := by
  let d := clearRow χ |>.d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (d * a ·) (μ i _ hx i)
    J (μ i _ hf i |>.toRadial) (D.window_lid ..).toRadial J
  intro j ω
  simp only [clear_eq, hy, Finset.mul_sum, d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  rw [D.lid_of_mem _ _ _ hD] at h ⊢
  rw [max_eq_right V V lt_max_iff.mp h resolve_left F lt_irrefl _ le,
    map_mul, log_mul V v.abv.pos hd ne' V v.abv.pos ha ne']
  field_simp
  linarith [hle i ha r hD]
  simp [D.lid_of_notMem _ _ _ hD] at h

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : Q «k» W.HasTapMod c t 0 <| y «k»)
    (h : κ = 0 ∨ Q i v.abv F χ i ≤ 1) : RealizesRow «W» c D t χ <| σ • y := by
  apply RealizesRow.of_linearCombination _ χ _ (k D.window_up ..)
      (ν i ScaledModel.RealizesProfile.up_of_exact G tapped_conj σ F hy i _) μ _ _ rfl
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  refine add_le_of_nonpos_right J |>.trans
    <| mul_le_mul_of_nonneg_right Res le_max_right <| D.pos.le.trans hr.1
  apply h.elim _ (mul_nonpos_of_nonneg_of_nonpos L.nonneg <| log_nonpos F v.abv.nonneg _ <| · i)
  intro e
  simp [e]

lemma RealizesRow.of_flag {«F»} hk (σ: Gal(K/ℚ)): (Q i W.HasTapMod c (t + if i
    = 0 then F.w / 2 else -cap F.w 2) 0
        μ j ω S «k» (F.mat i «k» : 𝓞 K) * y «k» j ω) → X flagBox «F» D Contains v χ →
            RealizesRow «W» c G D.scale κ hk t χ (σ • y) :=
  by
  rintro hy ⟨a, ha, rfl⟩
  apply RealizesRow.of_linearCombination _ a _
      (ν i D.scale .. |>.window_up ..) ν i ScaledModel.RealizesProfile.up_of_exact G tapped_conj σ
      F hy i _
  intro j ω
  have e (z : ℤ) : σ • T z F 𝓞 K = z
  apply RingOfIntegers.ext
  change σ z = _; simp
  simp [ e]
  ring!
  intro i hai r hr
  rw [D.scale .. |>.up_of_mem _ _ hr]
  apply le_trans _ <| mul_le_mul_of_nonneg_right Res le_max_right
      <| D.scale .. |>.pos.le.trans hr.1
  have hlog := mul_le_mul_of_nonneg_left w V log_le_iff_le_exp F v.abv.pos hai mpr ha i hk.le
  simp  [flagBox, flagRate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split_ifs at hlog ⊢
  linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]

/-- At zero temperature, realization on a basis of rows gives realization on each coordinate. -/
lemma realizesProfile_of_basis (hk : κ = 0) (b : Module.Basis F Fin 2 K _)
    (hy : Q i RealizesRow «W» c D t F b i y) «k» :
    L.RealizesProfile «W» c G D.up 0 t <| y «k» := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  let a i := b.repr G Pi.single «k» 1 i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (ν i a i / V clearRow F b i d)
    (μ i _ hy i) J (μ _ _ D.window_up .. |>.toRadial)
    (D.window_up ..).toRadial <| by simp
  intro j ω
  calc
    _ = S l (Pi.single «k» 1 : Row K) l * y l j ω := by simp [Pi.single_apply]
    _ = S l S i a i * (b i l * y l j ω) := by
      apply Finset.sum_congr rfl
      intro l _
      have ha : S i a i * b i l = (Pi.single «k» 1 : Row K) l
      simpa using congrFun F b.sum_repr _ l
      grind [Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have hd : T V clearRow F b i d K ≠ 0
      exact_mod_cast V clearRow F b i ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp
end

/-! ### The cost of denominator places -/

variable {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W» c s D}
  [IsGalois ℚ K] [JetAPI K]

/-- Shift a two-layer feed up the Frobenius ladder; obtain a boost
worth two denominators. -/
lemma two_layer hk (hu : v.abv F discr K = 1)
    {I } (hp : v.resPrime ∈ denominators I D)
    {a t δ } (hδ : OVal δ) (ht : Z t) (ha : a = cooling I δ v.resPrime)
    {τ x } : L.Feeds «W» c ⟨τ, I.scale κ hk⟩ M a B t δ x → W.HasTapMod c M a t 0 x →
        L.RealizesProfile «W» c (D.scale κ hk |>.lid 0 M a t <| κ * M 2 F log v.resPrime.val)
        (frob v • τ⁻¹ • x) :=
  by
  intro hx hb
  have ha0  := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hlow := mul_pos hk <| mul_pos zero_lt_two <| prime_log_pos v.resPrime
  apply JetAPI.feeds_frob hk hu (D.scale .. |>.window_lid ..) ht0 G mul_le_mul_of_nonneg_left F
      le_add_of_nonneg_right hδ.le ha0.le _ _ hx hb
  intro r hr
  by_cases h : r ∈ D.scale κ hk
  rw [Band.lid_of_mem _ _ _ _ h, max_eq_right <| add_nonneg ht0 <| div_nonneg hlow.le hr.le,
    add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
  exact Band.lid_of_notMem _ _ _ _ h ▸ X mul_nonpos_of_nonneg_of_nonpos hr.le F sub_nonpos.mpr ht0
      trans hlow.le
  intro r hr
  by_cases h : v.resPrime.val * r ∈ D.scale κ hk
  have hm := Band.mem_scale .. |>.mp h
  rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ <| by
    rw [Band.mem_scale, ← Band.mul_mem_scale ..]
    exact denominators_band hp <| by rwa [← mul_div_assoc], mul_add]
  refine max_le_max ht0 <| add_le_add le_rfl J
  simpa  [ha] using le_trans (by field_simp; rfl) <| cooling_budget hδ hp hm
  simpa [Band.lid_of_notMem _ _ _ _ h] using ht0.trans <| I.scale .. |>.window_up .. |>.le hr

lemma RealizesRow.of_loose [L.WindowLaws]
    hk (hu : v.abv F discr K = 1) (hp : v.resPrime ∈ denominators s.band D)
    {a t δ } (hδ : OVal δ) (ht : Z t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y } (hy : Q «k» W.HasTapMod c M a t 0 <| y «k»)
    (hx : Q τ L.Feeds «W» c ⟨τ, s.band.scale κ hk⟩ M a B t δ
      μ j ω S i s.L F s.slot τ i * y i j ω)
    {χ } (h : Loose s frob v χ) : RealizesRow «W» c G D.scale κ hk M a t χ <| σ • y := by
  let x  := μ j ω S i s.L w s.slot frob v i * σ • y i j ω
  let g := D.scale κ hk |>.lid 0 M a t <| κ * M 2 F log v.resPrime.val
  obtain ⟨b, e, hb, he, heq⟩ := h
  apply RealizesRow.of_linearCombination (ι := Option _) (·.elim x <| σ • y)
      (·.elim ..) ν i i.elim g k D.scale κ hk |>.up 0 _
  rintro (_ | i)
  exact Band.window_lid ..
  exact Band.window_up ..
  rintro (_ | i)
  let τ := σ⁻¹ * frob v
  have el i : σ • s.L F s.slot τ i = s.L w s.slot frob v i
  apply RingOfIntegers.ext
  change σ Res s.L = _
  simp_all [s.slot_eq, τ]
  have hgot := two_layer hk hu hp hδ ht ha F hx τ
    <| World.hasTapMod_pointwise_sum μ i _ hy i |>.mul_left _
  rw [← mul_smul, (by simp [τ] : frob v * τ⁻¹ = σ)] at hgot
  exact hgot.congr <| .of_forall ν j by
    apply funext
    simp [x, el]
  exact ScaledModel.RealizesProfile.up_of_exact G tapped_conj σ F hy i _
  intro j ω
  simp [x, heq]
  ring!
  rintro (_ | i) hi r hr
  have hr0 := D.scale .. |>.pos.trans_le hr.1
  dsimp [g]
  rw [Band.lid_of_mem _ _ _ _ hr]
  apply le_trans _ <| mul_le_mul_of_nonneg_right Res le_max_right hr0.le
  rw [add_mul, div_mul_cancel₀ _ hr0.ne']
  exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    F V log_le_iff_le_exp F v.abv.pos hi mpr hb hk.le
  simp  [ Band.up_of_mem _ _ _ hr]
  apply V add_le_of_nonpos_right G mul_nonpos_of_nonneg_of_nonpos hk.le G log_nonpos F
      v.abv.nonneg _ F he i trans
  gcongr; exact D.scale .. |>.pos.le.trans hr.1; exact le_max_right ..
end
section
variable {v : FinPlace K} {κ} {L : ScaledModel v κ}

lemma refocus {«W» c g x } : L.RealizesProfile «W» c g x → W.Typed c.J x → L.RealizesProfile «W»
    F .full c.J g x :=
  by
  intro hx ht
  use ht, hx.floor
  rw [ScaledModel.view_full, ← L.view_res ]
  exact World.has_res c.le |>.mpr mk F ht.map _ hx.has
abbrev play {n } : ModO K n → 𝓞 K := ModO.rep <| RingOfIntegers.basis K
variable {ι : Type} [Fintype ι]

def tile I (t : ℝ) (D : ι → Band) n : Test K <| Env.atom I <| ModO K n :=
  ∑ σ : Gal(K/ℚ), S i Test.win
    (.marker I (σ • play ·) Env.typed_atom) F D i t
variable {I t} {D : ι → Band} {n : ℕ} [NeZero n]

lemma sees_tile {«W» x }
    (ha : W.Assigns (k Env.atom I _) x) :
    W.Sees (tile I t D n |>.read L) x ↔ ∀ σ: Gal(K/ℚ),Q i L.RealizesProfile «W» F .full I
        (D i |>.up 0 t) <| σ • μ j ω play <| x j ω:= by
  simp  [tile, World.sees_finset_sup, ha, Win.sees_read,
    Win.slope_one («w» := Win.marker ..) rfl, Band.lid_zero]
  rfl

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  (c) {f} {«T» : Test K A}

/-- Coverage of a signal through windows by a test, in one lab. -/
def HasWindows (L : ScaledModel v κ) (D : ι → Band) t 
    (f : «X» → 𝓞 K) («T» : Test K A)  :=
  R «W» x W.Sees F T.read L x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile «W» c (D i |>.up 0 t) <| σ • μ j ω f <| x j ω

lemma decouple [L.WindowLaws] hf : HasWindows c L D t f «T» → («T»
    + Test.tap ⟨c, f, hf, 0⟩ t |>.read L).cost + (tile c.J t D n |>.read L).cost ≤
      (V T.read L left (k Env.atom c.J <| ModO K n) ⊔
        Read.tapMod c t 0 ν x f x.1 + play x.2).cost := by
  intro hw
  refine Read.cost_decouple J (Read.tapMod c t 0 play) J
  intro «W» x
  rw [World.sees_sup, World.sees_left, World.sees_tapMod <| by
    intro x y h
    simp  [hf h.1, h.2 c.le], World.sees_right]
  rintro ⟨⟨ha, ht⟩, -, hs⟩
  have hy := World.assigns_prod.mp ha |>.2
  use ha, sees_tile hy |>.mpr μ σ i J
  apply refocus _ <| (World.assigns_atom.mp hy).1.map μ _ y σ • play y
  exact (ScaledModel.RealizesProfile.up_of_exact G tapped_conj σ hs _ |>.sub
      <| hw «W» _ ht σ i).congr
    <| .of_forall ν j funext ν ω by simp
  intro «W» x
  rw [World.sees_sup, World.sees_sup, World.sees_left,
    World.sees_tapMod <| by
      intro x y h
      simp  [hf h.1, h.2 c.le], World.sees_right,
    World.sees_tapMod <| Env.typed_atom.mono c.le, World.sees_left, Test.read_add,
    World.sees_sup, Test.read_tap, Tap.sees_read]
  rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
  exact ⟨ha, ht, World.assigns_prod.mp ha |>.1,
    hs.sub hy |>.congr <| .of_forall ν j funext ν ω by simp⟩

/-- Adding a tap is cheap under window coverage. -/
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    («P» : System K) hf (ht : Z t) {ε } : OVal ε → E «R» ∀ {v : FinPlace K}, v.abv F discr K = 1 →
        «R» ≤ log v.resPrime.val →
      ∀ {ι } [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ «T» : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f «T») →
        P.C.cost B «T» G Test.tap ⟨c, f, hf, 0⟩ t ≤ P.C.cost «T» + ε / log v.resPrime.val := by
  intro hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| Read.tile_ub F RingOfIntegers.basis K ht hf ε hε
  use N, fun {v} hu hv {ι} _ {D} hc «T» hw => J
  let localVal := c.J.mass * t
  let «cap» := localVal * Module.finrank ℚ K * log v.resPrime.val
  have lo : «cap» ≤ P.C.cost _ := (by
    obtain ⟨κ, hk, low⟩ : ∃ κ > 0, Q i t * V D i hi ≤ κ * log v.resPrime.val
    obtain ⟨«M», hM⟩ := (Set.finite_range ν i t * V D i hi / log v.resPrime.val).bddAbove
    use max 1 «M»,lt_max_of_lt_left zero_lt_one,ν i w V div_le_iff₀ F prime_log_pos _ mp V hM F
        Set.mem_range_self i trans Res le_max_right
    apply le_trans _ <| P.dom v hk <| by simp [tile,  Win.marker]
    apply P.W_transfer v hk |>.le F .const _ <| .cost _
    intro L
    rw [← Asymptotic.const_le , (by
      rw [ModO.card, Nat.cast_pow, log_pow]
      ring : localVal * Module.finrank .. * log v.resPrime.val =
        localVal * log F Nat.card G ModO K v.resPrime.val), L.const_testPrice, ←
          Read.cost_tap_id_atom_up ht]
    refine Read.cost_mono <| Read.le_iff.mpr names «W» x hx J
    rw [World.sees_tap]
    use hx.assigns
    simpa  using JetAPI.covers hk hu ht hc low <| sees_tile hx.assigns |>.mp hx : localVal
        * Module.finrank .. * log v.resPrime.val ≤
      P.C.cost (tile c.J t D v.resPrime.val))
  suffices P.C.cost B «T» Res Test.tap + P.C.cost Res tile
      ≤ P.C.cost «T» + B «cap» cap ε F log v.resPrime.val by linarith
  apply P.C_transfer.le G .add F .cost _ F .cost _ <| .add F .cost «T» <| .const _
  intro L
  rw [← Asymptotic.const_le («u» := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  apply (decouple c hf <| hw L).trans
  simpa  [ Read.cost_left] using
    (hN _ (by exact_mod_cast hv.trans <| log_le_self V prime_pos _ le : ) L.series |>.sup_left <|
      T.read L |>.left _).cost
end

/-! ### Transmission through the auxiliary rows -/

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J»} [Fintype «J»] (Y : Signals K A «J»)
  {s : Input K} {«S» d p m}
  (a : Aux s frob «S» d p m) (hd) {κ : ℝ} (hk : OVal κ) {v : FinPlace K}
section
section
variable {κ₀} {L : ScaledModel v κ₀} {«W» : World L.series} {x}
def signal : (W.Val k «X») → «J» → Fin 2 → W.Val k 𝓞 K := fun x j «k» n ω => Y.y j G x n ω «k»
attribute [local simp] Test.read_sum World.sees_finset_sup Tap.sees_read Win.sees_read
variable (ha : W.Assigns (k A) x)
include ha

lemma sees_taps d :
    W.Sees (Y.taps d |>.read L) x ↔
      R j «k» W.HasTapMod Y.cut C F Y.t j d 0 <| signal Y x j «k» := by
  simp [Signals.taps, ha]; rfl

lemma sees_taps_scale r :
    W.Sees (Y.taps 0 |>.scale r |>.read L) x ↔
      R j «k» W.HasTapMod Y.cut M r F Y.t j 0 <| signal Y x j «k» := by
  simp [Signals.taps,  ha]; rfl

lemma sees_flag «F» :
    W.Sees (Y.flagTaps «F» |>.read L) x ↔
      R j i W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -cap F.w 2) 0
        μ n ω S «k» (F.mat i «k» : 𝓞 K) * signal Y x j «k» n ω := by
  simp [Signals.flagTaps, signal, ha]

lemma sees_aux (t : «J» → ℝ) :
    W.Sees (S i S «k» S j S σ Test.win (Y.auxWin a hd i «k» j σ)
      (a.D i |>.scale κ hk) F t j |>.read L) x ↔
      ∀ i «k» j σ, RealizesRow «W» Y.cut (a.D i |>.scale κ hk) F t j G a.χ i «k»
        <| (σ : Gal(K/ℚ)) • signal Y x j := by
  simp [ha]
  rfl

lemma sees_star :
    W.Sees (Y.star a hd hk |>.read L) x ↔
      ∀ i «k» j σ, RealizesRow «W» Y.cut (a.D i |>.scale κ hk) F Y.t j G a.χ i «k»
        <| (σ : Gal(K/ℚ)) • signal Y x j := sees_aux Y a hd hk ha _
end
variable [Profiles] («P» : System K) («T»)

lemma discount: T.Pure → P.C.cost («T» + Y.star a hd hk |>.discount κ)
    ≤ P.C.cost B «T» F Y.taps d :=
    by
  intro hT
  rw [map_add, hT.discount, Y.star_discount]
  apply P.C_transfer.cost_le
  intro
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr names «W» x hx J
  exact sees_aux Y a hd hk hx.assigns _ |>.mpr fun _ _ j σ =>
    RealizesRow.of_taps σ (sees_taps Y hx.assigns d |>.mp hx j) <| .inl rfl

lemma flagged: v ∈ «S» → X P.W v κ cost B «T» W Y.star a hd hk
    ≤ X P.W v κ cost B «T» w Y.flagTaps s.flag v :=
  by
  intro hv
  apply P.W_transfer v hk |>.cost_le
  intro
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr names «W» x hx J
  exact sees_star Y a hd hk hx.assigns |>.mpr fun i «k» j σ =>
    RealizesRow.of_flag hk σ (sees_flag Y hx.assigns _ |>.mp hx j)
        <| a.admits .. |>.fin v |>.flag hv

lemma plain: v ∉ «S» → (Q i v.resPrime ∉ denominators s.band F a.D i) →
    X P.W v κ cost B «T» W Y.star a hd hk ≤ X P.W v κ cost B «T» F Y.taps 0 :=
  by
  intro hv hi
  apply P.W_transfer v hk |>.cost_le
  intro
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl <| Read.le_iff.mpr names «W» x hx J
  have hy := sees_taps Y hx.assigns 0 |>.mp hx
  simp only [sub_zero] at hy
  exact sees_star Y a hd hk hx.assigns |>.mpr fun i «k» j σ =>
    RealizesRow.of_taps σ F hy j <| .inr <| a.admits .. |>.fin v |>.integral hv <| hi i

open OAI.NumberTheory.Beal.NeutralSubstitution.Signals in
lemma cooled [IsGalois ℚ K] [JetAPI K] (hv : v ∉ «S») (ht : Q j Z Y.t j) (hT : T.Pure)
    {δ r } : OVal δ → r ∈ Set.Icc 0 1 → (Q i v.resPrime ∈ denominators s.band F a.D i →
      (v.abv F discr K = 1 ∧ Supply s Y «T» hk δ v) ∧ r = cooling s.band δ v.resPrime) →
          X P.W v κ cost B «T» W Y.star a hd hk ≤ r * P.C.cost B «T» F Y.taps 0 +
      C 1 r * P.C.cost B «T» W Y.star a hd hk := by
  intro hδ hr hs
  apply P.recession_scale v hk hr.2 _ |>.trans
  rw [← P.C_scale_nonneg hr.1]
  apply add_le_add _ le_rfl
  apply le_trans _ <| P.dom v hk <| by
    simp
    use hT, (by simp [ taps] : Y.taps 0 |>.Taps) |>.pure
  refine P.W_transfer v hk |>.cost_le ν L Read.le_iff.mpr names «W» x hx J
  have h := hx
  simp at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr mk h₁ J
  simp only [Signals.star, map_sum,  Test.scale_run]
  apply sees_aux Y a hd hk hx.assigns _ |>.mpr
  intro i «k» j σ
  have hy := sees_taps_scale Y hx.assigns r |>.mp h₂ j
  have hfin := a.admits i «k» |>.fin v
  by_cases hi : v.resPrime ∈ denominators s.band F a.D i
  obtain ⟨⟨hu, hsupp⟩, he⟩ := hs i hi
  exact RealizesRow.of_loose hk hu hi hδ F ht j he σ hy
    (hsupp r (he ▸ cooling_pos hδ) hr.2 L «W» x hx j) <| hfin.loose hv
  exact RealizesRow.of_taps σ hy <| .inr <| hfin.integral hv hi
end

/-! ### Cost of the neutral taps -/

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv F discr K = 1 :=
  w Place.eventually_iff_fin.mp Place.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero K

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
   («P» : System K)

variable (s «S») in
lemma gap «T» (ht : Q j Z Y.t j) {ε } : OVal ε → E «R» Q p «R» ≤ log p.val → ∀ {m} (a :
    Aux s frob «S» d p m),
      (P.C.cost B «T» F Y.taps 0 - P.C.cost B «T» W Y.star a hd hk) * log p.val ≤ ε := by
  have auxLemma _ :
    Q ε OVal ε → E «R» Q p «R» ≤ log p.val →
      ∀ {m} (a : Aux s frob «S» d p m) «T»,
      P.C.cost («T» + Y.star .. + Y.taps 0) ≤
        P.C.cost B «T» W Y.star a hd hk + ε / log p.val
  have auxLemma («Q» : Test .. → Prop) h0 
    (ht : R j «k» «Q» <| Test.tap G Y.arg j «k» <| Y.t j)
    (ha : R x y «Q» x → «Q» y → «Q» B x y) : «Q» <| Y.taps 0
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 μ j _ Finset.sum_induction _ _ ha h0 μ «k» _ ht ..
  apply auxLemma ν t Q ε OVal ε → E «R» Q p «R» ≤ log p.val →
      ∀ {m} (a : Aux s frob «S» d p m) «T»,
      P.C.cost («T» + Y.star a .. + t) ≤
        P.C.cost («T» + Y.star a ..) + ε / log p.val
  intro ε hε
  use 0
  intro p _ _ a «T»
  rw [add_zero]; exact le_add_of_nonneg_right <| div_nonneg hε.le V prime_log_pos p le
  intro j «k» ε hε
  obtain ⟨«R», hR⟩ := increment Y.cut «P» (Y.arg ..).typed F ht j hε
  obtain ⟨«B», hB⟩ : E «R» Q p «R» ≤ log p.val →
    ∃ v : FinPlace K, v.resPrime = p ∧ v.abv F discr K = 1
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp <| discr_unit (K := K)).image
    ν v log v.resPrime.val).bddAbove
  use u b
  intro p hp
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) <| some p
  contradiction
  obtain rfl  := Option.some.inj he
  use v, rfl, of_not_not ν hv lt_add_one b |>.not_ge <| hp.trans <| hb receipt v hv rfl
  use max «R» «B»
  intro p hp m a «T»
  obtain ⟨v, rfl, hu⟩ := hB p <| le_trans Res le_max_right hp
  apply hR hu G le_trans Res le_max_left hp F a.cover.scale hk _
  intro L «W» x hx σ i
  simp at hx
  exact realizesProfile_of_basis rfl _ (ν l sees_star Y a hd hk hx.2.assigns |>.mp hx.2 ..) «k»
  intro x y hx hy ε hε
  obtain ⟨«R», hx⟩ := hx _ <| half_pos hε
  obtain ⟨R', hy⟩ := hy _ <| half_pos hε
  use max «R» R'
  intro p hp m a «T»
  have h₂ := hy p G le_trans Res le_max_right hp a <| «T»+x
  grind
  intro hε
  obtain ⟨«R», hR⟩ := auxLemma ht ε hε
  use «R», fun p hp m a => V le_div_iff₀ F prime_log_pos p mp J
  rw [sub_le_iff_le_add']
  apply le_trans _ <| hR p hp ..
  apply P.C_transfer.cost_mono
  gcongr; exact le_self_add
end
variable {K} [Field K] [NumberField K]

def remove_error c {x y } (hc : OVal c)
    (h : ∀ ε : ℝ, OVal ε → x ≤ y + ε * c) := le_of_forall_pos_le_add μ _ ha by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ <| div_pos ha hc

theorem rule [IsGalois ℚ K] [Profiles] [JetAPI K]
    (hpnt : PrimeEstimate.Result) «P» (s : Input K) : Rule «P» s := by
  have auxLemma {«X» } {A : Env «X»} («T» : Test K A) :
    tail «V» atTop T.Covered «V»
  induction «T» using Test.induct2 with
  | zero
  | tap => simp 
  | win «w» =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp <| Place.eventually_one <| by exact_mod_cast w.ne
    filter_upwards [eventually_ge_atTop _] with «V» hV
    simp 
    exact μ v hv of_not_not ν hn hv <| hV <| eventually_cofinite.mp h |>.mem_toFinset.mpr hn
  | add x y hx hy =>
    filter_upwards [hx, hy] with «V» h «k»
    exact Test.all_add .. |>.mpr mk h «k»
  intro «X» «J» _ _ _ A Y «T» hY hT κ hk δ hδ hs «S» H hS hSH
  have ht j := V s.band.width_pos.trans_le F hY.1 j le
  -- It suffices to take the discount slightly smaller.
  apply ge_of_tendsto <| (P.C_transfer.continuous_cost fun x y t _ =>
      Test.Mix.refl .. |>.add <| Test.Mix.sum μ _ _ Test.Mix.sum μ _ _ .run <| le_of_eq
          <| by ring: Continuous ν d P.C.cost <| «T» + Y.taps
          d).continuousWithinAt  (s := Set.Iio s.band.width).tendsto.sub_const _ |>.add_const _
  filter_upwards [selection Y s frob «S» hpnt (μ v hv of_not_not (hv <| hS v ·))
    hk hδ <| discr_unit.and hs |>.and <| show tail v cofinite v ∉ H by simp ] with d sel
  obtain ⟨hd, «C», hC, choose⟩ := sel
  let n (v : FinPlace K) := v.place.weight
  have hn : Q v Z n v := ν v v.place.weight_pos.le
  apply remove_error _ <| ((by
    intro hC
    unfold charge
    linarith [«S».sum_nonneg μ v _ hn v, H.sum_nonneg μ v _ hn v] : Z «C» → OVal charge n «S» H
        «C») hC.le)
  intro ε hε
  -- Choose a covering family with period large enough for the gap estimate.
  obtain ⟨«R», hR⟩ := gap Y s «S» hd hk «P» «T» ht hε
  obtain ⟨p, hp, m, a, «fee», ⟨r⟩⟩ := choose ε hε _
  obtain ⟨hpr, hp1⟩ := max_le_iff.mp hp
  obtain ⟨«V», hV, hSV, hHV⟩ := (auxLemma _ |>.and
    <| eventually_ge_atTop «S» |>.and <| eventually_ge_atTop H).exists
  -- Product formula and local comparisons.
  refine balance n hn hSH hSV hHV («w» := ν v P.W v κ |>.cost <| «T» + Y.star a hd hk)

    hε hp1 W hR p hpr a J J J (r.range · |>.1) r.cost J
  apply P.pf hk hV |>.trans
  rw [map_add Test.fee, mul_add, ← add_assoc]
  exact add_le_add G add_le_add G sub_le_sub (discount Y a hd hk «P» «T» hT) le_rfl le_rfl «fee»
  exact ν v flagged Y a hd hk «P» «T»
  exact μ v hv plain Y a hd hk «P» «T» (Finset.disjoint_left.mp hSH · hv)
    μ i hi (r.hits v i hi).1.2 hv
  exact names v hv _ cooled Y a hd hk «P» «T» hv ht hT hδ F r.range v
    μ i hi mk (r.hits v i hi).1.1 r.hits v i hi |>.2
