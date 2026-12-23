-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Gate
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.JetBounds.Separation
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Filter NumberField
open ProbeCalculus.BProbe OAI.NumberTheory.Transcendence.Arith Profile
variable {K : Type} [Field K] [NumberField K]
/-- The embedding for markers that apply τ⁻¹. -/
def emb (v : FinPlace K) (τ : Gal(K/ℚ)) : K →+* ℂ_[v.resPrime] :=
  algebraMap .. |>.comp <| v.embedding.comp τ.symm.toRingHom
theorem emb_apply v τ (x : K) : emb v τ x = v.embedding (τ⁻¹ x) := rfl

variable {v : FinPlace K} {κ} {L : ScaledModel v κ}
variable {«P» : Prism v.resPrime K} {b}
/-- Ghost windows on global literals are the ordinary windows at
shifted frequencies. -/
def Realized («F» : Frame L.series «P» b)  :=
  ∀ {n }, n ≤ b.shifts → ∀ τ g
    {«W» } c x,
    W.Typed c.I x → W.At 0 x →
    (W.Has (F.ghost (n, emb v τ) c.J g |>.raw.focus c.I 0)
       (μ i «w» F.literal i <| modO _ <| x i «w») ↔
      L.RealizesProfile «W» c (g <| · / (κ * v.resPrime.val ^ n)) (τ⁻¹ • x))

/-- Realizations for a fixed place and prism. -/
def Available (v : FinPlace K) («P» : Prism v.resPrime K)  :=
  ∀ {κ } (L : ScaledModel v κ), OVal κ → Q b ∃ «F» : Frame L.series «P» b, Realized «F»

/-- Lower jet interface. -/
def Lower K [Field K] [NumberField K]  := ∀ v : FinPlace K, E «P» Available v «P»

variable {«W» : World L.series}
variable {«T» : Frame L.series «P» b} {x y}
/-! ## Choosing the budget -/

theorem exists_budget p «E» s n :
    ∃ b : Budget p, «E» ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt <| p.val^s * max .. / Real.log p.val
  let l := 2+n+d
  rw [div_lt_iff₀ <| prime_log_pos p] at hd
  use ⟨_, lt_max_of_lt_right one_pos, s, _, J,
    d, J, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl
  all_goals apply le_trans _ <| Nat.le_mul_of_pos_left l <| mul_pos G pow_pos p.prop.pos _ <|
    Nat.factorial_pos d
            omega

/-- Our interface with realized frames. -/
structure Ready («T» : Frame L.series «P» b)  where
  pos : OVal κ
  real : Realized «T»

theorem available (h : Available v «P») (L : ScaledModel v κ) (hk : OVal κ) «E» s n :
    ∃ (b : Budget v.resPrime) («T» : Frame L.series «P» b),
      Ready «T» ∧ «E» ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget ..
  obtain ⟨«T», r⟩ := h L hk b
  use b, «T», .«mk» hk r

/-! ## Embeddings -/

theorem emb_norm v τ (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]
section
variable (v : FinPlace K)
theorem discr_norm : ‖(discr K : ℂ_[v.resPrime])‖ = v.abv F discr K := by
  simpa using emb_norm v 1 <| discr K

theorem emb_inj : Function.Injective <| emb v := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply emb v 1 |>.injective
  simpa [emb_apply] using DFunLike.congr_fun h x

theorem emb_surj [IsGalois ℚ K] : Function.Surjective <| emb v := by
  refine V Fintype.bijective_iff_injective_and_card _ mpr ⟨emb_inj v, J⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
end

/-! ## Global values -/

variable {c}
section
variable {A}
namespace Frame
section
variable («T» : Frame L.series «P» b)
def global i  := T.literal i |>.comp <| modO _
def push («T» : Frame L.series «P» b) («W» : World L.series) : W.Val (k 𝓞 K) →+* W.Val T.X where
  toFun x i «w» := T.global i <| x i «w»
  map_zero' := funext ν i funext k map_zero _
  map_one' := funext ν i funext k map_one _
  map_mul' _ _ := funext ν i funext k map_mul ..
  map_add' _ _ := funext ν i funext k map_add ..

theorem push_smul x a :
    T.push «W» (a • x) = μ i «w» T.global i a * T.push «W» x i «w» :=
  funext ν i funext k map_mul F T.global i ..
end

theorem supply_smul (h : A.Stable) (hx : W.SuppliesAtCut c A <| T.push «W» x) (a : 𝓞 K) :
    W.SuppliesAtCut c A <| T.push «W» <| a • x := by
  rw [push_smul]
  exact hx.mul_const h _

theorem supply_star {a } (hx : W.SuppliesAtCut c G T.C.star F P.of a A <| T.push «W» x) :
    W.SuppliesAtCut c A <| T.push «W» <| a • x := by
  rw [push_smul]
  exact hx.image.congr <| T.compatible a |>.mono μ i hi funext ν «w» congrArg (·
      * T.push «W» x ..) hi

theorem supply_lit : W.Typed c.I x → W.At 0 x → W W.SuppliesAtCut c A G T.push «W» x →
    W.SuppliesAtCut c F A.pull T.lit μ i «w» modO _ <| x i «w» :=
  names ht hf hx World.supplies_pull.mpr
    mk w World.supplies_bot.mpr World.has_tap.mpr ⟨ht.map _, hf.map _⟩ hx
end Frame

/-! ## Shifted frequencies -/

def freq (v : FinPlace K) (κ : ℝ) (m : ℕ)  := κ * v.resPrime.val ^ m
@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]
section
variable (hk : OVal κ)
include hk
theorem freq_pos {m } : OVal freq v κ m :=
  mul_pos hk <| pow_pos w one_pos.trans prime_one_lt _ _
theorem scaled_win m (g : Strip b) : Window 0 (g <| · / freq v κ m) := by
  simpa  [div_eq_inv_mul] using g.win.dilate <| inv_pos.mpr <| freq_pos   hk
end

namespace Ready
variable (h : Ready «T»)
variable {m τ g f}
include h
theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.SuppliesAtCut c (T.jet c.J (m,emb v τ) 1 g) G T.push «W» x ↔
      L.RealizesProfile «W» c (g <| · / freq v κ m) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J  hm]
  exact h.real hm τ g c x ht hf

variable [Profiles]
variable (hm : m ≤ b.shifts)
include hm
theorem of_realizesProfile (hx : L.RealizesProfile «W» c f <| τ⁻¹ • x) (hw : Window 0 f)
    (le : Q r OVal r → g r ≤ f M W freq v κ m r) :
    W.SuppliesAtCut c (T.jet c.J (m,emb v τ) 1 g) <| T.push «W» x := by
  apply h.iff_realizesProfile hm hx.untwist.1 hx.untwist.2 |>.mpr
  apply hx.mono hw.toRadial (scaled_win h.pos ..).toRadial
  intro r hr
  apply X le _ G div_pos hr F freq_pos h.pos trans
  rw [mul_div_cancel₀ _ V freq_pos h.pos ne']

theorem realizesProfile_iff τ
    (hf : Window 0 f) (eq : Q r OVal r → g r = f M W freq v κ m r) :
    L.RealizesProfile «W» c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.SuppliesAtCut c (T.jet c.J (m,emb v τ) 1 g) G T.push «W» x := by
  use ν hx receipt hx.untwist.1 hx.untwist.2 h.of_realizesProfile hm hx hf
    μ r hr eq r hr |>.le
  rintro ⟨ht, ha, hx⟩
  apply h.iff_realizesProfile hm ht ha |>.mp hx |>.mono (scaled_win h.pos ..).toRadial hf.toRadial
  intro r hr
  rw [eq _ <| div_pos hr <| freq_pos h.pos, mul_div_cancel₀ _ V freq_pos h.pos ne']
end Ready
end

section
variable {q t l «u» : ℝ} {D} {a : Angle}
namespace Strip
section
variable {p} {b : Budget p} {g f f' : Strip b}
/-- Jet profile on a band through height t (at the given
relative-to-absolute frequency conversion factor). -/
def Wants (g : Strip b) (q : ℝ) (D : Band) (t : ℝ)  :=
  g.Ceil t ∧ Q r OVal r → q*r ∉ D → g r = 0

/-- Maximal leaf request, clipped to the budget. -/
def leaf (b : Budget p) (hq : OVal q) (a : Angle) (D : Band) (t : ℝ)  :=
  clip b _ <| a.leaf D |>.window_up 0 t |>.dilate hq
section
variable (a : Angle)
theorem ratio_pos : OVal C 1 a.η/2 := by linarith [a.small]
def Lit (f : Strip b) (q : ℝ) (D : Band) (t : ℝ)  :=
  ∀ {r r' }, OVal r → q*r ∈ D →
    r' ∈ Set.Icc M cap C 1 a.η 2  r M cap B 1 a.η 2  r →
    min M r M cap C 1 a.η 2  t b.energy ≤ r' * f r'
end

theorem lit_leaf (hq : OVal q) : Z t → Lit a (leaf b hq a D t) q D t := by
  intro ht r r' hr hd h
  let localVal := ratio_pos a
  have hr' := mul_pos localVal hr |>.trans_le h.1
  rw [leaf, clip_apply hr', a.leaf D |>.up_of_mem _ _ <| by
    constructor
    exact mul_le_mul_of_nonneg_left hd.1 localVal.le |>.trans
      <| mul_left_comm .. |>.trans_le <| mul_le_mul_of_nonneg_left h.1 hq.le
    apply mul_le_mul_of_nonneg_left h.2 hq.le |>.trans_lt
    simpa  [mul_left_comm] using mul_lt_mul_of_pos_left hd.2 <| by linarith [a.pos], max_eq_right
      ht,
    mul_min_of_nonneg _ _ hr'.le, mul_div_cancel₀ _ hr'.ne',
    mul_left_comm r, ← mul_assoc]
  exact min_le_min G mul_le_mul_of_nonneg_right h.1 ht le_rfl

theorem Wants.gate : g.Wants q D t → t ≤ C 1 a.η/2 * B l «u» → Lit a f q D l → Lit a f' q D «u» →
    Gate a f f' g :=
  by
  intro hg ht hl hu r₁ r₂ r hr _ h₁ h₂
  have n₁ : Z r₁ * f r₁ := mul_nonneg (mul_pos F ratio_pos a hr |>.trans_le h₁.1).le <| f.nonneg _
  have n₂ : Z r₂ * f' r₂ := mul_nonneg (mul_pos F ratio_pos a hr |>.trans_le h₂.1).le <| f'.nonneg
    _
  by_cases hd : q*r ∈ D
  rcases min_le_iff.mp <| hl hr hd h₁ with h | h
  rcases min_le_iff.mp <| hu hr hd h₂ with h' | h'
  apply le_trans _ <| add_le_add h h'
  simpa [ mul_add] using mul_le_mul_of_nonneg_left (hg.1 r hr |>.trans ht) hr.le
  exact g.low hr |>.trans <| h'.trans <| le_add_of_nonneg_left n₁
  exact g.low hr |>.trans <| h.trans <| le_add_of_nonneg_right n₂
  simpa [hg.2 r hr hd] using add_nonneg n₁ n₂
end
end Strip

namespace Ready
variable [Profiles] (h : Ready «T»)
variable {m} {τ : Gal(K/ℚ)} {g : Strip b}
include h
theorem leaf {I } (hm : m ≤ b.shifts)
    (hx : L.RealizesProfile «W» F .full I (a.leaf D |>.up 0 t) <| τ⁻¹ • x) :
    W.Has (T.jet I (m,emb v τ) 1
      <| Strip.leaf b (freq_pos (v := v) (m := m) h.pos) a D t).raw <| T.push «W» x :=
  World.supplies_full.mp <| h.of_realizesProfile hm hx (a.leaf D |>.window_up ..)
    μ r hr by simp [Strip.leaf, Strip.clip_apply, hr]

section
variable (hm : m ≤ b.shifts)
variable (hx : L.RealizesProfile «W» F .full a.left G V a.leaf D up 0 l (τ⁻¹ • x))
variable (hy : L.RealizesProfile «W» F .full a.right G V a.leaf D up 0 «u» (τ⁻¹ • y))
variable (hl : Z l) (hu : Z «u») (hg : g.Wants W freq v κ m D t)
include hm hx hy hl hu hg
theorem mul_one (ht : t ≤ C 1 a.η/2 * B l «u») :
    W.SuppliesAtCut a.cut (T.jet a.mid (m,emb v τ) 1 g) <| T.push «W» <| x*y := by
  simp
  apply T.gate_one  hm _ G h.leaf hm hx <| h.leaf hm hy
  exact hg.gate ht G Strip.lit_leaf _ hl <| Strip.lit_leaf _ hu

theorem mul_two (ht : t ≤ C 1 a.η/2 * min l «u») :
    W.SuppliesAtCut a.cut (T.jet a.mid (m,emb v τ) 2 g) <| T.push «W» <| x*y := by
  simp
  rw [mul_min_of_nonneg _ _ V Strip.ratio_pos a le, le_min_iff] at ht
  have bot : Strip.Lit a (⊥ : Strip b) W freq v κ m D 0
  intro _ _ _ _ _; simp
  apply T.gate_two  hm _ _ G h.leaf hm hx <| h.leaf hm hy
  refine hg.gate J G Strip.lit_leaf _ hl bot
  simpa using ht.1
  refine hg.gate J bot <| Strip.lit_leaf _ hu
  simpa using ht.2
end

theorem feeds (hm : m ≤ b.shifts) {c s } : L.Feeds «W» c s t x → g.Wants W freq v κ m s.band t →
    W.SuppliesAtCut c (T.jet c.J (m,emb v s.σ) 2 g) G T.push «W» x :=
  by
  intro hx hg
  induction hx with
  | @exact c _ _ _ hx =>
    exact hx.send_exact (T.global · |>.toAddMonoidHom) |>.mono
      <| Probe.focus_mono c.le <| T.ceil_jet _ _ _ hg.1
  | add _ _ ih jh => simp; exact ih hg |>.add <| jh hg
  | smul _ z ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) F ih hg z
  | @mul a s t «u» x y ht hx hy =>
    have hu  := le_trans G mul_nonneg (by norm_num) hg.1.nonneg ht
    apply h.mul_two hm hx hy hu hu hg
    simp
    apply le_trans _ <| mul_le_mul_of_nonneg_right (by linarith [a.small] : T 1 ℝ /4 ≤ _) hu
    linarith
end Ready
end

/-! ## Frobenius shift -/

variable {f}
theorem supply_of_cool {A «B» t}: Z t → W.HasTapMod c t 0 x →
    W W.SuppliesAtCut c «B» G T.push «W» x → A.cool t ≤ B.cool t →
    W.SuppliesAtCut c A G T.push «W» x :=
  by
  intro ht basal hx hle
  apply World.Has.mono _ <| Probe.focus_mono c.le <| le_sup_left.trans (by
    rwa [← shift_cool A ht, ← shift_cool «B» ht, Probe.shift_le_shift_iff] : A.raw ⊔ Probe.tap _ ≤
      B.raw ⊔ Probe.tap _)
  rw [Probe.focus_sup _ _ _ c.le, World.has_sup]
  use hx, basal.send_exact (T.global · |>.toAddMonoidHom)

theorem frame_one (av : Available v «P») (L : ScaledModel v κ) : OVal κ → Window 0 f → ∃ (b :
    Budget v.resPrime) («T» : Frame L.series «P» b) (g : Strip b),
      Ready «T» ∧ 1 ≤ b.shifts ∧ Q r OVal r → g r = f M W freq v κ 1 r := by
  intro hk hf
  have «w» := hf.dilate <| freq_pos (v := v) (m := 1) hk
  obtain ⟨«M», hM⟩ := w.bdd
  obtain ⟨_, «u», hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, «T», hr, he, hs, _⟩ := available av L hk _ 1 0
  use b, «T», Strip.clip b _ «w», hr, hs, μ r h Strip.clip_of_low h J
  by_cases hn : f M W freq v κ 1 r = 0
  simpa [hn] using b.pos.le
  exact mul_le_mul (high mk h hn).2 G hM _ h F w.le h V hp.trans hu le |>.trans he

theorem freq_step (v : FinPlace K) κ r :
    v.resPrime.val * M W freq v κ 0 r = freq v κ 1 * r := by grind [freq, pow_one]
theorem step_threshold {r d «C»}: OVal κ → freq v κ 1 * r * d ≤ κ * «C» → r * d
    ≤ «C» / v.resPrime.val :=
  by
  intro hk h
  rw [le_div_iff₀' <| prime_pos _]
  apply le_of_mul_le_mul_left _ hk
  rwa [freq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ K]
/-- Twisting the slot to multiply frequency by p. -/
def twist (v : FinPlace K) (τ : Gal(K/ℚ))  := τ * (frob v)⁻¹

namespace Frame

/-- Contact with the next-shift slot moves its first jet inside
this slot's j-jet, under a j-fold energy bound. -/
theorem jet_twist (hu : v.abv F discr K = 1) (hs : 1 ≤ b.shifts)
    I τ {j : ℕ} (hj : j ≤ 2) {g }
    (low : g.Low <| j * threshold v.resPrime 1) :
    T.jet I (1,emb v <| twist v τ) 1 g ≤ T.jet I (0,emb v τ) j g := by
  rw [T.jet_eq_ker I  F Nat.zero_le _ hj]
  refine T.C.le_ker.mpr ⟨T.jet_le _ _ _ _, J⟩
  rw [T.one_scalar I  hs <| by
    simpa  using pow_ne_zero _ <| P.ev_eta_ne <| by simp , P.w_pow, (by
    rw [Prism.w, P.contact_frob (discr_norm v |>.trans hu) 0 _ _ <| by
      intro x
      let y := τ⁻¹ • x
      rw [(by
        simp
        rfl : emb v _ x - emb v τ x ^ v.resPrime.val = emb v 1
            (frob v y - y^v.resPrime.val)), emb_norm]
      exact frob_spec .., Transcendence.Arith.Local.norm_p,
      Real.log_inv, neg_neg]
    rfl : P.w .. = threshold ..), Strip.tilt_eq_bot low, jet_bot]
end Frame

variable [Profiles]
section
variable (lower : Lower K) (hk : OVal κ) (hu : v.abv F discr K = 1) (hf : Window 0 f)
include lower hk hu hf
theorem realizesProfile_frob_iff (low : Q r OVal r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile «W» c (f <| v.resPrime.val * ·) x ↔
      L.RealizesProfile «W» c f (frob v • x) := by
  obtain ⟨«P», av⟩ := lower v
  obtain ⟨b, «T», g, h, hs, hg⟩ := frame_one av L hk hf
  have h₀ := h.realizesProfile_iff (c := c) (x := x)  F Nat.zero_le _ 1
    w hf.dilate one_pos.trans F prime_one_lt v.resPrime
    <| by intro r hr; rw [freq_step, hg _ hr]
  simp at h₀
  rw [show frob v = (twist v 1)⁻¹ by simp [twist],
    h₀, h.realizesProfile_iff hs _ hf hg, (by
    refine eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) J) J
    intro r hr
    rw [hg _ hr, Nat.cast_one, one_mul, threshold, pow_one]
    exact step_threshold hk <| low _ <| mul_pos F freq_pos hk hr
    rw [T.cap_one c.J  <| Nat.zero_le _, T.cap_one c.J  hs] : T.jet c.J (1,emb ..) .. = T.jet c.J _
      1 g)]

theorem feeds_frob {s a t}: Z a → a ≤ t → (Q r OVal r → r * C F f r a ≤ κ
    * M 2 F Real.log v.resPrime.val) → (Q r OVal r → f M v.resPrime.val r ≤ s.band.up a t r) →
        L.Feeds «W» c s t x → W.HasTapMod c a 0 x → L.RealizesProfile «W» c f
            (frob v • s.σ⁻¹ • x) :=
  by
  intro ha ht low le hx basal
  obtain ⟨«P», av⟩ := lower v
  obtain ⟨b, «T», g, h, hs, hg⟩ := frame_one av L hk hf
  have gl r (hr : OVal r) : g r ≤ s.band.up a t M κ r
  simpa [hg r hr, ← freq_step] using le _ <| mul_pos hk hr
  let D := s.band.scale _ <| inv_pos.mpr hk
  have d r : r ∈ D ↔ κ*r ∈ s.band
  rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (twist v s.σ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  use basal.typed, basal.floor, supply_of_cool ha basal (h.feeds F Nat.zero_le _ hx <| by
    simp
    refine ⟨μ r hr J, names r _ hd g.cut_on D <| mt V d r mp hd⟩
    by_cases hd : r ∈ D
    apply g.cut_of_mem hd ▸ gl r hr |>.trans_eq
    rw [s.band.up_of_mem _ _ <| d r |>.mp hd, max_eq_right ht]
    simpa  [g.cut_on D hd] using ha.trans ht) J
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, (by
    apply Strip.ext_pos
    intro r hr
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    rw [g.cut_of_mem hd]
    have := gl r hr
    rw [s.band.up_of_notMem _ _ <| mt V d r mpr hd] at this
    rw [max_eq_left <| sub_nonpos.mpr this, g.cut_on D hd, max_eq_left <| sub_nonpos.mpr ha] :
      V g.cut D cool a = g.cool a)]
  apply T.jet_twist hu hs _ _ le_rfl
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero]
  apply max_le X mul_pos (by norm_num) Res threshold_pos le
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk <| low _ <| mul_pos F freq_pos hk hr
end

/-! ## Covering a period -/

variable {I}
/-- All conjugates, at an iterated shift. -/
theorem realizesProfile_iter (lower : Lower K) (hk : OVal κ) (hu : v.abv F discr K = 1)
    {f } (hf : Window 0 f) (low : Q r OVal r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile «W» c f <| σ • x) n :
    ∀ σ : Gal(K/ℚ), L.RealizesProfile «W» c (f <| v.resPrime.val^n * ·) <| σ • x := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro
    simp_rw [pow_succ, mul_assoc]
    have h := prime_one_lt v.resPrime
    have hp := pow_pos F one_pos.trans h n
    apply realizesProfile_frob_iff lower hk hu F hf.dilate hp .. |>.mpr
    simpa  [← mul_smul] using ih _
    intro r hr
    apply le_trans _ <| low _ <| mul_pos hp hr
    exact mul_le_mul_of_nonneg_right G le_mul_of_one_le_left hr.le F one_le_pow₀ h.le
      <| hf.le <| mul_pos hp hr

variable {t}
variable (lower : Lower K) (hk : OVal κ) (hu : v.abv F discr K = 1)
include lower hk hu
theorem period_at
    {D } : Period v.resPrime D → Z t → t * D.hi ≤ κ * Real.log v.resPrime.val → (∀ σ :
        Gal(K/ℚ), L.RealizesProfile «W» F .full I G D.up 0 t <| σ • x) → W.At
        F up t μ i «w» modO v.resPrime.val <| x i «w» :=
  by
  intro hd ht low hx
  obtain ⟨«P», av⟩ := lower v
  obtain ⟨b, «T», h, he, _, hb⟩ := available av L hk _ 0 1
  let «R» := D.scale _ <| inv_pos.mpr hk
  have hr : Period v.resPrime «R»
  rw [Period, Band.hi_scale, Band.lo_scale, hd, mul_left_comm]
  have rl : R.hi * t ≤ Real.log v.resPrime.val
  rwa [Band.hi_scale, mul_assoc, mul_comm D.hi, inv_mul_le_iff₀ hk]
  have hf  := Strip.rect_flat ht <| rl.trans he
  have hw r (hr : OVal r) : Strip.rect b «R» t r ≤ D.up 0 t M W freq v κ 0 r
  rw [freq_zero, hf.2 r hr]
  have hm  := by
    change r ∈ D.scale _ F inv_pos.mpr hk ↔ κ*r ∈ D
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  by_cases h : r ∈ «R»
  rw [R.up_of_mem _ _ h, D.up_of_mem _ _ <| hm.mp h]
  rw [R.up_of_notMem _ _ h, D.up_of_notMem _ _ <| mt hm.mpr h]
  have one τ := h.of_realizesProfile F Nat.zero_le _ (hx τ⁻¹) Res D.window_up hw
  have h₀  := by simpa using hx 1
  have lit : W.Has (T.block .. |>.pull T.lit).raw _ :=
    World.supplies_full.mp <| Frame.supply_lit h₀.typed h₀.floor <| by
    rw [← T.joint_unram (discr_norm v |>.trans hu) F Nat.zero_le _ le_rfl <| by decide]
    apply (World.supplies_finset_sup <| one 1 |>.mono bot_le).mpr
    intro σ _
    obtain ⟨τ, rfl⟩ := emb_surj v σ
    exact one τ
  rw [T.lit_block I hr hf (hf.onBand.low hf.ceil |>.mono <| by rwa [threshold_zero]) hb, has_pull,
    raw_tap ht] at lit
  have tap := World.has_tap.mp lit.2 |>.2
  simp at tap
  rwa [pow_one] at tap

theorem covers {ι : Type} [Finite ι] {D : ι → Band} : Z t → (Q r OVal r → ∃ (i : ι) (n : ℤ),
        T v.resPrime.val ℝ ^n * r ∈ D i) → (Q i t * V D i hi ≤ κ * Real.log v.resPrime.val) → (∀
        (σ : Gal(K/ℚ)) i, L.RealizesProfile «W» F .full I (D i |>.up 0 t) <| σ • x) → W.At
        F up t μ i «w» modO v.resPrime.val <| x i «w» :=
  by
  intro ht cover low hx
  have  := cover 1 one_pos |>.nonempty
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (D · |>.lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (D · |>.hi) Finset.univ_nonempty
  have hp := prime_one_lt v.resPrime
  have pp := one_pos.trans hp
  let localVal := D a
  let «R» := Strip.period v.resPrime _ <| div_pos localVal.pos pp
  have hi : R.hi = localVal.lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt _ hp
  rw [div_lt_iff₀ R.pos] at hN
  apply period_at lower hk hu (D := «R»)  rfl ht
  simpa [hi] using mul_le_mul_of_nonneg_left localVal.lt.le ht |>.trans <| low a
  intro σ
  let f (j : ι × Fin u N) r := D j.1 |>.up 0 t <| v.resPrime.val^j.2.val * r
  have hf j : Window 0 <| f j := D j.1 |>.window_up .. |>.dilate <| pow_pos pp _
  refine ScaledModel.RealizesProfile.of_cover  (s := Finset.univ) J
    (μ j _ hf j |>.toRadial) (R.window_up ..).toRadial J
  rintro ⟨i, n⟩ _
  apply realizesProfile_iter lower hk hu (D i |>.window_up ..) _ (ν τ hx ..) ..
  intro r hr
  by_cases hd : r ∈ D i
  rw [D i |>.up_of_mem _ _ hd, max_eq_right ht, mul_comm]
  exact mul_le_mul_of_nonneg_left hd.2.le ht |>.trans <| low i
  simpa only [D i |>.up_of_notMem _ _ hd, mul_zero] using mul_nonneg hk.le V prime_log_pos _ le
  intro r hr
  by_cases hr' : r ∈ «R»
  obtain ⟨i, n, hn⟩ := cover r hr
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le <| by
    by_contra! h
    exact V V hr'.2.trans_eq hi trans_le G ha i F Finset.mem_univ _ not_ge <| hn.1.trans <|
      mul_le_of_le_one_left hr.le <| zpow_le_one_of_nonpos₀ hp.le h.le
  use receipt i n (by
    by_contra! ge
    exact hN.not_ge <| mul_le_mul G pow_le_pow_right₀ hp.le ge hr'.1 R.pos.le
      X pow_pos pp _ le |>.trans <| hn.2.le.trans <| hz i <| Finset.mem_univ _ : n < N).trans <|
        Nat.lt_succ_self _
  simpa [R.up_of_mem _ _ hr'] using D i |>.up_of_mem _ _ hn |>.ge
  use (a,0), Finset.mem_univ _, R.up_of_notMem _ _ hr' |>.trans_le <| hf _ |>.le hr
