-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Mark
import OAI.NumberTheory.Beal.JetBounds.Taper
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {«P» : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
section
variable (c : Clearing s v «P»)
variable («T» : Frame L «P» b) (I)
namespace Frame
def envelope (g : Strip b)  :=
  T.C.star c.a <| T.joint I 2 Finset.univ (ν σ (0,σ)) g
theorem le_envelope g σ : T.C.star c.a (T.jet I (0,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ <| Finset.le_sup (f := ν σ T.jet ..) <| Finset.mem_univ _
end Frame

end

section
variable {Y : ι → Type} [Q i AddCommGroup F Y i] [Q i Finite F Y i]
variable {I : Sector}
/-! ## Linear combinations with coefficients -/

namespace Coeff
variable {«X» : ι → Type} [Q i CommRing F «X» i]
variable {«R»} [CommRing «R»] («C» : Coeff «u» «R» «X»)
variable (f g : Q i Y i →+ «X» i)
/-- Linear combination. -/
def row (x y : «R») i  := X C.act x i comp F f i + X C.act y i comp F g i

omit [Q i Finite _] in
theorem row_apply x y i a :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl

variable [Q i Finite F «X» i] («Q» : BProbe L I «X»)
theorem row_le x y : Q.pull (C.row f g x y) ≤ X C.star x «Q» pull f ⊔ X C.star y «Q» pull g := by
  simp  [star, pull_pull]
  apply pull_add_le

theorem row_star x y a :
    X C.star a «Q» pull (C.row f g x y) = Q.pull (C.row f g M a x <| a*y) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y]
  simp_all [act_apply, row_apply, mul_add, mul_assoc]

theorem row_mod {x y x' y' a } : C.star a «Q» = ⊥ → a ∣ x-x' → a ∣ y-y' → Q.pull (C.row f g x y)
    ≤ Q.pull (C.row f g x' y') :=
  by
  intro h hx hy
  have hb := C.row_le f g «Q» C x x' <| y-y'
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot] at hb
  have h : Q.pull (C.row f g x y) ≤ Q.pull (C.row f g C x x' <| y-y') ⊔
      Q.pull (C.row f g x' y')
  refine pull_congr _ J |>.trans_le <| pull_add_le _ _ _
  filter_upwards [C.add C x x' x', C.add C y y' y'] with i h «k» z
  simp at h «k»
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, «k», add_mul]
  exact add_add_add_comm ..
  simp_all
end Coeff

namespace Frame
variable («T» : Frame L «P» b)
section Blocks
variable (I) {m g h}

theorem ceil_block m j {t } (h : g.Ceil t) : T.block I m j g |>.Ceil t :=
  T.ceil_F I g h |>.of_le <| T.block_le _ _ _ _
end Blocks

/-! ## Band requests -/

variable (α β : Q i Y i →+ T.X i)
/-- Requests on the linear rows of the slots. -/
def requests I (s : Input K) (D : Band) (U : ℝ)  :=
  Finset.univ.sup ν τ (T.jet I W branch v 0 τ 2 <| Strip.rect b D U).pull
      <| T.C.row α β F P.of W hot s v τ <| P.of <| cold s v τ

variable {D : Band} {A U H «B» : ℝ} (c : Clearing s v «P»)
/-- Common argument. -/
def common := T.C.row α β c.z <| c.t₀ + P.xi 0 * c.t₁

/-- Supply frame probes on a form up to height t. -/
def Covers («G» : BProbe L I Y) (t : ℝ)  := ∀ «Q» : BProbe .., Q.Ceil t → Q.pull α ≤ «G»

variable {α β} {«G» : BProbe L I Y}
variable («R» : Design b D F s.flag v A U c.Z H «B»)
/-- Extra first-layer request on β. -/
def extra (β : Q i Y i →+ T.X i)  := T.block I 0 1 R.extra |>.pull β

/-- Two shorter profiles. -/
def shorter  := T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂

theorem savings: W T.Covers α «G» B A cap V s.flag v «w» 2 →
    W T.Covers β «G» C A cap V s.flag v «w» 2 →
    T.block I 0 2 F R.g.tilt «B» ≤ T.envelope c I R.g → (T.requests α β I s D U).defect «G» ≤
      (T.envelope c I R.g).«cap» - Module.finrank ℚ K * B R.h₁.area R.h₂.area
       + Module.finrank ℚ K * C R.extra.area R.free.area := by
  intro ha hb h
  let localVal := T.extra c «R» β ⊔ «G»
  refine defect_triangle _ localVal _ |>.trans <| add_le_add J J
  refine X defect_mono (by
    apply Finset.sup_le
    intro τ _
    refine pull_mono _ (by
      rw [T.jet_teich I _ _ G pow_mem c.teich _ <| by
      intro he
      have := congrArg F P.ev W branch v 0 τ he
      rw [map_pow, map_zero] at this
      exact pow_ne_zero _ W P.teich_ne c.teich c.ne _ this, Prism.w_pow, c.w]
      exact T.jet_mono I _ _ R.target : T.jet .. ≤ T.C.star ..) |>.trans <| le_trans J
          <| pull_mono _
        <| T.le_envelope c I _ <| emb v τ
    rw [common, Coeff.row_star, Coeff.row_star]
    exact T.C.row_mod α β _ (T.kill_jet I  F Nat.zero_le _ le_rfl _) F c.alpha τ <| c.beta τ :
        T.requests α β I s D U ≤
      (T.envelope c I R.g).pull W T.common α β c) (by
      have auxLemma m j g {x } {t } (h : P.AtLeast x t) :
        T.C.star x (T.block I m j g) ≤ T.block I m j F g.tilt t
      by_cases hx : x = 0
      simp_all
      rw [T.block_teich I _ _ W branch v m 1 h.1 hx]
      apply T.block_mono
      apply Strip.le_of_pos
      intro r hr
      simp only [Strip.tilt, Strip.lower]
      gcongr
      exact h.2 hx _
      unfold shorter
      refine T.C.row_le _ _ _ _ _ |>.trans <| sup_le J J
      apply le_sup_of_le_right
      apply ha
      refine (T.ceil_block I 0 2 R.alpha |>.of_le <| auxLemma _ _ _ mk c.teich μ _ i c.w
        i |>.ge).of_le <| T.C.star_mono _ J
      exact sup_le W T.block_one_le_two _ _ _ <| T.block_mono I _ _ R.order
      apply X pull_mono _ W T.C.star_add _ _ _ trans
      have hk := T.kill_block I F Nat.zero_le _ (by decide : 1 ≤ 2) R.h₁
      simp at hk
      rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ <| P.xi 0, hk, bot_sup_eq, T.cancel_block]
      apply sup_le _ <| le_sup_of_le_left <| pull_mono _
        <| auxLemma _ _ _ c.deriv |>.trans <| T.block_mono I _ _ R.deriv
      rw [Coeff.star_sup, pull_sup]
      apply sup_le_sup
      exact pull_mono _ <| auxLemma _ _ _ c.value |>.trans <| T.block_mono I _ _ R.beta₁
      exact hb _ <| T.ceil_block I _ _ R.beta₂ |>.of_le <| auxLemma _ _ _ c.value :
          X T.shorter c «R» pull W T.common α β c ≤ localVal) trans <|
          defect_pull_le .. |>.trans J
  rw [shorter, defect_of_ge, (by
    have hj : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.block_eq_ker I F Nat.zero_le _ hj R.h₁
    simp at he
    rw [T.C.cap_ker_sup he <| T.block_le _ _ _ _ |>.trans <| T.F_mono I R.order, cancel_block,
      T.cap_block I F Nat.zero_le _ hj, T.cap_block I
          F Nat.zero_le _ hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add] :
          (T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂).«cap» = Module.finrank ℚ K
              * B R.h₁.area R.h₂.area)]
  refine sup_le J J |>.trans h
  exact T.block_one_le_two _ _ _ |>.trans <| T.block_mono I _ _ R.shorter
  exact T.block_mono I _ _ <| R.order.trans R.shorter
  have hj : 1 ≤ b.n := le_trans (by decide) b.big
  rw [defect, sup_right_idem]
  refine (defect_mono le_rfl <| hb _ <| T.ceil_block I 0 1 R.cold).trans <| defect_pull_le
    .. |>.trans J
  rw [defect_of_ge <| T.block_mono I _ _ R.free_le, T.cap_block I F Nat.zero_le _ hj,
    T.cap_block I F Nat.zero_le _ hj, Nat.cast_one, one_mul, one_mul, mul_sub]
end Frame

/-! ## Net band price -/

variable (s : Input K) (v : FinPlace K)
/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder (A U : ℝ) (D : Band)  :=
  Module.finrank ℚ K * (2*C U A*D.len - V s.flag v psi D - 2 * s.δ v * D.width)
    + 2 * Real.log w v.abv discr K * D.width

/-- Condition for a budget, uniformly in the frame. -/
def Priced («P» : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band)  :=
  ∀ {ι «u» } {L : Series «u»} («T» : Frame L «P» b)
    {I } {Y : ι → Type} [Q i AddCommGroup <| Y i] [Q i Finite <| Y i]
    {α β } {«G» : BProbe L I Y},
    T.Covers α «G» B A  cap  V s.flag v «w»  2 →
    T.Covers β «G» C A  cap  V s.flag v «w»  2 →
    (T.requests α β I s D U).defect «G» ≤ remainder s v A U D

end

namespace FlagOverlap
open ScaledModel (overlapCoords)
variable {I A U}
/-! ## Coordinates and taps -/

abbrev Coord (s : Input K) (b : Budget v.resPrime) := overlapCoords s → b.alphabet K
def entry (r : s.Rows) : Coord s b →+ b.alphabet K := Pi.evalAddMonoidHom _ <| .inl r
def rows : Coord s b →+ s.Rows → b.alphabet K := AddMonoidHom.pi entry
def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x F .inl r - S i modO _ G s.L r i * x F .inr i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := S i f i * x F .inr i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

section
variable (s) (b : Budget v.resPrime)
abbrev alpha : Coord s b →+ b.alphabet K := flag V s.flag v α
abbrev beta : Coord s b →+ b.alphabet K := flag V s.flag v β
end

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I k Coord s b :=
  tap t |>.pull k f
def taps (A U : ℝ) : BProbe L I k Coord s b :=
  Finset.univ.sup (listen U <| cipher ·) ⊔
  (listen B A cap V s.flag v «w»  2 Res alpha ⊔ listen C A cap V s.flag v «w»  2 Res beta)

/-! ## Markers -/

variable («T» : Frame L «P» b)
def lit (f : Coord s b →+ b.alphabet K) i  := T.lit i |>.comp f
theorem covers {«Q» : BProbe L I k Coord s b} f {t } : Z t → listen t f ≤ «Q» → T.Covers
    G lit «T» f «Q» t :=
  by
  intro ht h «R» hr
  unfold lit
  rw [← pull_pull]
  exact X pull_mono _ F V le_tap ht mpr G hr.pull ht _ trans h

def want I (U : ℝ) (D : Band) (τ : Gal(K/ℚ))  :=
  (T.jet I W branch v 0 τ 2 <| Strip.rect b D U).pull <| lit «T» <| entry <| s.slot τ
def marker s I U :=
  Finset.univ.sup <| want (s := s) «T» I U s.band
theorem cap_marker : (marker «T» s I U).«cap» = (T.mark s I 2 <| Strip.rect b s.band U).«cap» := by
  rw [← cap_pull G Function.const _ rows _
    <| Eventually.of_forall μ _ x by
    use Sum.elim x 0
    rfl]
  simp  [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet s I A U := marker «T» s I U ⊓ taps A U

/-! ## Defect -/

theorem defect_marker : V s.flag v «w» /2 ≤ A → Z U → Priced s v «P» b A U s.band →
    (marker «T» s I U).defect G taps A U ≤ remainder s v A U s.band :=
  by
  intro hA hu h
  let localVal := s.flag v
  apply defect_mono (by
    have auxLemma τ x :
      entry F s.slot τ x = cipher F s.slot τ x +
        (modO _ W hot s v τ * alpha s b x + modO _ W cold s v τ * beta s b x)
    have he i : s.L .. = hot s .. * localVal.α i + cold s v τ * localVal.β i :=
      Flag.coords ..
    change x _ = x _ - S i modO _ _ * x _ +
      (_ * S i localVal.α i * x _ +
       _ * S i localVal.β i * x _)
    simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
       Finset.mul_sum, sub_add_cancel]
    apply Finset.sup_le
    intro τ _
    let j := s.slot τ
    let f := lit «T» <| cipher j
    let g := T.C.row G lit «T» Res alpha G lit «T» G beta s b F P.of W hot s v τ <| P.of
        <| cold s v τ
    refine pull_congr _ (by
      filter_upwards [T.compatible <| hot s v τ, T.compatible <| cold s v τ] with i h1 h2 x
      have lp a : lit «T» a i x = T.literal i _ := rfl
      simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
        auxLemma, map_add, map_mul, h1, h2] : tail i «u» Q x lit «T» _ i x =
            B f g i x) |>.trans_le <|
          pull_add_le _ _ _ |>.trans <| sup_le_sup J J
    apply covers «T» _ hu
    exact le_sup_of_le_left <| Finset.le_sup_of_le F Finset.mem_univ j le_rfl
    exact T.ceil_jet _ _ _ (Strip.le_rect hu |>.mp le_rfl).2
    exact Finset.le_sup_of_le F Finset.mem_univ τ le_rfl : Finset.univ.sup (want «T» I U s.band)
        ≤ taps A U ⊔
      T.requests G lit «T» Res alpha G lit «T» G beta s b I s s.band U) le_rfl |>.trans
  rw [sup_comm, defect, sup_right_idem]
  apply h «T»
  apply covers
  linarith  [hA, localVal |>.w_nonneg]
  exact le_sup_of_le_right le_sup_left
  exact covers «T» _ F sub_nonneg.mpr hA <| le_sup_of_le_right le_sup_right

/-- Target overlap. -/
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ)  :=
  Module.finrank ℚ K * (2 * s.band.len * A + V s.flag v psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log w v.abv discr K - 4 * loss

theorem eventually_gain [IsGalois ℚ K] «P» : V s.flag v «w» /2 ≤ A →
    tail U atTop tail b F ample v.resPrime ∀ {ι} {«u»: Ultrafilter ι} {L: Series «u»}
        («T»: Frame L «P» b) I,
        gain s v A G Marker.loss s «P» ≤ (meet «T» s I A U).«cap» := by
  have auxLemma s v («P» : Prism v.resPrime K)
    {A } (hA : V s.flag v «w» /2 ≤ A) D :
    tail U atTop tail b F ample v.resPrime Priced s v «P» b A U D
  obtain ⟨c⟩ := Clearing.exists_clearing s ..
  obtain ⟨H, discount⟩ : E H ∀ {b }
      {ι } {«u» : Ultrafilter ι} {L : Series «u»}
      («T» : Frame L ..) I {g : Strip b} {D },
      g.High D H →
      (T.envelope c I g).«cap» ≤
        Module.finrank ℚ K * C M 2 g.area M M 2 B c.Z F s.δ v D.width
          + 2 * Real.log w v.abv discr K * D.width
  let : LinearOrder <| K →+* ℂ_[v.resPrime] := IsWellOrder.linearOrder WellOrderingRel
  use eK 2 * P.contacts Finset.univ (ν σ (0,σ)) +
    P.charge 2 Finset.univ (ν σ (0,σ)) c.a
  intro b ι «u» L «T» I g D hg
  rw [Frame.envelope, T.cap_star_joint I (by simp)
    (fun _ _ _ _ => congrArg Prod.snd) (by decide) le_rfl (μ _ _ c.a_ne _) hg]
  simp only [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have he : -Real.log w v.abv discr K ≤
      2 * P.contacts Finset.univ ν σ (0,σ)
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, pow_zero, div_one, Finset.sum_neg_distrib]
  rw [mul_neg]
  exact neg_le_neg <| P.contact_discr 0
  have := D.width_pos
  nlinarith
  obtain ⟨«B», hB, contains⟩ : E «B» Z «B» ∧
    ∀ {b }
      {ι } {«u» : Ultrafilter ι} {L : Series «u»} («T» : Frame L ..) I (g : Strip b),
      T.block I 0 2 F g.tilt «B» ≤ T.envelope c I g
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout 0 c.a c.a_ne 2 <| by decide
  use P.w W branch v 0 1 z, P.w_nonneg ..
  intro b ι «u» L «T» I g
  rw [← T.block_teich I _ _ _ hz hn,
    T.C.star_congr <| T.C.kill_dvd (T.kill_block I F Nat.zero_le _ le_rfl g) hd]
  refine T.C.star_sum _ _ _ |>.trans <| Finset.sup_le μ σ _ J
  apply le_trans _ <| T.le_envelope c I g σ
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I 0 2 g) <| dvd_mul_right ..
  filter_upwards [Design.eventually v.resPrime D _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h] with b hd
  obtain ⟨«R»⟩ := hd
  intro ι «u» L «T» I Y _ _ α β «G» ha hb
  apply (T.savings c «R» ha hb <| contains «T» I R.g).trans
  apply add_le_add G sub_le_sub_right W discount «T» I R.high _ le_rfl |>.trans_eq
  rw [remainder]
  linear_combination Module.finrank ℚ K * R.net
  intro hA
  filter_upwards [auxLemma s v «P» hA s.band, Marker.eventually_active s «P» 2 1 one_pos]
    with U hp ha
  filter_upwards [hp, ha] with b price active
  simp at active
  intro ι «u» L «T» I
  have hd := defect_marker «T» (I := I) hA active.flat.1 price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder] at hd
  rw [gain, meet]
  linear_combination hd

section
omit [NumberField K]
variable {n n' }
def lower {α : Type} : n ∣ n' → ι → (α → ModO K n') →+ α → ModO K n :=
  μ h i AddMonoidHom.pi ν «k» down h i |>.comp <| Pi.evalAddMonoidHom _ «k»
theorem surj_lower α (h : n ∣ n') :
    ∀ᶠ (i : ι) in «u», Function.Surjective <| lower (K := K) (α := α) h i :=
  Eventually.of_forall k surj_reduce h |>.comp_left

theorem lower_modO {α } (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (modO _ <| x ·) = (modO _ <| x ·) := funext k down_modO h i _
end

def mulAll : ℕ → ι → Coord s b →+ Coord s b :=
  μ n i AddMonoidHom.pi ν «k» mulBy n i |>.comp <| Pi.evalAddMonoidHom _ «k»

variable («T» : Frame L «P» b)

/-- Descend to precision fixed from U. -/
theorem descend (hu : Z U)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ M e 2 ∣ v.resPrime.val ^ b.n) :
    ∃ «Q» : BProbe L I k overlapCoords s → ModO K (v.resPrime.val ^ M e 2),
      Q.pull F lower hd = meet «T» s I A U ∧ Q.Ceil U := by
  apply exists_descend F (ceil_finset_sup hu μ _ _ T.ceil_jet I _ 2
      (Strip.le_rect hu |>.mp le_rfl).2 |>.pull hu _: marker .. |>.Ceil U).of_le inf_le_left _
      (k surj_reduce hd |>.comp_left) <| mulAll _
  swap
  intro i x hx
  choose y hy using (down_ker hd i _ <| congrFun hx ·)
  use y, funext hy
  refine le_bot_iff.mp <| pull_mono _ inf_le_left |>.trans J
  simp only [marker, pull_finset_sup]
  apply Finset.sup_le
  intro τ _
  let i := branch v 0 τ
  have he := congrArg (ν q q.pull k entry <| s.slot τ) (by
    rw [T.lit_mulBy, map_natCast, (by
      rw [Nat.cast_pow, pow_mul, T.C.star_congr <| T.C.kill_dvd (T.C.kill_down (T.jet_le I i 2 _) <|
        T.kill_teich_p_pow I _ _ (by
        obtain ⟨onD, hc⟩ := Strip.le_rect   hu |>.mp le_rfl
        apply onD.low hc |>.mono
        rwa [threshold_zero] : Strip.rect .. |>.Low <| e * threshold v.resPrime 0)) <| dvd_of_eq
            (sub_sub_cancel ..).symm |>.trans <|
          sub_dvd_pow_sub_pow ..]
      exact T.C.kill_dvd (T.kill_jet I F Nat.zero_le _ le_rfl _) <| pow_dvd_pow_of_dvd
          (P.xi_def i.1 ▸ P.eta_dvd_xi
        i |>.trans <| sub_dvd_pow_sub_pow ..) 2 : T.C.star (v.resPrime.val ^ M e 2 : )
            (T.jet I i 2 _) = ⊥), pull_bot] : (T.jet I
      .. |>.pull T.lit).pull _ = ⊥)
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le
