-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Mark
import OAI.NumberTheory.Beal.JetBounds.Taper
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}
section
variable (c : Clearing s v P)
variable (T : Frame L P b) (I : Sector)
namespace Frame
def envelope (g : Strip b)  :=
  T.C.star c.a <| T.joint I 2 Finset.univ (fun σ => (0,σ)) g
theorem le_envelope g σ : T.C.star c.a (T.jet I (0,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ <| Finset.le_sup (f := fun σ => T.jet ..) <| Finset.mem_univ _
end Frame
namespace Clearing
/-- The envelope dominates a block profile. -/
theorem contains :
    ∃ B , 0 ≤ B ∧
    ∀ {b }
      {ι } {u : Ultrafilter ι} {L : Series u} (T : Frame L ..) I (g : Strip b),
      T.block I 0 2 (g.tilt B) ≤ T.envelope c I g := by
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout 0 c.a c.a_ne 2 <| by decide
  use P.w (branch v 0 1) z, P.w_nonneg ..
  intro b ι u L T I g
  rw [← T.block_teich I _ _ _ hz hn,
    T.C.star_congr <| T.C.kill_dvd (T.kill_block I (Nat.zero_le _) le_rfl g) hd]
  refine (T.C.star_sum _ _ _).trans <| Finset.sup_le fun σ _ => ?_
  apply le_trans _ <| T.le_envelope c I g σ
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I 0 2 g) <| dvd_mul_right ..

/-- Capacity with the discriminant saving. -/
theorem discount :
    ∃ H ,
    ∀ {b }
      {ι } {u : Ultrafilter ι} {L : Series u}
      (T : Frame L ..) I {g : Strip b} {D },
      g.High D H →
      (T.envelope c I g).cap ≤
        Module.finrank ℚ K * (2*g.area - 2*(c.Z + s.δ v) * D.width)
          + 2 * Real.log (v.abv <| discr K) * D.width := by
  let : LinearOrder <| K →+* ℂ_[v.resPrime] := IsWellOrder.linearOrder WellOrderingRel
  use 2^2 * P.contacts Finset.univ (fun σ => (0,σ)) +
    P.charge 2 Finset.univ (fun σ => (0,σ)) c.a
  intro b ι u L T I g D hg
  rw [Frame.envelope, T.cap_star_joint I (by simp)
    (fun _ _ _ _ => congrArg Prod.snd) (by decide) le_rfl (fun _ _ => c.a_ne _) hg]
  simp only [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have he : -Real.log (v.abv <| discr K) ≤
      2 * P.contacts Finset.univ fun σ => (0,σ)
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, pow_zero, div_one, Finset.sum_neg_distrib]
  rw [mul_neg]
  exact neg_le_neg <| P.contact_discr 0
  have := D.width_pos
  nlinarith
end Clearing
end

section
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}
/-! ## Linear combinations with coefficients -/

namespace Coeff
variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)
/-- Linear combination. -/
def row (x y : R) i  := (C.act x i).comp (f i) + (C.act y i).comp (g i)

omit [∀ i, Finite _] in
theorem row_apply x y i a :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl

variable [∀ i, Finite (X i)] (Q : BProbe L I X)
theorem row_le x y : Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp  [star, pull_pull]
  apply pull_add_le

theorem row_star x y a :
    (C.star a Q).pull (C.row f g x y) = Q.pull (C.row f g (a*x) <| a*y) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y] 
  simp_all [act_apply, row_apply, mul_add, mul_assoc]

theorem row_mod {x y x' y' a } (h : C.star a Q = ⊥) (hx : a ∣ x-x') (hy : a ∣ y-y') :
    Q.pull (C.row f g x y) ≤ Q.pull (C.row f g x' y') := by
  have hb := C.row_le f g Q (x-x') <| y-y'
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot] at hb
  have h : Q.pull (C.row f g x y) ≤ Q.pull (C.row f g (x-x') <| y-y') ⊔
      Q.pull (C.row f g x' y')
  refine (pull_congr _ ?_).trans_le <| pull_add_le _ _ _
  filter_upwards [C.add (x-x') x', C.add (y-y') y'] with i h k z
  simp at h k
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, k, add_mul]
  exact add_add_add_comm ..
  simp_all
end Coeff

namespace Frame
variable (T : Frame L P b)
section Blocks
variable (I) {m : ℕ} {g h : Strip b}
theorem cap_blocks (hm : m ≤ b.shifts) (hle : h ≤ g) :
    (T.block I m 1 g ⊔ T.block I m 2 h).cap = Module.finrank ℚ K * (g.area + h.area) := by
  have hj : 1 ≤ b.n := le_trans (by decide) b.big
  have he := T.block_eq_ker I hm hj g
  simp at he
  rw [T.C.cap_ker_sup he <| (T.block_le _ _ _ _).trans <| T.F_mono I hle, cancel_block,
    T.cap_block I hm hj, T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add]

theorem tilt_block m j g {x } {t } (h : P.AtLeast x t) :
    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t) := by
  by_cases hx : x = 0
  simp_all
  rw [T.block_teich I _ _ (branch v m 1) h.1 hx]
  apply T.block_mono
  apply Strip.le_of_pos
  intro r hr
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _

theorem ceil_block m j {t } (h : g.Ceil t) : (T.block I m j g).Ceil t :=
  (T.ceil_F I g h).of_le <| T.block_le _ _ _ _
end Blocks

/-! ## Band requests -/

variable (α β : ∀ i, Y i →+ T.X i)
/-- Requests on the linear rows of the slots. -/
def requests I (s : Input K) (D : Band) (U : ℝ)  :=
  Finset.univ.sup fun τ =>
    (T.jet I (branch v 0 τ) 2 <| Strip.rect b D U).pull
      <| T.C.row α β (P.of <| hot s v τ) <| P.of <| cold s v τ

variable {D : Band} {A U H B : ℝ} (c : Clearing s v P)
/-- Common argument. -/
def common := T.C.row α β c.z <| c.t₀ + P.xi 0 * c.t₁
theorem cleared (R : Design b D (s.flag v) A U c.Z H B) :
    T.requests α β I s D U ≤
      (T.envelope c I R.g).pull (T.common α β c) := by
  apply Finset.sup_le
  intro τ _
  refine (pull_mono _ (by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) <| by
    intro he
    have := congrArg (P.ev <| branch v 0 τ) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this, Prism.w_pow, c.w]
    exact T.jet_mono I _ _ R.target : T.jet .. ≤ T.C.star ..)).trans <| le_trans ?_ <| pull_mono _
      <| T.le_envelope c I _ <| emb v τ
  rw [common, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I  (Nat.zero_le _) le_rfl _) (c.alpha τ) <| c.beta τ

/-- Supply frame probes on a form up to height t. -/
def Covers (G : BProbe L I Y) (t : ℝ)  := ∀ Q : BProbe .., Q.Ceil t → Q.pull α ≤ G

variable {α β} {G : BProbe L I Y}
variable (R : Design b D (s.flag v) A U c.Z H B)
/-- Extra first-layer request on β. -/
def extra (β : ∀ i, Y i →+ T.X i)  := (T.block I 0 1 R.extra).pull β

/-- Two shorter profiles. -/
def shorter  := T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂
theorem shorter_pull (ha : T.Covers α G <| A+(s.flag v).w/2)
    (hb : T.Covers β G <| A-(s.flag v).w/2) :
    (T.shorter c R).pull (T.common α β c) ≤ T.extra c R β ⊔ G := by
  unfold shorter  
  refine (T.C.row_le _ _ _ _ _).trans <| sup_le ?_ ?_
  apply le_sup_of_le_right
  apply ha
  refine ((T.ceil_block I 0 2 R.alpha).of_le <| T.tilt_block I _ _ _ ⟨c.teich, fun _ i => (c.w
    i).ge⟩).of_le <| T.C.star_mono _ ?_
  exact sup_le (T.block_one_le_two _ _ _) <| T.block_mono I _ _ R.order
  apply (pull_mono _ <| T.C.star_add _ _ _).trans
  have hk := T.kill_block I (Nat.zero_le _) (by decide : 1 ≤ 2) R.h₁
  simp at hk
  rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ <| P.xi 0, hk, bot_sup_eq, T.cancel_block]
  apply sup_le _ <| le_sup_of_le_left <| pull_mono _
    <| (T.tilt_block I _ _ _ c.deriv).trans <| T.block_mono I _ _ R.deriv
  rw [Coeff.star_sup, pull_sup]
  apply sup_le_sup
  exact pull_mono _ <| (T.tilt_block I _ _ _ c.value).trans <| T.block_mono I _ _ R.beta₁
  exact hb _ <| (T.ceil_block I _ _ R.beta₂).of_le <| T.tilt_block I _ _ _ c.value

theorem savings (ha : T.Covers α G <| A+(s.flag v).w/2)
    (hb : T.Covers β G <| A-(s.flag v).w/2) (h : T.block I 0 2 (R.g.tilt B) ≤ T.envelope c I R.g) :
    (T.requests α β I s D U).defect G ≤
      (T.envelope c I R.g).cap - Module.finrank ℚ K * (R.h₁.area + R.h₂.area)
       + Module.finrank ℚ K * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.extra c R β ⊔ G) _).trans <| add_le_add ?_ ?_
  refine (defect_mono (T.cleared α β c R)
    <| T.shorter_pull c R ha hb).trans <| (defect_pull_le ..).trans ?_
  rw [shorter, defect_of_ge, T.cap_blocks I (Nat.zero_le _) R.order]
  refine (sup_le ?_ ?_).trans h
  exact (T.block_one_le_two _ _ _).trans <| T.block_mono I _ _ R.shorter
  exact T.block_mono I _ _ <| R.order.trans R.shorter
  have hj : 1 ≤ b.n := le_trans (by decide) b.big
  rw [defect, sup_right_idem]
  refine (defect_mono le_rfl <| hb _ <| T.ceil_block I 0 1 R.cold).trans <| (defect_pull_le
    ..).trans ?_
  rw [defect_of_ge <| T.block_mono I _ _ R.free_le, T.cap_block I (Nat.zero_le _) hj,
    T.cap_block I (Nat.zero_le _) hj, Nat.cast_one, one_mul, one_mul, mul_sub]
end Frame

/-! ## Net band price -/

/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder (s : Input K) (v : FinPlace K) (A U : ℝ) (D : Band)  :=
  Module.finrank ℚ K * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + 2 * Real.log (v.abv <| discr K) * D.width

/-- Condition for a budget, uniformly in the frame. -/
def Priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band)  :=
  ∀ {ι } {u } {L : Series u} (T : Frame L P b)
    {I } {Y : ι → Type} [∀ i, AddCommGroup <| Y i] [∀ i, Finite <| Y i]
    {α β } {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.requests α β I s D U).defect G ≤ remainder s v A U D

theorem eventually_priced s v (P : Prism v.resPrime K)
    {A } (hA : (s.flag v).w/2 ≤ A) D :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, Priced s v P b A U D := by
  obtain ⟨c⟩ := Clearing.exists_clearing s ..
  obtain ⟨H, discount⟩ := c.discount
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h] with b hd
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  apply (T.savings c R ha hb <| contains T I R.g).trans
  apply (add_le_add (sub_le_sub_right (discount T I R.high) _) le_rfl).trans_eq
  rw [remainder]
  linear_combination Module.finrank ℚ K * R.net
end

namespace FlagOverlap
open ScaledModel (overlapCoords)
variable {I : Sector} {A U : ℝ}
/-! ## Coordinates and taps -/

abbrev Coord (s : Input K) (b : Budget v.resPrime) := overlapCoords s → b.alphabet K
def entry (r : s.Rows) : Coord s b →+ b.alphabet K := Pi.evalAddMonoidHom _ <| .inl r
def rows : Coord s b →+ s.Rows → b.alphabet K := AddMonoidHom.pi entry
def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, f i * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha s (b : Budget v.resPrime) : Coord s b →+ b.alphabet K := flag (s.flag v).α
abbrev beta s (b : Budget v.resPrime) : Coord s b →+ b.alphabet K := flag (s.flag v).β
theorem slot_eq τ x :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (hot s v τ) * alpha s b x + modO _ (cold s v τ) * beta s b x) := by
  have he i : s.L .. = hot s .. * (s.flag v).α i + cold s v τ * (s.flag v).β i :=
    Flag.coords ..
  change x _ = x _ - ∑ i, modO _ _ * x _ +
    (_ * ∑ i, (s.flag v).α i * x _ +
     _ * ∑ i, (s.flag v).β i * x _)
  simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
     Finset.mul_sum, sub_add_cancel]

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I fun _ => Coord s b :=
  (tap t).pull fun _ => f
def taps (A U : ℝ) : BProbe L I fun _ => Coord s b :=
  Finset.univ.sup (fun r => listen U <| cipher r) ⊔
  (listen (A + (s.flag v).w/2) (alpha ..) ⊔ listen (A - (s.flag v).w/2) (beta ..))

/-! ## Markers -/

variable (T : Frame L P b)
def lit (f : Coord s b →+ b.alphabet K) i  := (T.lit i).comp f
theorem covers {Q : BProbe L I fun _ => Coord s b} f {t } (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    T.Covers (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ <| (le_tap ht).mpr <| hr.pull ht _).trans h

def want I (U : ℝ) (D : Band) (τ : Gal(K/ℚ))  :=
  (T.jet I (branch v 0 τ) 2 <| Strip.rect b D U).pull <| lit T <| entry <| s.slot τ
def marker s I U :=
  Finset.univ.sup <| want (s := s) T I U s.band
theorem cap_marker : (marker T s I U).cap = (T.mark s I 2 <| Strip.rect b s.band U).cap := by
  rw [← cap_pull (fun _ => rows) _
    <| Eventually.of_forall fun _ x => by
    use Sum.elim x 0
    rfl]
  simp  [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet s I A U := marker T s I U ⊓ taps A U

/-! ## Defect -/

theorem supply_slot (hu : 0 ≤ U) D :
    Finset.univ.sup (want T I U D) ≤ taps A U ⊔
      T.requests (lit T <| alpha ..) (lit T <| beta s b) I s D U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T <| cipher j
  let g := T.C.row (lit T <| alpha ..) (lit T <| beta s b) (P.of <| hot s v τ) <| P.of <| cold s v τ
  refine (pull_congr _ (by
    filter_upwards [T.compatible <| hot s v τ, T.compatible <| cold s v τ] with i h1 h2 x
    have lp a : lit T a i x = T.literal i _ := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2] : ∀ᶠ i in u, ∀ x, lit T _ i x = (f+g) i x)).trans_le <|
        (pull_add_le _ _ _).trans <| sup_le_sup ?_ ?_
  apply covers T _ hu
  exact le_sup_of_le_left <| Finset.le_sup_of_le (Finset.mem_univ j) le_rfl
  exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : Priced s v P b A U s.band) :
    (marker T s I U).defect (taps A U) ≤ remainder s v A U s.band := by
  apply (defect_mono (supply_slot T  hu s.band) le_rfl).trans
  rw [sup_comm, defect, sup_right_idem]
  apply h T
  apply covers
  linarith  [hA, (s.flag v).w_nonneg]
  exact le_sup_of_le_right le_sup_left
  exact covers T _ (sub_nonneg.mpr hA) <| le_sup_of_le_right le_sup_right

/-- Target overlap. -/
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ)  :=
  Module.finrank ℚ K * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log (v.abv <| discr K) - 4 * loss

theorem eventually_gain [IsGalois ℚ K] P
    (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι } {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) I,
        gain s v A (Marker.loss s P) ≤ (meet T s I A U).cap := by
  filter_upwards [eventually_priced s v P hA s.band, Marker.eventually_active s P 2 1 one_pos]
    with U hp ha
  filter_upwards [hp, ha] with b price active
  simp at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.flat.1 price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder] at hd
  rw [gain, meet]
  linear_combination hd


section
omit [NumberField K]
def lower {n n' } {α : Type} (h : n ∣ n') (i : ι) : (α → ModO K n') →+ α → ModO K n :=
  AddMonoidHom.pi fun k => (down h i).comp <| Pi.evalAddMonoidHom _ k
theorem surj_lower {n n' } α (h : n ∣ n') :
    ∀ᶠ (i : ι) in u, Function.Surjective <| lower (K := K) (α := α) h i :=
  Eventually.of_forall fun _ => (surj_reduce h).comp_left

theorem lower_modO {n n' } {α } (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (fun k => modO _ <| x k) = fun k => modO _ <| x k := funext fun _ => down_modO h i _
end

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi fun k => (mulBy n i).comp <| Pi.evalAddMonoidHom _ k

variable (T : Frame L P b)
theorem kill_jet {i } (hi : i.1 ≤ b.shifts)
    {g } {e : ℕ} (hl : g.Low <| e * threshold v.resPrime i.1) :
    T.C.star (v.resPrime.val ^ (e*2) : ) (T.jet I i 2 g) = ⊥ := by
  rw [Nat.cast_pow, pow_mul, T.C.star_congr <| T.C.kill_dvd (T.C.kill_down (T.jet_le I i 2 g) <|
    T.kill_teich_p_pow I _ _ hl) <| (dvd_of_eq (sub_sub_cancel ..).symm).trans <|
      sub_dvd_pow_sub_pow ..]
  exact T.C.kill_dvd (T.kill_jet I hi le_rfl g) <| pow_dvd_pow_of_dvd ((P.xi_def i.1 ▸ P.eta_dvd_xi
    i).trans <| sub_dvd_pow_sub_pow ..) 2

/-- Descend to precision fixed from U. -/
theorem descend (hu : 0 ≤ U)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2)),
      Q.pull (lower hd) = meet T s I A U ∧ Q.Ceil U := by
  apply exists_descend ((ceil_finset_sup hu fun _ _ =>
      (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _ : (marker ..).Ceil U).of_le
        inf_le_left) _ (fun _ => (surj_reduce hd).comp_left) <| mulAll _
  swap
  intro i x hx
  choose y hy using fun k => down_ker hd i _ <| congrFun hx k
  use y, funext hy
  refine le_bot_iff.mp <| (pull_mono _ inf_le_left).trans ?_
  simp only [marker, pull_finset_sup]
  apply Finset.sup_le
  intro τ _
  let i := branch v 0 τ
  have he := congrArg (fun q => q.pull fun _ => entry <| s.slot τ) (by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (Nat.zero_le _) (by
    obtain ⟨onD, hc⟩ := (Strip.le_rect   hu).mp le_rfl
    apply (onD.low hc).mono
    rwa [threshold_zero] : (Strip.rect ..).Low <| e * threshold v.resPrime 0), pull_bot] : ((T.jet I
      ..).pull T.lit).pull _ = ⊥)
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le
end FlagOverlap
end OAI.NumberTheory.Beal.Jets
