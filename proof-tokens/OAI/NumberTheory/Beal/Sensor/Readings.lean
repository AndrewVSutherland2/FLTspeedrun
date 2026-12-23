-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Bracket
import OAI.NumberTheory.Beal.Sensor.Listening
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

/-!
# Readings for the sensor argument

We work in a concrete run of the sensor rig at zoom. The actual
transcript will consist of a *base* (the rig taps) and one reading
per sensor through the full profile (of that sensor's power leg).
Here we write this reading in sector pieces; it hears through the
focused profile on each piece. We also introduce readings on
individual inputs through other profiles, for comparison.

-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J» D N} {«P» : Mux K A «J» D N} {v κ L}
  {«S» : Schedule «P» v κ} {«T»} («R» : S.Run «T» L)

/-! ## Conventions -/

/-- Assignments of all noise variables. -/
abbrev Random («k» : L.ι) := P.Noise → Seed F R.b «k».1

/-- Assignments of all variables. -/
abbrev Data «k» := («J» → «X») × R.Random «k»
abbrev onPage (_R : S.Run «T» L) (_ : L.ι) := A
abbrev atom («u» : P.Noise) («k» : L.ι) : Env <| Seed <| R.b «k».1 := Env.atom «u».2.2.val _
abbrev pageEnv [Fintype «J»] («k» : L.ι) : Env <| «J» → «X» := Env.pi k R.onPage «k»
section
variable [Fintype D]
abbrev seedEnv «k» : Env <| R.Random «k» := Env.pi (R.atom · «k»)
abbrev env [Fintype «J»] «k» : Env <| R.Data «k» := R.pageEnv «k» |>.prod <| R.seedEnv «k»
end

/-- The focus for a piece. -/
abbrev focus («P» : Mux K A «J» D N) i (a : P.Piece i) : Cut :=
  .«mk» _ a <| P.win i |>.cut.partition_parts.le a.property

/-! ## The sum to be transmitted -/

/-- Factor divided out of each sensor polynomial. -/
def gauge : S.Run «T» L → D → L.I → L.B :=
  names _R i «k» L.lab «k» |>.lab.scl <| P.floorScore S.h «T» i / L.b «k»
def phase i (t : P.Term i) («k» : L.I)  := R.z «k» i t / R.gauge i «k»
section
variable (i : D)
def sigCoeff (j : Fin N) «k»  := L.red «k» <| R.phase i (j.castSucc, none) «k».1

/-- Signal on one page. -/
def sig «k» (x : «X»)  :=
  if R.live then L.glob «k» <| P.win i |>.x x else 0
def noiseCoeff i j a «k»  :=
  L.red «k» W R.phase i (j, some a) «k».1 * L.glob «k» V P.win i d

/-- Noise from one letter. -/
def noise «k» (x : Seed <| R.b «k».1) : L.R «k» := L.red «k» <| R.σ <| Seed.value R.F x
def sigMix «k» (x : «J» → «X»)  :=
  S j R.sigCoeff i j «k» * R.sig i «k» F x G P.page i j
def noiseMix i (a : P.Piece i) «k» (x : R.Random «k»)  :=
  S j R.noiseCoeff i j a «k» * R.noise «k» (x receipt i j a)
def mix «k» (x : R.Data «k»)  := R.sigMix i «k» x.1 + S a R.noiseMix i a «k» x.2
end

/-! ## Pages -/

section
variable [Finite «X»] [Nonempty «X»] [Fintype D] [Fintype «J»]
def bare (s : «J») : Read L.series R.onPage := (if R.live then P.tap s else 0).read ..

/-- Collection on a page, before raising. -/
def pageRead (f : D → Fin N → ℝ → ℝ) (s : «J»)  :=
  R.bare s ⊔
    Finset.univ.sup ν i Finset.univ.sup ν j if P.page i j = s then (L.view V P.win i cut .id 0
        <| f i j).read <| R.sig i
      else ⊥

/-- Shifted bare readings. -/
def pageBase : Read L.series R.pageEnv := Read.pi ν s R.bare s |>.raise <| S.raiseBy «T» s

/-- Pages to bracket. -/
def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi ν s R.pageRead G S.depth «T» lower s |>.raise <| S.raiseBy «T» s

/-! ## Noise readings -/

/-- Profile heard on a particular noise input when requesting a given output profile. -/
def ear (_R : S.Run «T» L) «u» f :=
  listen W P.level S.h «T» «u» (S.curve «T» «u».1 «u».2.2 |>.slope «u».2.1) f
def noiseRead «u» (f : ℝ → ℝ) : Read L.series <| R.atom «u» :=
  (L.win «u».2.2.val .id 0 <| R.ear «u» f).read R.noise
def noiseBase : Read L.series R.seedEnv :=
  Read.pi (Read.raise ⊥ <| P.level S.h «T» ·)
def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi ν «u» X R.noiseRead «u» F f «u» raise <| P.level S.h «T» «u»
def extraMode (_R: S.Run «T» L) («u» : P.Noise) : ℝ → ℝ := S.curve «T» «u».1 «u».2.2 |>.comp «u».2.1
def winMode (_R : S.Run «T» L) («u» : P.Noise) : ℝ → ℝ := S.curve «T» «u».1 «u».2.2 |>.full

/-! ## Combined readings -/

def base : Read L.series R.env := R.pageBase.prod R.noiseBase

/-- One sensor, sending the given profiles. -/
def send i (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup ν a (L.view W focus «P» i a .id 0 <| f a).read <| R.mix i
def transcript (f : Q i P.Piece i → ℝ → ℝ)  :=
  R.base ⊔ Finset.univ.sup ν i R.send i <| f i
def full (_R : S.Run «T» L) i (a : P.Piece i) : ℝ → ℝ := S.curve «T» i a |>.full
def «cap» (_R : S.Run «T» L) i (a : P.Piece i) : ℝ → ℝ := S.curve «T» i a |>.«cap»

/-- Full transcript plus complementary readings (excluding the paying pieces). -/
def padded  := R.transcript R.full ⊔ V R.noises R.extraMode right R.pageEnv

/-- Side information on pages: the full profile on the signal mix. -/
def side : Read L.series R.pageEnv :=
  Finset.univ.sup ν i Finset.univ.sup ν a (L.view W focus «P» i a .id 0 <| R.full i a).read
      <| R.sigMix i
end

/-! ## Valuations, typing, level bounds. -/

section -- Phase
variable (i : D) (t «k»)
theorem gauge_ne : R.gauge i «k» ≠ 0 := L.lab «k» |>.lab.scl_ne_zero _
theorem av_gauge: V L.lab «k» av G R.gauge i «k» = Real.exp (-(P.floorScore S.h «T» i / L.b «k»)) :=
  L.lab «k» |>.lab.av_scl _
def gap (_R : S.Run «T» L) i t := P.score S.h «T» S.δ S.β i t - P.floorScore S.h «T» i
theorem av_phase : V L.lab «k» av W R.phase i t «k» = Real.exp (-(R.gap i t / L.b «k»)) := by
  rw [phase, map_div₀, R.av, R.av_gauge, ← Real.exp_sub, gap, sub_div, neg_sub']

theorem phase_O : R.phase i t «k» ∈ V L.lab «k» O := by
  apply L.lab «k» |>.mem_O_of_lt
  rw [av_phase, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos F sub_pos.mpr Res R.ok.score_gt <| L.b_pos «k»

theorem val_phase : L.Val (ν j L.red j <| R.phase i t j.1) <| R.gap i t := by
  refine ⟨_, .of_forall ν «k» mk Res R.phase_O J, .of_forall k rfl, J⟩
  exact ne_zero_of_map <| R.av_phase .. |>.trans_ne V Real.exp_pos _ ne'
  apply tendsto_const_nhds.congr
  intro «k»
  rw [av_phase, Real.log_exp, neg_neg, mul_div_cancel₀ _ V L.b_pos «k» ne']

theorem val_sigCoeff j : L.Val G R.sigCoeff i j <| S.port «T» i |>.slope j := by
  simpa  [gap, score, add_sub_assoc] using! R.val_phase ..

theorem val_noiseCoeff j a :
    L.Val W R.noiseCoeff i j a <| S.curve «T» i a |>.slope j := (by
    simp [curve, Mux.curve, γ, gap, score, add_assoc] : (S.curve «T» i a).slope j = R.gap i (j, some
      a) + V P.win i slope v κ) ▸ (R.val_phase ..).mul <| L.val_glob V P.win i ne

theorem sig_typed : tail j L.U A.Typed (P.win i).cut.I <| R.sig i j := by
  refine .of_forall fun j x y h => J
  rw [sig, sig, P.win i |>.typed h]

section
variable [Fintype «J»]
theorem sigMix_typed :
    tail j L.U V R.pageEnv j Typed (P.win i).cut.I <| R.sigMix i j := by
  filter_upwards [R.sig_typed i] with j h
  exact names x y e Finset.sum_congr rfl μ n _ congrArg _ <| h <| e _

theorem mix_typed [Fintype D] :
    tail j L.U V R.env j Typed (P.win i).cut.I <| R.mix i j := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [mix, h e.1]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro n _
  rw [e.2 _ (focus «P» i a).le]
end

include «R»
theorem raise_nonneg s : Z S.raiseBy «T» s :=
  X mul_pos F P.off_pos _ G mul_pos S.pos R.ok.t_pos le

omit [NumberField K] «R» in
theorem at_slot j : S.raiseBy «T» G P.page i j = X S.port «T» i level j := by
  rw [raiseBy, P.page_off]
  rfl

theorem level_nonneg «u» : Z P.level S.h «T» «u» := R.ok.curve .. |>.level «u».2.1
theorem radial_full a : Radial 0 <| R.full i a := R.ok.curve .. |>.radial_full
theorem radial_cap a : Radial 0 <| R.cap i a := R.ok.curve .. |>.radial_cap
theorem radial_extra «u» : Radial 0 <| R.extraMode «u» :=
  R.ok.curve .. |>.radial_comp «u».2.1
theorem radial_win «u» : Radial 0 <| R.winMode «u» := R.radial_full ..
theorem radial_ear «u» {f } : Radial 0 f → Radial 0 G R.ear «u» f :=
  radial_listen F R.level_nonneg «u» <| R.ok.curve .. |>.slope _
end -- Phase

open World
/-! ## Relating page readings to hearing the combined signal through the cap. -/

section
variable {«W» : World L.series} {I} {p : Probe L.series I L.R}
    {x y}

theorem has_add_left (hx : W.Has p x) : W.Has p B x y ↔ W.Has p y :=
  by
  constructor
  intro h
  simpa using h.sub hx
  exact hx.add
theorem has_add_right (hy : W.Has p y) : W.Has p B x y ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]

/-- Isolate a term by subtraction. -/
theorem has_of_sum {ι : Type} [Fintype ι] j {f : ι → W.Val L.R} (hs : W.Has p <| S i f i)
    (hf : ∀ i ≠ j, W.Has p <| f i) : W.Has p <| f j := by
  rw [← Finset.add_sum_erase _ _ <| Finset.mem_univ j] at hs
  exact (has_add_right <| has_sum μ i hi hf i (Finset.mem_erase.mp hi).1).mp hs
end

/-! ## Pages -/

section
variable («W» : World L.series)
section
variable (x : W.Val k «J» → «X») (i : D)
def sIn (j : Fin N) : W.Val L.R :=
  μ «k» «w» R.sig i «k» <| x «k» «w» <| P.page i j
def sOut (j : Fin N) : W.Val L.R :=
  μ «k» «w» R.sigCoeff i j «k» * R.sIn «W» x i j «k» «w»
def sMix : W.Val L.R := μ «k» «w» R.sigMix i «k» <| x «k» «w»
end

variable {«W» x}
theorem sMix_eq i : R.sMix «W» x i = S j R.sOut «W» x i j := by
  funext
  simp [sMix, sOut, sIn, sigMix]

variable [Finite «X»] [Nonempty «X»] [Fintype «J»]
theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      Q s (W.shift <| -up G S.raiseBy «T» s).Sees F R.bare s μ «k» «w» x «k» «w» s := by
  rw [pageBase, sees_pi]
  exact forall_congr' k sees_raise <| R.raise_nonneg _

theorem sIn_tap (hx : W.Sees R.pageBase x) i j :
    W.Typed (P.win i).cut.I (R.sIn «W» x i j) ∧
    W.At (up <| S.port «T» i |>.level j) (R.sIn «W» x i j) := by
  use assigns_pi.mp hx.assigns _ |>.typed <| R.sig_typed i
  have h : W.shift _ |>.At .. :=
    (R.sees_pageBase.mp hx <| P.page i j).assigns.zero.map <| R.sig i
  rwa [shift_at, sub_neg_eq_add, zero_add, at_slot] at h

variable [Profiles]
def channel : S.Run «T» L → Bool → D → Fin N → ℝ → ℝ :=
  names _R lower i S.port «T» i |>.channel W S.curve «T» i F P.core i lower

variable [Fintype D]
theorem sees_pages lower :
    W.Sees F R.pages lower x ↔ W.Sees R.pageBase x ∧
      R i j W.Has (L.view V P.win i cut .id 0 <| R.channel lower i j) <| R.sOut «W» x i j := by
  have auxLemma (hx : W.Sees R.pageBase x) lower i j :
    W.Has (L.view V P.win i cut .id 0 <| R.channel lower i j) (R.sOut «W» x i j) ↔
      (W.shift <| -up G S.raiseBy «T» G P.page i j).Has
        (L.view V P.win i cut .id 0 <| S.depth «T» lower i j) (R.sIn «W» x i j)
  rw [at_slot]
  exact has_mul_iff (S.port .. |>.radial_channel _ _ <| R.ok.curve ..)
    (R.ok.port i |>.level j) Res R.val_sigCoeff (R.sIn_tap hx ..).1 (R.sIn_tap hx ..).2
  rw [pages, sees_pi]
  simp only [sees_raise <| R.raise_nonneg _, pageRead, sees_sup,
    sees_finset_sup, Finset.mem_univ, forall_true_left]
  constructor
  intro h
  have hb := R.sees_pageBase.mpr (h · |>.1)
  use hb, μ i j auxLemma hb .. |>.mpr J
  have hh := (h <| P.page i j).2.2 i |>.2 j
  rw [ite_eq_left rfl, sees_read <| R.sig_typed i] at hh
  exact hh.2
  rintro ⟨hb, hh⟩ s
  have h := R.sees_pageBase.mp hb s
  use h, h.assigns, ν i mk h.assigns ν j J
  split
  subst s
  exact V sees_read F R.sig_typed i mpr mk h.assigns auxLemma hb .. |>.mp <| hh ..
  exact sees_bot.mpr h.assigns
end

/-! ## Noise readings and recovery. -/

section -- Noises
variable («W» : World L.series)
section
variable (x : W.Val R.Random)
def nIn («u» : P.Noise) : W.Val L.R := μ «k» «w» R.noise «k» <| x «k» «w» «u»
def nOut i (a : P.Piece i) (j : Fin <| u N) : W.Val L.R :=
  μ «k» «w» R.noiseCoeff i j a «k» * R.nIn «W» x ⟨i,j,a⟩ «k» «w»
def nBlock i (a : P.Piece i)  := S j R.nOut «W» x i a j
def nMix (i : D)  := S a R.nBlock «W» x i a
end

variable {«W» x} [Fintype D]
theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      Q «u» (W.shift <| -up W P.level S.h «T» «u»).Assigns F R.atom «u» μ «k» «w» x «k» «w» «u»:= by
  rw [noiseBase, sees_pi]
  exact forall_congr' k V sees_raise F R.level_nonneg _ trans sees_bot

section
variable (hx : W.Sees R.noiseBase x)
include hx
theorem nIn_tap «u» :
    W.Typed «u».2.2.val W R.nIn «W» x «u» ∧ W.At F up W P.level S.h «T» «u» W R.nIn «W» x «u» := by
  use assigns_pi.mp hx.assigns «u» |>.typed <| etype
  have h : W.shift _ |>.At .. := R.sees_noiseBase.mp hx «u» |>.zero.map R.noise
  rwa [shift_at, sub_neg_eq_add, zero_add] at h

/-- Other pieces are invisible. -/
theorem apart_block i
    a b (hne : b ≠ a) f :
    W.Has (L.view W focus «P» i a .id 0 f) <| R.nBlock «W» x i b := by
  refine has_sum μ j _ has_auto_apart J J (focus «P» i b).le <| P.win
    i |>.cut.partition_parts.apart a.property b.property
      ν h hne <| Subtype.ext h.symm
  exact (R.nIn_tap hx _).1.map _
  simp
  exact hx.assigns.zero.map μ «k» y R.noiseCoeff .. * R.noise «k» F y _
end

variable [Profiles]
section
variable (hx : W.Sees R.noiseBase x)
include hx
/-- All noise terms through the cap are automatic. -/
theorem auto_cap i a :
    W.Has (L.view W focus «P» i a .id 0 <| R.cap i a) <| R.nMix «W» x i := by
  apply has_sum
  intro b _
  by_cases h : b = a
  subst b
  exact has_sum μ j _ has_mul_auto Res R.radial_cap F R.level_nonneg _ Res R.val_noiseCoeff
      F (R.nIn_tap hx _).1.mono (focus ..).le
      (R.nIn_tap hx _).2 μ r _ S.curve .. |>.listen_cap ..
  exact R.apart_block hx _ _ _ h _

def ear_iff i a j
    {f } (hf : Radial 0 f) :=
  has_mul_iff (c := focus «P» i a) hf (R.level_nonneg receipt i j a) W R.val_noiseCoeff i j a
    F (R.nIn_tap hx receipt i j a).1.mono (focus «P» i a).le (R.nIn_tap hx receipt i j a).2 |>.trans
      <| has_piece_iff <| shift_typed.mpr (R.nIn_tap hx receipt i j a).1
end

/-- Recover full individual noise readings by supplementing the mix with
the complementary readings. -/
theorem noise_recover : W.Sees F R.noises R.extraMode x → (R i a W.Has (L.view
    W focus «P» i a .id 0 <| R.full i a) <| R.nMix «W» x i) → W.Sees F R.noises R.winMode x :=
  by
  have auxLemma {f } (hf : Q «u» Radial 0 <| f «u») :
    W.Sees F R.noises f x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view W focus «P» i a .id 0 <| f receipt i j a) <| R.nOut «W» x i a j
  rw [noises, sees_pi]
  simp only [sees_raise <| R.level_nonneg _, noiseRead, sees_read etype]
  constructor
  intro h
  have hb := R.sees_noiseBase.mpr (h · |>.1)
  use hb, names i a j (R.ear_iff hb _ _ _ <| hf _).mpr (h _).2
  rintro ⟨hb, h⟩ ⟨i,j,a⟩
  use R.sees_noiseBase.mp hb _
  exact (R.ear_iff hb i a j <| hf _).mp <| h ..
  intro hx hs
  obtain ⟨hb, h⟩ := auxLemma R.radial_extra |>.mp hx
  refine auxLemma R.radial_win |>.mpr mk hb names i a j J
  have hc := R.ok.curve i a

  let c := S.curve «T» i a
  -- Hear through full = pay ∪ comp.
  have e : R.winMode ⟨i,j,a⟩ = ν r max G c.pay j r <| c.comp j r :=
    funext k c.max_pay_comp .. |>.symm
  let localVal := hc.radial_pay j
  rw [e, ← L.view_sup localVal <| hc.radial_comp j, has_sup]
  refine mk J h i a j
  -- Through pay, isolate this term of the sum, since the others are
  -- available from their complementary readings.
  refine has_of_sum j ((has_of_sum a G hs i a (μ _ hne R.apart_block hb _ _ _ hne _)).mono
      <| L.view_mono localVal hc.radial_full
    μ r _ c.pay_le_full j r) J
  exact μ «k» hne h i a «k» |>.mono
    <| L.view_mono localVal F hc.radial_comp «k» μ r _ c.pay_le_comp hne.symm r
end -- Noises

/-! ## The combined transmission and its recovery bounds. -/

variable [Fintype «J»] [Fintype D] [Finite «X»] [Nonempty «X»]
  {«W» : World L.series} {z}
theorem sees_transcript f :
    W.Sees F R.transcript f z ↔
      W.Sees R.pageBase (μ «k» «w» z «k» «w» |>.1) ∧
      W.Sees R.noiseBase (μ «k» «w» z «k» «w» |>.2) ∧
      R i a W.Has (L.view W focus «P» i a .id 0 <| f i a)
        <| R.sMix «W» (μ «k» «w» z «k» «w» |>.1) i + R.nMix «W» (μ «k» «w» z «k» «w» |>.2) i := by
  have he i :
      (μ «k» «w» R.mix i «k» <| z «k» «w») =
      R.sMix «W» (μ «k» «w» z «k» «w» |>.1) i + R.nMix «W» (μ «k» «w» z «k» «w» |>.2) i
  funext
  simp [mix, nMix, nBlock, sMix, nIn, nOut, noiseMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  apply and_congr_right
  intro h
  simp only [send, sees_finset_sup, sees_read <| R.mix_typed _, he, h.assigns,
    Finset.mem_univ, forall_true_left, true_and]

variable [Profiles]
/-- Sending through the cap costs at most the upper pages plus noise base. -/
theorem cap_upper : R.transcript R.cap ≤ V R.pages false prod R.noiseBase := by
  intro «W» z hz
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  -- The separate upper slot readings suffice to hear the signal through the cap.
  obtain ⟨hb, hs⟩ := R.sees_pages false |>.mp hx
  refine R.sees_transcript _ |>.mpr receipt hb hy μ i a World.Has.add J <| R.auto_cap hy ..
  rw [sMix_eq]
  apply has_sum
  intro j _
  by_cases ha : a = P.core i
  subst a
  specialize hs i j
  assumption
  exact has_mul_auto Res R.radial_cap (R.ok.port i |>.level j)
    Res R.val_sigCoeff (R.sIn_tap hb ..).1 (R.sIn_tap hb ..).2
    μ r hr listen_eq_zero.mpr <| R.ok.exterior i j ha r hr

/-- The cap suffices to recover the lower slot readings on each page. -/
theorem pages_lower : V R.pages true left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr names «W» z hz sees_left.mpr mk hz.assigns J
  obtain ⟨hb, hy, h⟩ := R.sees_transcript _ |>.mp hz
  refine R.sees_pages true |>.mpr mk hb μ i j J
  have hc := R.ok.curve i <| P.core i
  have hs := (has_add_right <| R.auto_cap hy ..).mp
    <| h .. |>.mono <| L.view_mono hc.radial_cap hc.radial_full
      μ r _ S.curve .. |>.cap_le_full r
  rw [sMix_eq] at hs
  have hrad := S.port «T» i |>.radial_channel true j hc
  -- At the lower channel profile all but one summand are automatic.
  refine has_of_sum j F hs.mono J J
  exact L.view_mono hrad hc.radial_cap k S.port .. |>.channel_le true j hc
  exact μ «k» hne has_mul_auto hrad (R.ok.port i |>.level «k»)
    Res R.val_sigCoeff (R.sIn_tap hb ..).1 (R.sIn_tap hb ..).2
    k R.ok.port i |>.listen_other j hne

theorem padded_lower : V R.pages true cost + V R.noises R.winMode cost ≤ R.padded.cost :=
  Read.cost_decouple' F R.pages_lower.trans le_sup_left R.side (by
  refine Read.le_iff.mpr names «W» z hz sees_right.mpr mk hz.assigns J
  rw [padded, sees_sup, sees_sup, R.sees_transcript, sees_right, sees_left] at hz
  have hs := hz.2.2
  simp only [side, sees_finset_sup, sees_read <| R.sigMix_typed _, hs.assigns, true_and,
    Finset.mem_univ, forall_true_left] at hs
  exact R.noise_recover hz.1.2.2 μ i a V has_add_left Res hs mp <| hz.1.1.2.2 .. :
      V R.noises R.winMode right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv)
