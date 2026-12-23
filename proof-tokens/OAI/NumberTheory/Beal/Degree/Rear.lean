-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Segre.Roof
import OAI.NumberTheory.Beal.Degree.Transfer
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics Real Filter Cone
open scoped Topology BigOperators
variable {«B»} [Field «B»] [CharZero «B»] {p}
/-- Bounds needed on zoom and metric exponent. -/
def Rate {Ω : Type} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) (b : Ω → ℝ)  :=
  Tendsto b «u» atTop ∧
    E «C» tail ω «u» b ω * -log (L ω |>.av p.val) ≤ «C»

/-- The flattened index ultrafilter. -/
abbrev flat «B» {Ω : Type} («u» : Ultrafilter Ω)  :=
  u.bind ν ω LocalModel.U «B» |>.map <| Prod.mk ω

section determinant
variable {«J» I : Type} [Fintype «J»]
  {Ω : Type} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) (b : Ω → ℝ)
/-- Price of fresh single input with powers at the lines j, scores s j before
division by zoom. Includes the floor tap. -/
def oneCost : Sector → Plane → («J» → Plane) → («J» → ℝ) → Asymptotic G flat «B» «u» :=
  fun «S» d h s => Asymptotic.mk _ ν z let l := L z.1
    let line j := Leg.power l.lab <| l.lab.scl (s j / b z.1) • l.lift z.2
    Body.tap l.lab d id + S j V line j atSite F h j |>.cost <| Env.atom «S» _

def Exposed [DecidableEq «J»] («S» : Sector) (d : Plane) (h : «J» → Plane) (s a : «J» → ℝ)  :=
  Q j E f HasDerivAt f (-a j) 0 ∧ tail t F 𝓝 0 oneCost «u» L b «S» d h B s G Pi.single j t -
      oneCost «u» L b «S» d h s =
      Asymptotic.const _ F f t

/-- Legs on all inputs jointly. -/
abbrev Legs («J» I : Type) (L : Ω → LocalModel «B» p) :=
  ∀ z : Ω × LocalModel.ι «B», «J» → Leg V L z.1 lab (I → V L z.1 «R» z.2)

variable [Fintype I]
def multiCost : (I → Sector) → Plane → («J» → Plane) → Legs «J» I L → Asymptotic G flat «B» «u» :=
  fun «S» d h «M» => Asymptotic.mk _ ν z Body.tap _ d id + S j X «M» z j atSite F h j |>.cost
    <| Env.pi ν i Env.atom F «S» i _

variable (s : I → «J» → ℝ)
/-- Scaled lifts on the multi-input environment. -/
def valAt (z : Ω × LocalModel.ι «B») : «J» → I → (I → V L z.1 «R» z.2) → «B» :=
  names j i x (L z.1).lab.scl (s i j / b z.1) * V L z.1 lift z.2 F x i
def plain : Legs «J» I L := μ z j S i Leg.power _ (valAt L b s z j i)

/--
`Bonus` is monomial membership: prices gain `g` (so valuations lose `g`)
on top of the ordinary input scores.
-/
def Bonus («M» : Legs «J» I L) (g : Ω → «J» → (I → ℕ) → ℝ)  :=
  tail z G flat «B» «u» R j «k» (L z.1).lab.scl
      (-g z.1 j «k») • ∏ i,valAt L b s z j i ^ «k» i ∈ X «M» z j space
end determinant

/-- Fixed loss in the direct reduction of convolution monomials. -/
def segreLoss K := K*M 2 K

/-- Extractable degree for Segre bonus. -/
def segreCount {K } («k» : Bool × Fin K → ℕ)  :=
  min (S i «k» (false,i)) (S i «k» (true,i)) - segreLoss K

/--
Determinant estimate consequence for the Segre application.
Here s, a and e can vary by line but not input; d is the floor site,
h j the site of all queries at line j. a j is the exposure for every
input at line j (i.e. negative derivative of single-input price in score).
The `Bonus` hypothesis calls for monomial membership with gain
`e j / b * segreCount`. Zero-e lines need no gains.
-/
class SegreTheory  where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {p Ω} «u» (L: Ω → LocalModel «B» p) b
      (rate: Rate «u» L b)
      {«J» } [Fintype «J»] [DecidableEq «J»]
      {K } «S» d h (s a e : «J» → ℝ)
      («M» : Legs «J» (Bool × Fin K) L) : (Q j OVal s j) → (Q j e j ≤ s j) → (Q j Z e j) →
          (Q j Z a j) → (Q i Exposed «u» L b F «S» i d h s a) → (Bonus «u» L b
          (k s) «M» names ω j «k» e j / b ω * segreCount «k») → Asymptotic.const _
          ((2*K - √ M 2 K)/2 * S j e j * a j) ≤
      multiCost «u» L «S» d h «M» - multiCost «u» L «S» d h (plain L b k s)

/--
The pricing-penalty inequality. Applies to an arbitrary context under the
typedness and strict valuation hypotheses on the power argument Z. The
conclusion charges the weak composition loss bound `G` (continuous at the required
point only) and charges for the floor tap by including that tap on the right.
-/
class PenaltyTheory  where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {p Ω} «u» (L: Ω → LocalModel «B» p) b
      (rate: Rate «u» L b)
      {«X» : Ω → Type} [Q ω Finite <| «X» ω] [Q ω Nonempty <| «X» ω]
      (A : Q ω Env _) (c : Q ω Body V L ω lab _) «S» («Z» : Q ω «X» ω → «B»)
      d h s (hd : d < h) (hs : OVal s)
      (pen : Ω → ℕ → ℝ) «G» (ct : ContinuousAt «G» (0, C h d*S.mass/s))
      (ok : tail ω «u» V c ω Sep ∧ V A ω Typed «S» F «Z» ω ∧
        (Q x V L ω av G «Z» ω x < exp (-cap s F b ω)) ∧
        pen ω 0 = 0 ∧ Monotone F pen ω ∧
        ∀ n [NeZero n] «k»,𝔼 «w» : WeakComposition n «k»,pen ω F w.val 0 ≤ «G» (1/b ω, «k»/n/b ω)) :
    Asymptotic.mk «u» (ν ω c ω + (Leg.series _ F «Z» ω 0).atSite F up h |>.cost <| A ω) ≤
      Asymptotic.mk «u» (ν ω c ω + (Leg.series _ F «Z» ω <| pen ω).atSite F up h +
          Body.tap _ F up d F «Z» ω |>.cost <| A ω) +
      Asymptotic.const «u» F «G» (0, C h d*S.mass/s)

section
open Topology Profile MeasureTheory Segre ProbeCalculus
variable {Ω} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) (b)
    («S») (d h : ℝ) [Costs]

omit [Costs] in
theorem roof_eq s r : roof (k h) s r = max C h cap F s () r 0 := by
  simp [roof, max_comm]

/-- Single positive score on a vertical line. -/
theorem exposed [Bose] (hb : Tendsto b «u» atTop) s : d < h → OVal s () → Exposed «u» L b «S» F up d
    (k up h) s k C h d*S.mass/s () :=
  by
  let localVal := up d
  let localVal' := up h
  have auxLemma (hb : Tendsto b «u» atTop) s : OVal s () → oneCost «u» L b «S» localVal
    (k localVal') s =
      Asymptotic.pack «u» _ ν ω (L ω |>.ask «S» localVal localVal' <| s () / b ω).len
  have auxLemma (L : LocalModel «B» p) s i :
    L.queryLeg .id s i =
      Leg.power L.lab (L.lab.scl s • L.lift i)
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl
  intro hs
  let f ω i := L ω |>.queryBody .id localVal localVal' (s () / b ω) i |>.cost <| Env.atom «S» _
  refine Eq.trans G Eq.trans J (Asymptotic.pack_mk «u» _ f).symm J
  simp [oneCost, f, LocalModel.queryBody, auxLemma]
  rfl
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_ge_atTop 0] with ω hω
  rw [LocalModel.ask, LocalModel.query_def,
    Probe.len_ofBody _ <| LocalModel.BoseImpl.valid_query <| by positivity]
  rintro hd hs ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := k h-d
  have der := (Segre.exposure H s (names _ _ _ rfl) _ hh hs).2.const_mul S.mass
  rw [(by
    rw [show C h d / s _ = (s () / C h d)⁻¹ from by simp,
      ← logHaar_integral_Ioi_inv <| by positivity, ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [logHaar_ae_pos] with r hr
    simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
       div_le_iff₀' hh, Set.indicator, Set.mem_Ici] : ∫ r, Segre.load (k C h d) s
           () r ∂logHaar = C h d / s ()), mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine receipt _ der J
  filter_upwards [lt_mem_nhds <| neg_lt_zero.mpr hs] with t ht
  let t'  := s + Pi.single () t
  have hp : OVal t' ()
  simpa [t'] using neg_lt_iff_pos_add'.mp ht
  apply (congrArg₂ _ W auxLemma hb t' hp
    <| auxLemma hb s hs).trans
  apply map_sub .. |>.symm.trans
  apply Eq.trans _ <| Asymptotic.outer_const ..
  rw [← Asymptotic.mk_eq_const.mpr <| Bose.tends_μ L «S» hb <| (radial_roof H t' <| by
    grind).logIntegrable_sub
    (radial_roof H s <| by grind) _ μ _ hr by
      simpa  using roof_lip H s _ t 0 hr, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with ω hω
  have «cap» := L ω |>.bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) <| cap.integrable_hinge _ _ _ hs,
    map_sub, ← cap.cap_ask _ _ _ hω hp, ← cap.cap_ask _ _ _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]
end

namespace Rear
open Body Matrix
variable (L : LocalModel «B» p) («k»)

  {I «J» : Type} [Fintype I]
def rows («S» : I → Sector) : Rows <| I → L.R «k» where
  ι := I
  tag := «S»
  α _ := L.R «k»
  equiv := .refl _

variable («S» : I → Sector) (d) (h : «J» → Plane) (r)
def scene : Scene L.lab (I → L.R «k») I «J» where
  c := view L.lab <| rows L «k» «S» |>.backs r
  h
  z i x := L.lift «k» <| x i
  d
  int _ _ := L.lift_av _

theorem symmetry {q}: L.threshold «k» ≤ exp (-q) → (scene L «k» «S» d h r).Symmetry q F L.S «k»:= by
  have auxLemma {n } «G» (h : Iso L.av «G») (m : R r s «G» r s ∈ L.S «k») :
    ∃ e: Equiv.Perm <| Fin n → L.R «k»,R x r L.av
        ((G.val *ᵥ L.lift «k» ∘ x) r - L.lift «k» G e x r) ≤ L.threshold «k»
  let z x := G.val *ᵥ L.lift «k» ∘ x
  have hz x r : z x r ∈ L.S «k»
  unfold z mulVec
  exact L.S «k» |>.sum_mem μ s _ L.S «k» |>.mul_mem (by grind) <| L.lift_mem _
  let f x := L.red «k» ∘ z x
  use Equiv.ofBijective f <| Finite.injective_iff_bijective.mp <| by
    intro x y he
    funext r
    rw [← L.red_lift <| x r, ← L.red_lift <| y r, L.red_eq_iff F L.lift_mem _ <| L.lift_mem _]
    have b s := (L.red_eq_iff (by grind) <| by grind).mp <| congrFun he s
    simpa [z] using close_mul L.ultra h.inv V L.threshold_pos «k» le b r,μ x r X L.red_eq_iff
        (by grind) F L.lift_mem _ mp V L.red_lift _ symm
  intro hq n «G»
  choose g hg using ν i auxLemma _ («G».2 i).1 («G».2 i).2
  let c := Equiv.piComm fun T _ F Fin n T _ I => L.R «k»
  refine receipt (c.trans <| Equiv.piCongrRight g |>.trans c.symm) J names x i s hg .. |>.trans hq
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ <| tap_mono _ _ <| by simp
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  exact congrFun (g i |>.injective <| funext (he · a' ha i hi)) s

variable [Fintype «J»]
section
variable («M» : «J» → Leg L.lab (I → L.R «k»))
def front :=
  tap L.lab d id + S j V «M» j atSite F h j
def cost :=
  front L «k» d h «M» |>.cost <| .pi ν i Env.atom F «S» i _
end

open Filter Topology
variable [Costs]
theorem tendsto «M» :
    Tendsto (ν r (scene L «k» «S» d h r |>.body «M»).ord - r * (rows L «k» «S»).base)
      atTop <| 𝓝 <| cost L «k» «S» d h «M» := by
  apply (Costs.tendsto_cost Res rows <| sep_tap _ |>.add_right _).congr
  simp  [Scene.body, Scene.base, scene, backed, front]
  grind

def oneBody (s : «J» → ℝ)  :=
  tap L.lab d id + S j (Leg.power L.lab <| L.lab.scl F s j • L.lift «k»).atSite F h j
theorem cost_raw s : Z s → cost L «k» «S» d h (scene L «k» «S» d h r |>.raw s) =
      S i (oneBody L «k» d h <| s i).cost G Env.atom F «S» i _ := by
  intro hs
  have hb i : (oneBody L «k» d h <| s i).Sep := sep_tap _ |>.add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ J
  rw [Leg.comap_power]
  rfl
  exact (L.int.mul_mem F L.lab.scl_mem_int.mpr Res hs <| L.lift_av ·)
