-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Segre.Roof
import OAI.NumberTheory.Beal.Degree.Transfer
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics Real Filter Cone
open scoped Topology BigOperators
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
/-- Bounds needed on zoom and metric exponent. -/
def Rate {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)  :=
  Tendsto b u atTop ∧
    ∃ C , ∀ᶠ ω in u, b ω * -log ((L ω).av p.val) ≤ C

/-- The flattened index ultrafilter. -/
abbrev flat B {Ω : Type} (u : Ultrafilter Ω)  :=
  u.bind fun ω => (LocalModel.U B).map <| Prod.mk ω

section determinant
variable {J I : Type} [Fintype J]
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
/-- Price of fresh single input with powers at the lines j, scores s j before
division by zoom. Includes the floor tap. -/
def oneCost (S : Sector) (d : Plane) (h : J → Plane) (s : J → ℝ) : Asymptotic <| flat B u :=
  Asymptotic.mk _ fun z =>
    let l := L z.1
    let line j := Leg.power l.lab <| l.lab.scl (s j / b z.1) • l.lift z.2
    (Body.tap l.lab d id + ∑ j, (line j).atSite (h j)).cost <| Env.atom S _

def Exposed [DecidableEq J] (S : Sector) (d : Plane) (h : J → Plane) (s a : J → ℝ)  :=
  ∀ j , ∃ f, HasDerivAt f (-a j) 0 ∧ ∀ᶠ t in 𝓝 0,
    oneCost u L b S d h (s + Pi.single j t) - oneCost u L b S d h s =
      Asymptotic.const _ (f t)

/-- Legs on all inputs jointly. -/
abbrev Legs (J I : Type) (L : Ω → LocalModel B p) :=
  ∀ z : Ω × LocalModel.ι B, J → Leg (L z.1).lab (I → (L z.1).R z.2)

variable [Fintype I]
def multiCost (S : I → Sector) (d : Plane) (h : J → Plane) (M : Legs J I L) :
    Asymptotic <| flat B u := Asymptotic.mk _ fun z =>
  (Body.tap _ d id + ∑ j, (M z j).atSite (h j)).cost
    <| Env.pi fun i => Env.atom (S i) _

/-- Scaled lifts on the multi-input environment. -/
def valAt (s : I → J → ℝ) (z : Ω × LocalModel.ι B) (j : J) (i : I) : (I → (L z.1).R z.2) → B :=
  fun x => (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)
def plain (s : I → J → ℝ) : Legs J I L := fun z j => ∑ i, Leg.power _ (valAt L b s z j i)

/--
`Bonus` is monomial membership: prices gain `g` (so valuations lose `g`)
on top of the ordinary input scores.
-/
def Bonus (s : I → J → ℝ) (M : Legs J I L) (g : Ω → J → (I → ℕ) → ℝ)  :=
  ∀ᶠ z in flat B u, ∀ j k,
    (L z.1).lab.scl (-g z.1 j k) • ∏ i, valAt L b s z j i ^ k i ∈ (M z j).space
end determinant

/-- Fixed loss in the direct reduction of convolution monomials. -/
def segreLoss K := K*(2*K)

/-- Extractable degree for Segre bonus. -/
def segreCount {K } (k : Bool × Fin K → ℕ)  :=
  min (∑ i, k (false,i)) (∑ i, k (true,i)) - segreLoss K

/--
Determinant estimate consequence for the Segre application.
Here s, a and e can vary by line but not input; d is the floor site,
h j the site of all queries at line j. a j is the exposure for every
input at line j (i.e. negative derivative of single-input price in score).
The `Bonus` hypothesis calls for monomial membership with gain
`e j / b * segreCount`. Zero-e lines need no gains.
-/
class SegreTheory  where
  bound {B : Type} [Field B] [CharZero B] {p }
      {Ω } u (L : Ω → LocalModel B p) b (rate : Rate u L b)
      {J } [Fintype J] [DecidableEq J]
      {K } S d h (s a e : J → ℝ)
      (M : Legs J (Bool × Fin K) L) (hs : ∀ j, 0 < s j)
      (hes : ∀ j, e j ≤ s j) (he : ∀ j, 0 ≤ e j) (ha : ∀ j, 0 ≤ a j)
      (hex : ∀ i, Exposed u L b (S i) d h s a)
      (bonus : Bonus u L b (fun _ => s) M fun ω j k => e j / b ω * segreCount k) :
    Asymptotic.const _ ((2*K - √(2*K))/2 * ∑ j, e j * a j) ≤
      multiCost u L S d h M - multiCost u L S d h (plain L b fun _ => s)

/--
The pricing-penalty inequality. Applies to an arbitrary context under the
typedness and strict valuation hypotheses on the power argument Z. The
conclusion charges the weak composition loss bound `G` (continuous at the required
point only) and charges for the floor tap by including that tap on the right.
-/
class PenaltyTheory  where
  bound {B : Type} [Field B] [CharZero B] {p }
      {Ω } u (L : Ω → LocalModel B p) b (rate : Rate u L b)
      {X : Ω → Type} [∀ ω, Finite <| X ω] [∀ ω, Nonempty <| X ω]
      (A : ∀ ω, Env _) (c : ∀ ω, Body (L ω).lab _) S (Z : ∀ ω, X ω → B)
      d h s (hd : d < h) (hs : 0 < s)
      (pen : Ω → ℕ → ℝ) G (ct : ContinuousAt G (0, (h-d)*S.mass/s))
      (ok : ∀ᶠ ω in u, (c ω).Sep ∧ (A ω).Typed S (Z ω) ∧
        (∀ x, (L ω).av (Z ω x) < exp (-(s / b ω))) ∧
        pen ω 0 = 0 ∧ Monotone (pen ω) ∧
        ∀ n [NeZero n] k, 𝔼 w : WeakComposition n k, pen ω (w.val 0) ≤ G (1/b ω, k/n/b ω)) :
    Asymptotic.mk u (fun ω =>
      (c ω + (Leg.series _ (Z ω) 0).atSite (up h)).cost <| A ω) ≤
      Asymptotic.mk u (fun ω =>
        (c ω + (Leg.series _ (Z ω) <| pen ω).atSite (up h) +
          Body.tap _ (up d) (Z ω)).cost <| A ω) +
      Asymptotic.const u (G (0, (h-d)*S.mass/s))

section
open Topology Profile MeasureTheory Segre ProbeCalculus
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (S : Sector) (d h : ℝ) [Costs]

omit [Costs] in
theorem query_leg (L : LocalModel B p) s i :
    L.queryLeg .id s i =
      Leg.power L.lab (L.lab.scl s • L.lift i) := by
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl

theorem single_len (hb : Tendsto b u atTop) s (hs : 0 < s ()) :
    oneCost u L b S (up d) (fun _ => up h) s =
      Asymptotic.pack u _ fun ω => ((L ω).ask S (up d) (up h) <| s () / b ω).len := by
  let f ω i := ((L ω).queryBody .id (up d) (up h) (s () / b ω) i).cost <| Env.atom S _
  refine Eq.trans (Eq.trans ?_ (Asymptotic.pack_mk u _ f).symm) ?_
  simp [oneCost, f, LocalModel.queryBody, query_leg]
  rfl
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_ge_atTop 0] with ω hω
  rw [LocalModel.ask, LocalModel.query_def,
    Probe.len_ofBody _ <| LocalModel.BoseImpl.valid_query <| by positivity]

omit [Costs] in
theorem roof_eq s r : roof (fun _ => h) s r = max (h - s () / r) 0 := by
  simp [roof, max_comm]

omit [Costs] in
theorem load_eq s (hh : 0 < h) (hs : 0 < s ()) :
    ∫ r, Segre.load (fun _ => h) s () r ∂logHaar = h / s () := by
  rw [show h / s _ = (s () / h)⁻¹ from by simp,
    ← logHaar_integral_Ioi_inv <| by positivity, ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
     div_le_iff₀' hh, Set.indicator, Set.mem_Ici]

/-- Single positive score on a vertical line. -/
theorem exposed [Bose] (hb : Tendsto b u atTop) s (hd : d < h) (hs : 0 < s ()) :
    Exposed u L b S (up d) (fun _ => up h) s fun _ => (h-d)*S.mass/s () := by
  rintro ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := fun _ => h-d
  have der := (Segre.exposure H s (fun _ _ _ => rfl) _ hh hs).2.const_mul S.mass
  rw [load_eq _ s hh hs, mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine ⟨_, der, ?_⟩
  filter_upwards [lt_mem_nhds <| neg_lt_zero.mpr hs] with t ht
  let t'  := s + Pi.single () t
  have hp : 0 < t' ()
  simpa [t'] using neg_lt_iff_pos_add'.mp ht
  apply (congrArg₂ _ (single_len _ _ _ _ _ _ hb t' hp)
    <| single_len _ _ _ _ _ _ hb s hs).trans
  apply (map_sub ..).symm.trans
  apply Eq.trans _ <| Asymptotic.outer_const ..
  rw [← Asymptotic.mk_eq_const.mpr <| Bose.tends_μ L S hb <| (radial_roof H t' <| by
    grind).logIntegrable_sub
    (radial_roof H s <| by grind) _ fun _ hr => by
      simpa  using roof_lip H s _ t 0 hr, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with ω hω
  have cap := (L ω).bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) <| cap.integrable_hinge _ _ _ hs,
    map_sub, ← cap.cap_ask _ _ _ hω hp, ← cap.cap_ask _ _ _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]
end

namespace Rear
open Body Matrix
variable (L : LocalModel B p) (k : LocalModel.ι B)
theorem action {n } G (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm <| Fin n → L.R k, ∀ x r,
      L.av ((G.val *ᵥ L.lift k ∘ x) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ L.lift k ∘ x
  have hz x r : z x r ∈ L.S k
  unfold z mulVec 
  exact (L.S k).sum_mem fun s _ => (L.S k).mul_mem (by grind) <| L.lift_mem _
  let f x := L.red k ∘ z x
  use Equiv.ofBijective f <| Finite.injective_iff_bijective.mp <| by
    intro x y he
    funext r
    rw [← L.red_lift <| x r, ← L.red_lift <| y r, L.red_eq_iff (L.lift_mem _) <| L.lift_mem _]
    have b s := (L.red_eq_iff (by grind) <| by grind).mp <| congrFun he s
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r, fun x r =>
    (L.red_eq_iff (by grind) <| L.lift_mem _).mp (L.red_lift _).symm

variable {I J : Type} [Fintype I]
def rows (S : I → Sector) : Rows <| I → L.R k where
  ι := I
  tag := S
  α _ := L.R k
  equiv := .refl _

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)
def scene : Scene L.lab (I → L.R k) I J where
  c := view L.lab <| (rows L k S).backs r
  h 
  z i x := L.lift k <| x i
  d 
  int _ _ := L.lift_av _

theorem symmetry {q } (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q <| L.S k := by
  intro n G
  choose g hg using fun i => action L k _ (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm fun (_ : Fin n) (_ : I) => L.R k
  refine ⟨c.trans <| (Equiv.piCongrRight g).trans c.symm,?_,fun x i s => (hg ..).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ <| tap_mono _ _ <| by simp
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  exact congrFun ((g i).injective <| funext fun t => he t a' ha i hi) s

variable [Fintype J]
def front (M : J → Leg L.lab (I → L.R k))  :=
  tap L.lab d id + ∑ j, (M j).atSite (h j)
def cost (M : J → Leg L.lab (I → L.R k))  :=
  (front L k d h M).cost <| .pi fun i => Env.atom (S i) _

open Filter Topology
theorem tendsto [Costs] M :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop <| 𝓝 <| cost L k S d h M := by
  apply (Costs.tendsto_cost (rows ..) <| (sep_tap _).add_right _).congr
  simp  [Scene.body, Scene.base, scene, backed, front]
  grind

def oneBody (s : J → ℝ)  :=
  tap L.lab d id + ∑ j, (Leg.power L.lab <| L.lab.scl (s j) • L.lift k).atSite (h j)
theorem cost_raw [Costs] s (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h <| s i).cost (Env.atom (S i) _) := by
  have hb i : (oneBody L k d h <| s i).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  rfl
  exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr <| hs ..) <| L.lift_av x
end Rear
end OAI.NumberTheory.Beal.Degree
