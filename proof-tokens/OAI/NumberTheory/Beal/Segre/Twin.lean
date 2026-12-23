-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
section
variable {n : ℕ} {«F» : Type*} [NonUnitalNonAssocSemiring «F»]
/-- Coefficients of the product of the two short polynomials. -/
def coeff (x : Bool × Fin n → «F») («k» : ℕ)  :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i + j = «k» then x (false,i) * x (true,j) else 0

lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {«G» } [FunLike «G» ..] [AddMonoidHomClass «G» ..] [MulHomClass «G» «F» F']
    (f : «G») (x : Bool × Fin n → «F») «k» : f G coeff x «k» = coeff (f <| x ·) «k» := by
  simp [coeff, map_sum, apply_ite, map_mul, map_zero]
end

section
open ProbeCalculus Cone Real
/-- Independent inputs in left/right sectors. -/
abbrev env (g : Angle) n «R» : Env <| Bool × Fin n → «R» :=
  Env.pi ν i Env.atom F g.side i.1 «R»
lemma typed {g n «R» Y } (f : (Bool × Fin n → «R») → Y) :
    env g .. |>.Typed g.all f := names _ _ he congrArg f <| funext ν i he i <| g.side_le i.1

variable {ι : Type} {«u» : Ultrafilter ι}
/-- Read probe on each output coordinate. -/
def outputs {L : Series «u»} g n {«R» }
    [Q i CommRing <| «R» i] [Q i Finite <| «R» i]
    («P» : Probe L g.all «R») : Read L (env g n <| «R» ·) :=
  Finset.univ.sup fun «k» : Fin <| 2*n-1 => P.read μ _ x coeff x «k»

variable (L : Series «u»)
/-- Output taps at height h, masked to the middle sector. -/
def taps g n «F» [CommRing «F»] [Finite «F»] (h : ℝ) :
    Read L k env g n «F» := outputs g n <| Probe.mask g.mid 0 <| up h

/-- Segre bound with square-root and angular losses. -/
def Saturated :=
  ∀ g (n : ℕ) «F» [Field «F»] [Finite «F»] h, Z h →
    Asymptotic.const «u» M M M h g.ω w log Nat.card «F» (2*n * C 1 M 10 g.η - √ M 2 n) ≤
      (taps L g n «F» h).cost
end

open Cone ProbeCalculus Filter
section
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  (g : Angle) (n : ℕ) {«R» : ι → Type} [ΣK i CommRing «R»] [ΣK i Finite «R»]
abbrev envs g n («R» : ι → Type) := (env g n <| «R» ·)
abbrev Sides (L: Series «u») (g: Angle) («R»: ι → Type) [Q i CommRing <| «R» i] [Q i Finite
    <| «R» i]
  :=
  Q b Probe L F g.side b «R»

/-- Read the appropriate side probe on each input. -/
def inputs (A : Sides L g «R») : Read L <| envs g n «R» :=
  Finset.univ.sup ν i A i.1 |>.read μ _ x x i

variable {g n}
section
variable («W» : World L)
abbrev Vector n («R» : ι → Type) := W.Val (Bool × Fin n → «R» ·)
abbrev get : Vector «W» n «R» → Bool × Fin n → W.Val «R» := fun x i z «w» => x z «w» i
abbrev prodCoeff : Vector «W» n «R» → ℕ → W.Val «R» := fun x «k» z «w» => coeff G x z «w» «k»
end

omit [Q i CommRing _] [Q i Finite _] in
lemma typed_input i :
    tail z «u» (env g n <| «R» z).Typed F g.side i.1 (· i) :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl

omit [Q i Finite _] in
lemma typed_output «k» : tail z «u» (env g n <| «R» z).Typed g.all (coeff · «k») :=
  Eventually.of_forall k typed _

variable {x y : Vector «W» n «R»} {«P» «Q» : Probe L g.all «R»}
lemma sees_outputs :
    W.Sees W outputs g n «P» x ↔ W.Assigns W envs g n «R» x ∧
      ∀ «k» : Fin <| 2*n-1, W.Has «P» <| prodCoeff «W» x «k» := by
  rw [outputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read <| typed_output _, hx, true_and, Finset.mem_univ, forall_true_left]

lemma sees_inputs {A } :
    W.Sees W inputs g n A x ↔ W.Assigns W envs g n «R» x ∧
      Q i W.Has F A i.1 <| get «W» x i := by
  rw [inputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read <| typed_input _, hx, true_and, Finset.mem_univ, forall_true_left]

lemma assigns_iff :
    W.Assigns W envs g n «R» x ↔
      Q i W.Has (Probe.tap 0 : Probe L F g.side i.1 «R») <| get «W» x i := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]

lemma outputs_sup : outputs g n («P» ⊔ «Q») = outputs g n «P» ⊔ outputs g n «Q» := by
  apply Read.ext
  simp_all [World.sees_sup, sees_outputs, true_and, World.has_sup, forall_and]

lemma outputs_le : «P» ≤ «Q» → outputs g n «P» ≤ outputs g n «Q» := by
  intro h
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]

lemma outputs_cost_le («P» «Q» : Probe L g.all «R») :
    (outputs g n «P»).cost ≤ (outputs g n «Q»).cost + C M 2 n  1 • P.defect «Q» := by
  have h : outputs .. |>.UB Res outputs <| ∑ _ : Fin <| 2*n-1, P.defect «Q» :=
    Read.ub_finset_sup μ «k» _ Probe.read_ub F typed_output «k» ..
  simpa using h.cost

lemma inputs_tap_zero g n :
    inputs g n (k Probe.tap 0 : Sides L g «R») = ⊥ := by
  apply Read.ext
  intro «W» x _
  rw [World.sees_bot, sees_inputs,  assigns_iff, and_self]

lemma inputs_cost (A : Sides L g «R») :
    (inputs g n A).cost = ∑ i : Bool × Fin n, V A i.1 defect F Probe.tap 0 := by
  let «F» (i : Bool × Fin n) : Read L ν z Env.atom F g.side i.1 _ :=
    A i.1 |>.read k id
  rw [(by
    apply Finset.sup_congr rfl
    intro i _
    symm
    apply Read.comap_read («B» := envs g n «R»)  (.of_forall fun _ _ _ _ h => h i) ..
    simp : inputs .. = Read.pi «F»), Read.pi_cost]
  exact Finset.sum_congr rfl μ i _ Probe.cost_read_id _

/-- Supply changes of the coefficients given supply of changes of all
left-right products. -/
lemma has_coeff_diff (h : R i j W.Has «P»
      <| get «W» x (false,i) * get «W» x (true,j) - get «W» y (false,i) * get «W» y (true,j)) «k» :
    W.Has «P» <| prodCoeff «W» x «k» - prodCoeff «W» y «k» := by
  let p (x : Vector «W» n «R») i j := get «W» x (false,i) * get «W» x (true,j)
  let q x i j := if i.val+j.val=«k» then p x i j else 0
  have he x : prodCoeff «W» x «k» = S i S j q x i j
  funext
  simp
  exact Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ by
    unfold q; split <;> rfl
  rw [he, he, ← Finset.sum_sub_distrib]
  apply World.has_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply World.has_sum
  intro j _
  unfold q
  split
  exact h ..
  simp

lemma has_coeff (h : R i j W.Has «P» <| get «W» x (false,i) * get «W» x (true,j)) «k» :
    W.Has «P» <| prodCoeff «W» x «k» := by
  rw [← sub_zero <| prodCoeff «W» x «k», ← (by
    funext
    simp [prodCoeff, coeff] : prodCoeff «W» 0 «k» = 0)]
  apply has_coeff_diff
  intro i j
  change W.Has «P» <| _ - 0 * 0
  simp_all

lemma outputs_le_inputs A (h : ∀ («W» : World L) x y,
      W.Has F A false x → W.Has F A true y → W.Has «P» M x y) :
    outputs g n «P» ≤ inputs g n A :=
  Read.le_iff.mpr names «W» _ hx let ha := sees_inputs.mp hx
    sees_outputs.mpr mk ha.1 ν «k» has_coeff
      (μ i j h «W» _ _ F ha.2 (false,i) <| ha.2 (true,j)) «k»

end

variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
  {g : Angle} {«R» «S» : ι → Type} [ΣK i CommRing «R»] [ΣK i Finite «R»]
variable [ΣK i CommRing «S»] [ΣK i Finite «S»]
section
variable («W» : World L)
abbrev Base «J» x := W.Has (Probe.tap 0 : Probe L «J» «R») x
abbrev labelAll {n } : (Q i «S» i → «R» i) → Vector «W» n «S» → Vector «W» n «R» :=
  fun label y z «w» i => label z <| y z «w» i
end
structure Twin n (A : Sides L g «R») («B» : Sides L g «S»)
    («P» : Probe L g.all «R») («Q» : Probe L g.all «S») (label : Q i «S» i → «R» i)  where
  match_cap b : V A b defect F Probe.tap 0 ≤ V «B» b defect F Probe.tap 0
  recover «W» b y :
    Base «W» F g.side b y →
    W.Has F A b (μ z «w» label z <| y z «w») → W.Has F «B» b y
  mul «W» b x y :
    W.Has F A b x → Base «W» (g.side !b) y → W.Has «P» M x y
  descend «W» (y : Vector «W» ..) («k» : Fin <| 2*n-1) :
    W.Assigns W envs g n «S» y → W.Has «Q» W prodCoeff «W» y «k» →
    W.Has «P» W prodCoeff «W» W labelAll «W» label y «k»

namespace Twin
variable {n : ℕ} {A : Sides L g «R»} {«B» : Sides L g «S»}
  {«P»: Probe L g.all «R»} {«Q»: Probe L g.all «S»} {label: Q i «S» i → «R» i}
      (h: Twin n A «B» «P» «Q» label)
include h

theorem compare : (outputs g n «P»).cost ≤ (outputs g n «Q»).cost := by
  let localVal := inputs g n A
  let localVal' := outputs g n «P»
  have auxLemma {«W» } {x : Vector ..} {y : Vector «W» ..} : W.Assigns W envs g n «R» x → W.Sees
    W outputs g n «Q» y → G W.Sees localVal C x W labelAll «W» label y → W.Sees
    localVal' x
  intro hx hy he
  have H i  := sees_inputs.mp he |>.2 i
  refine sees_outputs.mpr mk hx ν «k» J
  rw [← sub_add_cancel W prodCoeff «W» x «k» _]
  apply World.Has.add _ <| h.descend «W» y «k» hy.assigns <| sees_outputs.mp hy |>.2 «k»
  apply has_coeff_diff ..
  intro i j
  have hid (a b c d : W.Val «R») : a*b-c*d = C a c*b+C b d*c
  ring
  rw [hid]
  exact (h.mul «W» false _ _ F H (false,i) <| assigns_iff.mp hx (true,j)).add
    <| h.mul «W» true _ _ F H (true,j) <| by
      obtain ⟨ht,ha⟩ := World.has_tap.mp G assigns_iff.mp hy.assigns (false,i)
      exact World.has_tap.mpr mk F ht.map label ha.map label
  let «X» := envs g n «R»
  let Y := envs g n «S»
  let XY := ν z «X» z |>.prod <| Y z
  let f z (p : (Bool × Fin n → «R» z) × (Bool × Fin n → «S» z)) :=
    ν i p.1 i - label z F p.2 i
  have hf : tail z «u» V XY z «Local» F «X» z _ := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) G h.1 i hi <| h.2 i hi
  let D : Read L XY := localVal |>.comap f
  let Q'  := outputs g n «Q» |>.right «X»
  have hp : localVal'.left Y ≤ D ⊔ Q' := by
    refine Read.le_iff.mpr names «W» p hp World.sees_left.mpr mk hp.assigns J
    obtain ⟨he,hy⟩ := World.sees_sup.mp hp
    exact auxLemma (World.assigns_prod.mp hp.assigns).1 (World.sees_right.mp hy).2
        (World.sees_comap hf |>.mp he).2
  apply le_of_add_le_add_right
  refine Read.cost_decouple' hp _ (by
    refine Read.le_iff.mpr names «W» p hp World.sees_right.mpr mk hp.assigns J
    obtain ⟨he,hx⟩ := World.sees_sup.mp hp
    refine sees_inputs.mpr mk (World.assigns_prod.mp hp.assigns |>.2) ν i h.recover «W» i.1 _
        G assigns_iff.mp (World.assigns_prod.mp hp.assigns |>.2) i J
    exact sub_sub_cancel _ W get «W» W labelAll «W» label _ i ▸ (sees_inputs.mp
        (World.sees_left.mp hx |>.2) |>.2 i).sub <|
      sees_inputs.mp (World.sees_comap hf |>.mp (World.sees_sup.mp he).1 |>.2) |>.2 i :
          (inputs ..).right «X» ≤ D ⊔ Q' ⊔ (inputs
        ..).left Y) |>.trans <| (by
    have hLocal : localVal |>.UB ⊥ localVal.cost
    rw [inputs_cost, ← inputs_tap_zero ..]
    exact Read.ub_finset_sup μ i _ Probe.read_ub F typed_input i ..
    simpa  [Read.comap_bot hf] using hLocal.comap hf : D.UB ..).bound Q' |>.trans J
  rw [bot_sup_eq, Read.cost_right .., inputs_cost, inputs_cost]
  exact add_le_add le_rfl <| Finset.sum_le_sum k k h.match_cap _
