-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
section
variable {n : ℕ} {F : Type*} [NonUnitalNonAssocSemiring F]
/-- Coefficients of the product of the two short polynomials. -/
def coeff (x : Bool × Fin n → F) (k : ℕ)  :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i + j = k then x (false,i) * x (true,j) else 0

lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {G } [FunLike G ..] [AddMonoidHomClass G ..] [MulHomClass G F F']
    (f : G) (x : Bool × Fin n → F) k : f (coeff x k) = coeff (fun i => f <| x i) k := by
  simp [coeff, map_sum, apply_ite, map_mul, map_zero]
end

section
open ProbeCalculus Cone Real
/-- Independent inputs in left/right sectors. -/
abbrev env (g : Angle) n R : Env <| Bool × Fin n → R :=
  Env.pi fun i => Env.atom (g.side i.1) R
lemma typed {g } {n } {R Y } (f : (Bool × Fin n → R) → Y) :
    (env g ..).Typed g.all f := fun _ _ he => congrArg f <| funext fun i => he i <| g.side_le i.1

variable {ι : Type} {u : Ultrafilter ι}
/-- Read probe on each output coordinate. -/
def outputs {L : Series u} g n {R }
    [∀ i, CommRing <| R i] [∀ i, Finite <| R i]
    (P : Probe L g.all R) : Read L fun i => env g n <| R i :=
  Finset.univ.sup fun k : Fin <| 2*n-1 => P.read fun _ x => coeff x k

/-- Output taps at height h, masked to the middle sector. -/
def taps (L : Series u) g n F [CommRing F] [Finite F] (h : ℝ) :
    Read L fun _ => env g n F := outputs g n <| Probe.mask g.mid 0 <| up h

/-- Segre bound with square-root and angular losses. -/
def Saturated (L : Series u)  :=
  ∀ g (n : ℕ) F [Field F] [Finite F] h, 0 ≤ h →
    Asymptotic.const u (h * g.ω * log (Nat.card F) *
        (2*n * (1 - 10*g.η) - √(2*n))) ≤
      (taps L g n F h).cost
end

open Cone ProbeCalculus Filter
section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
abbrev envs g n (R : ι → Type) := fun i => env g n <| R i
abbrev Sides (L : Series u) (g : Angle) (R : ι → Type) [∀ i, CommRing <| R i] [∀ i, Finite <| R i]
  :=
  ∀ b, Probe L (g.side b) R

/-- Read the appropriate side probe on each input. -/
def inputs (A : Sides L g R) : Read L <| envs g n R :=
  Finset.univ.sup fun i  => (A i.1).read fun _ x => x i

variable {g n}
abbrev Vector (W : World L) n (R : ι → Type) := W.Val fun i => Bool × Fin n → R i
abbrev get (W : World L) (x : Vector W n R) (i : Bool × Fin n) : W.Val R := fun z w => x z w i
abbrev prodCoeff (W : World L) (x : Vector W n R) (k : ℕ) : W.Val R := fun z w => coeff (x z w) k

omit [∀ i, CommRing _] [∀ i, Finite _] in
lemma typed_input i :
    ∀ᶠ z in u, (env g n <| R z).Typed (g.side i.1) fun x => x i :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl

omit [∀ i, Finite _] in
lemma typed_output k : ∀ᶠ z in u, (env g n <| R z).Typed g.all fun x => coeff x k :=
  Eventually.of_forall fun _ => typed _

variable {x y : Vector W n R} {P Q : Probe L g.all R}
lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin <| 2*n-1, W.Has P <| prodCoeff W x k := by
  rw [outputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read <| typed_output _, hx, true_and, Finset.mem_univ, forall_true_left]

lemma sees_inputs {A } :
    W.Sees (inputs g n A) x ↔ W.Assigns (envs g n R) x ∧
      ∀ i, W.Has (A i.1) <| get W x i := by
  rw [inputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read <| typed_input _, hx, true_and, Finset.mem_univ, forall_true_left]

lemma assigns_iff :
    W.Assigns (envs g n R) x ↔
      ∀ i, W.Has (Probe.tap 0 : Probe L (g.side i.1) R) <| get W x i := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]

lemma outputs_sup : outputs g n (P ⊔ Q) = outputs g n P ⊔ outputs g n Q := by
  apply Read.ext
  simp_all [World.sees_sup, sees_outputs, true_and, World.has_sup, forall_and]

lemma outputs_le (h : P ≤ Q) : outputs g n P ≤ outputs g n Q := by
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]

lemma outputs_cost_le (P Q : Probe L g.all R) :
    (outputs g n P).cost ≤ (outputs g n Q).cost + (2*n-1) • P.defect Q := by
  have h : (outputs ..).UB (outputs ..) <| ∑ _ : Fin <| 2*n-1, P.defect Q :=
    Read.ub_finset_sup fun k _ => Probe.read_ub (typed_output k) ..
  simpa using h.cost

lemma inputs_tap_zero g n :
    inputs g n (fun _ => Probe.tap 0 : Sides L g R) = ⊥ := by
  apply Read.ext
  intro W x _
  rw [World.sees_bot, sees_inputs,  assigns_iff, and_self]

lemma inputs_cost (A : Sides L g R) :
    (inputs g n A).cost = ∑ i : Bool × Fin n, (A i.1).defect (Probe.tap 0) := by
  let F (i : Bool × Fin n) : Read L fun z => Env.atom (g.side i.1) _ :=
    (A i.1).read fun _ => id
  rw [(by
    apply Finset.sup_congr rfl
    intro i _
    symm
    apply Read.comap_read (B := envs g n R)  (.of_forall fun _ _ _ _ h => h i) ..
    simp : inputs .. = Read.pi F), Read.pi_cost]
  exact Finset.sum_congr rfl fun i _ => Probe.cost_read_id _

/-- Supply changes of the coefficients given supply of changes of all
left-right products. -/
lemma has_coeff_diff (h : ∀ i j, W.Has P
      <| get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j)) k :
    W.Has P <| prodCoeff W x k - prodCoeff W y k := by
  let p (x : Vector W n R) i j := get W x (false,i) * get W x (true,j)
  let q x i j := if i.val+j.val=k then p x i j else 0
  have he x : prodCoeff W x k = ∑ i, ∑ j, q x i j
  funext 
  simp
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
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

lemma has_coeff (h : ∀ i j, W.Has P <| get W x (false,i) * get W x (true,j)) k :
    W.Has P <| prodCoeff W x k := by
  rw [← sub_zero <| prodCoeff W x k, ← (by
    funext 
    simp [prodCoeff, coeff] : prodCoeff W 0 k = 0)]
  apply has_coeff_diff
  intro i j
  change W.Has P <| _ - 0 * 0
  simp_all

lemma outputs_le_inputs A (h : ∀ (W : World L) x y,
      W.Has (A false) x → W.Has (A true) y → W.Has P (x*y)) :
    outputs g n P ≤ inputs g n A :=
  Read.le_iff.mpr fun W _ hx =>
    let ha := sees_inputs.mp hx
    sees_outputs.mpr ⟨ha.1, fun k => has_coeff
      (fun i j => h W _ _ (ha.2 (false,i)) <| ha.2 (true,j)) k⟩

lemma inputs_ub (A : Sides L g R) : (inputs g n A).UB ⊥ (inputs g n A).cost := by
  rw [inputs_cost, ← inputs_tap_zero ..]
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (typed_input i) ..
end

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {g : Angle} {R S : ι → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
variable [∀ i, CommRing (S i)] [∀ i, Finite (S i)]
abbrev Base (W : World L) J x := W.Has (Probe.tap 0 : Probe L J R) x
abbrev labelAll (W : World L) {n } (label : ∀ i, S i → R i) (y : Vector W n S) : Vector W n R :=
  fun z w i => label z <| y z w i
structure Twin n (A : Sides L g R) (B : Sides L g S)
    (P : Probe L g.all R) (Q : Probe L g.all S) (label : ∀ i, S i → R i)  where
  match_cap b : (A b).defect (Probe.tap 0) ≤ (B b).defect (Probe.tap 0)
  recover W b y :
    Base W (g.side b) y →
    W.Has (A b) (fun z w => label z <| y z w) → W.Has (B b) y
  mul W b x y :
    W.Has (A b) x → Base W (g.side !b) y → W.Has P (x*y)
  descend W (y : Vector W ..) (k : Fin <| 2*n-1) :
    W.Assigns (envs g n S) y → W.Has Q (prodCoeff W y k) →
    W.Has P (prodCoeff W (labelAll W label y) k)

lemma base_map {W : World L} {J } {y } (h : Base W J y) (f : ∀ z, S z → R z) :
    Base W J fun z w => f z <| y z w := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp h
  exact World.has_tap.mpr ⟨ht.map f, ha.map f⟩

namespace Twin
variable {n : ℕ} {A : Sides L g R} {B : Sides L g S}
  {P : Probe L g.all R} {Q : Probe L g.all S} {label : ∀ i, S i → R i} (h : Twin n A B P Q label)
include h
lemma see_output {W } {x : Vector ..} {y : Vector W ..}
    (hx : W.Assigns (envs g n R) x) (hy : W.Sees (outputs g n Q) y)
    (he : W.Sees (inputs g n A) <| x - labelAll W label y) : W.Sees (outputs g n P) x := by
  have H i  := (sees_inputs.mp he).2 i
  refine sees_outputs.mpr ⟨hx, fun k => ?_⟩
  rw [← sub_add_cancel (prodCoeff W x k) _]
  apply World.Has.add _ <| h.descend W y k hy.assigns <| (sees_outputs.mp hy).2 k
  apply has_coeff_diff ..
  intro i j
  have hid (a b c d : W.Val R) : a*b-c*d = (a-c)*b+(b-d)*c
  ring
  rw [hid]
  exact (h.mul W false _ _ (H (false,i)) <| assigns_iff.mp hx (true,j)).add
    <| h.mul W true _ _ (H (true,j)) <| base_map (assigns_iff.mp hy.assigns (false,i)) label

lemma see_recovery {W } {x : Vector ..} {y : Vector W ..}
    (hy : W.Assigns (envs g n S) y) (hx : W.Sees (inputs g n A) x)
    (he : W.Sees (inputs g n A) <| x - labelAll W label y) : W.Sees (inputs g n B) y := by
  refine sees_inputs.mpr ⟨hy, fun i => h.recover W i.1 _ (assigns_iff.mp hy i) ?_⟩
  exact sub_sub_cancel _ (get W (labelAll W label y) i) ▸ ((sees_inputs.mp hx).2 i).sub <|
    (sees_inputs.mp he).2 i

theorem compare : (outputs g n P).cost ≤ (outputs g n Q).cost := by
  let X := envs g n R
  let Y := envs g n S
  let XY := fun z => (X z).prod <| Y z
  let f z (p : (Bool × Fin n → R z) × (Bool × Fin n → S z)) :=
    fun i => p.1 i - label z (p.2 i)
  have hf : ∀ᶠ z in u, (XY z).Local (X z) _ := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) (h.1 i hi) <| h.2 i hi
  let D : Read L XY := (inputs g n A).comap f
  let Q'  := (outputs g n Q).right X
  have hp : (outputs g n P).left Y ≤ D ⊔ Q' := by
    refine Read.le_iff.mpr fun W p hp => World.sees_left.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hy⟩ := World.sees_sup.mp hp
    exact h.see_output (World.assigns_prod.mp hp.assigns).1 (World.sees_right.mp hy).2
      ((World.sees_comap hf).mp he).2
  apply le_of_add_le_add_right
  refine (Read.cost_decouple' hp _ (by
    refine Read.le_iff.mpr fun W p hp => World.sees_right.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hx⟩ := World.sees_sup.mp hp
    exact h.see_recovery (World.assigns_prod.mp hp.assigns).2 (World.sees_left.mp hx).2
      ((World.sees_comap hf).mp (World.sees_sup.mp he).1).2 : (inputs ..).right X ≤ D ⊔ Q' ⊔ (inputs
        ..).left Y)).trans <| ((by
    simpa  [Read.comap_bot hf] using (inputs_ub ..).comap hf : D.UB ..).bound Q').trans ?_
  rw [bot_sup_eq, Read.cost_right .., inputs_cost, inputs_cost]
  exact add_le_add le_rfl <| Finset.sum_le_sum fun _ _ => h.match_cap _
end Twin
end OAI.NumberTheory.Beal.Segre
