-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cyclic.Gain
import OAI.NumberTheory.Beal.Jets.Peel
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real Shape
namespace Fiber
def q : ℝ := 2
lemma one_lt_q : 1 < q := by norm_num [q]
def unitGain (short : Bool)  := score q (weightLog short) 1 <| 4/5

section
variable {p : ℕ} [Fact p.Prime]
structure Pays (X : PadicAlgCl p) (x : ℝ)  where
  nonneg : 0 ≤ x
  one : JExact X x <| x - 1
  rebate : JExact X x <| x - x/4

variable {X Y : PadicAlgCl p} {x g : ℝ}
inductive Input (X Y : PadicAlgCl p) g : Prop 
  | mk {t x y } (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
      (ht : JExact (X - Y) t <| t - 1) (hm : t = 0 ∨ 5 ≤ t) (eq : g = 0.5507*t)

lemma Input.primitive (h : Input X Y g) : max ‖X‖ ‖Y‖ = 1 := by
  obtain ⟨hx,hy,cop,-,-,-⟩ := h
  have hm : Antitone fun x : ℝ => (p:ℝ)^(-x) :=
    fun _ _ le => rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
      <| neg_le_neg le
  rw [hx.one.val, hy.one.val, ← hm.map_min, cop, neg_zero, rpow_zero]
end

variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {x y t : ℝ}
lemma inactive (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
    (hr : r ^ 2 = X / Y) : Local p q r <| -wild p.val := by
  have vx := hx.nonneg
  have vy := hy.nonneg
  have h := (by
    simpa [hr] using JExact.div_loss (hx.rebate.mono <| by linarith) <| hy.rebate.mono <| by
      linarith : JExact (r ^ 2) _ <| x-y - (x+y)/4).of_sq (b := wild p.val) VExact.two
  rw [sub_sub ..] at h
  refine .inactive h rfl ?_
  grind

/-- Use four fifths of the depth and reserve four units at the wild prime.
The same choice works for every Fermat exponent from five onwards. -/
lemma active_scale (h : 2 * 0.5507 ≤ unitGain true + unitGain false)
    (ht : 5 ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ b r,
        JExact (r - ε b) (t - wild p.val) (t - wild p.val - 1) →
        Local p q r (g b)) ∧
      2 * (0.5507*t - wild p.val) ≤ g true + g false := by
  have vu : 0 ≤ wild p.val ∧ wild p.val ≤ 1
  grind [wild]
  let z := t - 4*wild p.val
  have hz : 0 ≤ z
  grind
  use fun b => 2*vf p.val b + z*unitGain b
  constructor
  intro b r hr
  refine Local.active b z (z*(4/5)) hr ?_ ?_ ?_ (by positivity)
    (by grind) ?_
  grind
  grind [depth, vf]
  grind [depth, vf]
  rw [score_scale_one _ _ _ hz]; rfl
  have e := mul_le_mul_of_nonneg_left h hz
  simp  [vf, ite_true, Bool.false_eq_true, ite_false]
  grind

/-- Mean local gain on the two roots. -/
lemma Input.gain (h : 2 * 0.5507 ≤ unitGain true + unitGain false) {g } (inp : Input X Y g)
    (hr : r ^ 2 = X / Y) :
    ∃ a b, Local p q r a ∧ Local p q (-r) b ∧
      2 * (g - wild p.val) ≤ a + b := by
  obtain @⟨t,x,y,hx,hy,cop,ht,hm,rfl⟩ := inp
  rcases hm with h0 | hm
  refine ⟨_, _, inactive hx hy cop hr, inactive hx hy cop <| by grind, ?_⟩
  grind
  -- X and Y are units here.
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have v : VExact p.val _ <| wild p.val := VExact.two
  rcases (by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, (by
    by_cases eq : x = y
    grind
    have e := hx.one.val.sub_of_ne hy.one.val eq
    rw [cop] at e
    linarith only [hm, ht.val.unique e] : y = 0)] at c
    grind : JExact (r ^ 2 - 1) t _).peel_sq_one v (by linarith only [hm,v.two_le])
      <| by linarith only [hm,v.two_le] with e | e
  exact ⟨_, _, good true r e,
    good false _ <| by simpa [ε, sub_eq_add_neg, add_comm] using e.neg, total⟩
  rw [add_comm _] at total
  exact ⟨_, _, good false r <| by simpa [ε] ,
    good true _ <| by simpa [ε, sub_eq_add_neg, add_comm] using e.neg, total⟩

def expense  := log 2 + max 0 (log 4.001 + budget q) + log 2
end Fiber
end OAI.NumberTheory.Beal.Cyclic
