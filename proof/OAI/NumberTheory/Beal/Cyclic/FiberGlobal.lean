module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.Gain
public import OAI.NumberTheory.Beal.Jets.Peel
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

namespace Fiber

def unitGain (short : Bool) : ℝ := score (weightLog short) 1 (4/5)

section
variable {p : ℕ} [Fact p.Prime]

structure Pays (X : PadicAlgCl p) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - x/4)

variable {X Y : PadicAlgCl p} {x g : ℝ}

inductive Input (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y : ℝ} (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ 5 ≤ t) (eq : g = 0.5507*t)

lemma Input.primitive (h : Input X Y g) : max ‖X‖ ‖Y‖ = 1 := by
  obtain ⟨hx,hy,cop,-,-,-⟩ := h
  have hm : Antitone (fun x : ℝ => (p:ℝ)^(-x)) :=
    fun _ _ le => rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
      (neg_le_neg le)
  rw [hx.one.val, hy.one.val, ← hm.map_min, cop, neg_zero, rpow_zero]

end

variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {x y t : ℝ}

private lemma inactive (hx : Pays X x) (hy : Pays Y y) (cop : min x y = 0)
    (hr : r ^ 2 = X / Y) : Local p r (-wild p.val) := by
  have vx := hx.nonneg
  have vy := hy.nonneg
  have hp : JExact (r ^ 2) (x-y) (x-y - (x+y)/4) := by
    have h₁ : x / 4 ≤ (x+y)/4 := by gcongr; exact le_add_of_nonneg_right vy
    have h₂ : y / 4 ≤ (x+y)/4 := by gcongr; exact le_add_of_nonneg_left vx
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (sub_le_sub_left h₁ _))
      (hy.rebate.mono (sub_le_sub_left h₂ _))
  have h := hp.of_sq (b := wild p.val) VExact.two
  rw [sub_sub _ ((x+y)/4) _] at h
  refine .inactive h rfl ?_
  have ab : |x-y| = x+y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h] at cop
      rw [cop, zero_sub, abs_neg, abs_of_nonneg vy, zero_add]
    · rw [min_eq_right h] at cop
      rw [cop, sub_zero, abs_of_nonneg vx, add_zero]
  rw [abs_div, ab, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [div_div, show (2:ℝ)*2 = 4 by norm_num, ← sub_sub, sub_self, zero_sub]

/-- Use four fifths of the depth and reserve four units at the wild prime.
The same choice works for every Fermat exponent from five onwards. -/
private lemma active_scale (h : 2 * 0.5507 ≤ unitGain true + unitGain false)
    (ht : 5 ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - wild p.val) (t - wild p.val - 1) →
        Local p r (g b)) ∧
      2 * (0.5507*t - wild p.val) ≤ g true + g false := by
  have vu : 0 ≤ wild p.val ∧ wild p.val ≤ 1 := by
    unfold wild; split <;> norm_num
  let z := t - 4*wild p.val
  have hz : 0 ≤ z := by unfold z; linarith_grobner [vu.2]
  -- Both flag lengths give depth at least z plus the wild loss.
  have base (b : Bool) : z + wild p.val ≤ depth p.val b (t - wild p.val) := by
    have hb : vf p.val b ≤ wild p.val := by
      cases b
      · exact half_le_self vu.1
      · exact le_rfl
    unfold z depth
    linear_combination (norm := grind only) 2 * hb
  have hd : z * (4/5) ≤ z + wild p.val - 1 := by
    unfold z
    linear_combination (norm := grind only) (ht + vu.1) / 5
  refine ⟨fun b => 2*vf p.val b + z*unitGain b, ?_, ?_⟩
  · intro b r hr
    refine Local.active b z (z*(4/5)) hr ?_ ((le_add_of_nonneg_right vu.1).trans (base b))
      (hd.trans (sub_le_sub (base b) le_rfl)) (by positivity)
      (mul_le_of_le_one_right hz (by norm_num)) ?_
    · exact vu.2.trans_lt ((show (1:ℝ) < 5 - 1 - 1 by norm_num).trans_le
        (sub_le_sub (sub_le_sub ht vu.2) vu.2))
    · rw [score_scale_one _ _ hz]; exact le_rfl
  · have e := mul_le_mul_of_nonneg_left h hz
    simp only [vf, ite_true, Bool.false_eq_true, ite_false]
    unfold z at e ⊢
    linarith_grobner only [e, vu.1]

/-- Mean local gain on the two roots. -/
lemma Input.gain (h : 2 * 0.5507 ≤ unitGain true + unitGain false) {g : ℝ} (inp : Input X Y g)
    (hr : r ^ 2 = X / Y) :
    ∃ a b, Local p r a ∧ Local p (-r) b ∧
      2 * (g - wild p.val) ≤ a + b := by
  obtain @⟨t,x,y,hx,hy,cop,ht,hm,rfl⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop hr, inactive hx hy cop ((neg_sq r).trans hr), ?_⟩
    rw [h0, mul_zero, zero_sub, two_mul]
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      have ht0 := ht.val.unique e
      exact ((show (0:ℝ) < 5 by norm_num).not_ge (hm.trans_eq ht0)).elim
  have close : JExact (r ^ 2 - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have v : VExact p.val (2:PadicAlgCl p.val) (wild p.val) := VExact.two
  have hm' := v.two_le.trans ((show (1:ℝ) ≤ 5 - 1 by norm_num).trans (sub_le_sub hm v.two_le))
  rcases close.peel_sq_one v (v.two_le.trans_lt ((show (1:ℝ) < 5 by norm_num).trans_le hm))
      hm' with e | e
  · exact ⟨_, _, good true r e,
      good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩
  · rw [add_comm (G true)] at total
    exact ⟨_, _, good false r (by simpa [ε] using e),
      good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩

def expense : ℝ := log 2 + max 0 (log 4.001 + budget) + log 2

end Fiber
end OAI.NumberTheory.Beal.Cyclic
