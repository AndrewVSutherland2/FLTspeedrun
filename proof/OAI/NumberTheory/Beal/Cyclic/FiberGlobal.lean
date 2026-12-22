module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.Gain

import OAI.Arithmetic
import OAI.NumberTheory.Beal.Cyclic.Directions
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Jets.Peel

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

namespace Fiber

variable {p : ℕ} [Fact p.Prime]

variable {X Y : PadicAlgCl p} {x y t : ℝ}

/-- The fourth-root construction needs only a loss of one quarter of the
order on each input. At an active place both orders vanish. -/
inductive Input (X Y : PadicAlgCl p) (t : ℝ) : Prop where
  | mk {x y : ℝ} (hx : JExact X x (x - x/4)) (hy : JExact Y y (y - y/4))
      (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ 5 ≤ t)

lemma Input.primitive (h : Input X Y t) :
    VExact p (X-Y) t ∧ max ‖X‖ ‖Y‖ = 1 := by
  obtain ⟨hx,hy,cop,ht,-⟩ := h
  refine ⟨ht.val, ?_⟩
  have hm : Antitone (fun x : ℝ => (p:ℝ)^(-x)) :=
    fun _ _ le => rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
      (neg_le_neg le)
  rw [hx.val, hy.val, ← hm.map_min, cop, neg_zero, rpow_zero]

variable {w z : PadicAlgCl p}

private lemma inactive (hx : JExact X x (x - x/4)) (hy : JExact Y y (y - y/4))
    (cop : min x y = 0)
    (ht : VExact p (X-Y) 0) (hw : Root w) (hr : (z^2)^2 = X / Y) :
    Witness w z 0 (-wild p) := by
  have vx := cop.ge.trans (min_le_left ..)
  have vy := cop.ge.trans (min_le_right ..)
  have hp : JExact ((z^2)^2) (x-y) (x-y - (x+y)/4) := by
    have h₁ : x / 4 ≤ (x+y)/4 := by gcongr; exact le_add_of_nonneg_right vy
    have h₂ : y / 4 ≤ (x+y)/4 := by gcongr; exact le_add_of_nonneg_left vx
    rw [hr]
    exact JExact.div_loss (hx.mono (sub_le_sub_left h₁ _))
      (hy.mono (sub_le_sub_left h₂ _))
  refine witness_inactive hw cop hp ?_
  have h := ht.div hy.val
  rw [sub_div, div_self hy.val.ne, ← hr] at h
  exact h

/-- Use four fifths of the depth and reserve four units at the wild prime.
The same choice works for every Fermat exponent from five onwards. -/
private lemma active_scale
    (ht : 5 ≤ t) (hw : Root w) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p),
        JExact (r^2 - ε b) (t - wild p) (t - wild p - 1) →
        Witness w r t (g b)) ∧
      2 * (0.5507*t - wild p) ≤ g true + g false := by
  have vu := And.intro (wild_nonneg p) (wild_le p)
  let z := t - 4*wild p
  have hz : 0 < z := by unfold z; linarith_grobner [vu.2]
  -- Both flag lengths give depth at least z plus the wild loss.
  have base (b : Bool) : z + wild p ≤ depth p b (t - wild p) := by
    unfold z depth
    linear_combination (norm := grind only) 2 * vf_le p b
  have hd : z * (4/5) ≤ z + wild p - 1 := by
    unfold z
    linear_combination (norm := grind only) (ht + vu.1) / 5
  refine ⟨fun b => 2*vf p b + z*unitGain b, ?_, ?_⟩
  · intro b r hr
    exact witness_active hw ht hr ((le_add_of_nonneg_right vu.1).trans (base b))
      (hd.trans (sub_le_sub (base b) le_rfl)) hz
  · norm_num [vf, z, unitGain, ratio]
    linarith_grobner only [vu.1]

/-- Mean local gain on the two roots. -/
lemma Input.gain (inp : Input X Y t) (hw : Root w) (hr : (z^2)^2 = X / Y) :
    ∃ a b, Witness w z t a ∧ Witness w (w*z) t b ∧
      2 * (0.5507*t - wild p) ≤ a + b := by
  obtain @⟨x,y,hx,hy,cop,ht,hm⟩ := inp
  have rot : (w*z)^2 = -(z^2) := by rw [mul_pow, hw.sq, neg_one_mul]
  rcases hm with h0 | hm
  · subst t
    refine ⟨_, _, inactive hx hy cop ht.val hw hr,
      inactive hx hy cop ht.val hw (by rw [rot, neg_sq, hr]), ?_⟩
    rw [mul_zero, zero_sub, two_mul]
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.val.sub_of_ne hy.val eq
      rw [cop] at e
      have ht0 := ht.val.unique e
      exact ((show (0:ℝ) < 5 by norm_num).not_ge (hm.trans_eq ht0)).elim
  have close : JExact ((z^2)^2 - 1) t (t - 1) := by
    subst y
    have c := ht.div_loss (hy.mono (sub_le_sub_left (by norm_num : (0:ℝ)/4 ≤ 1) _))
    rw [sub_div, div_self hy.val.ne, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale hm hw
  have v : VExact p (2:PadicAlgCl p) (wild p) := VExact.two
  have hm' := v.two_le.trans ((show (1:ℝ) ≤ 5 - 1 by norm_num).trans (sub_le_sub hm v.two_le))
  rcases close.peel_sq_one v (v.two_le.trans_lt ((show (1:ℝ) < 5 by norm_num).trans_le hm))
      hm' with e | e
  · exact ⟨_, _, good true z e,
      good false (w*z) (by simpa [rot, ε, sub_eq_add_neg, add_comm] using e.neg), total⟩
  · rw [add_comm (G true)] at total
    exact ⟨_, _, good false z (by simpa [ε] using e),
      good true (w*z) (by simpa [rot, ε, sub_eq_add_neg, add_comm] using e.neg), total⟩

def expense : ℝ := log 2 + 1.1 + log 2

end Fiber
end OAI.NumberTheory.Beal.Cyclic
