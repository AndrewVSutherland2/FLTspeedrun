-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Asymptotic

/-!
# ε-close to a real constant
-/

set_option autoImplicit false
section
noncomputable section
namespace OAI.NumberTheory.Beal.Asymptotic
open Filter
variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε}
def Near (x : Asymptotic U) (r ε : ℝ)  := |x - const U r| ≤ const U ε
section
variable (h : Near x r ε)
include h
lemma Near.lower : const U C r ε ≤ x := by
  rw [map_sub, sub_le_comm]
  apply le_abs_self _ |>.trans
  rwa [abs_sub_comm]

lemma Near.upper : x ≤ const U B r ε := by
  simpa only [map_add,  sub_le_iff_le_add'] using le_abs_self _ |>.trans h
end

lemma Near.diff (h : Near C x b r <| ε/2) (h' : Near C y b s <| ε/2) :
    Near C x y C r s ε := by simpa using (by
      rw [Near, map_sub, sub_sub_sub_comm]
      exact abs_sub .. |>.trans <| add_le_add h h' |>.trans_eq <| by rw [← map_add, add_halves] :
          Near C C x b  C y b C r s ε)
lemma Near.smul {g } : OVal g → W Near x r cap ε g → Near (g • x) M g r ε := by
  intro hg h
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U _ by rw [← const_mul, mul_div_cancel₀ _ hg.ne'], ← smul_neg]
  use smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le

/-- Approaches a finite limit. -/
def Tracks (f : ℝ → Asymptotic U) (r : ℝ)  := Q ε OVal ε → tail t atTop Near F f t r ε

namespace Tracks
variable {f g : ℝ → Asymptotic U}
lemma smul {a } : Tracks f r → OVal a → Tracks (a • f ·) M a r :=
  fun h ha _ hε => X h _ G div_pos hε ha mono k Near.smul ha
variable (h : Tracks f r) (h' : Tracks g s)
include h h'
lemma le (hle : Q t f t ≤ g t) : r ≤ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := (X h _ F half_pos hε and <| h' _ <| half_pos hε).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp <| ht.lower.trans <| hle t |>.trans ht'.upper

lemma eq (he : Q t f t = g t) : r = s :=
  le_antisymm (h.le h' (he · |>.le)) <| h'.le h (he · |>.ge)
