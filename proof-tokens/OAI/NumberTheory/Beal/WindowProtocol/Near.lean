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
variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}
def Near (x : Asymptotic U) (r ε : ℝ)  := |x - const U r| ≤ const U ε
lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  apply (le_abs_self _).trans
  rwa [abs_sub_comm]

lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  simpa only [map_add,  sub_le_iff_le_add'] using (le_abs_self _).trans h

lemma Near.sub (h : Near x r <| ε/2) (h' : Near y s <| ε/2) : Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub ..).trans <| (add_le_add h h').trans_eq <| by rw [← map_add, add_halves]

lemma Near.diff (h : Near (x-b) r <| ε/2) (h' : Near (y-b) s <| ε/2) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'
lemma Near.smul {g } (hg : 0 < g) (h : Near x r <| ε/g) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U _ by rw [← const_mul, mul_div_cancel₀ _ hg.ne'], ← smul_neg]
  use smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le

/-- Approaches a finite limit. -/
def Tracks (f : ℝ → Asymptotic U) (r : ℝ)  := ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

namespace Tracks
variable {f g c : ℝ → Asymptotic U}
lemma smul {a } (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) <| a*r :=
  fun _ hε => (h _ <| div_pos hε ha).mono fun _ => Near.smul ha
lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := ((h _ <| half_pos hε).and <| h' _ <| half_pos hε).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp <| ht.lower.trans <| (hle t).trans ht'.upper

lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) <| h'.le h fun t => (he t).ge
end Tracks
end OAI.NumberTheory.Beal.Asymptotic
