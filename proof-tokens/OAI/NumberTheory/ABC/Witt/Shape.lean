-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.Beal.Profile.Shape
noncomputable section
open OAI.NumberTheory.Beal.Profile
namespace OAI.NumberTheory.ABC.Witt.W
variable {«R» «T» : Type} [CommRing «R»] [CommRing «T»]
  {«p» : ℕ} [Fact p.Prime] {m n : ℕ}
/-! ## Truncated operations -/
variable (h : m ≤ n)
lemma trunc_surjective : Function.Surjective <| trunc («p» := «p») («R» := «R») h :=
  ofFull_surjective.of_comp (g := ofFull)

@[simp] lemma trunc_teich (x : «R») : trunc («p» := «p») h F teich x = teich x := rfl

open WittVector in
/-- In a vector of length n+1 only the constant coefficient survives n shifts. -/
lemma final_shift (x : WittVector «p» «R») :
    ofFull (s := u n) (verschiebung^[n] x) =
    «mk» ν j if j.val = n then x.coeff 0 else 0 := by
  ext j
  by_cases h : j.val = n
  simpa [h] using iterate_verschiebung_coeff x n 0
  simpa [h] using iterate_verschiebung_coeff_eq_zero x <| by omega

open WittVector in
/-- Embedding into the final coordinate of W of length n+1. -/
def final : «R» →+ «W» «p» u n «R» where
  toFun x := «mk» ν j if j.val = n then x else 0
  map_zero' := by ext; simp
  map_add' x y := by
    have := final_shift (n := n) <| teichmuller «p» x + teichmuller «p» y
    rw [iterate_map_add, map_add, final_shift, final_shift, add_coeff_zero] at this
    simp_all

@[simp] lemma slot_final (x : «R») (j : Fin <| u n) :
    (final («p» := «p») x).slot j = if j.val = n then x else 0 := rfl
@[simp] lemma map_final (f : «R» →+* «T») x :
    map («p» := «p») (s := u n) f F final x = final F f x := by
  ext; simp_all [apply_ite]

lemma exact_final : Function.Exact final <| trunc («p» := «p») («R» := «R») n.le_succ := by
  intro x
  constructor
  intro hx
  use x.slot <| Fin.last n
  ext j
  simp; split
  rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
  rw [← show (⟨j, by omega⟩ : Fin n).castLE n.le_succ = j from rfl, ← slot_trunc, hx, slot_zero]
  rintro ⟨x,rfl⟩
  ext
  rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right <| by omega, slot_zero]

def ghostFun (x : «W» «p» ..) :=
  ∑ j : Fin <| u n, T «p» «R» ^ j.val * x.slot j ^ «p» ^ C n j.val
variable (x : WittVector «p» «R»)
lemma ghostFun_ofFull :
    ghostFun (n := n) F ofFull x = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
def ghost : «W» «p» u n «R» →+* «R» :=
  ofDesc ghostFun _ ghostFun_ofFull
lemma ghost_ofFull :
    ghost (n := n) F ofFull x = WittVector.ghostComponent n x := ghostFun_ofFull _

lemma ghost_def (x : «W» «p» ..) :
    ghost x = ∑ j : Fin <| u n, T «p» «R» ^ j.val * x.slot j ^ «p» ^ C n j.val := rfl
@[simp] lemma ghost_teich (x : «R») : ghost (n := n) («p» := «p») F teich x = x ^ «p» ^ n := by
  change ghost  F ofFull _ = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]

lemma ghost_dvd (x : «W» «p» u n «R») : T «p» «R» ∣ base x ^ «p» ^ n - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum μ i _ dvd_mul_of_dvd_left G dvd_pow_self _ F Nat.succ_ne_zero _ _

instance [Finite «R»] : Finite <| «W» «p» n «R» := Finite.of_equiv _ slotEquiv.symm

/-! ## Weighted shape -/

variable («p» n)
/-- W with the usual positive grading. -/
abbrev shape : Shape where
  «X» := «W» «p» n
  group := by intros; infer_instance
  D := Fin n
  «w» i := «p» ^ i.val
  pos i := pow_pos (Fact.out («p» := p.Prime)).pos _
  coord := slotEquiv
  map f := map f |>.toAddMonoidHom
  scale r := AddMonoidHom.mulLeft <| teich r
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul

abbrev final_op : Shape.Unary («p»^n) 1 .id <| shape «p» <| u n where
  f := final
  map_f := map_final
  f_scale c x := by
    ext j
    simp_all [slot_teich_mul]

lemma reflects_final : final_op «p» n |>.Reflects := by
  intro
  use Fin.last n
  constructor
  simp
  exact ν x ite_eq_left rfl

abbrev ghost_op : Shape.Unary 1 («p»^n) G shape «p» u n .id where
  f := ghost.toAddMonoidHom
  map_f f x := (by
    simp [ghost_def] : ghost G map f x = f F ghost x).symm
  f_scale  := by simp

abbrev mul_op : Shape.Bilin G shape «p» n G shape «p» n <| shape «p» n where
  f := AddMonoidHom.mul
  map_f f := by simp
  scale_l c := mul_assoc _
  scale_r c x := mul_left_comm x _

variable {n}
abbrev trunc_op  : Shape.Unary 1 1 G shape «p» n <| shape «p» m where
  f := trunc h |>.toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul F trunc h ..
