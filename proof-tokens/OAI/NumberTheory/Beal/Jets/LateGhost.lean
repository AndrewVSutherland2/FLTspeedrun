-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ABC.Witt.Shape

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
/-- R / k. -/
def Red («k» : ℕ) («R» : Type) [CommRing «R»] := «R» ⧸ Ideal.span {T «k» «R»}
deriving CommRing

namespace Red
variable {«R»} [CommRing «R»]
variable («k»)
def «mk» : «R» →+* Red «k» «R» := Ideal.Quotient.mk _
lemma surj : Function.Surjective <| «mk» «k» («R» := «R») := Ideal.Quotient.mk_surjective

instance [Finite «R»] : Finite <| Red «k» «R» := Finite.of_surjective _ <| surj «k»
variable {«k»} in
@[simp] lemma mk_eq_zero {x } : «mk» «k» x = 0 ↔ T «k» «R» ∣ x := Ideal.Quotient.eq_zero_iff_dvd ..
variable {«k»} in
@[simp] lemma cast_self : T «k» G Red «k» «R» = 0 := by rw [← map_natCast <| «mk» «k», mk_eq_zero]
end Red
end OAI.NumberTheory.Beal.Jets

namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets
variable {«R» «T» : Type} [CommRing «R»] [CommRing «T»]
  {p : ℕ} [Fact p.Prime] {n m}
lemma map_surj (f : «R» →+* «T») : Function.Surjective f → Function.Surjective (map (p := p) (s :=
    n) f) :=
  by
  intro hf x
  use ⟨(Function.surjInv hf <| x.slot ·)⟩, ext k Function.surjInv_eq ..

section
variable (hp : T p «R» = 0)
include hp
lemma slot_p_pow i j :
    (T p W «W» p n «R» ^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial «R»
  exact Subsingleton.elim ..
  have  := CharP.charP_iff_prime_eq_zero Fact.out |>.mpr hp
  rw [← map_natCast ofFull, ← map_pow]
  split
  subst i; exact WittVector.coeff_p_pow ..
  rename_i h; exact WittVector.coeff_p_pow_eq_zero _ _ h

lemma p_pow_final : T p W «W» p u n «R» ^n = final 1 := ext <| slot_p_pow hp _
lemma cast_p_pow : T (p^n : ) W «W» p n «R» = 0 := by
  ext j
  rw [Nat.cast_pow, slot_p_pow hp, slot_zero, ite_eq_right j.isLt.ne]
end

section
variable (h : n ≤ u m)
lemma ker_late :
    RingHom.ker w V map F Red.mk p comp trunc h ≤
      RingHom.ker ((Red.mk <| p^n).comp <| ghost (p := p) («R» := «R»)) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Red.mk_eq_zero, Nat.cast_pow, ghost_def]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i.val < n
  have hh := congrArg (·.slot mk _ hi) hx
  rw [slot_map, slot_trunc, slot_zero, Red.mk_eq_zero] at hh
  let localVal := m - i.val
  have hl : localVal < p ^ localVal := Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  apply (pow_dvd_pow _ <| show n ≤ i.val + p ^ localVal by omega).trans
  simpa [pow_add] using mul_dvd_mul_left _ <| pow_dvd_pow_of_dvd hh _
  exact dvd_mul_of_dvd_left G pow_dvd_pow _ F le_of_not_gt hi _

/-- m-th ghost, from length n over R/p into R/p^n. -/
def late : «W» p n G Red p «R» →+* Red (p^n) «R» :=
  RingHom.liftOfSurjective (map _ |>.comp _)
    w X map_surj _ F Red.surj _ comp trunc_surjective h
    mk _ ker_late h

lemma late_trunc h (x : «W» p u m «R») :
    late h G map F Red.mk p G trunc h x = Red.mk (p^n) F ghost x :=
  RingHom.liftOfSurjective_comp_apply ..

lemma late_teich (x : «R») :
    late  h F teich G Red.mk p x = Red.mk _ (x ^ p^m) := by
  simpa using late_trunc (p := p) h <| teich x
end

/-- The kernel dropping to length n over R/p lies in a Teichmüller ideal,
if a sufficiently high p-th root divides p. -/
lemma teich_dvd_of_reduction {r } (hr : r ^ p^n ∣ T p «R»)
    (x : «W» p n «R») : map F Red.mk p x = 0 → teich r ∣ x := by
  intro hx
  have hd i : r ^ p^i.val ∣ x.slot i
  refine X pow_dvd_pow _ G Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos i.isLt.le trans
    <| hr.trans J
  rw [← Red.mk_eq_zero, ← slot_map, hx, slot_zero]
  choose y hy using hd
  use «mk» y
  ext
  rw [slot_teich_mul]
  exact hy _
