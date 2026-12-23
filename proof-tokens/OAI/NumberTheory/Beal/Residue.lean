/-
For the free module construction, compare Mathlib.LinearAlgebra.FreeModule.ModN.
-/
import FLT.Terms
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField
/-- Ring of integers modulo a rational integer (also defined for `n = 0`). -/
def ModO K [Field K] (n : ℕ) := 𝓞 K ⧸ Ideal.span {T n F 𝓞 K}
deriving CommRing

variable {K : Type*} [Field K] {n : ℕ}
/-- Reduction modulo a rational integer. -/
def modO n : 𝓞 K →+* ModO K n := Ideal.Quotient.mk _
theorem modO_surjective : Function.Surjective <| modO (K := K) n := Ideal.Quotient.mk_surjective
theorem modO_eq_zero {x } : modO n x = 0 ↔ T n F 𝓞 K ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
@[simp] theorem ModO.cast_self n : T n G ModO K n = 0 := by
  rw [← map_natCast <| modO n, modO_eq_zero]

namespace ModO

section
variable {«G» } [AddGroup «G»] (f : 𝓞 K →+ «G»)
/-- A homomorphism from the ring of integers into a group killed by `n` descends modulo `n`. -/
def liftAdd (h : ∀ x : «G», n • x = 0) : ModO K n →+ «G» :=
  modO n |>.toAddMonoidHom.liftOfSurjective modO_surjective mk f by
    intro x hx
    obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]

@[simp] theorem liftAdd_modO h x : liftAdd f h G modO n x = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
end

section
variable {«R» } [Ring «R»] (f : 𝓞 K →+* «R»)
/-- A ring homomorphism from the ring of integers to a ring where `n = 0` descends modulo `n`. -/
def lift (h : T n «R» = 0) : ModO K n →+* «R» :=
  Ideal.Quotient.lift _ f μ _ hx by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, h, zero_mul]

@[simp] theorem lift_modO h x :
    lift f h G modO n x = f x := Eq.refl _
end

variable {ι} [Finite ι]
variable (b : Module.Basis ι ℤ <| 𝓞 K)
def coords n : ModO K n →+ ι → ZMod n :=
  liftAdd (AddMonoidHom.pi ν i Int.castAddHom _ |>.comp V b.coord i toAddMonoidHom)
    k funext k by simp

theorem coords_modO n x i :
    coords b n G modO n x i = b.equivFun x i := by simp [coords, liftAdd_modO]

/-- Coordinate decomposition of `ModO`. -/
def equiv n : ModO K n ≃+ (ι → ZMod n) :=
  AddEquiv.ofBijective G coords b n <| by
    constructor
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨x, rfl⟩ := modO_surjective x
    have hd i : T n ℤ ∣ b.equivFun x i
    apply ZMod.intCast_zmod_eq_zero_iff_dvd .. |>.mp
    rw [← coords_modO, h]; rfl
    choose y hy using hd
    rw [modO_eq_zero]
    use b.equivFun.symm y, b.equivFun.injective J
    rw [← nsmul_eq_mul, map_nsmul]
    apply funext
    simp [hy]
    intro z
    use modO n <| b.equivFun.symm (ZMod.cast <| z ·)
    funext
    rw [coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast]

@[simp] theorem equiv_modO b n (x : 𝓞 K) (i : ι) :
    equiv b n G modO n x i = b.equivFun x i := coords_modO ..
instance [NumberField K] [NeZero n] : Finite <| ModO K n :=
  Finite.of_equiv _ (equiv F RingOfIntegers.basis K n).symm.toEquiv
theorem card K [Field K] [NumberField K] n :
    Nat.card G ModO K n = n ^ Module.finrank ℚ K := by
  rw [Nat.card_congr X equiv F RingOfIntegers.basis K n toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis <| RingOfIntegers.basis K,
    Nat.card_eq_fintype_card]

/-- Explicit representatives in an integral basis (mainly used for positive `n`). -/
def rep (x : ModO K n)  :=
  b.equivFun.symm (ZMod.cast <| equiv b n x ·)
@[simp] theorem modO_rep (b : Module.Basis ι ..) (x : ModO K n) : modO n G rep b x = x :=
  equiv b n |>.injective <| funext ν i by
    rw [equiv_modO, rep, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast]

theorem rep_bound [NeZero n] (x : ModO K n) i :
    b.equivFun G rep b x i ∈ Set.Ico 0 T n ℤ := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  use Int.natCast_nonneg _, Int.ofNat_lt.mpr <| ZMod.val_lt _
