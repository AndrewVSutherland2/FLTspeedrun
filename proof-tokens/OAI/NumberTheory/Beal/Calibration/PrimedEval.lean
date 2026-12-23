-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.Polar
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators
variable {K} [Field K] [NumberField K]
section -- Forms
variable (s : Input K) {«M»} [AddCommGroup «M»]
def cipherVal [Module F 𝓞 K «M»] (x : Coord s.m → «M») (i : XCoord s.m)  :=
  x F .inl i - S j s.L i j • x F .inr j
def flagVal (v : FinPlace K) (x : Coord s.m → «M») (i : Fin 2)  :=
  S j V s.flag v mat i j • x F .inr j
theorem cipher_mulVec x :
    cipher s *ᵥ x = Sum.elim G cipherVal s x (x <| .inr ·) := by
  rw [cipher, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

theorem cipherFlag_mulVec v x :
    cipherFlag s v *ᵥ x = Sum.elim G cipherVal s x W flagVal s v x := by
  rw [cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  refine congrArg _ <| funext ν i J
  simp [mulVec, dotProduct, flagVal]
end -- Forms

namespace State
variable {s : Input K} {q A} [Fintype A] («S» : State s q A)
section
variable (j : A × Fin q) (x : S.P.Assign)
/-- Vector of primed outputs. -/
def primed (i : Letter s.m)  :=
  S x' S.B j.1 x' * S.P.out (x', i) j.2 x
def «X» (i : Coord s.m)  := S.primed j x <| .inl i
def «Z» (i : Coord s.m)  := S.primed j x <| .inr i
end

/-- Primed outputs in move basis. -/
def resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign)  :=
  a.mat *ᵥ S.primed j x

/-- Ask for one tap on a signal in the angle, focused on the middle. -/
def ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m  := 0)  :=
  Test.tap ⟨S.P.angle.cut, f, S.P.typed _, m⟩ h
@[simp] theorem scale_ask f h m b :
    (S.ask f h m).scale b = S.ask f M b h m := Test.scale_run ..

theorem packet_taps_eq a h m :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      S j S i S.ask (S.resp a j · i) F h (j.1,i) m := by
  have auxLemma a j x i :
    S.P.row F (S.B ⊗ₖ a.mat) (j.1,i) j.2 x = S.resp a j x i
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  grind
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [← auxLemma]
  rfl

theorem taps_eq a :
    S.taps a = S j S i S.ask (S.resp a j · i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

theorem reserve_eq a m H :
    S.reserve a m H = S j S i S.ask (S.resp a j · i) H m :=
  S.packet_taps_eq ..

section
variable (j x)
theorem resp_idle : S.resp .idle j x = S.primed j x := one_mulVec _
theorem resp_xOnly «M» h :
    S.resp G .xOnly «M» h j x = Sum.elim («M» *ᵥ S.X j x) G S.Z j x := by
  simp  [resp, Act.xOnly, fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

theorem resp_pure U t :
    S.resp W .pure s U t j x =
      Sum.elim
        (Sum.elim G cipherVal s G S.X j x (S.X j x <| .inr ·))
        G S.Z j x := by rw [Act.pure, resp_xOnly, cipher_mulVec]

theorem resp_mix U t v :
    S.resp (.mix s U t v) j x =
      Sum.elim
        (Sum.elim
          (cipherVal s <| S.X j x + S.Z j x)
          <| flagVal s v <| S.X j x + S.Z j x)
        G S.Z j x := by
  simp  [resp, Act.mix, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  rw [← mulVec_add, cipherFlag_mulVec]
  rfl
end

/-- Convert from system-normalized price. -/
theorem sum_j_denom (f : A → ℝ) : ∑ j : A × Fin q, S.P.angle.ω * f j.1 = S.denom * 𝔼 x, f x := by
  simp [← S.sum_eq_denom, Fintype.sum_prod_type, mul_assoc, mul_left_comm S.P.angle.ω]

theorem sum_j_const [Nonempty A] c : ∑ _ : A × Fin q, S.P.angle.ω * c = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom k c

theorem denom_mul_resCost a m H :
    S.denom * S.resCost a m H =
      ∑ j: A × Fin q,S i S.P.angle.ω * M C H (S.d j.1 + a.h i) (Module.finrank ℚ K
          * Real.log m):= by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]
end OAI.NumberTheory.Beal.Calibration.State
end

noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K} [Field K] [NumberField K]
  {s : Input K} {q A} [Fintype A] {«S» : State s q A}
  {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W» : World L.series}
variable {x m a H}
theorem sees_ask {f } :
    W.Sees (S.ask f H m |>.read L) x ↔ W.Assigns (k S.P.env) x ∧
      W.HasTapMod S.P.angle.cut H m μ i «w» f <| x i «w» := by
  rw [ask, Test.read_tap]
  exact World.sees_tapMod <| S.P.typed f

theorem sees_taps :
    W.Sees (S.taps a |>.read L) x ↔ W.Assigns (k S.P.env) x ∧
      R j i W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0
        μ n «w» S.resp a j G x n «w» i := by
  rw [taps_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]

theorem sees_reserve :
    W.Sees (S.reserve a m H |>.read L) x ↔ W.Assigns (k S.P.env) x ∧
      R j i W.HasTapMod S.P.angle.cut H m μ n «w» S.resp a j G x n «w» i := by
  rw [reserve_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]
