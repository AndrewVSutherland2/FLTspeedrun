-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-! ### Environment codec -/

namespace Codec
def port : Codec Port := Codec.fin 4
def env {α } (c : Codec α)  :=
  (c.prod <| Codec.pi k c.prod port).equiv Env.equiv

variable {σ α} {c : Codec α} {«w» «k»} {«S» : Signals σ} {z}
@[simp] theorem len_port : port.len = 2 := by
  change Nat.card F Fin _ = _
  simp
  decide

theorem fast_port : port.Fast «w» 3 := by
  simpa using Codec.fast_short (c := port)  <| by rw [len_port]; omega

theorem easy_env_iff :
    c.env.Easy «w» «S» «k» z ↔ c.Easy «w» «S» «k» (z · |>.self) ∧
      Q i c.prod port |>.Easy «w» «S» «k» ν x z x |>.nbr i := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl

section
variable (h : c.env.Easy «w» «S» «k» z)
include h
theorem Easy.self : c.Easy «w» «S» «k» (z · |>.self) :=
  easy_env_iff.mp h |>.1
theorem Easy.nbr i :
    c.prod port |>.Easy «w» «S» «k» ν x z x |>.nbr i := easy_env_iff.mp h |>.2 i
end
theorem Fast.env (h : c.Fast «w» «k») : c.env.Fast «w» <| 5*«k»+24 :=
  by
  apply (h.prod <| .pi k h.prod fast_port).equiv Env.equiv |>.mono
  simp; omega
end Codec

/-! ### Specification -/

namespace Scale
variable (s : Scale)
/-- Name space. -/
abbrev mesoNames := 2 ^ s.B (10^20)
/-- Shrink goal. -/
abbrev mesoShrink := s.B <| 2*gap
/-- Block size cap. -/
abbrev mesoSize := s.B <| 10^950
/-- Bit budget for the scheme. -/
abbrev mesoBudget := s.B <| 10^100
/-- Bit-combination width for Phase A certificates. -/
abbrev mesoWidth := s.B 1000
end Scale

structure MesoScheme (s : Scale) extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : Codec.fin s.mesoNames |>.Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (Codec.fin s.mesoNames |>.prod codec).env.src s.mesoBudget test

class HasMeso  where
  scheme s : Nonempty <| MesoScheme s
