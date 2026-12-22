-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale)
/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin
abbrev Invoc := s.Header × s.Cables
abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := (fin _).prod bool
abbrev headerCodec : Codec s.Header := s.pidCodec.prod <| bool.prod s.pinCodec
abbrev cablesCodec : Codec s.Cables := pi fun _ => word _
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

/-! ## Host codec bounds  -/

set_option exponentiation.threshold 6000
variable {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp 
theorem pin_len : s.pinCodec.len ≤ 2*s.L+2 := by
  rw [len_prod, len_bool, len_fin, Nat.succ_le_succ_iff,
    Nat.clog_le_iff_le_pow <| by decide, D, N, ← pow_mul, Nat.mul_comm s.L]
  apply Nat.pow_lt_pow_right _ <| Nat.lt_succ_self _
  decide

theorem header_len : s.headerCodec.len ≤ 3*s.L+3 := by
  rw [len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega

theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L := by
  apply (fast_word _).mono
  simp
theorem fast_pinCodec : s.pinCodec.Fast w <| s.B <| 10^8 := by
  have h := s.pin_len
  simp at h
  apply ((fast_fin _).prod fast_bool).mono
  diag_bound s [h]

theorem fast_headerCodec : s.headerCodec.Fast w <| s.B <| 10^9 :=
  by
  apply (s.fast_pidCodec.prod <| fast_bool.prod s.fast_pinCodec).mono
  diag_bound s
theorem fast_cablesCodec : s.cablesCodec.Fast w <| s.B <| peak+10^8 :=
  by
  apply (Fast.pi fun _ => fast_word _).mono
  simp only [Nat.card_fin]; diag_bound s
theorem fast_invocCodec : s.invocCodec.Fast w <| s.B <| peak+10^9 :=
  by
  apply (s.fast_headerCodec.prod s.fast_cablesCodec).mono
  diag_bound s
theorem easy_neighbor {σ } {S } {k } {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) i :
    s.pidCodec.Easy w S (k+1) fun x => s.neighbor (p x) i := by
  intro j
  change Fin s.L at j
  exact (h j).map fun b => if j = i then !b else b
end Scale

namespace Host
variable {s : Scale}
/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s)  where
  bound p b i c : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B <| 10^1200) F.run
end Host

/-- Diagonalizing host specification. -/
def HostDiagonal  :=
  ∀ s , ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
