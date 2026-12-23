-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
def PhaseA  :=
  E «T» Q s «T» ≤ s.T →
    ∀ «F» : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ Q x Near cap 1 4 F F.val x <| A.val x

def CompressionImpliesPhaseA  := HasCompression → PhaseA
def CompressionImpliesPhaseB  := HasCompression → PhaseB
theorem diagonal_impossible : HostDiagonal → PhaseA → PhaseB → False := by
  rintro diag ⟨ta,a⟩ ⟨tb,b⟩
  obtain ⟨s,hs⟩ := Scale.exists_large _
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨«F»,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha «F» hF
  obtain ⟨«B»,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag «B» Bs Bf
  have := V V f x trans F g x diag hx
  norm_num at this
