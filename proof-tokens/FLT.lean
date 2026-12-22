import Endgame
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem noCrossing : NoCrossing := NoCrossing.assemblyStep Host.assemblyStep
  CrossingImpliesPatch.assemblyStep
    (@PatchImpliesCompression.assemblyStep (@HasPanelCert.assemblyStep HasNames.assemblyStep)
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep)
      (@CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep HasMeso.assemblyStep)
        Recut.assemblyStep

/-- Fermat's Last Theorem for all natural exponents greater than two. -/
theorem _root_.fermatLastTheorem : FermatLastTheorem := flt_of_noCrossing noCrossing
end OAI.NumberTheory.Beal
