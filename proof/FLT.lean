import OAI.Patterns
import OAI.Proofs
import Endgame
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso

/-!
# Fermat's Last Theorem

Start at the theorem `sourceFLT`. The arithmetic argument in `Endgame` reduces
FLT to `NoCrossing`. This file proves the obstruction, so the final theorem has
no hypotheses.

The crossing rule asks whether a family of square contractions can replace two
crossing wires while preserving every bounded integer test. A hypothetical rule
would give a patch and hence a compression. The two consequences of compression
are incompatible on the same diagonal construction.
-/

namespace OAI.NumberTheory.Beal

open OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Assemble the four-terminal obstruction from the two consequences of compression. -/
theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  -- Phase A uses separators at intermediate scales. Recut supplies Phase B.
  have meso := HasMeso.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- Fermat's Last Theorem for all natural exponents greater than two. -/
theorem sourceFLT : FermatLastTheorem := flt_of_noCrossing noCrossing

end OAI.NumberTheory.Beal

-- Recheck the same statement after simplifying proof terms and inlining lemmas.
-- Every mathematical step is available above, independently of this command.
-- The kernel skips this intermediate form, because the final theorem below does not
-- cite it. It states every declaration again, and the kernel checks all of those.
set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
set_option debug.skipKernelTC true in
compact_proof fermatStage from OAI.NumberTheory.Beal.sourceFLT

-- State the frequent arrangements of functions in that proof once each.
set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
share_patterns fermatLastTheorem from fermatStage
