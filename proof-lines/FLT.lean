/-
Adapted from OpenAI, ShortFLT9 and the FLTspeedrun contributions through Rudy Alvarez's
source-token record (tokens-0043). Ported to ordinary Lean for the Lines board, including
revised local estimates and the three-gap endgame of lines-0001. See LICENSE and NOTICE.
-/
import OAI.M31
import OAI.M38
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.M41
import Height

-- Assemble the unconditional proof of Fermat’s Last Theorem.
theorem fermatLastTheorem : FermatLastTheorem :=
  flt_of_global <|
    Cyclic.localBridge.global_of_spectral
      (Spectral.inequality
        (by
          constructor
          intro crossing
          have h :=
            @PatchImpliesCompression.assemblyStep
              ⟨fun M _ _ => ⟨PanelChecker.cert (Nat.nameScheme M) Nat.sumScheme.infer2⟩⟩
              HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
              (CrossingImpliesPatch.assemblyStep crossing)
          let ⟨ta, a⟩ :=
            @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep ⟨Separator.Fast.meso⟩
              h
          let ⟨tb, b⟩ := Recut.assemblyStep h
          let ⟨s, hs⟩ :=
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.exists_large (Max.max ta tb)
          let ⟨ha, hb⟩ := max_le_iff.mp hs
          let ⟨F, hF, hdiag⟩ :=
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.assemblyStep s
          let ⟨A, ⟨As, Af, f⟩⟩ := a s ha F hF
          let ⟨B, ⟨Bs, Bf, g⟩⟩ := b s hb A As Af
          let ⟨x, hx⟩ := hdiag B Bs Bf
          let ⟨i, hi⟩ := f.infer1.trans (g x)
          simp [hx] at hi
          have hi : |1 - 2 * (i : ℝ)| < 1 := by linarith
          norm_cast at hi
          grind))
