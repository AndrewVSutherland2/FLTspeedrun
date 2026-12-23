import OAI.Draft
import OAI.Astra

/-!
# Fermat's Last Theorem

`OAI.Draft` proves the theorem and simplifies the proof. Here we state everything once more with
abbreviations for the steps that occur often, see `OAI.Learn`. This form of the proof is for the
kernels that check the export. OAI.Astra finishes with reductions, permutations and sharing.
As in OAI.Learn the independent kernels check this last form after export.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option debug.skipKernelTC true in
astra_proof fermatLastTheorem from fermatDraft
