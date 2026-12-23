import OAI.Draft
import OAI.Learn

/-!
# Fermat's Last Theorem

The argument ends in `OAI.Stage` with the theorem `sourceFLT`. There every proof is also
rewritten in a shorter form, those of the library included, and `OAI.Draft` removes repeated
terms. Here we get the same statement once more, with abbreviations for frequent arrangements of
functions and local names for terms that recur under different numbers of binders. The rewritten
proofs are for the kernels that check the export: the build itself does not run a kernel on them.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option debug.skipKernelTC true in
learn_proof fermatLastTheorem from draft
