import OAI.Stage
import OAI.Patterns

/-!
# Fermat's Last Theorem

The argument ends in `OAI.Stage` with the theorem `sourceFLT`. There every proof is also
rewritten in a shorter form, those of the library included. Here we get the same statement
after stating frequent arrangements of functions once each. The rewritten proofs are for the
kernels that check the export: the build itself does not run a kernel on them.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
share_patterns fermatLastTheorem from stage
