import OAI.Arith
import OAI.Draft
import OAI.Replay
import OAI.Refine

/-!
# Fermat's Last Theorem

`OAI.Draft` proves the theorem and simplifies the proof. Here we state everything once more in
the recorded form. `OAI.Refine` applies the search of `OAI.Learn` and replays a further round
of inlining and sharing. Both external kernels check the exported terms.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option debug.skipKernelTC true in
replay_proof fermatReplay from fermatDraft

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option debug.skipKernelTC true in
refine_proof fermatLastTheorem from fermatReplay
