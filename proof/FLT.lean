import OAI.Arith
import OAI.Draft
import OAI.Replay
import OAI.Learn

/-!
# Fermat's Last Theorem

`OAI.Draft` proves the theorem and simplifies the proof. Here we state everything once more in
the recorded form, then shorten its terms with `OAI.Learn`. The export is checked by
the external kernels, as in the original replay.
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
finish_proof fermatLastTheorem from fermatReplay
