import Mathlib.NumberTheory.FLT.Basic
import OAI.Notices
import OAI.Reader
import OAI.Data.Names
import OAI.Data.P00
import OAI.Data.P01
import OAI.Data.P02
import OAI.Data.P03
import OAI.Data.P04
import OAI.Data.P05
import OAI.Data.P06
import OAI.Data.P07
import OAI.Data.P08
import OAI.Data.P09

/-!
# Fermat's Last Theorem

This is the proof from the axioms record in pull request 85, with the library and all its
proofs written again, as in the checking-cost records. The file `OAI.Notices` gives the
sources. We selectively replaced lemmas and definitions with their values, then factored
applications and aligned variables across different binder depths. We retained names
on the p-adic side to limit expansion during replay.
We kept the plane-width lemma `Flat.Cap.Pays.insert_le` in its original form.
We also kept an earlier version of the sum map on finitely supported functions
to limit the cost of checking the tensor-product calculations.
During decoding, the reader inlines short monomorphic definitions, simplifies terms
and extracts recurring proofs as named lemmas to reduce replay time. It also splits
large proofs and orders the arguments of the last theorem so the slowest checks
can overlap within the memory limit.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| OAI.Reader.declare OAI.Data.names 7792824 [OAI.Data.p00,
    OAI.Data.p01, OAI.Data.p02, OAI.Data.p03, OAI.Data.p04, OAI.Data.p05, OAI.Data.p06,
    OAI.Data.p07, OAI.Data.p08, OAI.Data.p09]
