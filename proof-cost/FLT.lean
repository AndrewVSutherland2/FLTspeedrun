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

/-!
# Fermat's Last Theorem

This is the proof that `proof-axioms` had after pull request 72 (OpenAI's proof with the changes of
the records) and everything that it uses from Mathlib and from the core library, written again so
that the kernels need fewer instructions to check it. `OAI.Notices` names the sources.

The copies have new names such as `x.17`, because the old names belong to the originals. They are
stored in `OAI.Data` in a compressed form. `OAI.Reader` reads them and adds them to the environment.
For some declarations the reader asks Lean for the type of a proof term. The two kernels
that check the export check the entire proof. Auxiliary lemmas in the reader become
definitions with opaque hints with their original proofs. The final declaration is a theorem.

Following #95, reorder arguments with shared types and proofs in mind. A small number
of partial applications keep their old interfaces. Reuse earlier statements, proofs in the
local context and subterms shared with other declarations. For polynomial identities, group
repeated subexpressions and pass their values in the smaller variable assignment. Shorten
equality transports by applying transitivity or the corresponding implication directly.
The recipes also support new shared helpers with explicit types and bodies. When
matching local hypotheses, a proof can be reused with just the variables it needs.
In choosing which common steps to name, account for both the sharing lost at other
uses and the cost of checking the new declarations. The kernel checks everything
in declaration order. In the largest auxiliary proof, keep selected lambda applications
so that repeated let substitution does not expand long chains of dependent terms.
-/

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
run_cmd Lean.Elab.Command.liftCoreM <| OAI.Reader.declare OAI.Data.names 7490961 [OAI.Data.p00,
    OAI.Data.p01, OAI.Data.p02, OAI.Data.p03, OAI.Data.p04, OAI.Data.p05, OAI.Data.p06,
    OAI.Data.p07, OAI.Data.p08]
