import OAI.Learn
import OAI.Additions
import OAI.Redirects
import OAI.Inlined

/-!
# Sharing terms across local contexts

After `finishProof`, many subterms differ only in the positions of the variables they use.
An offline search compares terms after beta, zeta and eta reduction. It tries a shared
function when its parameters can be matched against a call, or a sequence of local
definitions when a few variables need new positions. It also inlines small declarations
and contracts applications made cheaper by the inlining.

The search charges a node only when it gains its first reference, and credits it only
when it loses its last. The three tables record the selected changes relative to the graph
of `finishProof`. Applying all redirects while rebuilding the graph lets one change cover
every use of a subterm. The export contains ordinary terms for both kernels to check.
-/

namespace ShortFLT.Refine

open Lean ShortFLT.Learn

/-- Read nonnegative decimal integers separated by spaces or newlines. -/
def numbers (s : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut n := 0
  let mut active := false
  for b in s.toUTF8 do
    if b >= 48 && b <= 57 then
      active := true
      n := n * 10 + (b.toNat - 48)
    else if active then
      out := out.push n
      n := 0
      active := false
  return if active then out.push n else out

/-- The node numbers use the order of `readProgram`. Check it before replaying the edits. -/
def refineGraph (g : Graph) : CoreM Graph := do
  let checksum := g.key.foldl (fun s k => (s * 31 + k) % 1000000007) 0
  unless g.key.size == 1549734 && checksum == 949762133 do
    throwError "unexpected graph of {g.key.size} nodes, checksum {checksum}"
  -- The additional nodes use Learn.pack, with both fields written as decimal numbers.
  let extra := numbers additions
  let mut key := g.key
  for j in [0:extra.size:3] do
    key := key.push (pack extra[j]! extra[j+1]! extra[j+2]!)
  let edits := numbers redirects
  let mut rep := Array.replicate key.size 0
  for j in [0:edits.size:2] do
    rep := rep.set! edits[j]! edits[j+1]!
  return { g with key, rep }

/-- Only declarations with charged roots have numbers. Constructors and recursors
are handled together with their inductive type, just as in `writeProgram`. -/
def retained (p : Program) : Program := Id.run do
  let drop : Std.HashSet Nat := .ofArray (numbers inlined)
  let mut names := #[]
  let mut roots := #[]
  let mut i := 0
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    if k == 0 || !drop.contains i then
      names := names.push n
      for l in [j:j+k] do roots := roots.push p.roots[l]!
    if k > 0 then i := i + 1
    j := j + k
  return { p with names, roots }

open Lean.Elab.Command in
/-- Use the original names when numbering the intermediate proof. Only the revised
declarations are kept in the environment. -/
elab "refine_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftTermElabM do
    let (p, g) ← withoutModifyingEnv do
      finishProof f n
      readProgram n
    writeProgram (retained p) (← refineGraph g) n n

end ShortFLT.Refine
