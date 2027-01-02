import Lean

/-!
# Rebuild the smaller proof

The terms in the decoded proof form a directed acyclic graph. Number each distinct
term once, children before parents, and use those indices for the edits in
`OAI.Reductions0`. The edits share equivalent terms and simplify applications and
let bindings. Only the resulting declarations take part in the exported proof.
-/

open Lean
namespace OAI.Reduce

private structure Maps where
  seen : Std.HashMap Expr Nat := {}
  entries : Array Expr := #[default]

private partial def index (e : Expr) : StateM Maps Nat := do
  if let some i := (← get).seen[e]? then return i
  match e with
  | .app f a => discard <| index f; discard <| index a
  | .lam _ t b _ | .forallE _ t b _ => discard <| index t; discard <| index b
  | .letE _ t a b _ => discard <| index t; discard <| index a; discard <| index b
  | .proj _ _ a => discard <| index a
  | _ => pure ()
  let i := (← get).entries.size
  modify fun m => { seen := m.seen.insert e i, entries := m.entries.push e }
  return i

private def number (ds : Array Declaration) : Maps := Id.run do
  let visit : StateM Maps Unit := do
    for d in ds do d.forExprM fun e => discard <| index e
  return (visit.run {}).2

/-- The first indices name terms already in the proof, in postorder. The rest are
new nodes stored as a tag and child indices. A replacement at an old index applies
everywhere the original term occurs. -/
private structure Edits where
  terms : Maps
  links : Std.HashMap Nat Nat
  nodes : Array (Nat × Nat × Nat × Nat)

private abbrev Memo := StateM (Array (Option Expr))

private partial def expand (s : Edits) (i : Nat) : Memo Expr := do
  if let some e := (← get)[i]! then return e
  let go := expand s
  let child := fun (e : Expr) => go s.terms.seen[e]!
  let v ← if i >= s.terms.entries.size then do
      let (k, a, b, c) := s.nodes[i - s.terms.entries.size]!
      match k with
      | 0 => pure <| mkBVar a
      | 3 => pure <| mkApp (← go a) (← go b)
      | 4 => pure <| mkLambda .anonymous .default (← go a) (← go b)
      | 5 => pure <| mkForall .anonymous .default (← go a) (← go b)
      | 6 => pure <| mkLet .anonymous (← go a) (← go b) (← go c)
      | _ => pure <| s.terms.entries[a]!.updateProj! (← go b)
    else if let some j := s.links[i]? then go j
    else do
      let e := s.terms.entries[i]!
      match e with
      | .app f a => pure <| e.updateApp! (← child f) (← child a)
      | .lam _ t b _ => pure <| e.updateLambdaE! (← child t) (← child b)
      | .forallE _ t b _ => pure <| e.updateForallE! (← child t) (← child b)
      | .letE _ t a b _ => pure <| e.updateLetE! (← child t) (← child a) (← child b)
      | .proj _ _ a => pure <| e.updateProj! (← child a)
      | _ => pure e
  modify (·.set! i (some v))
  return v

private def rewrite (s : Edits) (ds : Array Declaration) : Memo (Array Declaration) := do
  let go := fun e => expand s s.terms.seen[e]!
  ds.mapM fun d => do
    match d with
    | .thmDecl a => return .thmDecl { a with type := ← go a.type, value := ← go a.value }
    | .defnDecl a => return .defnDecl { a with type := ← go a.type, value := ← go a.value }
    | .opaqueDecl a => return .opaqueDecl { a with type := ← go a.type, value := ← go a.value }
    -- Keep the original types and constructor signatures for recursor generation.
    | _ => return d

/-- Integers in the edits use base 45. Digits in the upper half continue the number. -/
private def readEdits (data : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut n := 0
  for b in data.toUTF8 do
    if b == 10 then continue
    let d := b.toNat - (if b > 92 then 36 else 35)
    n := n * 45 + d % 45
    if d < 45 then
      out := out.push n
      n := 0
  return out

def reduce (ds : Array Declaration) (data : String) : IO (Array Declaration) := do
  let terms := number ds
  let ns := readEdits data
  if terms.entries.size != ns[0]! then throw (.userError "unexpected term count")
  let mut i := 1
  let mut nodes := #[]
  while ns[i]! != 99 do
    let k := ns[i]!
    nodes := nodes.push (k, ns[i+1]!, ns[i+2]!, if k == 6 then ns[i+3]! else 0)
    i := i + (if k == 6 then 4 else 3)
  i := i + 1
  let mut links : Std.HashMap Nat Nat := {}
  while ns[i]! != 0 do
    links := links.insert ns[i]! ns[i+1]!
    i := i + 2
  let memo := Array.replicate (terms.entries.size + nodes.size) none
  return ((rewrite { terms, links, nodes } ds).run memo).1

end OAI.Reduce
