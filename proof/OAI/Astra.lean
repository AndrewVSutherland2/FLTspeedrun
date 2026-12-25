import OAI.Learn
import OAI.AstraPlan

/-!
# Applying small reductions and dependent telescope permutations to a finished proof

The search runs on the public proof graph. It sends only choices to Lean. Reconstruct every
replacement from the old term, including its binder domains. A whole round may pay for a
subterm once and use it at many sites, so remeasure only after rebuilding the complete graph.
The statements, constructor types and definition bodies remain fixed.
The chosen library wrappers and lambda rearrangements can use any closed partial application
as a starting point. The domains of a wrapper are read directly from the environment.

Built on Andrew Sutherland's OAI.Learn (PR 41). The final pass driver below follows that
file so the draft and the compression stages can be compiled without the search data.
-/

namespace ShortFLT.Learn
open Lean Meta ShortFLT.Proofs

namespace Astra

/-- Ordinary decimal integers, separated by whitespace. -/
def numbers (s : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut acc := 0
  let mut active := false
  for c in s.toList do
    if c.isDigit then
      acc := acc * 10 + (c.toNat - 48)
      active := true
    else if active then
      out := out.push acc
      acc := 0
      active := false
  return if active then out.push acc else out

def addPart (h : Nat) (s : String) : Nat :=
  let step (a b : Nat) := (131 * a + b) % 281474976710656
  s.toList.foldl (fun a c => step a c.toNat) (step h 46)

/-- These numbers select theorem bodies only. Reject ambiguous selections. -/
def nameCode : Name → Nat
  | .anonymous => 1
  | .str p s => addPart (nameCode p) s
  | .num p i => addPart (nameCode p) (toString i)

def rootSlots (p : Program) (src : Name) (codes : Array Nat) : CoreM (Array Nat) := do
  let mut table : Std.HashMap Nat Nat := {}
  let mut j := 0
  for n in p.names do
    if let .thmInfo _ := p.store[n]! then
      let h := if n == src then 1 else nameCode (n.replacePrefix src .anonymous)
      if table.contains h then throwError "ambiguous theorem label"
      table := table.insert h (j + 1)
    j := j + (termsOf p.store n).1.size
  let mut out := #[]
  for h in codes do
    let some i := table[h]? | throwError "theorem label {h} not found"
    out := out.push i
  return out

/-- Right child first, using one-based positions. A kind-9 pair is internal to a let. -/
def positions (g : Graph) (roots slots : Array Nat) : Array Nat := Id.run do
  let mut seen := Array.replicate g.key.size false
  let mut todo := slots.reverse.map fun i => roots[i]!
  let mut out := #[0]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen[e]! then continue
    seen := seen.set! e true
    let k := g.key[e]!
    if kind k != 9 then out := out.push e
    todo := Graph.pushKids todo k
  return out

/-- Exactly one zeta or eta reduction, or beta reduction of the indicated spine. -/
def reduceSite (x : Expr) : Option Expr := Id.run do
  match x with
  | .letE _ _ v b _ => return some (b.instantiate1 v)
  | .lam _ _ (.app f (.bvar 0)) _ =>
    if f.hasLooseBVar 0 then return none
    return some (f.lowerLooseBVars 1 1)
  | .app .. =>
    let args := x.getAppArgs
    let mut b := x.getAppFn
    for _ in args do
      unless b.isLambda do return none
      b := b.bindingBody!
    return some (b.instantiateRev args)
  | _ => return none

/-- One head contraction on a possibly overapplied term. Reattach any remaining arguments.
An intermediate term can be larger, so no intermediate gain is required. -/
def stepSite (x : Expr) : Option Expr := Id.run do
  unless x.isApp do return reduceSite x
  let args := x.getAppArgs
  let mut h := x.getAppFn
  if let .letE _ _ v b _ := h then return some (mkAppN (b.instantiate1 v) args)
  let mut j := 0
  while j < args.size && h.isLambda do
    h := h.bindingBody!
    j := j + 1
  if j == 0 then return none
  let b := h.instantiateRev (args.extract 0 j)
  return some (mkAppN b (args.extract j args.size))

/-- The last k arguments, keeping the applied closed prefix as one function. -/
def splitSite (x : Expr) (k : Nat) : Expr × Array Expr :=
  let args := x.getAppArgs
  let d := args.size - k
  (mkAppN x.getAppFn (args.extract 0 d), args.extract d args.size)

/-- Expose k syntactic binders of the library function, instantiating the preceding
closed arguments. Its eta expansion is only ever used fully applied. -/
def libraryLambda (h : Expr) (k : Nat) : CoreM Expr := do
  let .const n us := h.getAppFn | throwError "expected a constant"
  if h.hasLooseBVars then throwError "expected a closed function"
  let ci ← getConstInfo n
  let mut t := ci.type.instantiateLevelParams ci.levelParams us
  for x in h.getAppArgs do
    t := t.consumeMData
    unless t.isForall do throwError "missing binder of {n}"
    t := t.bindingBody!.instantiate1 x
  let mut b := h
  let mut dom := #[]
  for j in [0:k] do
    t := t.consumeMData
    unless t.isForall do throwError "missing argument type of {n}"
    dom := dom.push t.bindingDomain!
    t := t.bindingBody!
    b := mkApp b (mkBVar (k - 1 - j))
  for ty in dom.reverse do b := .lam `x ty b .default
  return b

/-- Move the domains too. A domain may mention only parameters that still precede it. -/
def permuteHead (x : Expr) (order : Array Nat) : Option Expr := Id.run do
  let n := order.size
  let mut b := x
  if b.hasLooseBVars then return none
  let mut pos := Array.replicate n n
  let mut dom := #[]
  for j in [0:n] do
    let i := order[j]!
    if i >= n || pos[i]! != n || !b.isLambda then return none
    pos := pos.set! i j
    dom := dom.push b.bindingDomain!
    b := b.bindingBody!
  let mut fn := b.instantiateRev (pos.map fun j => mkBVar (n - 1 - j))
  for t in [0:n] do
    let j := n - 1 - t
    let i := order[j]!
    let mut xs := #[]
    for a in [0:i] do
      if pos[a]! >= j && dom[i]!.hasLooseBVar (i - 1 - a) then return none
      xs := xs.push (mkBVar (j - 1 - pos[a]!))
    fn := .lam `x (dom[i]!.instantiateRev xs) fn .default
  if fn.hasLooseBVars then return none
  return some fn

def replay (p : Program) (g : Graph) (src : Name) : CoreM (Array Nat × Graph) := do
  let ns := numbers choices
  let mut cursor := ns[0]! + 1
  let slots ← rootSlots p src (ns.extract 1 cursor)
  let rounds := ns[cursor]!
  cursor := cursor + 1
  let mut roots := p.roots
  let mut g := g
  for r in [0:rounds] do
    let atNode := positions g roots slots
    let keep := nodesOf g (fixedRoots p roots)
    let before := g.cost
    let groups := ns[cursor + 1]!
    if atNode.size != ns[cursor]! + 1 then throwError "graph changed before round {r}"
    cursor := cursor + 2
    for _ in [0:groups] do
      let code := ns[cursor]!
      let k := if code >= 128 then 0 else code % 64
      if code > 0 && code < 128 && (k < 2 || k > 10) then throwError "unexpected arity"
      cursor := cursor + 1
      let order := ns.extract cursor (cursor + k)
      cursor := cursor + k
      let count := ns[cursor]!
      cursor := cursor + 1
      if count == 0 then throwError "empty group"
      let mut head : Expr := default
      let mut fn : Expr := default
      let mut rank := 0
      for j in [0:count] do
        rank := rank + ns[cursor]!
        cursor := cursor + 1
        if rank == 0 || rank >= atNode.size then throwError "bad position in round {r}"
        let e := atNode[rank]!
        if keep[e]! || g.rep[e]! != 0 then throwError "bad site in round {r}"
        let x := g.expr[e]!
        let mut y := x
        if code >= 192 then
          let d := code - 192
          if d == 0 || d > 8 then throwError "unexpected chain length"
          for _ in [0:d] do
            let some v := stepSite y | throwError "bad head reduction in round {r}"
            y := v
        else if code >= 128 then
          let d := code - 128
          if d == 0 || d > 6 then throwError "unexpected shift"
          y := x.liftLooseBVars 0 d
          for _ in [0:d] do y := .letE `x (mkConst ``True) (mkConst ``True.intro) y false
        else if k == 0 then
          let some v := reduceSite x | throwError "inapplicable reduction in round {r}"
          y := v
        else
          let (h, args) := splitSite x k
          if args.size != k then throwError "too few arguments"
          if j == 0 then
            head := h
            let b ← if code >= 64 then libraryLambda h k else pure h
            let some v := permuteHead b order | throwError "bad permutation in round {r}"
            let (ids, g') := g.load #[v]
            fn := g'.expr[ids[0]!]!
            g := g'
          if h != head then throwError "different functions in one group"
          y := mkAppN fn (order.map fun i => args[i]!)
        let (ids, h) := g.load #[y]
        if ids[0]! == e then throwError "unchanged site in round {r}"
        g := { h with rep := h.rep.set! e ids[0]! }
    let (rs, h) := g.rebuild roots
    if h.cost >= before then throwError "no saving in round {r}"
    logInfo m!"round {r + 1} saved {before - h.cost} expression bytes"
    roots := rs
    g := h
  if cursor != ns.size then throwError "unread choices"
  return (roots, g)

end Astra

/-- After learning, shorten `fun x₁ … xₙ => f x₁ … xₙ` to `f`.
Children come first. Look through their replacements to see shorter bodies.
Try a whole telescope even if contracting its inner part alone did not pay. -/
def finishBinders (g : Graph) (skip : Std.HashSet Nat) : Graph := Id.run do
  let mut g := g
  for e in [1:g.key.size] do
    let k := g.key[e]!
    if kind k != 4 || g.rc[e]! == 0 || g.rep[e]! != 0 || g.delicate[e]! || skip.contains e then
      continue
    let mut n := 1
    let mut b := g.view (snd k)
    while kind b == 4 && n < 20 do
      b := g.view (snd b)
      n := n + 1
    let mut f := 0
    for i in [0:n] do
      if kind b != 3 || g.key[snd b]! != pack 0 i 0 then
        f := 0
        break
      f := fst b
      b := g.view f
    if f == 0 then continue
    let mut s := f
    if g.range[f]! != 0 then
      if (List.range n).any (g.expr[f]!.hasLooseBVar ·) then continue
      let (ids, g1) := g.load #[g.expr[f]!.lowerLooseBVars n n]
      g := g1
      s := ids[0]!
    let before := g.cost
    g := g.replace e s
    if g.cost ≥ before then g := g.replace e 0
  return g


def runSearchPlan (src dest : Name) (passes : List (List Pass)) : MetaM Unit := do
  let (p, g) ← readProgram src
  let env ← getEnv
  let mut g := g
  let mut roots := p.roots
  let mut failed : Std.HashSet UInt64 := {}
  let mut sizes := #[g.cost + p.base]
  for group in passes do
    let skip := outlines p g roots
    for pass in group do
      match pass with
      | .merge => g ← mergeClosed g p.names
      | .binders => g := dropBinders g skip
      | .calls =>
        -- Later on the local definitions are those of `shareAll`, which are worth their price.
        let lets := sizes.size ≤ 2
        let (g', failed') := contract g roots skip 4 lets failed
        g := g'
        failed := failed'
      | .abbreviations =>
        let types ← IO.mkRef {}
        let mut s : State := { g, frozen := skip }
        for profit in [200, 200, 200, 60, 60, 20] do s ← round types roots 4 profit s
        g := s.g
      | .functions => g := reuse g roots (fixedRoots p roots) skip
      | .projections => g := project g p.store env (fixedRoots p roots)
      | .names => g ← shareAll g skip
      | .align => g := align g (fixedRoots p roots)
      | .bindings => g := bindOnce g (fixedRoots p roots) skip
    let (rs, h) := g.rebuild roots
    roots := rs
    g := h
    sizes := sizes.push (g.cost + p.base)
  let (rs, finalGraph) ← Astra.replay { p with roots } g src
  -- Apply these only after replay so the numbered sites stay valid.
  let keep := nodesOf finalGraph (fixedRoots p rs)
  let frozen := outlines p finalGraph rs
  let s ← round (← IO.mkRef {}) rs 2 9 { g := finalGraph, frozen } (some keep)
  let (rs, compact) := s.g.rebuild rs
  let done := finishBinders compact (outlines p compact rs)
  writeProgram { p with roots := rs } done src dest
  logInfo m!"{p.names.size} declarations, bytes {sizes}"

open Lean.Elab.Command in
/-- State a finished proof again with shorter terms. -/
elab "astra_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftTermElabM <| runSearchPlan f n [[.merge, .binders], [.calls], [.abbreviations],
    [.calls, .functions, .projections], [.names], [.abbreviations], [.calls], [.names], [.align],
    [.calls, .functions, .projections], [.align, .bindings]]

end ShortFLT.Learn
