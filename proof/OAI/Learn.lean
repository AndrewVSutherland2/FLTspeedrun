import OAI.Patterns
import OAI.Proofs

/-!
# Learning abbreviations from a finished proof

The score counts every distinct subterm of the proof once. The same few steps, however, occur
in thousands of places with different arguments or below different numbers of binders, and
there every copy is charged. This file takes a finished proof, looks for such repetitions, and
states the proof again with shorter terms.

`Graph` holds all terms of the proof, with one node for each distinct term and the number of
references to it, so the price of a change in the whole proof is known exactly. The passes are:

* `mergeClosed`: one term for each instance and each proof of a closed proposition.
* `dropBinders`, `project`, `contract`: `f` for `fun x => f x`, a primitive projection for a
  projection function, and the value of a function that is hardly ever called.
* `round`: abbreviations. We look for applications with a frequent head in one of the
  arguments. The most specific pattern that covers all places becomes a closed function
  `fun x₁ … xₖ => pattern`, and the places apply it to what differs between them. Such a
  function is written out only once, and it needs neither a name nor a statement.
* `reuse`: calls of closed functions that occur in the proof anyway.
* `shareAll`: local names for terms that recur under different numbers of binders.
* `align`: unused local names around a term, which make it equal to a copy further inside.
* `bindOnce`: a local definition for a function that is written and called only once.

The results are ordinary declarations, so every kernel can check them.
-/

namespace ShortFLT.Learn
open Lean Meta ShortFLT.Proofs

unsafe def addrImpl (e : Expr) : Nat := (ptrAddrUnsafe e).toNat

/-- The address of an expression. The graph keeps the expressions of its nodes alive. -/
@[implemented_by addrImpl] opaque addr (e : Expr) : Nat

/-! ### The graph

A node is a number: four bits for the kind of the term, then two numbers for its parts.
Kinds: 0 bound variable, 1 sort, 2 constant, 3 application, 4 lambda, 5 function type,
6 let (type, and a node of kind 9 for value and body), 7 projection, 8 literal. -/

@[inline] def pack (t a b : Nat) : Nat := t ||| (a <<< 4) ||| (b <<< 33)
@[inline] def kind (k : Nat) : Nat := k &&& 15
@[inline] def fst (k : Nat) : Nat := (k >>> 4) &&& 536870911
@[inline] def snd (k : Nat) : Nat := k >>> 33

/-- The kernel compares instances for the completions of the algebraic numbers by unfolding
them, unless both sides are written in the same way. Their types and instances therefore
stay as they are, with the proofs that a number is prime on which they depend. -/
def isDelicate (n : Name) : Bool :=
  let s := n.toString
  ["Padic", "WittVector", "Completion", "AlgebraicClosure", "Jets.", "Valued", "Perfection",
    "PreTilt", "instFact", "fact_prime", "Fact.mk"].any fun t => (s.splitOn t).length > 1

def maxSize : Nat := 1152921504606846976

structure Graph where
  /-- The nodes. The number 0 is not used. -/
  key : Array Nat := #[0]
  tab : Std.HashMap Nat Nat := {}
  /-- One more than the largest index of a variable that is free in the term. -/
  range : Array Nat := #[0]
  expr : Array Expr := #[default]
  /-- The size of the term when it is written out without sharing, up to `maxSize`. -/
  size : Array Nat := #[0]
  /-- Whether the term mentions one of the completed fields, see `isDelicate`. -/
  delicate : Array Bool := #[false]
  ids : Std.HashMap Nat Nat := {}
  leaves : Array Expr := #[]
  prices : Array Nat := #[]
  leafId : Std.HashMap Expr Nat := {}
  leafDelicate : Array Bool := #[]
  /-- The number of references to a node. -/
  rc : Array Nat := #[0]
  /-- A node with an equal term that is written in place of this one, or 0. -/
  rep : Array Nat := #[0]
  cost : Nat := 0
  deriving Inhabited

namespace Graph

@[inline] def exprOf (g : Graph) (k : Nat) : Expr :=
  match kind k with
  | 0 => .bvar (fst k)
  | 3 => .app g.expr[fst k]! g.expr[snd k]!
  | 4 => .lam `x g.expr[fst k]! g.expr[snd k]! .default
  | 5 => .forallE `x g.expr[fst k]! g.expr[snd k]! .default
  | 6 => let p := g.key[snd k]!; .letE `x g.expr[fst k]! g.expr[fst p]! g.expr[snd p]! false
  | 7 => match g.leaves[fst k]! with
    | .proj s i _ => .proj s i g.expr[snd k]!
    | e => e
  | 9 => default
  | _ => g.leaves[fst k]!

@[inline] def delicateOf (g : Graph) (k : Nat) : Bool :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => g.delicate[fst k]! || g.delicate[snd k]!
  | 7 => g.delicate[snd k]!
  | 2 => g.leafDelicate[fst k]!
  | _ => false

@[inline] def rangeOf (g : Graph) (k : Nat) : Nat :=
  match kind k with
  | 0 => fst k + 1
  | 3 | 6 => max g.range[fst k]! g.range[snd k]!
  | 4 | 5 | 9 => max g.range[fst k]! (g.range[snd k]! - 1)
  | 7 => g.range[snd k]!
  | _ => 0

@[inline] def sizeOf (g : Graph) (k : Nat) : Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => min maxSize (g.size[fst k]! + g.size[snd k]! + 1)
  | 7 => min maxSize (g.size[snd k]! + 1)
  | _ => 1

/-- The node for a term, given by its parts. -/
def node (g : Graph) (k : Nat) : Nat × Graph :=
  match g.tab[k]? with
  | some i => (i, g)
  | none =>
    let i := g.key.size
    let s := g.sizeOf k
    let e := g.exprOf k
    let r := g.rangeOf k
    let d := g.delicateOf k
    (i, { g with
      delicate := g.delicate.push d, size := g.size.push s
      key := g.key.push k, tab := g.tab.insert k i, range := g.range.push r
      expr := g.expr.push e, ids := g.ids.insert (addr e) i
      rc := g.rc.push 0, rep := g.rep.push 0 })

@[inline] def app (g : Graph) (f a : Nat) : Nat × Graph := g.node (pack 3 f a)

/-- A sort, a constant, a literal, or the field name of a projection. -/
def leaf (g : Graph) (e : Expr) : Nat × Graph :=
  match g.leafId[e]? with
  | some i => (i, g)
  | none =>
    let i := g.leaves.size
    let p := match e with
      | .const _ us => 9 + 4 * us.length
      | .lit (.natVal n) => 5 + (max (Nat.log2 n + 1) 1 + 7) / 8
      | .lit (.strVal s) => 5 + s.utf8ByteSize
      | _ => 5
    let d := match e with
      | .const n _ => isDelicate n
      | _ => false
    (i, { g with
      leaves := g.leaves.push e, prices := g.prices.push p, leafId := g.leafId.insert e i
      leafDelicate := g.leafDelicate.push d })

/-- The canonical bytes of a node. -/
@[inline] def price (prices : Array Nat) (k : Nat) : Nat :=
  match kind k with
  | 0 => 5
  | 3 | 4 | 5 => 9
  | 6 | 7 => 13
  | 9 => 0
  | _ => prices[fst k]!

@[inline] def pushKids (st : Array Nat) (k : Nat) : Array Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => (st.push (fst k)).push (snd k)
  | 7 => st.push (snd k)
  | _ => st

partial def incGo (key rep prices : Array Nat) (st rc : Array Nat) (cost : Nat) :
    Array Nat × Nat :=
  if st.size == 0 then (rc, cost) else
  let e := st.back!
  let st := st.pop
  let r := rc[e]!
  let rc := rc.set! e (r + 1)
  if r > 0 then incGo key rep prices st rc cost else
  let p := rep[e]!
  if p != 0 then incGo key rep prices (st.push p) rc cost else
  let k := key[e]!
  incGo key rep prices (pushKids st k) rc (cost + price prices k)

partial def decGo (key rep prices : Array Nat) (st rc : Array Nat) (cost : Nat) :
    Array Nat × Nat :=
  if st.size == 0 then (rc, cost) else
  let e := st.back!
  let st := st.pop
  let r := rc[e]! - 1
  let rc := rc.set! e r
  if r > 0 then decGo key rep prices st rc cost else
  let p := rep[e]!
  if p != 0 then decGo key rep prices (st.push p) rc cost else
  let k := key[e]!
  decGo key rep prices (pushKids st k) rc (cost - price prices k)

/-- Add a reference to each of the nodes. -/
def inc (g : Graph) (es : Array Nat) : Graph :=
  let rc := g.rc
  let g := { g with rc := #[] }
  let (rc, cost) := incGo g.key g.rep g.prices es rc g.cost
  { g with rc, cost }

/-- Drop a reference to each of the nodes. -/
def dec (g : Graph) (es : Array Nat) : Graph :=
  let rc := g.rc
  let g := { g with rc := #[] }
  let (rc, cost) := decGo g.key g.rep g.prices es rc g.cost
  { g with rc, cost }

/-- Write the node `s` in place of the node `e`, where `s = 0` stands for `e` itself. -/
def replace (g : Graph) (e s : Nat) : Graph :=
  let old := g.rep[e]!
  if g.rc[e]! == 0 then { g with rep := g.rep.set! e s } else
  let k := g.key[e]!
  let g := if s == 0 then
      let g := g.inc (pushKids #[] k)
      { g with cost := g.cost + price g.prices k }
    else g.inc #[s]
  let g := if old == 0 then
      let g := g.dec (pushKids #[] k)
      { g with cost := g.cost - price g.prices k }
    else g.dec #[old]
  { g with rep := g.rep.set! e s }

/-- The parts of the term that is written for a node. -/
partial def view (g : Graph) (e : Nat) : Nat :=
  let r := g.rep[e]!
  if r == 0 then g.key[e]! else g.view r

/-- The longest closed prefix of an application, and the arguments after it. -/
partial def spine (g : Graph) (e : Nat) (acc : List Nat := []) : Nat × List Nat :=
  let k := g.view e
  if kind k == 3 && g.range[e]! != 0 then g.spine (fst k) (snd k :: acc) else (e, acc)

/-- The same, with the number of arguments only. -/
partial def headArity (g : Graph) (e n : Nat) : Nat × Nat :=
  let k := g.view e
  if kind k == 3 && g.range[e]! != 0 then g.headArity (fst k) (n + 1) else (e, n)

/-- Whether a node can be the head of a pattern. -/
def isHead (g : Graph) (h : Nat) : Bool :=
  g.range[h]! == 0 && (let t := kind (g.view h); t == 2 || t == 3 || t == 4)

partial def loadGo (st : Array Expr) (loc : Std.HashMap Nat Nat) (g : Graph) :
    Std.HashMap Nat Nat × Graph :=
  if st.size == 0 then (loc, g) else
  let e := st.back!
  let look (loc : Std.HashMap Nat Nat) (g : Graph) (e : Expr) : Nat :=
    match g.ids[addr e]? with
    | some i => i
    | none => loc.getD (addr e) 0
  if look loc g e != 0 then loadGo st.pop loc g else
  let two (st : Array Expr) (loc : Std.HashMap Nat Nat) (g : Graph) (t : Nat) (a b : Expr) :=
    let i := look loc g a
    let j := look loc g b
    if i != 0 && j != 0 then
      let (n, g) := g.node (pack t i j)
      loadGo st.pop (loc.insert (addr e) n) g
    else
      let st := if j == 0 then st.push b else st
      loadGo (if i == 0 then st.push a else st) loc g
  match e with
  | .app f a => two st loc g 3 f a
  | .lam _ a b _ => two st loc g 4 a b
  | .forallE _ a b _ => two st loc g 5 a b
  | .letE _ a v b _ =>
    let i := look loc g a
    let j := look loc g v
    let l := look loc g b
    if i != 0 && j != 0 && l != 0 then
      let (p, g) := g.node (pack 9 j l)
      let (n, g) := g.node (pack 6 i p)
      loadGo st.pop (loc.insert (addr e) n) g
    else
      let st := if l == 0 then st.push b else st
      let st := if j == 0 then st.push v else st
      loadGo (if i == 0 then st.push a else st) loc g
  | .proj s i x =>
    let j := look loc g x
    if j == 0 then loadGo (st.push x) loc g else
    let (l, g) := g.leaf (.proj s i (.sort .zero))
    let (n, g) := g.node (pack 7 l j)
    loadGo st.pop (loc.insert (addr e) n) g
  | .mdata _ x =>
    let j := look loc g x
    if j == 0 then loadGo (st.push x) loc g else loadGo st.pop (loc.insert (addr e) j) g
  | .bvar i =>
    let (n, g) := g.node (pack 0 i 0)
    loadGo st.pop (loc.insert (addr e) n) g
  | _ =>
    let t := match e with | .sort _ => 1 | .const .. => 2 | _ => 8
    let (l, g) := g.leaf e
    let (n, g) := g.node (pack t l 0)
    loadGo st.pop (loc.insert (addr e) n) g

/-- Read expressions into the graph. -/
def load (g : Graph) (es : Array Expr) : Array Nat × Graph :=
  let (loc, g) := loadGo es.reverse {} g
  (es.map fun e => match g.ids[addr e]? with
    | some i => i
    | none => loc.getD (addr e) 0, g)

/-- A new graph with the terms of the given nodes, all replacements carried out. -/
partial def rebuildGo (g : Graph) (st mp : Array Nat) (h : Graph) : Array Nat × Graph :=
  if st.size == 0 then (mp, h) else
  let e := st.back!
  if mp[e]! != 0 then g.rebuildGo st.pop mp h else
  let r := g.rep[e]!
  if r != 0 then
    let m := mp[r]!
    if m != 0 then g.rebuildGo st.pop (mp.set! e m) h else g.rebuildGo (st.push r) mp h
  else
  let k := g.key[e]!
  match kind k with
  | 3 | 4 | 5 | 6 | 9 =>
    let i := mp[fst k]!
    let j := mp[snd k]!
    if i != 0 && j != 0 then
      let (n, h) := h.node (pack (kind k) i j)
      g.rebuildGo st.pop (mp.set! e n) h
    else
      let st := if j == 0 then st.push (snd k) else st
      g.rebuildGo (if i == 0 then st.push (fst k) else st) mp h
  | 7 =>
    let j := mp[snd k]!
    if j == 0 then g.rebuildGo (st.push (snd k)) mp h else
    let (n, h) := h.node (pack 7 (fst k) j)
    g.rebuildGo st.pop (mp.set! e n) h
  | _ =>
    let (n, h) := h.node k
    g.rebuildGo st.pop (mp.set! e n) h

def rebuild (g : Graph) (roots : Array Nat) : Array Nat × Graph :=
  let h : Graph := { leaves := g.leaves, prices := g.prices, leafId := g.leafId
                     leafDelicate := g.leafDelicate }
  let (mp, h) := g.rebuildGo roots.reverse (Array.replicate g.key.size 0) h
  let rs := roots.map (mp[·]!)
  (rs, h.inc rs)

/-- Whether `e` is `a` with its free variables raised by `d`, below `c` binders. -/
partial def isLift (g : Graph) (a e d c : Nat) : Bool :=
  if g.range[a]! ≤ c then a == e else
  let k := g.key[a]!
  let l := g.key[e]!
  kind k == kind l && match kind k with
    | 0 => fst l == fst k + d
    | 3 | 6 => g.isLift (fst k) (fst l) d c && g.isLift (snd k) (snd l) d c
    | 4 | 5 | 9 => g.isLift (fst k) (fst l) d c && g.isLift (snd k) (snd l) d (c + 1)
    | 7 => fst k == fst l && g.isLift (snd k) (snd l) d c
    | _ => false

/-- Whether the pattern `p`, whose `n` outer variables stand for `args`, is `e`. -/
partial def fits (g : Graph) (n : Nat) (args : Array Nat) (p e d : Nat) : Bool :=
  if g.range[p]! ≤ d then p == e else
  let k := g.view p
  if kind k == 0 then
    let a := args[n - 1 - (fst k - d)]!
    if d == 0 then a == e else g.isLift a e d 0
  else
  let l := g.view e
  kind k == kind l && match kind k with
    | 3 | 6 => g.fits n args (fst k) (fst l) d && g.fits n args (snd k) (snd l) d
    | 4 | 5 | 9 => g.fits n args (fst k) (fst l) d && g.fits n args (snd k) (snd l) (d + 1)
    | 7 => fst k == fst l && g.fits n args (snd k) (snd l) d
    | _ => false

end Graph

/-! ### The declarations -/

/-- The declarations of the project, with those of the current file. -/
def declarations (env : Environment) : Store := Id.run do
  let mut store : Store := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`OAI, `Factor, `Endgame, `Height, `FLT, `ShortFLT].contains m.getRoot then
      for c in md.constants do store := store.insert c.name c
  for (n, c) in env.constants.map₂ do store := store.insert n c
  return store

/-- The terms of a declaration that are charged, and the charge for the declaration. -/
def termsOf (p : Store) (n : Name) : Array Expr × Nat :=
  match p[n]! with
  | .inductInfo a =>
    (#[a.type] ++ (a.ctors.map fun k => p[k]!.type).toArray, 21 + 4 * a.ctors.length)
  | .thmInfo a => (#[a.type, a.value], 13)
  | .defnInfo a => (#[a.type, a.value], 18)
  | .opaqueInfo a => (#[a.type, a.value], 13)
  | _ => (#[], 0)

/-- Universe parameters by position, as in the score. -/
def levelName (i : Nat) : Name := (`u).appendIndexAfter i

def canonicalLevels (ps : List Name) (e : Expr) : Expr :=
  if ps.isEmpty then e else
    e.instantiateLevelParams ps ((List.range ps.length).map fun i => .param (levelName i))

/-! ### Patterns -/

/-- An abbreviation, with the values of its parameters at every place that it covers. -/
structure Pattern where
  fn : Expr
  args : Array (Array Nat)
  /-- The abbreviation is a type, an instance or a function. -/
  guarded : Bool

abbrev Types := IO.Ref (Std.HashMap Nat Expr)

def typeOfHead (g : Graph) (types : Types) (h : Nat) : MetaM Expr := do
  if let some t := (← types.get)[h]? then return t
  let t ← inferType g.expr[h]!
  types.modify (·.insert h t)
  return t

/-- Unknowns for the first `k` arguments of a function of type `ty`, and the type of the result. -/
def unknowns (ty : Expr) (k : Nat) : MetaM (Option (Array Expr × Expr)) := do
  let mut ty := ty
  let mut xs := #[]
  let mut j := 0
  for _ in [0:k] do
    unless ty.isForall do
      ty ← whnf (ty.instantiateRevRange j xs.size xs)
      j := xs.size
      unless ty.isForall do return none
    xs := xs.push (← mkFreshExprMVar (ty.bindingDomain!.instantiateRevRange j xs.size xs))
    ty := ty.bindingBody!
  return some (xs, ty.instantiateRevRange j xs.size xs)

/-- If all entries of a column are applications of one closed function, that function
and the columns of its arguments. -/
def commonHead (g : Graph) (c : Array Nat) : Option (Nat × Array (Array Nat)) := Id.run do
  let (h, as) := g.spine c[0]!
  if as.isEmpty || !g.isHead h then return none
  let r := as.length
  let mut cols := Array.replicate r (Array.mkEmpty c.size)
  for e in c do
    let (h', as) := g.spine e
    if h' != h || as.length != r then return none
    let mut j := 0
    for a in as do
      cols := cols.modify j (·.push a)
      j := j + 1
  return some (h, cols)

def isConstant (g : Graph) (c : Array Nat) : Bool :=
  let a := c[0]!
  g.range[a]! == 0 && c.all (· == a)

/-- The number of different entries. -/
def variety (c : Array Nat) : Nat :=
  (c.foldl (fun (s : Std.HashSet Nat) a => s.insert a) {}).size

/-- What the places of a pattern have in common, apart from the head and the number of its
arguments: one argument is an application of the head `f` to `m` arguments, or it is the
closed term `f`, or it is equal to the argument with number `f`. -/
inductive Link where
  | head (f m : Nat)
  | closed (f : Nat)
  | equal (f : Nat)

/-- The most specific pattern for the places `occ`, all of which are applications of `h` to
`n` arguments, where the one with number `i` is as given by the link. -/
def findPattern (g : Graph) (types : Types) (h n i : Nat) (link : Link) (occ : Array Nat) :
    MetaM (Option Pattern) := do
  let some (xs, _) ← unknowns (← typeOfHead g types h) n | return none
  let x := xs[i]!
  let mut ys := #[]
  match link with
  | .head f m =>
    let some (zs, res) ← unknowns (← typeOfHead g types f) m | return none
    unless ← isDefEq (← inferType x) res do return none
    unless ← isDefEq x (mkAppN g.expr[f]! zs) do return none
    ys := zs
  | .closed f => unless ← isDefEq x g.expr[f]! do return none
  | .equal j => unless ← isDefEq x xs[j]! do return none
  let m := ys.size
  let mut cols := Array.replicate (n + m) (Array.mkEmpty occ.size)
  for e in occ do
    let mut j := 0
    for a in (g.spine e).2 do
      if j == i then
        if m != 0 then
          let mut l := n
          for b in (g.spine a).2 do
            cols := cols.modify l (·.push b)
            l := l + 1
      else cols := cols.modify j (·.push a)
      j := j + 1
  -- Equal columns share an unknown, and constant ones need none.
  let mut table : Std.HashMap (Array Nat) Expr := {}
  let mut todo : Array (Expr × Array Nat) := #[]
  let mut open_ : Array (Expr × Array Nat) := #[]
  let mut next : Array (Expr × Array Nat) := #[]
  for j in [0:n] do if j != i then next := next.push (xs[j]!, cols[j]!)
  for j in [0:m] do next := next.push (ys[j]!, cols[n + j]!)
  let mut fuel := 40
  repeat
    for (y, c) in next do
      if ← y.mvarId!.isAssigned then continue
      if isConstant g c then
        if ← isDefEq y g.expr[c[0]!]! then continue
      match table[c]? with
      | some z => if ← isDefEq y z then continue
      | none => table := table.insert c y
      todo := todo.push (y, c)
      open_ := open_.push (y, c)
    next := #[]
    -- Expand a column whose entries begin in the same way, if that needs no more unknowns.
    while todo.size > 0 && next.isEmpty && fuel > 0 do
      let (y, c) := todo.back!
      todo := todo.pop
      if ← y.mvarId!.isAssigned then continue
      let some (k, sub) := commonHead g c | continue
      let fresh := sub.foldl (init := 0) fun s c =>
        if isConstant g c || table.contains c then s else s + 1
      if fresh > 1 then continue
      let some (zs, _) ← unknowns (← typeOfHead g types k) sub.size | continue
      unless ← isDefEq y (mkAppN g.expr[k]! zs) do continue
      fuel := fuel - 1
      table := table.erase c
      next := zs.zip sub
    if next.isEmpty then break
  -- Collect the unknowns that are left, with those in their types.
  let body ← instantiateMVars (mkAppN g.expr[h]! xs)
  let mut colOf : Std.HashMap MVarId (Array Nat) := {}
  for (y, c) in open_ do
    unless ← y.mvarId!.isAssigned do colOf := colOf.insert y.mvarId! c
  let mut ids := (body.collectMVars {}).result
  let mut tys : Array Expr := #[]
  let mut j := 0
  while j < ids.size do
    let t ← instantiateMVars (← ids[j]!.getType)
    tys := tys.push t
    for d in (t.collectMVars {}).result do
      unless ids.contains d do ids := ids.push d
    j := j + 1
  if ids.isEmpty || ids.size > 40 then return none
  -- Parameters with few different values come first, so that applications share prefixes.
  let mut rest : Array (Nat × MVarId × Expr) := #[]
  for d in ids, t in tys do
    let some c := colOf[d]? | return none
    rest := rest.push (variety c, d, t)
  let mut ps := #[]
  let mut types' := #[]
  let mut args := #[]
  while rest.size > 0 do
    let mut best : Option Nat := none
    for l in [0:rest.size] do
      let (v, _, t) := rest[l]!
      let free := rest.all fun (_, d, _) => (t.findMVar? (· == d)).isNone
      if free && (match best with | none => true | some b => v < rest[b]!.1) then best := some l
    let some b := best | return none
    let (_, d, t) := rest[b]!
    ps := ps.push (mkMVar d)
    types' := types'.push t
    args := args.push colOf[d]!
    rest := rest.eraseIdx! b
  let ty ← whnfCore (← instantiateMVars (← inferType body))
  let guarded := ty.isSort || ty.isForall || (← isClass? ty).isSome
  let mut fn := body.abstract ps
  for q in [0:ps.size] do
    let l := ps.size - 1 - q
    fn := .lam `x (types'[l]!.abstractRange l ps) fn .default
  if fn.hasMVar || fn.hasLooseBVars then return none
  return some { fn, args, guarded }

/-- `findPattern`, limited in effort and without effects. -/
def findPattern? (g : Graph) (types : Types) (h n i : Nat) (link : Link) (occ : Array Nat) :
    MetaM (Option Pattern) := do
  let mctx ← getMCtx
  let r ← try
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) <|
        Core.withCurrHeartbeats <| tryCatchRuntimeEx (findPattern g types h n i link occ)
          fun _ => return none
    catch _ => pure none
  setMCtx mctx
  return r

namespace Graph

/-- The price of the nodes of a term that are not in use, and the nodes that they refer to. -/
partial def newCost (g : Graph) (st : Array Nat) (seen held : Std.HashSet Nat) (c : Nat) :
    Nat × Std.HashSet Nat :=
  if st.size == 0 then (c, held) else
  let e := st.back!
  let st := st.pop
  if g.rc[e]! != 0 then g.newCost st seen (held.insert e) c else
  if seen.contains e then g.newCost st seen held c else
  let seen := seen.insert e
  let r := g.rep[e]!
  if r != 0 then g.newCost (st.push r) seen held c else
  let k := g.key[e]!
  g.newCost (pushKids st k) seen held (c + price g.prices k)

/-- The price of all nodes that lose their last reference. -/
partial def dying (g : Graph) (held : Std.HashSet Nat) (st : Array Nat)
    (lost : Std.HashMap Nat Nat) (c : Nat) : Std.HashMap Nat Nat × Nat :=
  if st.size == 0 then (lost, c) else
  let e := st.back!
  let st := st.pop
  if held.contains e then g.dying held st lost c else
  let d := lost.getD e 0 + 1
  let lost := lost.insert e d
  if d != g.rc[e]! then g.dying held st lost c else
  let r := g.rep[e]!
  if r != 0 then g.dying held (st.push r) lost c else
  let k := g.key[e]!
  g.dying held (pushKids st k) lost (c + price g.prices k)

/-- What the proof saves when the places `occ` apply `m` to the given arguments. -/
def gain (g : Graph) (m : Nat) (occ : Array Nat) (args : Array (Array Nat)) : Int := Id.run do
  let mut held : Std.HashSet Nat := {}
  for e in occ do held := held.insert e
  for c in args do
    for a in c do held := held.insert a
  let (c, held') := g.newCost #[m] {} held 0
  let mut new : Std.HashMap Nat Nat := {}
  for j in [0:occ.size] do
    let mut s := 0
    for c in args do
      let k := s * 536870912 + c[j]!
      match new[k]? with
      | some i => s := i
      | none =>
        let i := new.size + 1
        new := new.insert k i
        s := i
  let mut lost : Std.HashMap Nat Nat := {}
  let mut saved := 0
  for e in occ do
    let r := g.rep[e]!
    let k := g.key[e]!
    if r == 0 then saved := saved + price g.prices k
    let (l, s) := g.dying held' (if r == 0 then pushKids #[] k else #[r]) lost saved
    lost := l
    saved := s
  return (saved : Int) - (c + 9 * new.size : Nat)

/-- The nodes of an abbreviation that are not closed terms. -/
partial def inner (g : Graph) (st : Array Nat) (seen : Std.HashSet Nat) : Std.HashSet Nat :=
  if st.size == 0 then seen else
  let e := st.back!
  let st := st.pop
  if g.range[e]! == 0 || seen.contains e then g.inner st seen else
  g.inner (pushKids st g.key[e]!) (seen.insert e)

/-- Below the first `n` binders. -/
def bodyOf (g : Graph) : Nat → Nat → Nat
  | 0, e => e
  | n + 1, e => g.bodyOf n (snd g.key[e]!)

end Graph

/-- The graph with the state of the search. -/
structure State where
  g : Graph
  /-- Nodes inside of abbreviations. They are not replaced, so no abbreviation is circular. -/
  frozen : Std.HashSet Nat := {}
  /-- Pairs that were not worth it, with the number of places and what they would save. -/
  failed : Std.HashMap Nat (Nat × Int) := {}

/-- All pairs of a head and a head in one of its arguments with at least `least` places.
In the final search we also consider partial applications. A call can pay for its
abbreviation by freeing either its prefix or its last argument. The latter also
covers compositions `f (g x)` with a shared prefix `f`. The mask `fixed` protects
types and definitions. -/
def pairs (g : Graph) (roots : Array Nat) (least : Nat) (fixed : Option (Array Bool)) :
    Array (Nat × Array Nat) := Id.run do
  let size := g.key.size
  let mut inArg := Array.replicate size false
  if let some keep := fixed then
    for e in [1:size] do
      let k := g.key[e]!
      if kind k == 3 && !keep[e]! && !g.delicate[e]! then
        let a := snd k
        if g.rc[fst k]! == 1 || (g.rc[a]! == 1 && kind g.key[a]! == 3 && g.range[a]! != 0) then
          inArg := inArg.set! e true
  else
    for e in roots do inArg := inArg.set! e true
    for e in [1:size] do
      if g.rc[e]! != 0 && g.rep[e]! == 0 then
        let k := g.key[e]!
        match kind k with
        | 3 | 7 => inArg := inArg.set! (snd k) true
        | 4 | 5 | 6 | 9 => inArg := (inArg.set! (fst k) true).set! (snd k) true
        | _ => pure ()
  let mut places : Array Nat := #[]
  let mut codes : Array Nat := #[]
  let mut count : Std.HashMap Nat Nat := {}
  for e in [1:size] do
    if inArg[e]! && g.rc[e]! != 0 && g.range[e]! != 0 && kind (g.view e) == 3 then
      let (h, as) := g.spine e
      if g.isHead h then
        let n := as.length
        if fixed.isSome && (n < 1 || n > 8) then continue
        let mut i := 0
        let mut later := as
        for a in as do
          later := later.tail
          -- A place is given by the term, the argument, and for equal arguments the other one.
          let mut found : Option (Nat × Nat) := none
          if g.range[a]! == 0 then found := some (a * 64, 63)
          else
            if kind (g.view a) == 3 then
              let (f, m) := g.headArity a 0
              if g.isHead f then found := some (f * 64 + m, 62)
            if let some j := later.idxOf? a then
              let c := (mixHash (hash (h * 4096 + n * 64 + i)) (hash (i + j + 3))).toNat / 4
              places := places.push ((e * 64 + i) * 64 + (i + j + 1))
              codes := codes.push c
              count := count.insert c (count.getD c 0 + 1)
          if let some (f, q) := found then
            let c := (mixHash (hash (h * 4096 + n * 64 + i)) (hash (f + 64))).toNat / 4
            places := places.push ((e * 64 + i) * 64 + q)
            codes := codes.push c
            count := count.insert c (count.getD c 0 + 1)
          i := i + 1
  let mut groups : Std.HashMap Nat (Array Nat) := {}
  for j in [0:places.size] do
    let c := codes[j]!
    if count.getD c 0 ≥ least then
      groups := groups.alter c fun
        | some a => some (a.push places[j]!)
        | none => some #[places[j]!]
  return groups.toArray

/-- One round of the search. An abbreviation must save at least `profit` bytes. -/
def round (types : Types) (roots : Array Nat) (least profit : Nat) (s : State)
    (fixed : Option (Array Bool) := none) : MetaM State := do
  let mut { g, frozen, failed } := s
  let ps := (pairs g roots least fixed).qsort fun a b =>
    a.2.size > b.2.size || a.2.size == b.2.size && a.1 < b.1
  let mut good : Array (Int × Nat × Nat × Array Nat × Array (Array Nat)) := #[]
  for (code, places) in ps do
    if let some (k, v) := failed[code]? then
      if places.size ≤ k && v < profit then continue
    let i := places[0]! / 64 % 64
    let occ := places.map (· / 4096)
    let (h, as) := g.spine occ[0]!
    let link := match places[0]! % 64 with
      | 63 => Link.closed as[i]!
      | 62 => let (f, m) := g.headArity as[i]! 0; Link.head f m
      | j => Link.equal j
    let r ← findPattern? g types h as.length i link occ
    let some p := r | failed := failed.insert code (places.size, 0); continue
    let (ids, g') := g.load #[p.fn]
    g := g'
    let fn := ids[0]!
    let k := p.args.size
    let body := g.bodyOf k fn
    if p.guarded && g.delicate[fn]! then failed := failed.insert code (places.size, 0); continue
    -- Keep the places where the pattern gives the very same term.
    let mut occ' := #[]
    let mut args := Array.replicate k #[]
    for j in [0:occ.size] do
      let e := occ[j]!
      let as := p.args.map (·[j]!)
      if e != body && !frozen.contains e && !(p.guarded && as.any (g.delicate[·]!)) &&
          g.fits k as body e 0 then
        occ' := occ'.push e
        for l in [0:k] do args := args.modify l (·.push as[l]!)
    let v := g.gain fn occ' args
    if v ≥ profit then good := good.push (v, fn, k, occ', args)
    else failed := failed.insert code (places.size, v)
  for (_, fn, k, occ, args) in good.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    let body := g.bodyOf k fn
    let mut occ' := #[]
    let mut args' := Array.replicate k #[]
    for j in [0:occ.size] do
      let e := occ[j]!
      let as := args.map (·[j]!)
      if g.rc[e]! != 0 && !frozen.contains e && g.fits k as body e 0 then
        occ' := occ'.push e
        for l in [0:k] do args' := args'.modify l (·.push as[l]!)
    if g.gain fn occ' args' < profit then continue
    frozen := g.inner #[fn, body] frozen
    for j in [0:occ'.size] do
      let mut s := fn
      for c in args' do
        let (n, g') := g.app s c[j]!
        g := g'
        s := n
      g := g.replace occ'[j]! s
  return { g, frozen, failed }

/-! ### Equal instances and proofs -/

/-- Rewriting leaves the same operation behind along many paths through the algebraic
hierarchy, and then no term that contains it is shared. Among instances of the same type that
are equal by definition, and among proofs of the same proposition, keep the smallest one.
This looks at closed terms only, so no variables are involved. -/
def mergeClosed (g : Graph) (names : Array Name) : MetaM Graph := do
  -- The last declaration that a term mentions: a replacement must not need a later one.
  let mut place : Std.HashMap Name Nat := {}
  for n in names, i in [1:names.size + 1] do place := place.insert n i
  let mut late := Array.replicate g.key.size 0
  for e in [1:g.key.size] do
    let k := g.key[e]!
    let leafPlace (n : Name) := place.getD n 0
    late := late.set! e <| match kind k with
      | 3 | 4 | 5 | 6 | 9 => max late[fst k]! late[snd k]!
      | 7 => match g.leaves[fst k]! with
        | .proj s _ _ => max (leafPlace s) late[snd k]!
        | _ => late[snd k]!
      | 2 => match g.leaves[fst k]! with
        | .const n _ => leafPlace n
        | _ => 0
      | _ => 0
  let mut groups : Std.HashMap Expr (Array Nat) := {}
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.range[e]! == 0 && kind g.key[e]! == 3 && !g.delicate[e]! then
      let ty? ← try
          let ty ← inferType g.expr[e]!
          if ty.isForall then pure none
          else if (← isClass? ty).isSome then pure (some ty)
          else if ← isProp ty then pure (some ty) else pure none
        catch _ => pure none
      if let some ty := ty? then
        groups := groups.alter ty fun | some a => some (a.push e) | none => some #[e]
  let mut g := g
  for (ty, es) in groups do
    if es.size > 1 then
      let proof ← isProp ty
      let sized := (es.map fun e => (g.size[e]!, e)).qsort fun a b =>
        a.1 < b.1 || a.1 == b.1 && a.2 < b.2
      let mut kept : Array Nat := #[]
      for (_, e) in sized do
        let mut done := false
        for r in kept do
          if !done && late[r]! ≤ late[e]! then
            let same ← if proof then pure true else
              try
                withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) <|
                  Core.withCurrHeartbeats <| tryCatchRuntimeEx
                    (withTransparency .instances <| isDefEq g.expr[e]! g.expr[r]!)
                    fun _ => return false
              catch _ => pure false
            if same then
              g := g.replace e r
              done := true
        if !done && kept.size < 6 then kept := kept.push e
  return g

/-- Write `f` for `fun x => f x`. -/
def dropBinders (g : Graph) (skip : Std.HashSet Nat) : Graph := Id.run do
  let mut g := g
  for e in [1:g.key.size] do
    let k := g.key[e]!
    if g.rc[e]! != 0 && g.rep[e]! == 0 && kind k == 4 && !skip.contains e then
      let b := g.key[snd k]!
      if kind b == 3 && g.key[snd b]! == pack 0 0 0 && !g.expr[fst b]!.hasLooseBVar 0 then
        let (ids, g') := g.load #[g.expr[fst b]!.lowerLooseBVars 1 1]
        g := g'
        let before := g.cost
        g := g.replace e ids[0]!
        if g.cost ≥ before then g := g.replace e 0
  return g

/-! ### Calls of functions that are written out -/

/-- Which nodes occur other than as the function of an application. -/
def inArgument (g : Graph) (roots : Array Nat) : Array Bool := Id.run do
  let mut inArg := Array.replicate g.key.size false
  for e in roots do inArg := inArg.set! e true
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.rep[e]! == 0 then
      let k := g.key[e]!
      match kind k with
      | 3 | 7 => inArg := inArg.set! (snd k) true
      | 4 | 5 | 6 | 9 => inArg := (inArg.set! (fst k) true).set! (snd k) true
      | _ => pure ()
  return inArg

partial def headOf (g : Graph) (e : Nat) : Nat :=
  let k := g.key[e]!
  if kind k == 3 then headOf g (fst k) else e

/-- Whether a term has more than `most` nodes that are not closed. -/
def isLarge (g : Graph) (e most : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[e]
  while todo.size > 0 && seen.size ≤ most do
    let e := todo.back!
    todo := todo.pop
    if (g.range[e]! != 0 || kind g.key[e]! == 9) && !seen.contains e then
      seen := seen.insert e
      todo := Graph.pushKids todo g.key[e]!
  return seen.size > most

/-- Below all binders at the beginning. -/
partial def bodyBelow (g : Graph) (e : Nat) : Nat :=
  let k := g.key[e]!
  if kind k == 4 then bodyBelow g (snd k) else e

/-- Count the different terms in `e` that contain one of the variables `vs`, below `d` binders.
The result says whether `e` itself does. -/
partial def dependents (g : Graph) (vs : Array Bool) (e d : Nat)
    (s : Std.HashMap Nat Bool × Nat) : Bool × Std.HashMap Nat Bool × Nat :=
  if g.range[e]! ≤ d then (false, s) else
  match s.1[e * 4096 + d]? with
  | some b => (b, s)
  | none =>
    let k := g.key[e]!
    let t := kind k
    if t == 0 then (vs.getD (fst k - d) false, s) else
    let (a, s) := if t == 7 then (false, s) else dependents g vs (fst k) d s
    let (b, s) := dependents g vs (snd k) (if t == 4 || t == 5 || t == 9 then d + 1 else d) s
    let r := a || b
    (r, s.1.insert (e * 4096 + d) r, if r then s.2 + 1 else s.2)

/-- How many terms in the body of the function `h` are different for each of the calls `es`. -/
def varying (g : Graph) (h : Nat) (es : List Nat) : Nat := Id.run do
  let rows := es.map fun e => Id.run do
    let mut args := #[]
    let mut e := e
    while kind g.key[e]! == 3 do
      args := args.push (snd g.key[e]!)
      e := fst g.key[e]!
    return args.reverse
  let mut b := h
  let mut n := 0
  while kind g.key[b]! == 4 do
    b := snd g.key[b]!
    n := n + 1
  let vs := (Array.range n).map fun i =>
    rows.any fun r => r[n - 1 - i]? != rows.head![n - 1 - i]?
  return (dependents g vs b 0 ({}, 0)).2.2

/-- A lemma that was inlined is a function `fun x₁ … xₖ => proof` with a few calls. Where that
is cheaper, write the proof with the arguments in place of the variables, and with `lets` do the
same for local definitions. Long proofs keep their variables if little of them would be shared:
this is rarely worth it, and in the completed fields the kernel would unfold the arguments. What
was not worth it is in `failed` and will not be tried again. -/
def contract (g : Graph) (roots : Array Nat) (skip : Std.HashSet Nat) (most : Nat) (lets : Bool)
    (failed : Std.HashSet UInt64) : Graph × Std.HashSet UInt64 := Id.run do
  let inArg := inArgument g roots
  let mut calls : Std.HashMap Nat (List Nat) := {}
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && !skip.contains e then
      if kind g.key[e]! == 6 && lets then calls := calls.insert e [e]
      else if kind g.key[e]! == 3 && inArg[e]! then
        let h := headOf g e
        if kind g.key[h]! == 4 && !inArg[h]! then calls := calls.insert h (e :: calls.getD h [])
  let mut g := g
  let mut failed := failed
  for (h, es) in calls.toArray.qsort fun a b => a.1 < b.1 do
    let code := mixHash g.expr[h]!.hash (hash (g.size[h]! * 8 + es.length))
    if es.length > most || failed.contains code || es.any (g.rc[·]! == 0) then continue
    let k := g.key[h]!
    let body := if kind k == 6 then snd g.key[snd k]! else bodyBelow g h
    if es.length > 1 && es.length * varying g h es > 600 || isLarge g body 2000 ||
        es.any (g.delicate[·]!) && isLarge g body 1000 then continue
    let before := g.cost
    let mut done := []
    for e in es do
      let value := match g.expr[e]! with
        | .letE _ _ v b _ => b.instantiate1 v
        | v => v.headBeta
      let (ids, g') := g.load #[value]
      g := g'
      if ids[0]! != e then
        g := g.replace e ids[0]!
        done := e :: done
    if g.cost ≥ before then
      for e in done do g := g.replace e 0
      failed := failed.insert code
  return (g, failed)

/-! ### Local names

A variable is written as the number of binders between it and its use. A term that occurs
at different depths is therefore charged several times. We bind such a term by `let` as far
outside as possible if that lowers the price of the whole proof. The candidates are found in
one region at a time: a closed term, without the closed terms inside. -/

/-- For each node its shape, that is a hash of the term up to the names of its free
variables, and these variables in the order of their first occurrence. -/
structure Shapes where
  shape : Array UInt64 := #[0]
  free : Array (Array Nat) := #[#[]]
  /-- How many terms in use have each shape, by the last bits of the hash. -/
  often : Array Nat := #[]

/-- Merge the variables of a subterm below `d` binders. -/
@[inline] def mergeFree (l r : Array Nat) (d : Nat) (h : UInt64) : Array Nat × UInt64 := Id.run do
  let mut l := l
  let mut h := h
  for v in r do
    if v < d then h := mixHash h 7
    else
      let v := v - d
      match l.idxOf? v with
      | some i => h := mixHash h (UInt64.ofNat (i + 11))
      | none =>
        h := mixHash h (UInt64.ofNat (l.size + 11))
        l := l.push v
  return (l, h)

def shapeBits : Nat := 8388608

/-- Add the nodes that are new since the last time, and count all terms again. -/
def Shapes.update (s : Shapes) (g : Graph) : Shapes := Id.run do
  let mut { shape, free, .. } := s
  for e in [shape.size:g.key.size] do
    let k := g.key[e]!
    let t := kind k
    if g.range[e]! == 0 && t != 9 then
      shape := shape.push (mixHash 3 (hash e))
      free := free.push #[]
    else match t with
    | 0 =>
      shape := shape.push 5
      free := free.push #[fst k]
    | 7 =>
      shape := shape.push (mixHash (hash (fst k)) shape[snd k]!)
      free := free.push free[snd k]!
    | _ =>
      let d := if t == 4 || t == 5 || t == 9 then 1 else 0
      let h := mixHash (hash t) (mixHash shape[fst k]! shape[snd k]!)
      let (l, h) := mergeFree free[fst k]! free[snd k]! d h
      shape := shape.push h
      free := free.push l
  let mut often := Array.replicate shapeBits 0
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 then often := often.modify (shape[e]!.toNat % shapeBits) (· + 1)
  return { shape, free, often }

/-- The part of the graph that belongs to one region: nodes that are new, with numbers from
`newBase` on, and the references to the nodes that only this region uses. Regions are treated
independently of each other, so this can be done in parallel. -/
structure Region where
  tab : Std.HashMap Nat Nat := {}
  key : Array Nat := #[]
  range : Array Nat := #[]
  expr : Array Expr := #[]
  delicate : Array Bool := #[]
  shape : Array UInt64 := #[]
  free : Array (Array Nat) := #[]
  /-- The references to nodes that regions before this one have changed. -/
  held : Std.HashMap Nat Nat := {}
  /-- The shapes of new nodes in these regions. -/
  shapes : Std.HashSet UInt64 := {}
  /-- How often the region refers to a node in the beginning, and now. -/
  lost : Std.HashMap Nat Nat := {}
  count : Std.HashMap Nat Nat := {}
  cost : Int := 0

def newBase : Nat := 268435456

/-- A graph that is only read, with the shapes of its nodes. -/
structure Ground where
  g : Graph
  sh : Shapes

namespace Region

@[inline] def keyAt (l : Region) (w : Ground) (e : Nat) : Nat :=
  if e < newBase then w.g.key[e]! else l.key[e - newBase]!

@[inline] def rangeAt (l : Region) (w : Ground) (e : Nat) : Nat :=
  if e < newBase then w.g.range[e]! else l.range[e - newBase]!

@[inline] def exprAt (l : Region) (w : Ground) (e : Nat) : Expr :=
  if e < newBase then w.g.expr[e]! else l.expr[e - newBase]!

@[inline] def delicateAt (l : Region) (w : Ground) (e : Nat) : Bool :=
  if e < newBase then w.g.delicate[e]! else l.delicate[e - newBase]!

@[inline] def shapeAt (l : Region) (w : Ground) (e : Nat) : UInt64 :=
  if e < newBase then w.sh.shape[e]! else l.shape[e - newBase]!

@[inline] def freeAt (l : Region) (w : Ground) (e : Nat) : Array Nat :=
  if e < newBase then w.sh.free[e]! else l.free[e - newBase]!

/-- The node for a term, given by its parts. -/
def node (l : Region) (w : Ground) (k : Nat) : Nat × Region :=
  match w.g.tab[k]? with
  | some i => (i, l)
  | none => match l.tab[k]? with
    | some i => (i, l)
    | none =>
      let i := newBase + l.key.size
      let t := kind k
      let e : Expr := match t with
        | 0 => .bvar (fst k)
        | 3 => .app (l.exprAt w (fst k)) (l.exprAt w (snd k))
        | 4 => .lam `x (l.exprAt w (fst k)) (l.exprAt w (snd k)) .default
        | 5 => .forallE `x (l.exprAt w (fst k)) (l.exprAt w (snd k)) .default
        | 6 =>
          let p := l.keyAt w (snd k)
          .letE `x (l.exprAt w (fst k)) (l.exprAt w (fst p)) (l.exprAt w (snd p)) false
        | 7 => match w.g.leaves[fst k]! with
          | .proj s j _ => .proj s j (l.exprAt w (snd k))
          | e => e
        | 9 => default
        | _ => w.g.leaves[fst k]!
      let r := match t with
        | 0 => fst k + 1
        | 3 | 6 => max (l.rangeAt w (fst k)) (l.rangeAt w (snd k))
        | 4 | 5 | 9 => max (l.rangeAt w (fst k)) (l.rangeAt w (snd k) - 1)
        | 7 => l.rangeAt w (snd k)
        | _ => 0
      let (f, h) := if r == 0 && t != 9 then (#[], mixHash 3 (hash i)) else match t with
        | 0 => (#[fst k], 5)
        | 7 => (l.freeAt w (snd k), mixHash (hash (fst k)) (l.shapeAt w (snd k)))
        | _ => mergeFree (l.freeAt w (fst k)) (l.freeAt w (snd k))
            (if t == 4 || t == 5 || t == 9 then 1 else 0)
            (mixHash (hash t) (mixHash (l.shapeAt w (fst k)) (l.shapeAt w (snd k))))
      let d := match t with
        | 3 | 4 | 5 | 6 | 9 => l.delicateAt w (fst k) || l.delicateAt w (snd k)
        | 7 => l.delicateAt w (snd k)
        | 2 => w.g.leafDelicate[fst k]!
        | _ => false
      (i, { l with
        delicate := l.delicate.push d
        tab := l.tab.insert k i, key := l.key.push k, range := l.range.push r
        expr := l.expr.push e, shape := l.shape.push h, free := l.free.push f })

/-- The number of references to a node before this region. -/
@[inline] def refs (l : Region) (w : Ground) (e : Nat) : Nat :=
  match l.held[e]? with
  | some n => n
  | none => if e < newBase then w.g.rc[e]! else 0

/-- Whether a node is in use without this region. -/
@[inline] def outside (l : Region) (w : Ground) (e : Nat) : Bool :=
  l.lost.getD e 0 < l.refs w e

/-- Add a reference to each of the nodes. -/
partial def inc (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then l else
  let e := st.back!
  let st := st.pop
  let c := l.count.getD e 0
  let l := { l with count := l.count.insert e (c + 1) }
  if c != 0 || l.outside w e then l.inc w st else
  let k := l.keyAt w e
  { l with cost := l.cost + Graph.price w.g.prices k }.inc w (Graph.pushKids st k)

/-- Drop a reference to each of the nodes. -/
partial def dec (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then l else
  let e := st.back!
  let st := st.pop
  let c := l.count.getD e 0 - 1
  let l := { l with count := l.count.insert e c }
  if c != 0 || l.outside w e then l.dec w st else
  let k := l.keyAt w e
  { l with cost := l.cost - Graph.price w.g.prices k }.dec w (Graph.pushKids st k)

/-- Start with the region that has the given parts: find the nodes that only it uses. -/
partial def enter (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then { l with count := l.lost } else
  let e := st.back!
  let st := st.pop
  let d := l.lost.getD e 0 + 1
  let l := { l with lost := l.lost.insert e d }
  if d != l.refs w e then l.enter w st else
  let k := l.keyAt w e
  { l with cost := l.cost + Graph.price w.g.prices k }.enter w (Graph.pushKids st k)

/-- Keep the changes of the region, and forget the region. -/
def leave (l : Region) (w : Ground) : Region := Id.run do
  let mut held := l.held
  let mut shapes := l.shapes
  for (e, c) in l.count do
    let n := l.refs w e
    let n' := n + c - l.lost.getD e 0
    if n' != n then held := held.insert e n'
    if e ≥ newBase && c != 0 then shapes := shapes.insert l.shape[e - newBase]!
  return { l with held, shapes, lost := {}, count := {}, cost := 0 }

/-- The term `e` with every free variable from `c` on lowered by `d`. -/
partial def lower (l : Region) (w : Ground) (e d c : Nat) : Nat × Region :=
  if l.rangeAt w e ≤ c then (e, l) else
  let k := l.keyAt w e
  match kind k with
  | 0 => l.node w (pack 0 (fst k - d) 0)
  | 7 =>
    let (j, l) := l.lower w (snd k) d c
    l.node w (pack 7 (fst k) j)
  | q =>
    let (i, l) := l.lower w (fst k) d c
    let (j, l) := l.lower w (snd k) d (if q == 4 || q == 5 || q == 9 then c + 1 else c)
    l.node w (pack q i j)

/-- Put a new variable for the places in `named`, given by term and depth, and make room
for it among the outer variables. -/
partial def abstract (w : Ground) (named : Std.HashSet Nat) (e d : Nat)
    (memo : Std.HashMap Nat Nat) (l : Region) : Nat × Std.HashMap Nat Nat × Region :=
  if l.rangeAt w e ≤ d then (e, memo, l) else
  let m := e * 4096 + d
  match memo[m]? with
  | some r => (r, memo, l)
  | none =>
    let k := l.keyAt w e
    let (r, memo, l) :=
      if named.contains m then
        let (r, l) := l.node w (pack 0 d 0)
        (r, memo, l)
      else match kind k with
      | 0 =>
        let (r, l) := l.node w (pack 0 (fst k + 1) 0)
        (r, memo, l)
      | 7 =>
        let (j, memo, l) := abstract w named (snd k) d memo l
        let (r, l) := l.node w (pack 7 (fst k) j)
        (r, memo, l)
      | q =>
        let (i, memo, l) := abstract w named (fst k) d memo l
        let d' := if q == 4 || q == 5 || q == 9 then d + 1 else d
        let (j, memo, l) := abstract w named (snd k) d' memo l
        let (r, l) := l.node w (pack q i j)
        (r, memo, l)
    (r, memo.insert m r, l)

/-- The term `e` with the node `b` replaced, where `memo` starts with that replacement and
`above` contains all nodes that have `b` as a subterm. -/
partial def substitute (w : Ground) (above : Std.HashSet Nat) (e : Nat)
    (memo : Std.HashMap Nat Nat) (l : Region) : Nat × Std.HashMap Nat Nat × Region :=
  match memo[e]? with
  | some r => (r, memo, l)
  | none =>
    if !above.contains e then (e, memo, l) else
    let k := l.keyAt w e
    match kind k with
    | 7 =>
      let (j, memo, l) := substitute w above (snd k) memo l
      let (r, l) := l.node w (pack 7 (fst k) j)
      (r, memo.insert e r, l)
    | q =>
      let (i, memo, l) := substitute w above (fst k) memo l
      let (j, memo, l) := substitute w above (snd k) memo l
      let (r, l) := l.node w (pack q i j)
      (r, memo.insert e r, l)

/-- Read an expression. The result is 0 if it has a leaf that the graph lacks. -/
partial def read (l : Region) (w : Ground) (e : Expr) : Nat × Region :=
  match w.g.ids[addr e]? with
  | some i => (i, l)
  | none =>
    let two (q : Nat) (a b : Expr) :=
      let (i, l) := l.read w a
      let (j, l) := l.read w b
      if i == 0 || j == 0 then (0, l) else l.node w (pack q i j)
    let atom (q : Nat) (e : Expr) := match w.g.leafId[e]? with
      | some i => l.node w (pack q i 0)
      | none => (0, l)
    match e with
    | .bvar i => l.node w (pack 0 i 0)
    | .app f a => two 3 f a
    | .lam _ a b _ => two 4 a b
    | .forallE _ a b _ => two 5 a b
    | .letE _ a v b _ =>
      let (i, l) := l.read w a
      let (j, l) := l.read w v
      let (q, l) := l.read w b
      if i == 0 || j == 0 || q == 0 then (0, l) else
      let (p, l) := l.node w (pack 9 j q)
      l.node w (pack 6 i p)
    | .proj s i x =>
      match w.g.leafId[Expr.proj s i (.sort .zero)]? with
      | some f =>
        let (j, l) := l.read w x
        if j == 0 then (0, l) else l.node w (pack 7 f j)
      | none => (0, l)
    | .mdata _ x => l.read w x
    | .sort _ => atom 1 e
    | .const .. => atom 2 e
    | .lit _ => atom 8 e
    | _ => (0, l)

end Region

/-- The binders around a place in a region. The first entry is the outside. -/
structure Scopes where
  /-- The names of the variables start with this. They must not occur anywhere else, since Lean
  remembers the types that it has found for terms. -/
  stamp : Name
  binder : Array Nat := #[0]
  /-- The scopes around each scope, from the outside to the scope itself. -/
  path : Array (Array Nat) := #[#[0]]
  index : Std.HashMap Nat Nat := {}
  /-- The scopes that a binder opens. -/
  opened : Std.HashMap Nat (List Nat) := {}
  /-- The type of the variable of a scope, and its value or 0. -/
  bound : Array (Nat × Nat) := #[(0, 0)]
  /-- The variables that have been declared so far. -/
  known : Std.HashMap Nat Expr := {}
  lctx : LocalContext := {}

namespace Scopes

/-- Enter the binder `b`, which has the type `t` and, for a let, the value `v`. -/
def enter (s : Scopes) (c b t v : Nat) : Nat × Scopes :=
  let q := c * newBase * 4 + b
  match s.index[q]? with
  | some i => (i, s)
  | none =>
    let i := s.binder.size
    (i, { s with
      binder := s.binder.push b, path := s.path.push (s.path[c]!.push i)
      index := s.index.insert q i
      opened := s.opened.insert b (i :: s.opened.getD b [])
      bound := s.bound.push (t, v) })

/-- The variables that are bound in a scope. -/
def vars (s : Scopes) (l : Region) (w : Ground) (c : Nat) : Array Expr × Scopes := Id.run do
  let mut s := s
  let mut xs := #[]
  let p := s.path[c]!
  for j in [1:p.size] do
    let i := p[j]!
    match s.known[i]? with
    | some x => xs := xs.push x
    | none =>
      let id : FVarId := ⟨.num s.stamp i⟩
      let (t, v) := s.bound[i]!
      let ty := (l.exprAt w t).instantiateRev xs
      let lctx := if v == 0 then s.lctx.mkLocalDecl id `x ty
        else s.lctx.mkLetDecl id `x ty ((l.exprAt w v).instantiateRev xs)
      s := { s with lctx, known := s.known.insert i (.fvar id) }
      xs := xs.push (.fvar id)
  return (xs, s)

end Scopes

/-- A region as a list of nodes, each before its parts. -/
structure Frame where
  nodes : Array Nat := #[]
  /-- The position of each node. -/
  place : Std.HashMap Nat Nat := {}
  /-- The positions of both parts plus 1, or 0 for parts outside of the region. -/
  left : Array Nat := #[]
  right : Array Nat := #[]
  /-- The uses of each node: twice the position of the parent, plus 1 if the parent binds a
  variable in it. -/
  uses : Array (List Nat) := #[]
  count : Array Nat := #[]
  /-- Whether a node is also in use without the region. -/
  outside : Array Bool := #[]
  /-- Whether several nodes of the region have the same shape. -/
  dup : Array Bool := #[]
  /-- Whether several nodes of the whole proof have the same shape. -/
  common : Array Bool := #[]
  /-- An interval for each term `2 * i` and each scope `2 * i + 1`. The interval of a term is
  inside of the interval of a scope if every way to the term leads through the scope. -/
  first : Array Nat := #[]
  last : Array Nat := #[]
  /-- The number of such scopes. -/
  depth : Array Nat := #[]

/-- Whether the second part of a node of this kind is below a binder. -/
@[inline] def binds (t : Nat) : Bool := t == 4 || t == 5 || t == 9

/-- Whether a node belongs to the region of a closed term that has it as a part. -/
@[inline] def Region.isOpen (l : Region) (w : Ground) (e : Nat) : Bool :=
  l.rangeAt w e != 0 || kind (l.keyAt w e) == 9

def Frame.of (l : Region) (w : Ground) (top : Nat) : Frame := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut order := #[]
  let mut todo := #[2 * top]
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    let e := c / 2
    if c % 2 == 1 then order := order.push e
    else if !seen.contains e then
      seen := seen.insert e
      todo := todo.push (c + 1)
      for x in Graph.pushKids #[] (l.keyAt w e) do
        if l.isOpen w x && !seen.contains x then todo := todo.push (2 * x)
  let nodes := order.reverse
  let n := nodes.size
  let mut place : Std.HashMap Nat Nat := {}
  let mut shapes : Std.HashMap UInt64 Nat := {}
  let mut outside := Array.mkEmpty n
  let mut i := 0
  for e in nodes do
    place := place.insert e i
    let h := l.shapeAt w e
    shapes := shapes.insert h (shapes.getD h 0 + 1)
    outside := outside.push (l.outside w e)
    i := i + 1
  let mut left := Array.mkEmpty n
  let mut right := Array.mkEmpty n
  let mut dup := Array.mkEmpty n
  let mut common := Array.mkEmpty n
  let mut uses := Array.replicate n []
  let mut count := Array.replicate n 0
  -- The last term or scope that every way to a term leads through.
  let mut dom := Array.replicate n 0
  let mut depth := Array.replicate (2 * n) 0
  i := 0
  for e in nodes do
    let mut d := 0
    let mut start := true
    for u in uses[i]! do
      if start then
        d := u
        start := false
      else
        let mut a := u
        while a != d do
          if a > d then a := if a % 2 == 1 then a - 1 else dom[a / 2]!
          else d := if d % 2 == 1 then d - 1 else dom[d / 2]!
    dom := dom.set! i d
    let q := depth[d]!
    depth := (depth.set! (2 * i) q).set! (2 * i + 1) (q + 1)
    let k := l.keyAt w e
    let t := kind k
    let a := if (3 ≤ t && t ≤ 6 || t == 9) && l.isOpen w (fst k) then place[fst k]! + 1 else 0
    let b := if (3 ≤ t && t ≤ 7 || t == 9) && l.isOpen w (snd k) then place[snd k]! + 1 else 0
    left := left.push a
    right := right.push b
    if a != 0 then
      uses := uses.modify (a - 1) (2 * i :: ·)
      count := count.modify (a - 1) (· + 1)
    if b != 0 then
      uses := uses.modify (b - 1) ((if binds t then 2 * i + 1 else 2 * i) :: ·)
      count := count.modify (b - 1) (· + 1)
    let h := l.shapeAt w e
    let two := decide (shapes.getD h 0 > 1)
    dup := dup.push two
    common := common.push <|
      two || decide (w.sh.often[h.toNat % shapeBits]! > 1) || l.shapes.contains h
    i := i + 1
  -- Number the tree.
  let mut size := Array.replicate (2 * n) 1
  for j in [1:2 * n] do
    let c := 2 * n - j
    let u := if c % 2 == 1 then c - 1 else dom[c / 2]!
    let s := size[c]!
    size := size.modify u (· + s)
  let mut first := Array.replicate (2 * n) 0
  let mut next := Array.replicate (2 * n) 1
  let mut last := Array.replicate (2 * n) size[0]!
  for c in [1:2 * n] do
    let u := if c % 2 == 1 then c - 1 else dom[c / 2]!
    let a := next[u]!
    let s := size[c]!
    next := (next.set! u (a + s)).set! c (a + 1)
    first := first.set! c a
    last := last.set! c (a + s)
  return { nodes, place, left, right, uses, count, outside, dup, common, first, last, depth }

/-- All terms around some nodes. -/
partial def Frame.above (f : Frame) (st : List Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match st with
  | [] => acc
  | i :: st => Id.run do
    let mut st := st
    let mut acc := acc
    for u in f.uses[i]! do
      let e := f.nodes[u / 2]!
      if !acc.contains e then
        acc := acc.insert e
        st := (u / 2) :: st
    return f.above st acc

/-- The node with the given parts, or 0. -/
@[inline] def Region.find (l : Region) (w : Ground) (k : Nat) : Nat :=
  match w.g.tab[k]? with
  | some i => i
  | none => l.tab.getD k 0

/-- A new binder raises the numbers of the outer variables below it by one, so a term with such
variables gets a new form there. This is the node for the new form of the term at position `i`,
if the binder is `d` levels further out, or 0 if there is no such node. -/
partial def Frame.form (f : Frame) (w : Ground) (l : Region) (i d : Nat)
    (memo : Std.HashMap Nat Nat) : Nat × Std.HashMap Nat Nat :=
  let e := f.nodes[i]!
  if l.rangeAt w e ≤ d then (e, memo) else
  let k := l.keyAt w e
  let t := kind k
  if t == 0 then (l.find w (pack 0 (fst k + 1) 0), memo) else
  if !f.common[i]! then (0, memo) else
  let m := i * 4096 + d
  match memo[m]? with
  | some r => (r, memo)
  | none =>
    let (a, memo) := match f.left[i]! with
      | 0 => (fst k, memo)
      | j + 1 => f.form w l j d memo
    if a == 0 && t != 7 then (0, memo.insert m 0) else
    let (b, memo) := match f.right[i]! with
      | 0 => (snd k, memo)
      | j + 1 => f.form w l j (if binds t then d + 1 else d) memo
    let r := if b == 0 then 0 else l.find w (pack t a b)
    (r, memo.insert m r)

/-- Whether a node is in use without a scope, which is given by its interval. -/
@[inline] def Frame.alive (f : Frame) (w : Ground) (l : Region) (lo hi e : Nat) : Bool :=
  match f.place[e]? with
  | some i => f.outside[i]! || (let j := f.first[2 * i]!; j < lo || hi ≤ j)
  | none => l.outside w e

/-- The price of the parts of `e` that are not in use without the scope, once the variables of
`e` are lowered by `d`. The first result is the node of the lowered term, or 0. -/
partial def Frame.value (f : Frame) (w : Ground) (l : Region) (lo hi e d c : Nat)
    (memo : Std.HashMap Nat Nat) (cost : Nat) : Nat × Std.HashMap Nat Nat × Nat :=
  if l.rangeAt w e ≤ c then (e, memo, cost) else
  let m := e * 4096 + c
  match memo[m]? with
  | some r => (r, memo, cost)
  | none =>
    let k := l.keyAt w e
    let t := kind k
    let (r, memo, cost) :=
      if t == 0 then (l.find w (pack 0 (fst k - d) 0), memo, cost)
      else
        let (i, memo, cost) :=
          if t == 7 then (fst k, memo, cost) else f.value w l lo hi (fst k) d c memo cost
        let (j, memo, cost) :=
          f.value w l lo hi (snd k) d (if binds t then c + 1 else c) memo cost
        (if (i == 0 && t != 7) || j == 0 then 0 else l.find w (pack t i j), memo, cost)
    let cost := if r != 0 && f.alive w l lo hi r then cost else cost + Graph.price w.g.prices k
    (r, memo.insert m r, cost)

/-- The price of the parts of a term that are not in use without the scope. -/
partial def Frame.price (f : Frame) (w : Ground) (l : Region) (lo hi : Nat) (st : Array Nat)
    (seen : Std.HashSet Nat) (c : Nat) : Nat :=
  if st.size == 0 then c else
  let e := st.back!
  let st := st.pop
  if seen.contains e || f.alive w l lo hi e then f.price w l lo hi st seen c else
  let k := l.keyAt w e
  f.price w l lo hi (Graph.pushKids st k) (seen.insert e) (c + Graph.price w.g.prices k)

/-- For every scope, what a new binder at its beginning costs or saves: a term below it gets a
new form, which may be in use already or not, and the old form may still be needed or not.
Here `contexts` gives the scopes in which each term occurs, and `code` their numbers in the
frame. -/
def Frame.shifts (f : Frame) (w : Ground) (l : Region) (sc : Scopes) (code : Array Nat)
    (contexts : Array (List Nat)) (memo : Std.HashMap Nat Nat) :
    Array Int × Std.HashMap Nat Nat := Id.run do
  let mut sum : Array Int := Array.replicate sc.path.size 0
  let mut own : Array Int := Array.replicate f.nodes.size 0
  let mut memo := memo
  let mut i := 0
  for cs in contexts do
    let out := f.outside[i]!
    let common := f.common[i]!
    let e := f.nodes[i]!
    match cs with
    | [] => pure ()
    | [c] =>
      -- The result depends on the scope in few steps, so we add up differences along the
      -- scopes around the term.
      if common || out then
        let p : Int := Graph.price w.g.prices (l.keyAt w e)
        let path := sc.path[c]!
        let n := path.size - 1
        let mut last := n + 1
        for v in (l.freeAt w e).qsort (· < ·) do
          -- The scopes from `a` to `b` give the same form.
          let a := n - v
          let b := last - 1
          last := a
          let mut r := 0
          if common then
            let (r', memo') := f.form w l i v memo
            r := r'
            memo := memo'
          -- The new form has to be paid in the scopes up to `x`.
          let mut x := b
          if r != 0 then
            match f.place[r]? with
            | none => if l.outside w r then x := 0
            | some j =>
              if f.outside[j]! then x := 0 else
              let z := f.first[2 * j]!
              let mut lo := a - 1
              let mut hi := b
              while lo < hi do
                let m := (lo + hi + 1) / 2
                let s := code[path[m]!]!
                if f.first[s]! ≤ z && z < f.last[s]! then lo := m else hi := m - 1
              x := lo
          if out then
            if a ≤ x then
              sum := (sum.modify path[x]! (· + p)).modify path[a - 1]! (· - p)
          else if x < b then
            sum := (sum.modify path[b]! (· - p)).modify path[max x (a - 1)]! (· + p)
    | _ =>
      -- In a scope around several occurrences, equal forms count once.
      let p : Int := Graph.price w.g.prices (l.keyAt w e)
      let free := l.freeAt w e
      let far := free.foldl max 0
      let z := f.first[2 * i]!
      let mut seen : Std.HashSet Nat := {}
      let mut done : Std.HashSet Nat := {}
      for c in cs do
        let path := sc.path[c]!
        let n := path.size - 1
        for d in [0:far + 1] do
          let s := path[n - d]!
          -- From here on this is like an earlier occurrence.
          if done.contains (s * 4096 + d) then break
          done := done.insert (s * 4096 + d)
          let u := code[s]!
          -- The number of variables that change.
          let q := free.foldl (fun q v => if d ≤ v then q + 1 else q) 0
          if !seen.contains (u * 1024 + q) then
            seen := seen.insert (u * 1024 + q)
            if !out && !seen.contains (u * 1024) then
              seen := seen.insert (u * 1024)
              if f.first[u]! ≤ z && z < f.last[u]! then own := own.modify (u / 2) (· - p)
            let mut r := 0
            if common then
              let (r', memo') := f.form w l i d memo
              r := r'
              memo := memo'
            if r == 0 || !f.alive w l f.first[u]! f.last[u]! r then
              own := own.modify (u / 2) (· + p)
    i := i + 1
  for j in [1:sum.size] do
    let s := sum.size - j
    let path := sc.path[s]!
    let u := path[path.size - 2]!
    let x := sum[s]!
    sum := sum.modify u (· + x)
  return (sum.mapIdx fun s x => if s == 0 then x else x + own[code[s]! / 2]!, memo)

/-- What the proof costs more if the term at the given places, by position and depth below the
scope `at_`, gets a name there. Here `base` is the price of the new binder alone. The type of the
name is not included. -/
def Frame.forecast (f : Frame) (w : Ground) (l : Region) (sc : Scopes) (contexts : Array (List Nat))
    (at_ lo hi : Nat) (base : Int) (places : List (Nat × Nat)) (memo : Std.HashMap Nat Nat) :
    Int × Std.HashMap Nat Nat := Id.run do
  let mut c := base + 13
  let mut memo := memo
  -- The places disappear, with the parts that nothing else in the region needs.
  let mut gone : Std.HashSet Nat := {}
  let mut cut : Std.HashMap Nat Nat := {}
  let mut todo := #[]
  for (i, d) in places do
    gone := gone.insert i
    todo := todo.push (i, d)
  while todo.size > 0 do
    let (i, d) := todo.back!
    todo := todo.pop
    let e := f.nodes[i]!
    if l.rangeAt w e ≤ d then continue
    let k := l.keyAt w e
    if kind k == 0 then continue
    let (r, memo') := f.form w l i d memo
    memo := memo'
    if r == 0 || !f.alive w l lo hi r then c := c - Graph.price w.g.prices k
    for (j, d) in [(f.left[i]!, d), (f.right[i]!, if binds (kind k) then d + 1 else d)] do
      if j != 0 && !gone.contains (j - 1) then
        let n := cut.getD (j - 1) 0 + 1
        if n == f.count[j - 1]! then
          gone := gone.insert (j - 1)
          todo := todo.push (j - 1, d)
        else cut := cut.insert (j - 1) n
  -- The terms around them get other forms, from the inside to the outside.
  let start := sc.path[at_]!.size - 1
  let mut form : Std.HashMap Nat Nat := {}
  let mut near : Array Nat := #[]
  for (i, d) in places do
    form := form.insert (i * 4096 + d) (l.find w (pack 0 d 0))
    near := near.push (i * 4096 + d)
  near := near.qsort (· < ·)
  while near.size > 0 do
    let m := near.back!
    near := near.pop
    if near.back? == some m then continue
    let i := m / 4096
    let d := m % 4096
    let mut up := true
    if !form.contains m then
      let e := f.nodes[i]!
      let k := l.keyAt w e
      let t := kind k
      let mut parts := (fst k, snd k)
      if let j + 1 := f.left[i]! then
        match form[j * 4096 + d]? with
        | some r => parts := (r, parts.2)
        | none =>
          let (r, memo') := f.form w l j d memo
          memo := memo'
          parts := (r, parts.2)
      if let j + 1 := f.right[i]! then
        let d := if binds t then d + 1 else d
        match form[j * 4096 + d]? with
        | some r => parts := (parts.1, r)
        | none =>
          let (r, memo') := f.form w l j d memo
          memo := memo'
          parts := (parts.1, r)
      let r := if (t != 7 && parts.1 == 0) || parts.2 == 0 then 0
        else l.find w (pack t parts.1 parts.2)
      let (shifted, memo') := f.form w l i d memo
      memo := memo'
      let p := Graph.price w.g.prices k
      let new := r == 0 || !f.alive w l lo hi r
      let newShifted := shifted == 0 || !f.alive w l lo hi shifted
      if new && !newShifted then c := c + p
      if !new && newShifted then c := c - p
      form := form.insert m r
      up := r != 0 || shifted != 0
    if up then
      for u in f.uses[i]! do
        if u % 2 == 0 || d > 0 then
          let d' := if u % 2 == 1 then d - 1 else d
          -- The term has to occur at this depth in the scope.
          if contexts[u / 2]!.any fun c =>
              let p := sc.path[c]!
              p.size == start + d' + 1 && p[start]! == at_ then
            near := near.binInsert (· < ·) (u / 2 * 4096 + d')
  -- The value of the name.
  match places with
  | (i, d) :: _ => return (c + (f.value w l lo hi f.nodes[i]! d 0 {} 0).2.2, memo)
  | [] => return (c, memo)

/-- The outcome for some regions: the closed terms with new terms that say the same. -/
structure Shared where
  terms : Array (Nat × Nat) := #[]
  key : Array Nat := #[]

/-- Introduce local names in the region of the closed term `r`. The result is the new term. -/
def shareRegion (w : Ground) (r : Nat) (l : Region) : MetaM (Nat × Region) := do
  let g := w.g
  let mut l := l.enter w (if g.rep[r]! == 0 then Graph.pushKids #[] g.key[r]! else #[g.rep[r]!])
  -- The root itself stays, but its parts are references from inside the region.
  let mut top := if g.rep[r]! == 0 then r else g.rep[r]!
  let mut failed : Std.HashSet UInt64 := {}
  for turn in [0:60] do
    let f := Frame.of l w top
    -- Walk through the region and collect equal terms, up to the numbers of variables.
    let mut sc : Scopes := { stamp := .num (.num `share r) turn }
    let mut code := #[0]
    let mut seen : Std.HashSet Nat := {}
    let mut contexts : Array (List Nat) := Array.replicate f.nodes.size []
    let mut groups : Std.HashMap UInt64 (List (Nat × Nat)) := {}
    let mut todo : Array (Nat × Nat) := #[(0, 0)]
    while todo.size > 0 do
      let (i, c) := todo.back!
      todo := todo.pop
      let e := f.nodes[i]!
      let k := l.keyAt w e
      let t := kind k
      if t == 0 then continue
      let pair := i * 1048576 + c
      if seen.contains pair then continue
      seen := seen.insert pair
      contexts := contexts.modify i (c :: ·)
      if f.dup[i]! then
        let p := sc.path[c]!
        let mut h := l.shapeAt w e
        for v in l.freeAt w e do h := mixHash h (hash p[p.size - 1 - v]!)
        match groups[h]? with
        | some a => if a.all (·.1 != i) then groups := groups.insert h ((i, c) :: a)
        | none => groups := groups.insert h [(i, c)]
      let a := f.left[i]!
      let b := f.right[i]!
      if a != 0 then todo := todo.push (a - 1, c)
      match t with
      | 3 | 7 => if b != 0 then todo := todo.push (b - 1, c)
      | 4 | 5 =>
        if b != 0 then
          let (s, sc') := sc.enter c e (fst k) 0
          sc := sc'
          if s == code.size then code := code.push (2 * i + 1)
          todo := todo.push (b - 1, s)
      | 6 =>
        let v := f.left[b - 1]!
        let body := f.right[b - 1]!
        if v != 0 then todo := todo.push (v - 1, c)
        if body != 0 then
          let (s, sc') := sc.enter c e (fst k) (fst (l.keyAt w (snd k)))
          sc := sc'
          if s == code.size then code := code.push (2 * (b - 1) + 1)
          todo := todo.push (body - 1, s)
      | _ => pure ()
    if groups.isEmpty then break
    let (shifts, memo') := f.shifts w l sc code contexts {}
    let mut memo := memo'
    -- Look for names that are worth it.
    let mut cands : Array (Int × UInt64 × List (Nat × Nat)) := #[]
    for (h, places) in groups do
      if places.length < 2 || failed.contains h then continue
      let (i, c) := places.head!
      -- The innermost of the binders that the term refers to.
      let p := sc.path[c]!
      let mut deep := 0
      for v in l.freeAt w f.nodes[i]! do deep := max deep (p.size - 1 - v)
      let scope := p[deep]!
      let b := sc.binder[scope]!
      let s := code[scope]!
      let mut base := shifts[scope]!
      if f.outside[s / 2]! then
        -- The binder is copied with the terms around it.
        for e in f.above [f.place[b]!] (({} : Std.HashSet Nat).insert b) do
          if l.outside w e then base := base + Graph.price g.prices (l.keyAt w e)
      let (price, memo') := f.forecast w l sc contexts scope f.first[s]! f.last[s]! base
        (places.map fun (i, c) => (i, sc.path[c]!.size - 1 - deep)) memo
      memo := memo'
      if price ≤ -5 then cands := cands.push (price, h, places)
    -- Take the best ones first.
    let mut moved : Std.HashMap Nat Nat := {}
    let mut changed : List Nat := []
    for (price, h, places) in cands.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
      let (i, c) := places.head!
      let e := f.nodes[i]!
      let p := sc.path[c]!
      let mut deep := 0
      for v in l.freeAt w e do deep := max deep (p.size - 1 - v)
      let scope := p[deep]!
      let b := sc.binder[scope]!
      -- The forecast is wrong if something has changed inside or around the binder.
      let path := sc.path[scope]!
      if changed.any fun s =>
          let q := sc.path[s]!
          q[deep]? == some scope || path[q.size - 1]? == some s then continue
      -- The type of the term has to be the same wherever the binder occurs.
      let d := p.size - 1 - deep
      let t0 := (l.exprAt w e).lowerLooseBVars d d
      let mut ty? : Option Expr := none
      let mut bad := false
      let mut guarded := false
      for o in sc.opened.getD b [] do
        unless bad do
          let (xs, sc') := sc.vars l w o
          sc := sc'
          let t? ← try
              withLCtx sc.lctx {} do
                let t ← inferType (t0.instantiateRev xs)
                let g := t.isSort || t.isForall || (← isClass? t).isSome
                pure (some (t.abstract xs, g))
            catch _ => pure none
          match t?, ty? with
          | none, _ => bad := true
          | some (t, g), none =>
            ty? := some t
            guarded := g
          | some (t, _), some t' => if t != t' then bad := true
      let some ty := ty? | failed := failed.insert h; continue
      if bad then failed := failed.insert h; continue
      if ty.looseBVarRange > l.rangeAt w b + 1 then continue
      let (tyId, l1) := l.read w ty
      l := l1
      let s := code[scope]!
      if tyId == 0 || guarded && (l.delicateAt w e || l.delicateAt w tyId) ||
          price + f.price w l f.first[s]! f.last[s]! #[tyId] {} 0 > -5 then
        failed := failed.insert h
        continue
      -- Write the new term.
      let mut named : Std.HashSet Nat := {}
      for (i, c) in places do
        named := named.insert (f.nodes[i]! * 4096 + (sc.path[c]!.size - 1 - deep))
      let k := l.keyAt w b
      let isLet := kind k == 6
      let body := if isLet then snd (l.keyAt w (snd k)) else snd k
      let (v, l2) := l.lower w e d 0
      let (body', _, l3) := Region.abstract w named body 0 {} l2
      let (q, l4) := l3.node w (pack 9 v body')
      let (x, l5) := l4.node w (pack 6 tyId q)
      let (b', l6) := if isLet then
          let (q, l6) := l5.node w (pack 9 (fst (l5.keyAt w (snd k))) x)
          l6.node w (pack 6 (fst k) q)
        else l5.node w (pack (kind k) (fst k) x)
      let mut around : Std.HashSet Nat := {}
      for u in f.above [f.place[b]!] {} do
        let mut u := u
        around := around.insert u
        while moved.contains u do
          u := moved[u]!
          around := around.insert u
      let (new, subst, l7) := Region.substitute w around top
        (({} : Std.HashMap Nat Nat).insert b b') l6
      l := l7
      if new == top then continue
      -- Compare the parts of both terms, since the root has the same price in any case.
      let old := l.cost
      let kNew := l.keyAt w new
      let kTop := l.keyAt w top
      l := l.inc w (Graph.pushKids #[] kNew)
      l := l.dec w (Graph.pushKids #[] kTop)
      let extra : Int := (Graph.price g.prices kNew : Int) - Graph.price g.prices kTop
      if l.cost + extra ≤ old - 5 then
        top := new
        changed := sc.opened.getD b [] ++ changed
        for (u, u') in subst do if u != u' then moved := moved.insert u u'
      else
        l := l.inc w (Graph.pushKids #[] kTop)
        l := l.dec w (Graph.pushKids #[] kNew)
        failed := failed.insert h
    if changed.isEmpty then break
  return (top, l)

/-- Introduce local names in several regions, one after the other. -/
def shareRegions (w : Ground) (rs : Array Nat) : MetaM Shared := do
  let mut l : Region := {}
  let mut terms := #[]
  for r in rs do
    let (new, l') ← shareRegion w r l
    l := l'.leave w
    terms := terms.push (r, new)
  return { terms, key := l.key }

namespace Graph

/-- Take over the new nodes, and write each new term if that is an improvement. -/
def accept (g : Graph) (s : Shared) : Graph := Id.run do
  let mut g := g
  let mut real : Array Nat := Array.replicate s.key.size 0
  for (root, new) in s.terms do
    -- Most of the new nodes belong to attempts that were given up.
    let mut need : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    let mut todo := #[new]
    while todo.size > 0 do
      let e := todo.back!
      todo := todo.pop
      if e ≥ newBase && real[e - newBase]! == 0 && !seen.contains e then
        seen := seen.insert e
        need := need.push (e - newBase)
        todo := pushKids todo s.key[e - newBase]!
    -- The parts of a node have smaller numbers.
    for i in need.qsort (· < ·) do
      let f (x : Nat) := if x < newBase then x else real[x - newBase]!
      let k := s.key[i]!
      let (n, g') := g.node <| match kind k with
        | 3 | 4 | 5 | 6 | 9 => pack (kind k) (f (fst k)) (f (snd k))
        | 7 => pack 7 (fst k) (f (snd k))
        | _ => k
      g := g'
      real := real.set! i n
    let new := if new < newBase then new else real[new - newBase]!
    if new != root then
      let old := g.rep[root]!
      let before := g.cost
      g := g.replace root new
      if g.cost > before then g := g.replace root old
  return g

end Graph

/-- Run a computation in a task of its own, with a copy of the current state. -/
def spawn {α : Type} (x : MetaM α) : MetaM (Task (Except Exception α)) := do
  let ctx ← readThe Meta.Context
  let st ← getThe Meta.State
  let cctx ← readThe Core.Context
  let cst ← getThe Core.State
  EIO.asTask ((x.run' ctx st).run' cctx cst)

def await {α : Type} (t : Task (Except Exception α)) : MetaM α := do
  match ← IO.wait t with
  | .ok a => return a
  | .error e => throw e

/-- Introduce local names in all regions, except in the types of constructors. Similar regions
have to see each other's names: two regions with the same term at different depths should not
both change to fit the other one. So regions that are close to each other are treated one after
the other, and there are several waves with a common state in between. -/
def shareAll (g : Graph) (skip : Std.HashSet Nat) (waves := 4) (length := 8000) :
    MetaM Graph := do
  let mut batches := #[]
  let mut part := #[]
  let mut deep := 0
  let mut start := 0
  for r in [1:g.key.size] do
    if r ≥ start + length && part.size > 0 then
      batches := batches.push (deep, part)
      part := #[]
      deep := 0
      start := r
    let k := g.key[r]!
    let t := kind k
    if g.range[r]! == 0 && g.rc[r]! != 0 && 3 ≤ t && t ≤ 7 && !skip.contains r then
      -- Only a region with a binder can have a term at several depths.
      if (Graph.pushKids #[] k).any (g.range[·]! != 0) || t == 6 then
        part := part.push r
        deep := max deep g.expr[r]!.approxDepth
  batches := (batches.push (deep, part)).filter (·.2.size > 0)
  let mut g := g
  let mut sh : Shapes := {}
  for wave in [0:waves] do
    sh := sh.update g
    let w : Ground := { g, sh }
    -- The tasks only read the graph. Without reference counts they do not disturb each other.
    let w ← unsafe Runtime.markPersistent w
    g := w.g
    sh := w.sh
    let mut mine := #[]
    for q in [0:batches.size / waves + 1] do
      if let some b := batches[q * waves + wave]? then mine := mine.push b
    let mut tasks := #[]
    for (_, rs) in mine.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2[0]! < b.2[0]! do
      tasks := tasks.push (← spawn (shareRegions w (rs.filter (w.g.rc[·]! != 0))))
    let mut results := #[]
    for t in tasks do results := results.push (← await t)
    for s in results do g := g.accept s
  return g

/-! ### Projections and functions that exist already -/

/-- All nodes of some terms. -/
def nodesOf (g : Graph) (roots : Array Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate g.key.size false
  let mut todo := roots
  while todo.size > 0 do
    let e := todo.back!
    todo := todo.pop
    if !seen[e]! then
      seen := seen.set! e true
      todo := Graph.pushKids todo g.key[e]!
  return seen

/-- If a function is `fun x₁ … xₖ => xₖ.i`, the number `k` and the field. -/
def projection? (store : Store) (env : Environment) (n : Name) : Option (Nat × Expr) := do
  let c ← match store[n]? with
    | some c => some c
    | none => env.find? n
  let mut v ← c.value? (allowOpaque := true)
  let mut k := 0
  for _ in [0:40] do
    if let .lam _ _ b _ := v then
      v := b
      k := k + 1
  match v with
  | .proj s i (.bvar 0) => some (k, .proj s i (.sort .zero))
  | _ => none

/-- Write a field of a structure as a primitive projection, without the parameters. -/
def project (g : Graph) (store : Store) (env : Environment) (fixed : Array Nat) :
    Graph := Id.run do
  let keep := nodesOf g fixed
  let fields := g.leaves.map fun e => match e with
    | .const n _ => projection? store env n
    | _ => none
  let mut g := g
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.rep[e]! == 0 && g.range[e]! != 0 && kind g.key[e]! == 3 &&
        !keep[e]! && !g.delicate[e]! then
      let mut h := e
      let mut n := 0
      while kind g.key[h]! == 3 do
        h := fst g.key[h]!
        n := n + 1
      if kind g.key[h]! == 2 then
        if let some (k, field) := fields[fst g.key[h]!]! then
          if k == n then
            let (l, g1) := g.leaf field
            let (s, g2) := g1.node (pack 7 l (snd g.key[e]!))
            g := g2
            let before := g.cost
            g := g.replace e s
            if g.cost ≥ before then g := g.replace e 0
  return g

/-- Write `let x := v; b` for `(fun x => b) v` if the function occurs nowhere else: this is one
node instead of two. -/
def bindOnce (g : Graph) (fixed : Array Nat) (skip : Std.HashSet Nat) : Graph := Id.run do
  let keep := nodesOf g fixed
  let mut g := g
  for e in [1:g.key.size] do
    let k := g.key[e]!
    if kind k == 3 && g.rc[e]! != 0 && g.rep[e]! == 0 && !keep[e]! && !g.delicate[e]! &&
        !skip.contains e then
      let f := fst k
      let l := g.key[f]!
      if kind l == 4 && g.rc[f]! == 1 && g.rep[f]! == 0 then
        let (p, g1) := g.node (pack 9 (snd k) (snd l))
        let (s, g2) := g1.node (pack 6 (fst l) p)
        g := g2
        let before := g.cost
        g := g.replace e s
        if g.cost ≥ before then g := g.replace e 0
  return g

/-- The free variables of a node, if they are all at least `d`, else none. -/
partial def Graph.above (g : Graph) (e d c : Nat) (seen : Std.HashSet Nat) :
    Bool × Std.HashSet Nat :=
  if g.range[e]! ≤ c || seen.contains (e * 4096 + c) then (true, seen) else
  let seen := seen.insert (e * 4096 + c)
  let k := g.key[e]!
  let t := kind k
  if t == 0 then (fst k ≥ c + d, seen) else
  let (a, seen) := if t == 7 then (true, seen) else g.above (fst k) d c seen
  if !a then (false, seen) else
  g.above (snd k) d (if t == 4 || t == 5 || t == 9 then c + 1 else c) seen

/-- Compare a term with the body of a function of `n` arguments, and find the arguments. -/
partial def Graph.arguments (n p e d : Nat) (vals : Array Nat) (g : Graph) :
    Option (Array Nat) × Graph :=
  if g.range[p]! ≤ d then (if p == e then some vals else none, g) else
  let k := g.key[p]!
  let t := kind k
  if t == 0 then
    let j := n - 1 - (fst k - d)
    let v := vals[j]!
    if v != 0 then (if (if d == 0 then v == e else g.isLift v e d 0) then some vals else none, g)
    else if d == 0 || g.range[e]! == 0 then (some (vals.set! j e), g)
    else if (g.above e d 0 {}).1 then
      let (ids, g) := g.load #[g.expr[e]!.lowerLooseBVars d d]
      (some (vals.set! j ids[0]!), g)
    else (none, g)
  else
  let l := g.key[e]!
  if kind l != t then (none, g) else
  if t == 7 then
    if fst k != fst l then (none, g) else Graph.arguments n (snd k) (snd l) d vals g
  else
    match Graph.arguments n (fst k) (fst l) d vals g with
    | (none, g) => (none, g)
    | (some vals, g) =>
      Graph.arguments n (snd k) (snd l) (if t == 4 || t == 5 || t == 9 then d + 1 else d) vals g

/-- The number of open nodes of a term, at most `most`. -/
def openSize (g : Graph) (e most : Nat) : Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[e]
  while todo.size > 0 && seen.size < most do
    let e := todo.back!
    todo := todo.pop
    if g.range[e]! != 0 && kind g.key[e]! != 0 && !seen.contains e then
      seen := seen.insert e
      todo := Graph.pushKids todo g.key[e]!
  return seen.size

/-- Whether each of the `n` variables of a function occurs as an argument in its body `b`. Then the
body gives the types of the variables: a term that is equal to the body for some arguments shows
that these have the right types. In `x.1` the variable could have any structure as its type. -/
def determined (g : Graph) (b n : Nat) : Bool := Id.run do
  let mut found := Array.replicate n false
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[(b, 0)]
  while todo.size > 0 do
    let (e, d) := todo.back!
    todo := todo.pop
    if g.range[e]! ≤ d || seen.contains (e * 4096 + d) then continue
    seen := seen.insert (e * 4096 + d)
    let k := g.key[e]!
    let t := kind k
    if t == 3 then
      let a := g.key[snd k]!
      if kind a == 0 && fst a ≥ d then found := found.set! (fst a - d) true
    if t != 7 && t != 0 then todo := todo.push (fst k, d)
    if t != 0 then todo := todo.push (snd k, if t == 4 || t == 5 || t == 9 then d + 1 else d)
  return found.all id

/-- Many closed functions occur in the proof already, for example the abbreviations and the
predicates of the statements. Call such a function wherever a term is a value of it. -/
def reuse (g : Graph) (roots fixed : Array Nat) (skip : Std.HashSet Nat) : Graph := Id.run do
  let keep := nodesOf g fixed
  let inArg := inArgument g roots
  -- The number of an application by its head and one closed argument.
  let code (h n i a : Nat) : Nat := (mixHash (hash (h * 64 + n)) (hash (a * 64 + i))).toNat
  let spine (e : Nat) : Nat × Array Nat := Id.run do
    let mut args := #[]
    let mut h := e
    while kind g.key[h]! == 3 && g.range[h]! != 0 do
      args := args.push (snd g.key[h]!)
      h := fst g.key[h]!
    return (h, args)
  let mut funs : Array (Nat × Nat × Nat × Nat × Array Nat) := #[]
  let mut wanted : Std.HashMap Nat (Array Nat) := {}
  for f in [1:g.key.size] do
    if g.rc[f]! != 0 && g.range[f]! == 0 && kind g.key[f]! == 4 && !g.delicate[f]! then
      let mut b := f
      let mut n := 0
      while kind g.key[b]! == 4 do
        b := snd g.key[b]!
        n := n + 1
      if g.range[b]! != 0 && n ≤ 12 && kind g.key[b]! == 3 && determined g b n then
        let (h, args) := spine b
        if g.range[h]! == 0 && args.size < 64 then
          let size := openSize g b 400
          if size ≥ 2 then
            let mut codes := #[]
            for i in [0:args.size] do
              if g.range[args[i]!]! == 0 then codes := codes.push (code h args.size i args[i]!)
            if codes.isEmpty then codes := #[code h args.size 63 0]
            for c in codes do wanted := wanted.insert c #[]
            funs := funs.push (size, f, b, n, codes)
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && inArg[e]! && g.range[e]! != 0 && kind g.key[e]! == 3 && !keep[e]! &&
        !skip.contains e && !g.delicate[e]! then
      let (h, args) := spine e
      if g.range[h]! == 0 && args.size < 64 then
        for i in [0:args.size] do
          if g.range[args[i]!]! == 0 then
            let c := code h args.size i args[i]!
            if wanted.contains c then wanted := wanted.modify c (·.push e)
        let c := code h args.size 63 0
        if wanted.contains c then wanted := wanted.modify c (·.push e)
  let mut g := g
  -- The bodies of functions that are in use now have to stay.
  let mut inUse : Std.HashSet Nat := {}
  for (_, f, b, n, codes) in funs.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    if g.rc[f]! == 0 || g.rep[b]! != 0 then continue
    let mut places := wanted.getD codes[0]! #[]
    for c in codes do
      let q := wanted.getD c #[]
      if q.size < places.size then places := q
    if places.size > 5000 then continue
    for e in places do
      if g.rc[e]! == 0 || g.rep[e]! != 0 || e == b || g.rep[b]! != 0 || inUse.contains e then
        continue
      let (vals?, g') := Graph.arguments n b e 0 (Array.replicate n 0) g
      g := g'
      let some vals := vals? | continue
      if vals.any fun v => v == 0 || g.delicate[v]! then continue
      let mut s := f
      let mut replaced := false
      for v in vals do
        let (x, g') := g.app s v
        g := g'
        s := x
        replaced := replaced || g.rep[x]! != 0
      -- A call that was contracted just before may be written as `e`: this would be a circle.
      if replaced then continue
      let before := g.cost
      g := g.replace e s
      if g.cost < before then inUse := inUse.insert b else g := g.replace e 0
  return g

/-! ### Unused names

The same term below two and below three more binders shares nothing, since the numbers of its
variables differ. With an unused local name around the first copy both are equal. -/

/-- Put unused names around terms that also occur deeper, where this is cheaper than a copy.
The terms that occur in `fixed` stay as they are. -/
def align (g : Graph) (fixed : Array Nat) : Graph := Id.run do
  let keep := nodesOf g fixed
  let sh := ({} : Shapes).update g
  -- Two terms differ by a shift if they have the same shape and all variables differ by the
  -- same number.
  let code (e : Nat) : UInt64 :=
    let f := sh.free[e]!
    f.foldl (fun h v => mixHash h (hash (v + 65536 - f[0]!))) sh.shape[e]!
  let use (e : Nat) : Bool :=
    let t := kind g.key[e]!
    g.rc[e]! != 0 && g.range[e]! != 0 && 3 ≤ t && t ≤ 7 && !keep[e]!
  let mut count : Std.HashMap UInt64 Nat := {}
  for e in [1:g.key.size] do
    if use e then count := count.alter (code e) fun n => some (n.getD 0 + 1)
  let mut groups : Std.HashMap UInt64 (Array (Nat × Nat)) := {}
  for e in [1:g.key.size] do
    if use e then
      let c := code e
      if count.getD c 0 > 1 then
        groups := groups.alter c fun a => some ((a.getD #[]).push (sh.free[e]![0]!, e))
  let mut cands : Array (Nat × Nat × Nat × Nat) := #[]
  for (_, a) in groups do
    let a := a.qsort fun x y => x.1 < y.1 || x.1 == y.1 && x.2 < y.2
    for i in [1:a.size] do
      let (v, e) := a[i - 1]!
      let (v', e') := a[i]!
      if v < v' then
        let k := g.key[e]!
        let (_, c) := g.dying {} (Graph.pushKids #[] k) {} (Graph.price g.prices k)
        if c > 13 * (v' - v) then cands := cands.push (c - 13 * (v' - v), e, e', v' - v)
  let mut g := g
  let (l, g1) := g.leaf (.const ``True [])
  let (type, g1) := g1.node (pack 2 l 0)
  let (l, g1) := g1.leaf (.const ``True.intro [])
  let (value, g1) := g1.node (pack 2 l 0)
  g := g1.inc #[type, value]
  for (_, e, e', n) in cands.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    if g.rc[e]! == 0 || g.rc[e']! == 0 then continue
    let mut s := e'
    for _ in [0:n] do
      let (p, g') := g.node (pack 9 value s)
      let (x, g') := g'.node (pack 6 type p)
      g := g'
      s := x
    let before := g.cost
    g := g.replace e s
    if g.cost ≥ before then g := g.replace e 0
  g := g.dec #[type, value]
  return g

/-! ### Writing the result -/

/-- The nodes that give the type of an inductive type or a constructor its form: the
kernel wants to see the function types and the applied inductive type at the end. -/
partial def outline (g : Graph) (e : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  let k := g.key[e]!
  match kind k with
  | 5 => outline g (snd k) (acc.insert e)
  | 3 => outline g (fst k) (acc.insert e)
  | _ => acc.insert e

/-- The declarations below a theorem, in order, and the nodes of their terms. -/
structure Program where
  store : Store
  names : Array Name
  roots : Array Nat
  /-- The price of the declarations without their terms. -/
  base : Nat

def readProgram (src : Name) : CoreM (Program × Graph) := do
  let store := declarations (← getEnv)
  let names := (arrange store src).sorted
  let mut es := #[]
  let mut base := 0
  for n in names do
    let (ts, c) := termsOf store n
    es := es ++ ts.map (canonicalLevels store[n]!.levelParams)
    base := base + c
  let (roots, g) := ({} : Graph).load es
  return ({ store, names, roots, base }, g.inc roots)

/-- Add the declarations with the terms of the graph, under new names. -/
def writeProgram (p : Program) (g : Graph) (src dest : Name) : CoreM Unit := do
  let mut rename : Std.HashMap Name Name := {}
  for n in p.names do
    let m := if n == src then dest else dest ++ n.replacePrefix src .anonymous
    rename := rename.insert n m
  -- Write constants and projections with the new names while the graph is copied.
  let g := { g with leaves := g.leaves.map fun (e : Expr) => match e with
    | .const n us => .const (rename.getD n n) us
    | .proj s i x => .proj (rename.getD s s) i x
    | e => e }
  let (roots, g) := g.rebuild p.roots
  let mut at_ := 0
  for n in p.names do
    let name := rename[n]!
    let c := p.store[n]!
    let levelParams := (List.range c.levelParams.length).map levelName
    let type := g.expr[roots[at_]!]!
    let value := g.expr[roots[at_ + 1]!]!
    match c with
    | .thmInfo a =>
      addDecl <| .thmDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .defnInfo a =>
      addDecl <| .defnDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .opaqueInfo a =>
      addDecl <| .opaqueDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .inductInfo a =>
      unless a.all == [n] && a.numNested == 0 do throwError "unsupported inductive block {n}"
      let mut ctors : List Constructor := []
      for k in a.ctors, j in [1:a.ctors.length + 1] do
        ctors := { name := rename.getD k (dest ++ k), type := g.expr[roots[at_ + j]!]! } :: ctors
      addDecl <| .inductDecl levelParams a.numParams [{ name, type, ctors := ctors.reverse }] false
      at_ := at_ + 1 + a.ctors.length
    | _ => pure ()

/-- The nodes that keep their form in the types of inductive types and constructors, and the
closed terms that are such types. -/
def outlines (p : Program) (g : Graph) (roots : Array Nat) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    if p.store[n]!.isInductive then
      for l in [j:j+k] do out := outline g roots[l]! out
    j := j + k
  return out

/-- The terms of the statements and definitions. -/
def fixedRoots (p : Program) (roots : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    for i in [0:k] do
      if i == 0 || !(p.store[n]! matches .thmInfo _) then out := out.push roots[j + i]!
    j := j + k
  return out

inductive Pass | merge | binders | calls | abbreviations | functions | projections | names | align
  | bindings
  deriving BEq

/-- State the proof `src` and everything that it needs again under the name `dest`, with the
shorter terms that the passes find. The passes of one group do not look at each other's
results, and after each group equal terms become one node again. -/
def learnProof (src dest : Name) (passes : List (List Pass)) : MetaM Unit := do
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
  writeProgram { p with roots } g src dest
  logInfo m!"{p.names.size} declarations, bytes {sizes}"

open Lean.Elab.Command in
/-- The first two steps of `share_patterns`. The steps above take the place of the others. -/
elab "share_terms " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftCoreM <| Patterns.build f n Patterns.keepLemma [.simplify 300000, .terms] false

open Lean.Elab.Command in
/-- State a finished proof again with shorter terms. -/
elab "learn_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftTermElabM <| learnProof f n [[.merge, .binders], [.calls], [.abbreviations],
    [.calls, .functions, .projections], [.names], [.abbreviations], [.calls], [.names], [.align],
    [.calls, .functions, .projections], [.align, .bindings]]

end ShortFLT.Learn
