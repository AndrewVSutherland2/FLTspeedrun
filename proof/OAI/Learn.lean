import OAI.Patterns

/-!
# Sharing applications after replay

The recorded proof has many calls that have a common shape. If their prefix or final
argument has just one use, replacing a group of them with calls of one shared function
can save the cost of those terms. After rebuilding, eta contraction can reveal more
of these groups. Keep a change only if the whole graph gets cheaper.

The graph, pattern search and declaration writer are adapted from Andrew Sutherland's
`OAI.Learn` in #41 with the changes in #63 and #67. Replaying #69 under a temporary
name lets the search infer the types of the new constants in its table.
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

/-- In the last round also consider calls with different closed arguments.
Look through closed prefixes both here and in each nested application. -/
def patternSpine (g : Graph) (e : Nat) (wide : Bool) : Nat × List Nat := Id.run do
  let (h, args) := g.spine e
  if !wide then return (h, args)
  let mut h := h
  let mut args := args
  for _ in [0:16] do
    let k := g.view h
    if kind k != 3 then break
    args := snd k :: args
    h := fst k
  return (h, args)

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
def commonHead (g : Graph) (c : Array Nat) (wide : Bool) :
    Option (Nat × Array (Array Nat)) := Id.run do
  let (h, as) := g.patternSpine c[0]! wide
  if as.isEmpty || !g.isHead h then return none
  let r := as.length
  let mut cols := Array.replicate r (Array.mkEmpty c.size)
  for e in c do
    let (h', as) := g.patternSpine e wide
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
def findPattern (g : Graph) (types : Types) (h n i : Nat) (link : Link) (occ : Array Nat)
    (wide : Bool) : MetaM (Option Pattern) := do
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
    for a in (g.patternSpine e wide).2 do
      if j == i then
        if m != 0 then
          let mut l := n
          for b in (g.patternSpine a wide).2 do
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
      let some (k, sub) := commonHead g c wide | continue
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
def findPattern? (g : Graph) (types : Types) (h n i : Nat) (link : Link) (occ : Array Nat)
    (wide : Bool) : MetaM (Option Pattern) := do
  let mctx ← getMCtx
  let r ← try
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) <|
        Core.withCurrHeartbeats <| tryCatchRuntimeEx (findPattern g types h n i link occ wide)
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

/-- Protect all nodes that a later replacement might touch. The ordinary search
cannot change closed terms, so it need only visit the open part of the body. -/
partial def inner (g : Graph) (st : Array Nat) (seen : Std.HashSet Nat)
    (wide : Bool) : Std.HashSet Nat :=
  if st.size == 0 then seen else
  let e := st.back!
  let st := st.pop
  if (!wide && g.range[e]! == 0) || seen.contains e then g.inner st seen wide else
  g.inner (pushKids st g.key[e]!) (seen.insert e) wide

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
def pairs (g : Graph) (roots : Array Nat) (least : Nat) (fixed : Option (Array Bool))
    (wide : Bool) : Array (Nat × Array Nat) := Id.run do
  let size := g.key.size
  let mut inArg := Array.replicate size false
  if let some keep := fixed then
    for e in [1:size] do
      let k := g.key[e]!
      if kind k == 3 && !keep[e]! && !g.delicate[e]! then
        let a := snd k
        if wide || g.rc[fst k]! == 1 ||
            (g.rc[a]! == 1 && kind g.key[a]! == 3 && g.range[a]! != 0) then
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
    if inArg[e]! && g.rc[e]! != 0 && (wide || g.range[e]! != 0) && kind (g.view e) == 3 then
      let (h, as) := g.patternSpine e wide
      if g.isHead h then
        let n := as.length
        if fixed.isSome && (n < 1 || n > 16) then continue
        let mut i := 0
        let mut later := as
        for a in as do
          later := later.tail
          -- A place is given by the term, the argument, and for equal arguments the other one.
          let context := hash (h * 4096 + n * 64 + i)
          if g.range[a]! == 0 then
            let c := (mixHash context (hash (a * 64 + 64))).toNat / 4
            places := places.push ((e * 64 + i) * 64 + 63)
            codes := codes.push c
            count := count.insert c (count.getD c 0 + 1)
          else
            if let some j := later.idxOf? a then
              let c := (mixHash context (hash (i + j + 3))).toNat / 4
              places := places.push ((e * 64 + i) * 64 + (i + j + 1))
              codes := codes.push c
              count := count.insert c (count.getD c 0 + 1)
          -- Distinct closed arguments can still have the same head.
          if (wide || g.range[a]! != 0) && kind (g.view a) == 3 then
            let (f, bs) := g.patternSpine a wide
            if g.isHead f && bs.length < 64 then
              let c := (mixHash context (hash (f * 64 + bs.length + 64))).toNat / 4
              places := places.push ((e * 64 + i) * 64 + 62)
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

/-- Remove the nodes just loaded for a rejected pattern. None has acquired a reference.
Keep the table of leaves, which is shared with all later patterns. (By Deicyde.) -/
def Graph.discardPattern (g : Graph) (start : Nat) : Graph := Id.run do
  if start == g.key.size then return g
  let mut tab := g.tab
  let mut ids := g.ids
  let g := { g with tab := {}, ids := {} }
  for i in [start:g.key.size] do
    tab := tab.erase g.key[i]!
    ids := ids.erase (addr g.expr[i]!)
  return { g with
    tab, ids, key := g.key.shrink start, range := g.range.shrink start
    expr := g.expr.shrink start, size := g.size.shrink start, delicate := g.delicate.shrink start
    rc := g.rc.shrink start, rep := g.rep.shrink start }

/-- One round of the search. An abbreviation must save at least `profit` bytes. -/
def round (types : Types) (roots : Array Nat) (least profit : Nat) (s : State)
    (fixed : Option (Array Bool) := none) (wide := false) : MetaM State := do
  let mut { g, frozen, failed } := s
  let ps := (pairs g roots least fixed wide).qsort fun a b =>
    a.2.size > b.2.size || a.2.size == b.2.size && a.1 < b.1
  let mut good : Array (Int × Nat × Nat × Array Nat × Array (Array Nat)) := #[]
  let mark ← IO.mkRef 0
  for (code, places) in ps do
    if let some (k, v) := failed[code]? then
      if places.size ≤ k && v < profit then continue
    let i := places[0]! / 64 % 64
    let occ := places.map (· / 4096)
    let (h, as) := g.patternSpine occ[0]! wide
    let link := match places[0]! % 64 with
      | 63 => Link.closed as[i]!
      | 62 => let (f, bs) := g.patternSpine as[i]! wide; Link.head f bs.length
      | j => Link.equal j
    let r ← findPattern? g types h as.length i link occ wide
    let some p := r | failed := failed.insert code (places.size, 0); continue
    if wide then mark.set g.key.size
    let (ids, g') := g.load #[p.fn]
    g := g'
    let fn := ids[0]!
    let k := p.args.size
    let body := g.bodyOf k fn
    if p.guarded && g.delicate[fn]! then
      if wide then g := g.discardPattern (← mark.get)
      failed := failed.insert code (places.size, 0)
      continue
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
    else
      if wide then g := g.discardPattern (← mark.get)
      failed := failed.insert code (places.size, v)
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
    let held := g.inner #[fn, body] frozen wide
    if wide && occ'.any held.contains then continue
    frozen := held
    for j in [0:occ'.size] do
      let mut s := fn
      for c in args' do
        let (n, g') := g.app s c[j]!
        g := g'
        s := n
      g := g.replace occ'[j]! s
  return { g, frozen, failed }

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
        let name := rename.getD k (dest ++ k.replacePrefix src .anonymous)
        ctors := { name, type := g.expr[roots[at_ + j]!]! } :: ctors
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

/-- Keep all inductive types, definitions and the statement of the final
theorem. Internal theorem statements can use the same abbreviations as the proofs. -/
def fixedRoots (p : Program) (roots : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    for i in [0:k] do
      if !(p.store[n]! matches .thmInfo _) || (i == 0 && j + k == roots.size) then
        out := out.push roots[j + i]!
    j := j + k
  return out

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

/-- Run a bounded search on the replayed proof. Keep the less expensive alternative
after rebuilding, including any newly shared terms in the comparison. -/
def finishProof (src dest : Name) : MetaM Unit := do
  let (p, g) ← readProgram src
  let mut g := g
  let mut roots := p.roots
  let mut sizes := #[g.cost + p.base]
  -- Start with the most common calls. Rebuild before looking for pairs again,
  -- since replacing a shared call may expose another common partial application.
  for least in [3, 2, 2] do
    let keep := nodesOf g (fixedRoots p roots)
    let frozen := outlines p g roots
    let s ← round (← IO.mkRef {}) roots least 5 { g, frozen } (some keep)
    let (rs, compact) := s.g.rebuild roots
    let done := finishBinders compact (outlines p compact rs)
    let (rs, h) := done.rebuild rs
    if h.cost < g.cost then
      roots := rs
      g := h
      sizes := sizes.push (g.cost + p.base)
  -- Try sharing even the variable-free parts of applications in the final round.
  let keep := nodesOf g (fixedRoots p roots)
  let frozen := outlines p g roots
  let s ← round (← IO.mkRef {}) roots 2 5 { g, frozen } (some keep) true
  let (rs, h) := s.g.rebuild roots
  if h.cost < g.cost then
    roots := rs
    g := h
    sizes := sizes.push (g.cost + p.base)
  writeProgram { p with roots } g src dest
  logInfo m!"{p.names.size} declarations, bytes {sizes}"

open Lean.Elab.Command in
/-- Share repeated applications after reconstructing the recorded declarations. -/
elab "finish_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftTermElabM <| finishProof f n

end ShortFLT.Learn
