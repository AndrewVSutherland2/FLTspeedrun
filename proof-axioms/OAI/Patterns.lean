import Lean.Elab.Command
import Lean.Meta.InferType
import Lean.Util.InstantiateLevelParams
import OAI.BaseCompact
import OAI.Aligned
import OAI.Folds
import OAI.Keys

/-!
# Sharing repeated patterns

A calculation often applies the same few functions in the same arrangement to
different arguments, for example the chain of instances which leads from a field
to its addition. In a term with named arguments that arrangement is written out for
every choice of the arguments. Here we look for such arrangements in the finished
proof, state each frequent one once as a closed function of its arguments, and
apply that function instead.

The proof is held as a directed graph with one node for each distinct
subterm, together with the number of its parents. So the bytes saved by a
replacement are known exactly, and a pattern which does not pay for its own
statement is withdrawn. Copies of a calculation which sit below different numbers of
variables become equal with the help of unused local definitions. The types of the
arguments of a pattern are read off from the types of the functions that it applies.
The values of definitions are treated in the same way. In the statements only the paths to
instances change, and nothing in the statement of the theorem itself. A mistake cannot pass:
the result is checked by a kernel like any other proof.
-/

namespace ShortFLT.Patterns
open Lean ShortFLT.Base

/-- The kinds of nodes: bound variable, constant or other atom, application, function,
product, local definition and projection. -/
inductive Kind | var | atom | app | lam | pi | letE | proj
  deriving BEq, Inhabited

/-- A node with its children. A variable has its index in `a`, an atom
its position in the table of atoms, and a projection has that position in `b`. -/
structure Node where
  kind : Kind
  a : Nat
  b : Nat := 0
  c : Nat := 0
  deriving Inhabited

def Node.key (n : Node) : UInt64 :=
  let k : UInt64 := match n.kind with
    | .var => 1 | .atom => 2 | .app => 3 | .lam => 4 | .pi => 5 | .letE => 6 | .proj => 7
  mixHash (mixHash (mixHash k (hash n.a)) (hash n.b)) (hash n.c)

open Meta in
/-- For each number `k` of arguments from 2 to `n`, the type `∀ a₁ … aₖ, Sort v` and the
function of that type which gives the type of `f a₁ … aₖ`. -/
def Meta.motives (f : Expr) (n : Nat) : MetaM (Array (Expr × Expr)) := do
  let type ← inferType f
  let mut r := #[]
  for k in [2:n + 1] do
    let some m ← forallBoundedTelescope type k fun xs rest => do
        if xs.size < k then return none
        let rest ← Core.betaReduce rest
        let v := (← getLevel rest).normalize
        let kind ← Core.betaReduce (← mkForallFVars xs (.sort v))
        return some (kind, ← mkLambdaFVars xs rest)
      | return r
    r := r.push m
  return r

open Meta in
/-- For a type `A = ∀ a₁ … aₖ, Sort v` of motives, a function which receives `a₁ … aₖ`,
then a motive `C : A` paired with some `f : ∀ a₁ … aₖ, C a₁ … aₖ`, and returns
`f a₁ … aₖ`. Also the function which forms such a pair. -/
def Meta.packing (kind : Expr) : MetaM (Expr × Expr) := do
  let k := kind.getForallBinderNames.length
  forallBoundedTelescope kind k fun xs _ => do
    let (family, level) ← withLocalDeclD `C kind fun c => do
      let type ← mkForallFVars xs (mkAppN c xs)
      return (← mkLambdaFVars #[c] type, (← getLevel type).normalize)
    let us := [(← getLevel kind).normalize, level]
    let pair := mkApp2 (.const ``PSigma us) kind family
    let apply ← withLocalDeclD `p pair fun p =>
      mkLambdaFVars (xs.push p) (mkAppN (.proj ``PSigma 1 p) xs)
    return (apply, mkApp2 (.const ``PSigma.mk us) kind family)

structure Graph where
  nodes : IO.Ref (Array Node)
  /-- The number of parents. A node with none does not count. -/
  refs : IO.Ref (Array Nat)
  /-- One more than the largest free variable, or 0. -/
  range : IO.Ref (Array Nat)
  /-- The free variables as bits. The last bit stands for all larger ones. -/
  free : IO.Ref (Array Nat)
  /-- The nodes in the position of a function, and heads with arguments known so far. -/
  applied : IO.Ref (Array Bool)
  spines : IO.Ref (Array (Nat × Array Nat))
  find : IO.Ref (Std.HashMap UInt64 Nat)
  atoms : IO.Ref (Array Expr)
  atomIds : IO.Ref (Std.HashMap Expr Nat)
  total : IO.Ref Nat
  /-- The nodes which were replaced in this pass. -/
  changed : IO.Ref (Array Bool)
  /-- Replaced nodes with their previous contents, and whether these were new. -/
  log : IO.Ref (Array (Nat × Node × Bool))
  terms : IO.Ref (Std.HashMap Expr Nat)
  types : IO.Ref (Std.HashMap Nat (Option Nat))
  keep : IO.Ref (Array Bool)
  /-- A hash of the contents of each node when it was made. -/
  sums : IO.Ref (Array UInt64)
  /-- The keys and the kinds of the patterns that were used, for each pass. -/
  used : IO.Ref (Array (Array UInt64 × Array UInt64))
  /-- The keys of the terms that received unused variables, with their number. -/
  aligned : IO.Ref (Array (Array (UInt64 × Nat)))
  env : Environment
  infer : Expr → IO (Option Expr)
  same : Expr → Expr → IO Bool
  motives : Expr → Nat → IO (Option (Array (Expr × Expr)))
  packing : Expr → IO (Option (Expr × Expr))
  /-- The expressions of nodes, for use in the previous function and in comparisons. -/
  exprs : IO.Ref (Std.HashMap Nat Expr)

/- Finish reading a table before anything else happens. Otherwise the table would
still be in use at the next change, and be copied. -/
section
variable {α β : Type} [BEq α] [Hashable α]

@[noinline] def at! [Inhabited β] (r : IO.Ref (Array β)) (i : Nat) : IO β :=
  return (← r.get)[i]!
@[noinline] def count (r : IO.Ref (Array β)) : IO Nat := return (← r.get).size
@[noinline] def look (r : IO.Ref (Std.HashMap α β)) (a : α) : IO (Option β) :=
  return (← r.get)[a]?
/-- Whether a flag is set, new nodes having none. -/
@[noinline] def flag (r : IO.Ref (Array Bool)) (i : Nat) : IO Bool := do
  return (← r.get).getD i false
end

variable (g : Graph)

@[inline] def node (x : Nat) : IO Node := at! g.nodes x
@[inline] def sum (x : Nat) : IO UInt64 := at! g.sums x
@[inline] def refs (x : Nat) : IO Nat := at! g.refs x
@[inline] def range (x : Nat) : IO Nat := at! g.range x

/-- The children of a node, padded with 0, which is not a node. -/
@[inline] def kids (n : Node) : Nat × Nat × Nat := match n.kind with
  | .var | .atom => (0, 0, 0)
  | .app | .lam | .pi => (n.a, n.b, 0)
  | .letE => (n.a, n.b, n.c)
  | .proj => (n.a, 0, 0)

def bytes (n : Node) : IO Nat := do
  match n.kind with
  | .var => return 5
  | .app | .lam | .pi => return 9
  | .letE | .proj => return 13
  | .atom => match (← at! g.atoms n.a) with
    | .sort _ => return 5
    | .const _ us => return 9 + 4 * us.length
    | _ => return 8

/-- Leave the scope of a variable. -/
def unbind (free : Nat) : Nat := free >>> 1 ||| free &&& (1 <<< 61)

/-- The number of variables in scope and the set of free variables. -/
def extent (n : Node) : IO (Nat × Nat) := do
  match n.kind with
    | .var => return (n.a + 1, 1 <<< min n.a 61)
    | .atom => return (0, 0)
    | .app => join (← range g n.a, ← at! g.free n.a) (← range g n.b, ← at! g.free n.b)
    | .lam | .pi =>
      join (← range g n.a, ← at! g.free n.a) ((← range g n.b) - 1, unbind (← at! g.free n.b))
    | .letE =>
      join (← range g n.a, ← at! g.free n.a) <|
        ← join (← range g n.b, ← at! g.free n.b)
          ((← range g n.c) - 1, unbind (← at! g.free n.c))
    | .proj => return (← range g n.a, ← at! g.free n.a)
where
  join (s t : Nat × Nat) : IO (Nat × Nat) := return (max s.1 t.1, s.2 ||| t.2)

/-- The node with given contents, new nodes having no parents yet. -/
def make (n : Node) : IO Nat := do
  let key := n.key
  if let some x := ← look g.find key then return x
  let (r, free) ← extent g n
  let x ← count g.nodes
  g.nodes.modify (·.push n)
  g.refs.modify (·.push 0)
  g.range.modify (·.push r)
  g.free.modify (·.push free)
  g.keep.modify (·.push false)
  let k := hash n.kind.ctorIdx
  let new ← match n.kind with
    | .var => pure (mixHash k (hash n.a))
    | .atom => pure (mixHash k (hash (← at! g.atoms n.a)))
    | .app | .lam | .pi => pure (mixHash (mixHash k (← sum g n.a)) (← sum g n.b))
    | .letE => pure (mixHash (mixHash (mixHash k (← sum g n.a)) (← sum g n.b)) (← sum g n.c))
    | .proj => pure (mixHash (mixHash k (← sum g n.a)) (hash (← at! g.atoms n.b)))
  g.sums.modify (·.push new)
  g.find.modify (·.insert key x)
  return x

def atom (e : Expr) : IO Nat := do
  if let some i := ← look g.atomIds e then return ← make g { kind := .atom, a := i }
  let i ← count g.atoms
  g.atoms.modify (·.push e)
  g.atomIds.modify (·.insert e i)
  make g { kind := .atom, a := i }

@[inline] def app (f x : Nat) : IO Nat := make g { kind := .app, a := f, b := x }
@[inline] def var (i : Nat) : IO Nat := make g { kind := .var, a := i }

/-- Add a parent, counting the nodes which become part of the proof. -/
partial def inc (x : Nat) : IO Unit := do
  if x == 0 then return
  let r ← refs g x
  g.refs.modify (·.set! x (r + 1))
  if r == 0 then
    let n ← node g x
    let b ← bytes g n
    g.total.modify (· + b)
    let (a, b, c) := kids n
    inc a; inc b; inc c

partial def dec (x : Nat) : IO Unit := do
  if x == 0 then return
  let r ← refs g x
  g.refs.modify (·.set! x (r - 1))
  if r == 1 then
    let n ← node g x
    let b ← bytes g n
    g.total.modify (· - b)
    let (a, b, c) := kids n
    dec a; dec b; dec c

/-- Change the contents of a node. Its parents refer to the node itself. -/
def assign (x : Nat) (n : Node) : IO Unit := do
  let old ← node g x
  if (← refs g x) > 0 then
    let (a, b, c) := kids n
    inc g a; inc g b; inc g c
    let new ← bytes g n
    let was ← bytes g old
    g.total.modify (· + new - was)
  if (← look g.find old.key) == some x then g.find.modify (·.erase old.key)
  g.nodes.modify (·.set! x n)
  if x < (← count g.spines) then
    if ← at! g.applied x then g.spines.set #[] else g.spines.modify (·.set! x (0, #[]))
  if (← look g.find n.key).isNone then g.find.modify (·.insert n.key x)
  if (← refs g x) > 0 then
    let (a, b, c) := kids old
    dec g a; dec g b; dec g c

def replace (x : Nat) (n : Node) : IO Unit := do
  let old ← node g x
  let changed ← flag g.changed x
  g.log.modify (·.push (x, old, changed))
  g.changed.modify (·.set! x true)
  assign g x n

def rollback (size : Nat) : IO Unit := do
  while true do
    let k ← count g.log
    if k ≤ size then break
    let (x, n, changed) ← at! g.log (k - 1)
    g.log.modify (·.pop)
    g.changed.modify (·.set! x changed)
    assign g x n

partial def ofExpr (e : Expr) : IO Nat := do
  match e with
  | .bvar i => var g i
  | .const .. | .sort _ | .lit _ => atom g e
  | .mdata _ e => ofExpr e
  | _ =>
    if let some x := ← look g.terms e then return x
    let x ← match e with
      | .app f x => app g (← ofExpr f) (← ofExpr x)
      | .lam _ t b _ => make g { kind := .lam, a := ← ofExpr t, b := ← ofExpr b }
      | .forallE _ t b _ => make g { kind := .pi, a := ← ofExpr t, b := ← ofExpr b }
      | .letE _ t v b _ =>
        make g { kind := .letE, a := ← ofExpr t, b := ← ofExpr v, c := ← ofExpr b }
      | .proj s i x =>
        let k ← node g (← atom g (.proj s i (.sort .zero)))
        make g { kind := .proj, a := ← ofExpr x, b := k.a }
      | _ => throw <| IO.userError "unexpected expression"
    g.terms.modify (·.insert e x)
    return x

partial def toExpr (memo : IO.Ref (Std.HashMap Nat Expr)) (names : NameMap Name) (x : Nat) :
    IO Expr := do
  if let some e := ← look memo x then return e
  let n ← node g x
  let go := toExpr memo names
  let e ← match n.kind with
    | .var => pure (.bvar n.a)
    | .atom => match (← at! g.atoms n.a) with
      | .const c us => pure (.const ((names.find? c).getD c) us)
      | e => pure e
    | .app => return ← save (.app (← go n.a) (← go n.b))
    | .lam => pure (.lam `x (← go n.a) (← go n.b) .default)
    | .pi => pure (.forallE `x (← go n.a) (← go n.b) .default)
    | .letE => pure (.letE `x (← go n.a) (← go n.b) (← go n.c) false)
    | .proj => match (← at! g.atoms n.b) with
      | .proj s i _ => pure (.proj ((names.find? s).getD s) i (← go n.a))
      | _ => throw <| IO.userError "projection expected"
  save e
where save (e : Expr) : IO Expr := do memo.modify (·.insert x e); return e

/-! ### Substitution -/

/-- Replace the free variables of a term. The function receives the index of
the variable and the number of binders crossed. -/
partial def mapVars (f : Nat → Nat → IO Nat) (x : Nat) : IO Nat := do
  go (← IO.mkRef {}) x 0
where go (memo : IO.Ref (Std.HashMap Nat Nat)) (x d : Nat) : IO Nat := do
  if (← range g x) ≤ d then return x
  let key := x <<< 16 ||| d
  if let some y := ← look memo key then return y
  let n ← node g x
  let y ← match n.kind with
    -- The recorded range can be too large after a change.
    | .var => if n.a < d then pure x else f (n.a - d) d
    | .atom => pure x
    | .app => app g (← go memo n.a d) (← go memo n.b d)
    | .lam | .pi => make g { n with a := ← go memo n.a d, b := ← go memo n.b (d + 1) }
    | .letE =>
      make g { n with a := ← go memo n.a d, b := ← go memo n.b d, c := ← go memo n.c (d + 1) }
    | .proj => make g { n with a := ← go memo n.a d }
  memo.modify (·.insert key y)
  return y

def lift (x k : Nat) : IO Nat :=
  if k == 0 then return x else mapVars g (fun i d => var g (i + k + d)) x

/-- Substitute for the innermost variables, the last entry being the innermost one. -/
def subst (x : Nat) (args : Array Nat) : IO Nat :=
  if args.isEmpty then return x else mapVars g (fun i d => do
    if i < args.size then lift g args[args.size - 1 - i]! d
    else var g (i - args.size + d)) x

/-- The head and the arguments of an application. -/
def spine (x : Nat) : IO (Nat × Array Nat) := do
  let mut args := #[]
  let mut x := x
  while true do
    let n ← node g x
    unless n.kind == .app do break
    args := args.push n.b
    x := n.a
  return (x, args.reverse)

/-- As above, but stop at the longest closed part. -/
def openSpine (x : Nat) : IO (Nat × Array Nat) := do
  let known := x < (← count g.spines)
  if known then
    let r ← at! g.spines x
    if r.1 != 0 then return r
  let mut args := #[]
  let mut y := x
  while (← range g y) > 0 do
    let n ← node g y
    unless n.kind == .app do break
    args := args.push n.b
    y := n.a
  let r := (y, args.reverse)
  if known then g.spines.modify (·.set! x r)
  return r

def constant? (x : Nat) : IO (Option (ConstantInfo × List Level)) := do
  let n ← node g x
  unless n.kind == .atom do return none
  let .const c us := (← at! g.atoms n.a) | return none
  return (g.env.find? c).map (·, us)

/-- Expose a product, reducing at the head and unfolding definitions. -/
partial def toPi (x : Nat) (fuel := 16) : IO Nat := do
  if fuel == 0 || (← node g x).kind == .pi then return x
  let (h, args) ← spine g x
  let n ← node g h
  if n.kind == .lam && !args.isEmpty then
    let mut b := h
    let mut k := 0
    while k < args.size do
      let n ← node g b
      unless n.kind == .lam do break
      b := n.b
      k := k + 1
    let mut y ← subst g b (args.extract 0 k)
    for z in args.extract k args.size do y ← app g y z
    return ← toPi y (fuel - 1)
  if let some (.defnInfo c, us) ← constant? g h then
    let mut y ← ofExpr g (c.value.instantiateLevelParams c.levelParams us)
    for z in args do y ← app g y z
    return ← toPi y (fuel - 1)
  return x

/-- The type of a function while arguments are supplied. For an explicit
function we read the types from its binders. -/
structure Tele where
  type : Nat
  lam : Bool := false
  args : Array Nat := #[]

def Tele.expose (t : Tele) : IO (Option Tele) := do
  let k := (← node g t.type).kind
  if t.lam then return if k == .lam then some t else none
  if k == .pi then return t
  let y ← toPi g (← subst g t.type t.args)
  return if (← node g y).kind == .pi then some { type := y } else none

def Tele.domain (t : Tele) : IO Nat := do subst g (← node g t.type).a t.args

def Tele.step (t : Tele) (x : Nat) : IO Tele := do
  return { t with type := (← node g t.type).b, args := t.args.push x }

def typeOf? (h : Nat) : IO (Option Nat) := do
  if let some r := ← look g.types h then return r
  let r ← match ← constant? g h with
    | some (c, us) => some <$> ofExpr g (c.type.instantiateLevelParams c.levelParams us)
    | none => match ← g.infer (← toExpr g g.exprs {} h) with
      | some t => some <$> ofExpr g t
      | none => pure none
  g.types.modify (·.insert h r)
  return r

def tele (f : Nat) : IO (Option Tele) := do
  let (h, args) ← spine g f
  let mut t : Tele ← if (← node g h).kind == .lam then pure { type := h, lam := true } else do
    let some ty ← typeOf? g h | return none
    pure { type := ty }
  for x in args do
    let some s ← t.expose g | return none
    t ← s.step g x
  return t

/-! ### Patterns -/

/-- View a term outside of the innermost `k` binders, if it does not use them. -/
def outside (k x : Nat) : IO (Option Nat) := do
  let bad ← IO.mkRef false
  let y ← mapVars g (fun i d => do
    if i < k then bad.set true; var g d else var g (i - k + d)) x
  return if ← bad.get then none else some y

/-- An application of variable arguments to a closed function. -/
def isCall (x : Nat) : IO Bool := do
  if (← range g x) == 0 then return false
  unless (← node g x).kind == .app do return false
  let (h, _) ← openSpine g x
  return (← range g h) == 0

/-- The domain and the value of a constant function. -/
def constant (x : Nat) : IO (Option (Nat × Nat)) := do
  let n ← node g x
  unless n.kind == .lam do return none
  if (← at! g.free n.b) &&& 1 == 1 then return none
  return (← outside g 1 n.b).map (n.a, ·)

/-- What is left of a term when some of its arguments are written out: a
fingerprint of the arrangement, the remaining arguments and the number of
nodes which no other term uses. -/
structure Shape where
  key : UInt64 := 1
  holes : Array Nat := #[]
  own : Nat := 0

partial def shape (x : Nat) (calls : Array Nat) (s : Shape := {}) (own := true) :
    IO Shape := do
  if let some (a, b) ← constant g x then
    let s := { s with key := mixHash s.key 5, own := if own then s.own + 1 else s.own }
    return ← arg (← arg s own a) own b
  let (h, args) ← openSpine g x
  let mut s := { s with key := mixHash (mixHash s.key (← sum g h)) (hash args.size) }
  if own then
    s := { s with own := s.own + 1 }
    let mut y := x
    for _ in [1:args.size] do
      y := (← node g y).a
      if (← refs g y) > 1 then break
      s := { s with own := s.own + 1 }
  for a in args do s ← arg s own a
  return s
where arg (s : Shape) (own : Bool) (a : Nat) : IO Shape := do
  if (← range g a) == 0 then return { s with key := mixHash s.key ((← sum g a) + 7) }
  if calls.contains a then
    return ← shape a calls { s with key := mixHash s.key 3 } (own && (← refs g a) == 1)
  match s.holes.idxOf? a with
  | some i => return { s with key := mixHash s.key (hash (1000000007 + i)) }
  | none => return { s with
      key := mixHash s.key (hash (1000000007 + s.holes.size)), holes := s.holes.push a }

/-- A coarse kind for each call, and the number of times that a call of one kind is an
argument of another kind. If this happens once, no pattern contains the two. -/
structure Kinds where
  kind : Array UInt64
  seen : Std.HashMap UInt64 Nat := {}

def Kinds.key (t : Kinds) (x a : Nat) : UInt64 :=
  mixHash (t.kind.getD x 0) (t.kind.getD a 0)

def Kinds.common (t : Kinds) (x a : Nat) : Bool :=
  t.kind.getD a 0 == 0 || t.kind.getD x 0 == 0 || t.seen.getD (t.key x a) 0 > 1

variable (t : Kinds)

/-- Try to express a hole by the other ones. Collect the calls written out. -/
partial def express (holes : Array Nat) (top a : Nat) (found : Array Nat) :
    IO (Option (Array Nat)) := do
  if a != top && holes.contains a || found.contains a then return found
  if found.size ≥ 12 then return none
  let parts ← if ← isCall g a then pure (← openSpine g a).2 else
    let some (d, b) ← constant g a | return none
    pure #[d, b]
  let mut found := found.push a
  for z in parts do
    if (← range g z) > 0 then
      let some f ← express holes top z found | return none
      if f.size > found.size && !t.common a z then return none
      found := f
  return found

/-- Write out the arguments which are determined by the others. -/
partial def determined (x : Nat) (inner : Array Nat) (s : Shape) : IO (Array Nat × Shape) := do
  if s.holes.size < 2 then return (inner, s)
  for a in s.holes do
    if let some f ← express g t s.holes a a #[] then
      let inner := inner ++ f
      return ← determined x inner (← shape g x inner)
  return (inner, s)

/-- The calls inside a term which no other term uses, up to a limit. -/
partial def nested (limit x : Nat) (found : Array Nat) : IO (Array Nat) := do
  let mut found := found
  for a in (← openSpine g x).2 do
    if found.size < limit && t.common x a && (← refs g a) == 1 && !found.contains a then
      if ← isCall g a then found ← nested limit a (found.push a)
  return found

/-- The part of a hash by which the lists of `OAI.Keys` refer to it. -/
def short (k : UInt64) : UInt64 := k >>> 22

/-- The arrangements which we consider at a term: write out none of its
arguments, one of them or all, provided that no other term uses them. An
argument is written out alone or with the calls inside it. -/
def choices (x : Nat) (allow : Option (Std.HashSet UInt64 × Std.HashSet UInt64)) :
    IO (Array (Array Nat × Shape × UInt64)) := do
  let mut own := #[]
  let mut simple := true
  let args := (← openSpine g x).2
  for h : i in [:args.size] do
    let a := args[i]
    if (← range g a) == 0 || args.idxOf a < i then simple := false
    else unless (← node g a).kind == .var do
      if t.common x a then
        simple := false
        if (← refs g a) == 1 then
          if ← isCall g a then own := own.push a
  -- A function applied to different variables is short already.
  if simple then return #[]
  let mut r := #[#[]]
  for a in own do
    r := r.push #[a]
    let all ← nested g t 12 a #[a]
    if all.size > 1 then r := r.push all
  if own.size > 1 then
    r := r.push own
    let all ← nested g t 24 x #[]
    if all.size > own.size then r := r.push all
  let mut out := #[]
  let mut more := #[]
  for c in r do
    let s ← shape g x c
    out := out.push (c, s, s.key)
    if let some (_, a) := allow then unless a.contains (short s.key) do continue
    let d ← determined g t x c s
    if d.1.size != c.size then more := more.push (d.1, d.2, s.key)
  return out ++ more

/-- State a pattern as a closed function. The holes are its variables, in the
order of their first use, so that their types refer to earlier ones. -/
partial def close (x : Nat) (calls holes : Array Nat) : IO (Option Nat) := do
  let types ← IO.mkRef (holes.map fun _ => 0)
  let some (b, t) ← body types x | return none
  let mut b := b
  let mut result ← if t.lam then pure 0 else subst g t.type t.args
  for i in [:holes.size] do
    let k := holes.size - 1 - i
    let some t ← outside g (holes.size - k) (← types.get)[k]! | return none
    b ← make g { kind := .lam, a := t, b := b }
    unless result == 0 do result ← make g { kind := .pi, a := t, b := result }
  unless result == 0 do g.types.modify (·.insert b (some result))
  return b
where
  /-- An argument has the right type in the proof, but perhaps only for
  the particular values of the holes there. So compare the types in general. -/
  same (types : IO.Ref (Array Nat)) (s t : Nat) : IO Bool := do
    if s == t then return true
    let mut s := s
    let mut t := t
    let prop ← atom g (.sort .zero)
    for i in [:holes.size] do
      let a ← at! types (holes.size - 1 - i)
      let a := (← outside g (i + 1) (if a == 0 then prop else a)).getD prop
      s ← make g { kind := .lam, a, b := s }
      t ← make g { kind := .lam, a, b := t }
    g.same (← toExpr g g.exprs {} s) (← toExpr g g.exprs {} t)
  /-- The domain of a function, which is compared with the expected one later. -/
  domain (types : IO.Ref (Array Nat)) (d : Nat) : IO (Option Nat) := do
    if (← range g d) == 0 then return d
    if calls.contains d then return (← body types d).map (·.1)
    let i := (holes.idxOf? d).get!
    if (← at! types i) == 0 then return none
    return ← var g (holes.size - 1 - i)
  /-- An argument of known type. -/
  arg (types : IO.Ref (Array Nat)) (a type : Nat) : IO (Option Nat) := do
    if (← range g a) == 0 then
      -- It may have this type only because a hole has a particular value.
      if (← range g type) > 0 then
        let some t ← typeOf? g a | return none
        unless ← same types type t do return none
      return a
    if calls.contains a then
      if let some (d, b) ← constant g a then
        let n ← node g (← toPi g type)
        unless n.kind == .pi do return none
        let some d ← domain types d | return none
        unless ← same types d n.a do return none
        let some t ← outside g 1 n.b | return none
        let some b ← arg types b t | return none
        return ← make g { kind := .lam, a := d, b := ← lift g b 1 }
      let some (b, t) ← body types a | return none
      let t ← if t.lam then
          let h := (← openSpine g a).1
          let some ty ← typeOf? g h | return none
          let mut t : Tele := { type := ty }
          for y in (← spine g b).2.extract ((← spine g h).2.size) do
            let some s ← t.expose g | return none
            t ← s.step g y
          pure t
        else pure t
      unless ← same types type (← subst g t.type t.args) do return none
      return b
    let i := (holes.idxOf? a).get!
    let was ← at! types i
    if was == 0 then types.modify (·.set! i type)
    else unless ← same types type was do return none
    return ← var g (holes.size - 1 - i)
  body (types : IO.Ref (Array Nat)) (x : Nat) : IO (Option (Nat × Tele)) := do
    let (h, args) ← openSpine g x
    let some t ← tele g h | return none
    let mut t := t
    let mut r := h
    for a in args do
      let some s ← t.expose g | return none
      let some b ← arg types a (← s.domain g) | return none
      t ← s.step g b
      r ← app g r b
    return some (r, t)

/-- The open terms inside a closed function. -/
partial def openParts (x : Nat) : IO (Std.HashSet Nat) := do
  let mut seen := {}
  let mut todo := #[x]
  while h : todo.size > 0 do
    let y := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains y then continue
    seen := seen.insert y
    let (a, b, c) := kids (← node g y)
    for z in [a, b, c] do
      if z != 0 then
        if y == x || (← range g z) > 0 || (← node g z).kind == .lam then todo := todo.push z
  return seen

structure Tally where
  count : Nat := 0
  saved : Nat := 0
  size : Nat := 0

/-- A place where a pattern applies, with the calls written out, the bytes saved there
and the size of the pattern. -/
structure Site where
  /-- The key before the arguments that others determine are written out. -/
  base : UInt64
  x : Nat
  calls : Array Nat
  saved : Nat
  size : Nat
  deriving Inhabited

/-- Prepare the tables. Returns the places to consider, namely the calls which have all
their arguments and are not the only ones of their kind. After the first pass, these
are only the calls which contain a change, as marked in the second array. -/
def sites (first : Bool) : IO (Array Nat × Array Bool × Kinds) := do
  let size ← count g.nodes
  let changed ← g.changed.get
  let mut fresh := Array.replicate size first
  let mut full := Array.replicate size false
  let mut applied := Array.replicate size false
  for x in [1:size] do
    if (← refs g x) > 0 then
      let n ← node g x
      let (a, b, c) := kids n
      if n.kind != .app then full := full.set! a true else applied := applied.set! a true
      full := (full.set! b true).set! c true
  g.applied.set applied
  g.changed.set (Array.replicate size false)
  g.spines.set (Array.replicate size (0, #[]))
  let mut kind := Array.replicate size 0
  let mut calls := #[]
  let mut seen : Std.HashMap UInt64 Nat := {}
  for x in [1:size] do
    if full[x]! && (← range g x) > 0 && (← refs g x) > 0 then
      if ← isCall g x then
        let (h, args) ← openSpine g x
        let mut k := mixHash (← sum g h) (hash args.size)
        let mut new := first || x ≥ changed.size || changed[x]!
        for a in args do
          if (← range g a) == 0 then k := mixHash k (← sum g a)
          else
            k := mixHash k 0
            if fresh[a]! then new := true
        if new then fresh := fresh.set! x true
        kind := kind.set! x k
        seen := seen.alter k fun n => some (n.getD 0 + 1)
        calls := calls.push x
  let mut r := #[]
  let mut pairs : Std.HashMap UInt64 Nat := {}
  let kinds : Kinds := { kind }
  for x in calls do
    if seen.getD kinds.kind[x]! 0 > 1 then
      for a in (← openSpine g x).2 do
        if kinds.kind[a]! != 0 then
          pairs := pairs.alter (kinds.key x a) fun n => some (n.getD 0 + 1)
      if fresh[x]! then
        unless ← at! g.keep x do r := r.push x
  return (r, fresh, { kinds with seen := pairs })

/-- Use a pattern wherever this helps. Returns whether the proof became shorter. -/
def tryPattern (k : UInt64) (users : Array Site) : IO Bool := do
  let start ← g.total.get
  let mark ← count g.log
  let mut pattern := 0
  let mut parts : Std.HashSet Nat := {}
  for { x, calls, .. } in users do
    if (← refs g x) == 0 then continue
    unless ← isCall g x do continue
    let s ← shape g x calls
    if s.key != k then continue
    if pattern == 0 then
      let some p ← close g x calls s.holes | return false
      pattern := p
      inc g p
      parts ← openParts g p
    if !parts.contains x then
      let before ← g.total.get
      let here ← count g.log
      let mut f := pattern
      for h in s.holes.pop do f ← app g f h
      replace g x { kind := .app, a := f, b := s.holes.back! }
      if (← g.total.get) ≥ before then rollback g here
  if pattern == 0 then return true
  let good := (← g.total.get) < start
  unless good do rollback g mark
  dec g pattern
  return good

/-- Seven characters for each hash. -/
def readKeys (lines : List String) : Std.HashSet UInt64 := Id.run do
  let mut r := {}
  let mut k : UInt64 := 0
  let mut i := 0
  for l in lines do
    for c in l.toList do
      k := k * 64 + (c.toNat - 40).toUInt64
      i := i + 1
      if i == 7 then
        r := r.insert k
        k := 0
        i := 0
  return r

/-- The table for `align`, from entries with a key as above and the number as one more letter. -/
def readAligned (lines : List String) : Std.HashMap UInt64 (Nat × Nat) := Id.run do
  let mut r := {}
  let mut k : UInt64 := 0
  let mut i := 0
  for l in lines do
    for c in l.toList do
      let n := c.toNat - 40
      i := i + 1
      if i % 8 == 0 then
        r := r.insert k (i, n)
        k := 0
      else k := k * 64 + n.toUInt64
  return r

/-- What one pass leaves for the next one: patterns which were not successful,
and the places of the other ones. -/
structure State where
  first : Bool := true
  skip : Std.HashSet UInt64 := {}
  found : Array (UInt64 × Site) := #[]

/-- The arrangements at the given places which are worth a count. Nothing changes in
the graph, so several threads can look for them, each with its own references.
These must not be shared, because every change of a shared table makes a copy. -/
def scan (skip : Std.HashSet UInt64) (places : Array Nat)
    (allow : Option (Std.HashSet UInt64 × Std.HashSet UInt64)) : IO (Array (UInt64 × Site)) := do
  -- Afterwards all values of constant functions are nodes already.
  let mut todo := #[]
  let mut seen : Std.HashSet Nat := {}
  for x in [1:← count g.nodes] do
    if (← refs g x) > 0 then if let some (_, b) ← constant g x then todo := todo.push b
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    if x == 0 || seen.contains x || (← range g x) == 0 then continue
    seen := seen.insert x
    let (a, b, c) := kids (← node g x)
    todo := (todo.push a).push b |>.push c
    if let some (_, b) ← constant g x then todo := todo.push b
  let threads := 4
  let nodes ← g.nodes.get
  let refs ← g.refs.get
  let range ← g.range.get
  let free ← g.free.get
  let spines ← g.spines.get
  let atoms ← g.atoms.get
  let find ← g.find.get
  let sums ← g.sums.get
  let env := g.env
  let look (i : Nat) : IO (Array (UInt64 × Site)) := do
    -- With a last entry which is taken away again, each thread has its own tables.
    let g : Graph := {
      nodes := ← IO.mkRef (nodes.push default).pop, refs := ← IO.mkRef (refs.push 0).pop
      range := ← IO.mkRef (range.push 0).pop, free := ← IO.mkRef (free.push 0).pop
      spines := ← IO.mkRef (spines.push default).pop, atoms := ← IO.mkRef atoms
      find := ← IO.mkRef find, keep := ← IO.mkRef #[], applied := ← IO.mkRef #[]
      changed := ← IO.mkRef #[], log := ← IO.mkRef #[], atomIds := ← IO.mkRef {}
      total := ← IO.mkRef 0, terms := ← IO.mkRef {}, types := ← IO.mkRef {}
      sums := ← IO.mkRef (sums.push 0).pop, used := ← IO.mkRef #[], aligned := ← IO.mkRef #[]
      exprs := ← IO.mkRef {}, env, infer := fun _ => return none
      same := fun _ _ => return false, motives := fun _ _ => return none
      packing := fun _ => return none }
    let mut found := #[]
    for x in places.extract (places.size * i / threads) (places.size * (i + 1) / threads) do
      if let some (_, a) := allow then unless a.contains (short t.kind[x]!) do continue
      for (c, s, base) in ← choices g t x allow do
        if let some (a, _) := allow then unless a.contains (short s.key) do continue
        if s.own > s.holes.size && !skip.contains s.key then
          found := found.push (s.key, {
            x, calls := c, base, saved := 9 * (s.own - s.holes.size)
            size := 9 * (2 * s.holes.size + c.size + 1) })
    if (← count g.nodes) != nodes.size then
      throw <| IO.userError s!"{(← count g.nodes) - nodes.size} new terms in a search"
    return found
  let tasks ← (Array.range threads).mapM fun i => IO.asTask (look i) .dedicated
  let mut found := #[]
  for task in tasks do found := found ++ (← IO.ofExcept task.get)
  return found

/-- One pass: count the arrangements, then try them, the most profitable first. -/
def round (state : State) (allow : Option (Std.HashSet UInt64 × Std.HashSet UInt64)) :
    IO State := do
  let { first, skip, found := old } := state
  let (calls, fresh, kinds) ← sites g first
  let mut found := #[]
  for (k, s) in old do
    unless fresh[s.x]! || skip.contains k do
      if (← refs g s.x) > 0 then found := found.push (k, s)
  found := found ++ (← scan g kinds skip calls allow)
  let mut tally : Std.HashMap UInt64 Tally := {}
  for (k, s) in found do
    tally := tally.alter k fun t =>
      let t := t.getD {}
      some { count := t.count + 1, saved := t.saved + s.saved, size := s.size }
  let mut order : Array (Nat × UInt64 × Nat) := #[]
  for (k, t) in tally do
    if t.count > 1 && t.saved > t.size then order := order.push (t.saved - t.size, k, t.size)
  order := order.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 > b.2.1
  let mut users : Std.HashMap UInt64 (Array Site) := {}
  for (_, k, _) in order do users := users.insert k #[]
  for (k, x) in found do
    if users.contains k then users := users.modify k (·.push x)
  tally := {}
  let mut skip := skip
  let mut good := #[]
  let mut goodKinds : Std.HashSet UInt64 := {}
  for (_, k, size) in order do
    -- Leave a pattern for the next pass if other ones took too many of its places.
    let mut saved := 0
    for s in users[k]! do
      unless (← flag g.changed s.x) || (← s.calls.anyM fun a => flag g.changed a) do
        saved := saved + s.saved
    if saved > size then
      let places := users[k]!
      if ← tryPattern g k places then
        good := good.push k
        for p in places do
          goodKinds := goodKinds.insert (kinds.kind.getD p.x 0)
          if p.base != k then goodKinds := goodKinds.insert p.base
      else skip := skip.insert k
  g.used.modify (·.push (good, goodKinds.toArray))
  g.log.set #[]
  g.spines.set #[]
  return { first := false, skip, found }

/-! ### Terms which differ in their variables

A function in the previous part has only calls in its body. Here we also share terms
with binders, if they are equal except for the names of the free variables. The types of
these variables come from their binders, and have to agree as well. -/

/-- A binder of a place in the proof, with its type, or 0 for a local definition. -/
structure Scope where
  outer : Nat := 0
  type : Nat := 0
  deriving Inhabited

/-- What we know about each term: a place where it occurs, a hash which ignores the
names of variables (or 0), and its size in units of 1/64 byte. The size of a shared
term is divided between its parents. -/
structure Survey where
  scopes : Array Scope := #[{}, {}]
  scope : Array Nat
  form : Array UInt64
  own : Array Nat
  order : Array Nat := #[]

/-- The variables `sub` as a part of `all`. -/
def within (sub all : Nat) : UInt64 := Id.run do
  if sub == all then return 1
  let mut h : UInt64 := 2
  let mut i := 0
  let mut sub := sub
  let mut all := all
  while sub > 0 do
    if all &&& 1 == 1 then
      if sub &&& 1 == 1 then h := mixHash h (hash i)
      i := i + 1
    sub := sub >>> 1
    all := all >>> 1
  return h

def manyVars (free : Nat) : Bool := free ≥ 1 <<< 60

def survey (roots : Array Nat) : IO Survey := do
  let size ← count g.nodes
  let mut s : Survey := {
    scope := Array.replicate size 0, form := Array.replicate size 0, own := Array.replicate size 0 }
  let mut todo := roots.map (·, 1, false)
  while h : todo.size > 0 do
    let (x, scope, done) := todo[todo.size - 1]
    todo := todo.pop
    let n ← node g x
    let free ← at! g.free x
    if done then
      let (a, b, c) := kids n
      let mut own := 64 * (← bytes g n)
      for y in [a, b, c] do
        if y != 0 then own := own + s.own[y]! / (← refs g y)
      s := { s with own := s.own.set! x own, order := s.order.push x }
      if free == 0 then s := { s with form := s.form.set! x (hash x) }
      else if !manyVars free then
        let inner := free <<< 1 ||| 1
        let part (y all : Nat) (h : UInt64) : IO UInt64 := do
          return mixHash h (mixHash s.form[y]! (within (← at! g.free y) all))
        let form ← match n.kind with
          | .var => pure 3
          | .atom => pure 0
          | .app => part a free (← part b free 4)
          | .lam => part a free (← part b inner 5)
          | .pi => part a free (← part b inner 6)
          | .letE => part a free (← part b free (← part c inner 7))
          | .proj => part a free (hash n.b)
        s := { s with form := s.form.set! x form }
    else if s.scope[x]! == 0 then
      let scope := if free == 0 then 1 else scope
      s := { s with scope := s.scope.set! x scope }
      todo := todo.push (x, scope, true)
      match n.kind with
      | .var | .atom => pure ()
      | .app => todo := (todo.push (n.b, scope, false)).push (n.a, scope, false)
      | .lam | .pi =>
        todo := (todo.push (n.b, s.scopes.size, false)).push (n.a, scope, false)
        s := { s with scopes := s.scopes.push { outer := scope, type := n.a } }
      | .letE =>
        todo := (todo.push (n.c, s.scopes.size, false)).push (n.b, scope, false)
        todo := todo.push (n.a, scope, false)
        s := { s with scopes := s.scopes.push { outer := scope } }
      | .proj => todo := todo.push (n.a, scope, false)
  return s

/-- A hash of a term with the types of its variables. There is none if a variable has a
value or if the types have other variables, whose names could depend on the place. -/
def signature (s : Survey) (x : Nat) : IO (Option UInt64) := do
  let free ← at! g.free x
  let mut h := s.form[x]!
  let mut scope := s.scope[x]!
  let mut i := 0
  while free >>> i != 0 do
    let { outer, type } := s.scopes[scope]!
    if (free >>> i) &&& 1 == 1 then
      if type == 0 then return none
      let more ← at! g.free type
      if more != 0 && (manyVars more || i > 58) then return none
      let more := more <<< (i + 1)
      if free ||| more != free then return none
      h := mixHash h (mixHash s.form[type]! (within more free))
    scope := outer
    i := i + 1
  return some h

/-- The free variables of a term from the outermost on. -/
def varsOf (x : Nat) : IO (Array Nat) := do
  let free ← at! g.free x
  return (Array.range 62).reverse.filter fun i => (free >>> i) &&& 1 == 1

/-- State a term as a function of its variables. -/
def abstract (s : Survey) (x : Nat) : IO Nat := do
  let vars ← varsOf g x
  let place (bound shift i d : Nat) : IO Nat :=
    var g (bound - 1 - (vars.idxOf? (i + shift)).getD 0 + d)
  let mut types := Array.replicate vars.size 0
  let mut scope := s.scope[x]!
  for i in [:vars[0]! + 1] do
    let { outer, type } := s.scopes[scope]!
    if let some k := vars.idxOf? i then
      types := types.set! k (← mapVars g (place k (i + 1)) type)
    scope := outer
  let mut f ← mapVars g (place vars.size 0) x
  for t in types.reverse do f ← make g { kind := .lam, a := t, b := f }
  return f

/-- One pass: group the terms, then replace the members of each group, the most
profitable group first. -/
def shareTerms (roots : Array Nat) : IO Unit := do
  let size ← count g.nodes
  g.changed.modify fun a => a ++ Array.replicate (size - a.size) false
  let s ← survey g roots
  let mut full := Array.replicate size false
  let mut forms : Std.HashMap UInt64 Nat := {}
  for x in s.order do
    let n ← node g x
    let (a, b, c) := kids n
    if n.kind != .app then full := full.set! a true
    full := (full.set! b true).set! c true
    if s.own[x]! ≥ 64 * 27 && s.form[x]! != 0 then
      forms := forms.alter s.form[x]! fun k => some (k.getD 0 + 1)
  let mut groups : Std.HashMap UInt64 (Array Nat) := {}
  for x in s.order do
    if full[x]! && s.own[x]! ≥ 64 * 27 && forms.getD s.form[x]! 0 > 1 then
      if (← range g x) > 0 && !(← at! g.keep x) then
        if let some h ← signature g s x then
          groups := groups.alter h fun xs => some ((xs.getD #[]).push x)
  let mut order : Array (Nat × Array Nat) := #[]
  for (_, xs) in groups do
    if xs.size > 1 then
      let vars := (← varsOf g xs[0]!).size
      let saved := xs.foldl (fun n x => n + (s.own[x]! - 64 * 9 * vars)) 0
      let size := 64 * 18 * vars + s.own[xs[0]!]!
      if saved > size then order := order.push (saved - size, xs)
  order := order.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2[0]! < b.2[0]!
  -- State all functions before the first change. Then their bodies take part in it.
  let trials ← order.mapM fun (_, xs) => return (← abstract g s xs[0]!, xs)
  for (pattern, xs) in trials do
    let start ← g.total.get
    let mark ← count g.log
    inc g pattern
    let parts ← openParts g pattern
    for x in xs do
      if (← refs g x) == 0 || parts.contains x then continue
      let vars ← varsOf g x
      let before ← g.total.get
      let here ← count g.log
      let mut f := pattern
      for v in vars.pop do f ← app g f (← var g v)
      replace g x { kind := .app, a := f, b := ← var g vars.back! }
      if (← g.total.get) ≥ before then rollback g here
    if (← g.total.get) ≥ start then rollback g mark
    dec g pattern
  g.log.set #[]

/-! ### The order of arguments

Two calls share their first arguments, but not a later one if an earlier one differs. So
let the arguments which vary least come first, as far as their types allow this. -/

/-- The height of a term. -/
partial def height (memo : IO.Ref (Std.HashMap Nat Nat)) (x : Nat) : IO Nat := do
  if x == 0 then return 0
  if let some h := ← look memo x then return h
  let (a, b, c) := kids (← node g x)
  let h := max (← height memo a) (max (← height memo b) (← height memo c)) + 1
  memo.modify (·.insert x h)
  return h

/-- The types of `n` arguments of a function and its value there. All are terms with
`n` variables. -/
def expand (f n : Nat) : IO (Option (Array Nat × Nat)) := do
  let mut types := #[]
  if (← node g f).kind == .lam then
    let mut f := f
    for i in [:n] do
      let { kind, a, b, .. } ← node g f
      unless kind == .lam do return none
      types := types.push (← lift g a (n - i))
      f := b
    return some (types, f)
  let some t ← tele g f | return none
  let mut t := t
  let mut value := f
  for i in [:n] do
    let some s ← t.expose g | return none
    types := types.push (← s.domain g)
    let v ← var g (n - 1 - i)
    t ← s.step g v
    value ← app g value v
  return some (types, value)

/-- Choose the next argument, always the one which leads to the fewest partial
applications. Returns the order if it saves something. -/
def bestOrder (types : Array Nat) (calls : Array (Array Nat)) : IO (Option (Array Nat)) := do
  let n := types.size
  let mut free := #[]
  for t in types do free := free.push (← at! g.free t)
  let mut order := #[]
  let mut used := 0
  let mut keys : Array UInt64 := Array.replicate calls.size 1
  let mut before : Array UInt64 := keys
  let mut nodes := 0
  let mut nodesBefore := 0
  for i in [:n] do
    let mut best := (0, calls.size + 1, keys)
    for j in [:n] do
      unless order.contains j || free[j]! &&& used != free[j]! do
        let next := calls.zipWith (fun args k => mixHash k (hash args[j]!)) keys
        let count := (Std.HashSet.ofArray next).size
        if count < best.2.1 then best := (j, count, next)
    if best.2.1 > calls.size then return none
    order := order.push best.1
    used := used ||| 1 <<< (n - 1 - best.1)
    nodes := nodes + best.2.1
    keys := best.2.2
    before := calls.zipWith (fun args k => mixHash k (hash args[i]!)) before
    nodesBefore := nodesBefore + (Std.HashSet.ofArray before).size
  return if nodes < nodesBefore then some order else none

/-- Change the order of the arguments of a function for all its calls. -/
def reorder (f : Nat) (users : Array Nat) (n : Nat) : IO Unit := do
  let some (types, value) ← expand g f n | return
  let mut calls := #[]
  let mut places := #[]
  for x in users do
    -- A change of another function can have changed this call too.
    let (h, args) ← openSpine g x
    if h == f && args.size == n then
      places := places.push x
      calls := calls.push args
  let some order ← bestOrder g types calls | return
  let place (bound i d : Nat) : IO Nat :=
    var g (bound - 1 - (order.idxOf? (n - 1 - i)).getD 0 + d)
  let mut pattern ← mapVars g (place n) value
  for i in [:n] do
    let k := n - 1 - i
    pattern ← make g { kind := .lam, a := ← mapVars g (place k) types[order[k]!]!, b := pattern }
  let start ← g.total.get
  let mark ← count g.log
  inc g pattern
  let parts ← openParts g pattern
  for x in places, args in calls do
    if (← refs g x) == 0 || parts.contains x then continue
    let mut y := pattern
    for i in order.pop do y ← app g y args[i]!
    replace g x { kind := .app, a := y, b := args[order.back!]! }
  if (← g.total.get) ≥ start then rollback g mark
  dec g pattern

/-- The calls of each closed function with a given number of arguments, functions which
occur in other ones first. In a final pass include intermediate applications, so
even calls of different arities can share a shorter, reordered prefix. -/
def groups (partialCalls := false) : IO (Array (Nat × Nat × Array Nat)) := do
  let size ← count g.nodes
  let mut full := #[]
  unless partialCalls do
    full := Array.replicate size false
    for x in [1:size] do
      if (← refs g x) > 0 then
        let n ← node g x
        let (a, b, c) := kids n
        if n.kind != .app then full := full.set! a true
        full := (full.set! b true).set! c true
  let mut groups : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for x in [1:size] do
    if (partialCalls || full[x]!) && (← refs g x) > 0 && !(← at! g.keep x) then
      if (← range g x) > 0 && (← node g x).kind == .app then
        let (h, args) ← openSpine g x
        if args.size > 1 && (!partialCalls || args.size ≤ 8) && (← range g h) == 0 then
          groups := groups.alter (h, args.size) fun a => some ((a.getD #[]).push x)
  let memo ← IO.mkRef {}
  let mut order := #[]
  for ((f, n), xs) in groups do
    if xs.size > 2 then order := order.push (← height g memo f, f, n, xs)
  order := order.qsort fun a b => a.1 < b.1 || a.1 == b.1 && (a.2.1 < b.2.1 ||
    a.2.1 == b.2.1 && a.2.2.1 < b.2.2.1)
  return order.map (·.2)

def reorderAll (partialCalls := false) : IO Unit := do
  let size ← count g.nodes
  g.changed.modify fun a => a ++ Array.replicate (size - a.size) false
  for (f, n, xs) in ← groups g partialCalls do
    let start ← g.total.get
    reorder g f xs n
    -- Calls already sharing a prefix can make a different order look expensive.
    -- Try the others alone: changing one of those frees its old prefix outright.
    if partialCalls && (← g.total.get) == start then
      let mut single := #[]
      for x in xs do
        if (← refs g x) > 0 && (← refs g (← node g x).a) == 1 then single := single.push x
      if single.size > 2 && single.size < xs.size then reorder g f single n
  g.log.set #[]

/-! ### Arguments which occur together

Many functions receive the same arguments first, for example two rings and their
structures. So we state each such list once, as the function `fun p => p.2 a₁ … aₖ`,
and apply it to the functions, paired with a motive for their types. -/

/-- A function with its calls. For each `k` there is the type of motives with the
motive, and hashes of the different lists of the first `k` arguments. -/
structure Client where
  f : Nat
  n : Nat
  places : Array Nat
  calls : Array (Array Nat)
  motives : Array (Expr × Expr)
  lists : Array (Array UInt64)
  deriving Inhabited

/-- Choose for each client how many arguments to take from a list, or 0. Start with a
low price for the lists, because they only pay if several clients use them. -/
def chooseLists (clients : Array Client) : Array Nat := Id.run do
  let mut choice := Array.replicate clients.size 0
  let mut users : Std.HashMap UInt64 Nat := {}
  for price in [2, 4, 7, 9, 9, 9] do
    for h : i in [:clients.size] do
      let c := clients[i]
      let old := choice[i]!
      if old > 0 then
        for l in c.lists[old - 2]! do users := users.modify l (· - 1)
      let mut best := (0, 0)
      for h : j in [:c.lists.size] do
        let k := j + 2
        let mut new := 0
        for l in c.lists[j] do
          if users.getD l 0 == 0 then new := new + 1
        let saved := 9 * (k - 1) * c.lists[j].size
        let cost := price * k * new + 9 * (2 * k + 8)
        if saved > cost + best.2 then best := (k, saved - cost)
      choice := choice.set! i best.1
      if best.1 > 0 then
        for l in c.lists[best.1 - 2]! do
          users := users.alter l fun n => some (n.getD 0 + 1)
  return choice

def bundle : IO Unit := do
  let size ← count g.nodes
  g.changed.modify fun a => a ++ Array.replicate (size - a.size) false
  let mut clients := #[]
  for (f, n, xs) in ← groups g do
    if xs.size < 3 then continue
    let some motives ← g.motives (← toExpr g g.exprs {} f) (min n 12) | continue
    let mut places := #[]
    let mut calls := #[]
    for x in xs do
      let (h, args) ← openSpine g x
      if h == f && args.size == n then
        places := places.push x
        calls := calls.push args
    let mut lists := #[]
    let mut keys : Array UInt64 := calls.map fun args => hash args[0]!
    for h : j in [:motives.size] do
      keys := keys.zipWith (fun k args => mixHash k (hash args[j + 1]!)) calls
      let kind := hash motives[j].1
      lists := lists.push ((Std.HashSet.ofArray keys).toArray.map (mixHash kind))
    clients := clients.push { f, n, places, calls, motives, lists }
  let packs ← IO.mkRef ({} : Std.HashMap Expr (Nat × Nat))
  -- The new contents of the calls, if `k` arguments come from a list.
  let form (c : Client) (k : Nat) : IO (Array (Nat × Node)) := do
    let (kind, motive) := c.motives[k - 2]!
    let (list, pair) ← match ← look packs kind with
      | some p => pure p
      | none =>
        let some (list, pair) ← g.packing kind | return #[]
        let p := (← ofExpr g list, ← ofExpr g pair)
        packs.modify (·.insert kind p)
        pure p
    let p ← app g (← app g pair (← ofExpr g motive)) c.f
    let parts ← openParts g list
    let mut change := #[]
    for x in c.places, args in c.calls do
      if (← refs g x) == 0 || parts.contains x then continue
      let mut l := list
      for a in args[:k] do l ← app g l a
      let mut y := l
      let mut last := p
      for a in args[k:] do
        y ← app g y last
        last := a
      change := change.push (x, { kind := .app, a := y, b := last })
    return change
  -- First the lists which several functions could use, then what pays one by one.
  let mark ← count g.log
  let start ← g.total.get
  let old ← clients.mapM fun c => c.places.mapM fun x => return (x, ← node g x)
  for calls in old do
    for (x, n) in calls do
      let changed ← flag g.changed x
      g.log.modify (·.push (x, n, changed))
  let mut now := old
  let choice := chooseLists clients
  for h : i in [:clients.size] do
    if choice[i]! > 0 then
      let change ← form clients[i] choice[i]!
      for (x, n) in change do assign g x n
      now := now.set! i change
  for _ in [:2] do
    for h : i in [:clients.size] do
      let c := clients[i]
      let mut size ← g.total.get
      if choice[i]! > 0 then
        for (x, n) in old[i]! do assign g x n
        if (← g.total.get) < size then
          size ← g.total.get
          now := now.set! i old[i]!
        else for (x, n) in now[i]! do assign g x n
      for h : j in [:c.lists.size] do
        if c.lists[j].size * (j + 1) ≤ j + 6 then continue
        let change ← form c (j + 2)
        for (x, n) in change do assign g x n
        if (← g.total.get) < size then
          size ← g.total.get
          now := now.set! i change
        else for (x, n) in now[i]! do assign g x n
  if (← g.total.get) ≥ start then rollback g mark
  for calls in old do
    for (x, n) in calls do
      if (← node g x).key != n.key then g.changed.modify (·.set! x true)
  g.log.set #[]

/-! ### Functions which are no longer needed

The other passes leave some functions with a single call, and some of the form
`fun x => f x`. Here we remove those if it saves something. We do the
same with local definitions and with projections of explicit pairs. -/

/-- The nodes of the proofs, parts first. -/
def ordered (roots : Array Nat) : IO (Array Nat) := do
  let seen ← IO.mkRef (Array.replicate (← count g.nodes) false)
  let order ← IO.mkRef #[]
  let rec visit (fuel x : Nat) : IO Unit := do
    match fuel with
    | 0 => throw <| IO.userError "deep recursion"
    | fuel + 1 =>
      if x == 0 || (← at! seen x) then return
      seen.modify (·.set! x true)
      let (a, b, c) := kids (← node g x)
      visit fuel a; visit fuel b; visit fuel c
      order.modify (·.push x)
  for x in roots do visit 100000 x
  order.get

/-- Let equal terms be the same node again, and find their free variables anew. -/
def merge (roots : Array Nat) : IO Unit := do
  let same ← IO.mkRef (Array.replicate (← count g.nodes) 0)
  let mut known : Std.HashMap UInt64 Nat := {}
  for x in ← ordered g roots do
    let n ← node g x
    let kids := n.kind != .var && n.kind != .atom
    let a ← if kids then at! same n.a else pure n.a
    let b ← if kids && n.kind != .proj then at! same n.b else pure n.b
    let c ← if n.kind == .letE then at! same n.c else pure n.c
    let new := { n with a, b, c }
    match known[new.key]? with
    | some y => same.modify (·.set! x y)
    | none =>
      if new.key != n.key then assign g x new
      let (r, free) ← extent g new
      g.range.modify (·.set! x r)
      g.free.modify (·.set! x free)
      known := known.insert new.key x
      same.modify (·.set! x x)
  for x in roots do
    let y ← at! same x
    if y != x then assign g x (← node g y)
  -- Forget other nodes, whose free variables can be out of date.
  g.find.set known
  g.terms.set {}
  g.spines.set #[]

/-- A simpler form of a node, if there is one. -/
def simpler (x : Nat) : IO (Option Nat) := do
  let n ← node g x
  match n.kind with
  | .lam =>
    let { kind, a, b, .. } ← node g n.b
    unless kind == .app && (← node g b).kind == .var && (← node g b).a == 0 do return none
    if (← at! g.free a) &&& 1 == 1 then return none
    -- The kernel finds `fun p => Nat.Prime p` in statements.
    if let some (c, _) ← constant? g a then if c.name == `Nat.Prime then return none
    mapVars g (fun i d => var g (i - 1 + d)) a
  | .app =>
    let f ← node g n.a
    unless f.kind == .lam && (← refs g n.a) == 1 do return none
    subst g f.b #[n.b]
  | .letE => subst g n.c #[n.b]
  | .proj =>
    let (f, args) ← spine g n.a
    let some (.ctorInfo c, _) ← constant? g f | return none
    let .proj s i _ := (← at! g.atoms n.b) | return none
    unless c.induct == s && args.size == c.numParams + c.numFields do return none
    return args[c.numParams + i]!
  | _ => return none

/-- Undo functions with few calls if they do not pay any more. The kernel checks the
value of a function again for each call, so `limit` is the largest size if there are
several calls. -/
def unfold (roots : Array Nat) (limit : Nat) : IO Unit := do
  let size ← count g.nodes
  -- For each application its head, if this is a function with few calls.
  let heads ← IO.mkRef (Array.replicate size 0)
  let places ← IO.mkRef (Array.replicate size (#[] : Array Nat))
  let mut order := #[]
  -- The size of the open part of each term, written as a tree.
  let mut tree := Array.replicate size 0
  -- 64 times the bytes of each term, where several users of a part share its bytes.
  let mut own := Array.replicate size 0
  for x in ← ordered g roots do
    let n ← node g x
    let (a, b, c) := kids n
    let mut bytes := 64 * (← bytes g n)
    for y in [a, b, c] do
      if y != 0 then bytes := bytes + own[y]! / (← refs g y)
    own := own.set! x bytes
    if (← range g x) > 0 then
      tree := tree.set! x (min limit (tree[a]! + tree[b]! + tree[c]! + 1))
    match n.kind with
    | .lam =>
      if (← refs g x) ≤ 12 then
        heads.modify (·.set! x x)
        order := order.push x
    | .app =>
      let f ← at! heads n.a
      if f != 0 then
        heads.modify (·.set! x f)
        unless ← at! g.keep x do places.modify (·.modify f (·.push x))
    | _ => pure ()
  for f in order do
    let mut calls := #[]
    for x in ← at! places f do
      if (← refs g x) > 0 then
        -- Other changes can have reached this call.
        let (f', args) ← spine g x
        if f' == f then calls := calls.push (x, args)
    if calls.isEmpty then continue
    let mut k := 0
    let mut body := f
    while (← node g body).kind == .lam && calls.any (·.2.size > k) do
      body := (← node g body).b
      k := k + 1
    if calls.size > 1 && tree.getD body 0 ≥ limit then continue
    let before ← g.total.get
    let mut old := #[]
    for (x, args) in calls do
      if args.size != k || (← refs g x) == 0 then continue
      -- Another call can be inside this one, but its new form is equal.
      old := old.push (x, ← node g x)
      assign g x (← node g (← subst g body args))
      -- In the end we save at most the bytes of the function.
      if 64 * (← g.total.get) > 64 * before + own[f]! then break
    if (← g.total.get) < before then
      for (x, _) in old do g.changed.modify fun a => if x < a.size then a.set! x true else a
    else for (x, n) in old.reverse do assign g x n
  merge g roots

/-- Rewrite each node where it saves something, then undo functions. -/
def simplify (roots : Array Nat) (limit : Nat) : IO Unit := do
  for x in ← ordered g roots do
    if (← refs g x) == 0 || (← at! g.keep x) then continue
    let some y ← simpler g x | continue
    let old ← node g x
    let before ← g.total.get
    assign g x (← node g y)
    if (← g.total.get) < before then
      g.changed.modify fun a => if x < a.size then a.set! x true else a
    else assign g x old
  unfold g roots limit
  g.log.set #[]

/-! ### Unused variables

A term has another form at each depth, since its variables are counted from the inside.
So the same calculation below two and below three binders shares nothing. With an unused
local definition around the first one, both have the same depth and become equal. -/

def width (n : Node) : Nat := match n.kind with
  | .var => 5
  | .atom => 0
  | .app | .lam | .pi => 9
  | .letE | .proj => 13

/-- Tables of plain numbers, which several threads can read without counting references:
the nodes as one number each, the body of a local definition, the number of uses and of
free variables, and a hash table of all nodes in use. -/
structure Tables where
  code : Array Nat
  body : Array Nat
  refs : Array Nat
  range : Array Nat
  keys : Array Nat
  values : Array Nat

/-- The state of a thread. Entries carry the number of the trial, `stamp`, so that we need
not clear the tables. For terms outside of all local variables there is one table for each
depth, and an entry which is a node in use stays. -/
structure Trial where
  here : Array Nat
  localKeys : Array Nat := Array.replicate 16381 0
  localValues : Array Nat := Array.replicate 16381 0
  newKeys : Array Nat := Array.replicate 2039 0
  newValues : Array Nat := Array.replicate 2039 0
  count : Nat := 0
  bytes : Nat := 0

/-- Numbers of nodes are below this. -/
def bound : Nat := 33554432

/-- The size of the hash table of all nodes, a prime number. -/
def slots : Nat := 14868299

/-- A node as a number. -/
@[inline] def pack (kind a b : Nat) : Nat := (kind * bound + a) * bound + b

def Kind.code : Kind → Nat
  | .atom => 0 | .var => 1 | .app => 2 | .lam => 3 | .pi => 4 | .letE => 5 | .proj => 6

/-- The key of a node, given its number and the body of a local definition. -/
@[inline] def keyOf (code body : Nat) : Nat :=
  if body == 0 then code
  else pack 7 ((code / bound % bound * 7919 + code % bound) % bound) body

partial def Tables.search (t : Tables) (key slot : Nat) : Nat :=
  let k := t.keys[slot]!
  if k == key then t.values[slot]!
  else if k == 0 then 0
  else search t key (if slot + 1 == t.keys.size then 0 else slot + 1)

partial def emptySlot (keys : Array Nat) (slot : Nat) : Nat :=
  if keys[slot]! == 0 then slot
  else emptySlot keys (if slot + 1 == keys.size then 0 else slot + 1)

/-- Only the nodes in use get a number here, `number[x]!`. -/
def Tables.make (nodes : Array Node) (refs range number : Array Nat) : Tables := Id.run do
  let mut uses := #[]
  let mut ranges := #[]
  let mut code := #[]
  let mut body := #[]
  let mut keys := Array.replicate slots 0
  let mut values := Array.replicate slots 0
  let mut x := 0
  for n in nodes do
    if x == 0 || number[x]! > 0 then
      let (a, b, c) := match n.kind with
        | .var | .atom => (n.a, n.b, 0)
        | .app | .lam | .pi => (number[n.a]!, number[n.b]!, 0)
        | .letE => (number[n.a]!, number[n.b]!, number[n.c]!)
        | .proj => (number[n.a]!, n.b, 0)
      let m := pack n.kind.code a b
      code := code.push m
      body := body.push c
      uses := uses.push refs[x]!
      ranges := ranges.push range[x]!
      if range[x]! > 0 then
        let key := keyOf m c
        let slot := emptySlot keys (key % slots)
        keys := keys.set! slot key
        values := values.set! slot number[x]!
    x := x + 1
  return { code, body, refs := uses, range := ranges, keys, values }

/-- The bytes which we save together with one use of each of the given nodes, or 0 if
there are more than `most`. The table `seen` counts the uses which go away. -/
partial def Tables.freed (t : Tables) (most stamp : Nat) (todo seen : Array Nat) (sum : Nat) :
    Nat × Array Nat :=
  if todo.size == 0 then (sum, seen) else
  let x := todo.back!
  let todo := todo.pop
  let refs := t.refs[x]!
  if refs == 1 then enter x todo seen
  else
    let old := seen[x]!
    let k := if old / bound == stamp then old + 1 else stamp * bound + 1
    let seen := seen.set! x k
    if k % bound == refs then enter x todo seen else freed t most stamp todo seen sum
where enter (x : Nat) (todo seen : Array Nat) : Nat × Array Nat :=
  let m := t.code[x]!
  let b := m % bound
  let m := m / bound
  let a := m % bound
  let kind := m / bound
  if kind == 0 then freed t most stamp todo seen sum
  else if kind == 1 then freed t most stamp todo seen (sum + 5)
  else
    let sum := sum + if kind ≥ 5 then 13 else 9
    if sum > most then (0, seen)
    else if kind == 6 then freed t most stamp (todo.push a) seen sum
    else if kind == 5 then freed t most stamp (((todo.push a).push b).push t.body[x]!) seen sum
    else freed t most stamp ((todo.push a).push b) seen sum

/-- The slot of a new term in this trial, or the one where it can be stored. -/
partial def Trial.slot (s : Trial) (stamp key slot : Nat) : Nat :=
  if s.newValues[slot]! / bound != stamp || s.newKeys[slot]! == key then slot
  else Trial.slot s stamp key (if slot + 1 == 2039 then 0 else slot + 1)

/-- The form of a term below `k` more variables, not counting its `d` local ones. Stop when
the new terms have more than `most` bytes. -/
partial def Tables.deeper (t : Tables) (k most stamp x d : Nat) (s : Trial) : Nat × Trial :=
  if t.range[x]! ≤ d then (x, s) else
  if s.bytes > most then (0, s) else
  if d == 0 then
    let v := s.here[x]!
    if v != 0 && (v < bound || v / bound == stamp) then (v % bound, s) else
    let (y, s) := form s
    (y, { s with here := s.here.set! x (if y < t.code.size then y else stamp * bound + y) })
  else
    let key := (stamp * bound + x) * 256 + d
    let slot := (x * 31 + d * 7919) % 16381
    if s.localKeys[slot]! == key then (s.localValues[slot]!, s) else
    let (y, s) := form s
    (y, { s with
      localKeys := s.localKeys.set! slot key
      localValues := s.localValues.set! slot y })
where
  form (s : Trial) : Nat × Trial :=
    let m := t.code[x]!
    let b := m % bound
    let m := m / bound
    let a := m % bound
    let kind := m / bound
    if kind == 1 then known 5 (pack 1 (a + k) b) s
    else
      let (a, s) := deeper t k most stamp a d s
      if kind == 2 then
        let (b, s) := deeper t k most stamp b d s
        known 9 (pack 2 a b) s
      else if kind == 6 then known 13 (pack 6 a b) s
      else if kind == 5 then
        let (b, s) := deeper t k most stamp b d s
        let (c, s) := deeper t k most stamp t.body[x]! (d + 1) s
        known 13 (keyOf (pack 5 a b) c) s
      else
        let (b, s) := deeper t k most stamp b (d + 1) s
        known 9 (pack kind a b) s
  known (bytes key : Nat) (s : Trial) : Nat × Trial :=
    if s.bytes > most then (0, s) else
    let y := t.search key (key % slots)
    if y != 0 then (y, s) else
    let slot := s.slot stamp key (key % 2039)
    let v := s.newValues[slot]!
    if v / bound == stamp then (v % bound, s) else
    let y := t.code.size + s.count
    (y, { s with
      newKeys := s.newKeys.set! slot key
      newValues := s.newValues.set! slot (stamp * bound + y)
      count := s.count + 1
      bytes := s.bytes + bytes })

/-- The best number of unused variables for each of the given terms, with the bytes saved. -/
def Tables.trials (t : Tables) (places : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut seen := Array.replicate t.code.size 0
  let mut own := Array.mkEmpty places.size
  let mut stamp := 0
  for x in places do
    stamp := stamp + 1
    let m := t.code[x]!
    let (bytes, seen') := t.freed 2000 stamp #[m / bound % bound, m % bound] seen 9
    seen := seen'
    own := own.push bytes
  let mut best := Array.replicate places.size 0
  let mut depth := Array.replicate places.size 0
  for k in [1:9] do
    let mut s : Trial := { here := Array.replicate t.code.size 0 }
    for i in [0:places.size] do
      let most := own[i]! - 13 * k - best[i]!
      if most ≤ 9 then continue
      let (_, s') := t.deeper k most (i + 1) places[i]! 0 { s with count := 0, bytes := 0 }
      s := s'
      if s.bytes < most then
        best := best.set! i (best[i]! + most - s.bytes)
        depth := depth.set! i k
  let mut r := #[]
  for i in [0:places.size] do
    if depth[i]! > 0 then r := r.push (best[i]!, places[i]!, depth[i]!)
  return r

/-- The terms of the proofs, but not the types of variables, which are worth a number of unused
variables, with this number. The most successful ones come first. -/
def alignments (proofs : Array Nat) : IO (Array (Nat × Nat)) := do
  -- 64 times the own bytes of each term.
  let size ← count g.nodes
  let mut own := Array.replicate size 0
  let mut inside := Array.replicate size false
  for x in proofs do inside := inside.set! x true
  let order ← ordered g proofs
  for x in order do
    let n ← node g x
    let mut bytes := 64 * width n
    let (a, b, c) := kids n
    for y in [a, b, c] do
      if y != 0 then bytes := bytes + own[y]! / (← refs g y)
    own := own.set! x bytes
  let mut places := #[]
  for x in order.reverse do
    if inside[x]! then
      let n ← node g x
      match n.kind with
      | .var | .atom => pure ()
      | .app => inside := (inside.set! n.a true).set! n.b true
      | .lam | .pi => inside := inside.set! n.b true
      | .letE => inside := (inside.set! n.b true).set! n.c true
      | .proj => inside := inside.set! n.a true
      if n.kind == .app || n.kind == .lam then
        if own[x]! ≥ 64 * 24 && own[x]! ≤ 64 * 2000 then
          if (← range g x) > 0 && !(← at! g.keep x) then places := places.push x
  let threads := 4
  let refs ← g.refs.get
  let mut number := Array.replicate size 0
  let mut nodes := #[0]
  for x in [1:size] do
    if refs[x]! > 0 then
      number := number.set! x nodes.size
      nodes := nodes.push x
  if nodes.size ≥ bound then throw (.userError "too many nodes")
  let t := Tables.make (← g.nodes.get) refs (← g.range.get) number
  places := places.map (number[·]!)
  let tasks := (Array.range threads).map fun i =>
    Task.spawn (prio := .dedicated) fun _ => t.trials <|
      places.extract (places.size * i / threads) (places.size * (i + 1) / threads)
  let mut found := #[]
  for task in tasks do found := found ++ task.get
  found := found.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 > b.2.1
  return found.map fun (_, x, k) => (nodes[x]!, k)

/-- Put unused variables around terms where this makes the proofs shorter. The table `allow`
has the keys of the terms where an earlier run did this, with the order and the number. -/
def align (proofs : Array Nat) (allow : Option (Std.HashMap UInt64 (Nat × Nat))) : IO Unit := do
  let prop ← atom g (.const ``True [])
  let proof ← atom g (.const ``True.intro [])
  inc g prop; inc g proof
  let found ← match allow with
    | none => alignments g proofs
    | some a => do
      let mut found := #[]
      let sums ← g.sums.get
      for x in [1:sums.size] do
        if let some (i, k) := a[short sums[x]!]? then
          if (← refs g x) > 0 && !(← at! g.keep x) then found := found.push (i, x, k)
      pure <| (found.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1).map (·.2)
  let mut good := #[]
  for (x, k) in found do
    if (← refs g x) == 0 then continue
    let n ← node g x
    if n.kind == .letE then continue
    let before ← g.total.get
    let mut y ← lift g x k
    if y == x then continue
    for _ in [1:k] do y ← make g { kind := .letE, a := prop, b := proof, c := y }
    assign g x { kind := .letE, a := prop, b := proof, c := y }
    if (← g.total.get) ≥ before then assign g x n else good := good.push (short (← sum g x), k)
  dec g prop; dec g proof
  g.aligned.modify (·.push good)

/-- An application of a lambda and a local definition have the same reduction.
A lambda and an application cost 18 bytes together, against 13 for a let.
Count parents on the finished graph: changing the last application frees the
lambda, whereas changing just one of several calls would usually cost bytes.
A local definition can also reuse a lambda when its body ignores the binder. -/
def compactBindings (roots : Array Nat) : IO Unit := do
  for x in ← ordered g roots do
    if (← refs g x) == 0 || (← at! g.keep x) then continue
    let n ← node g x
    match n.kind with
    | .app =>
      let f ← node g n.a
      if f.kind != .lam then continue
      let alt : Node := { kind := .letE, a := f.a, b := n.b, c := f.b }
      if (← refs g n.a) > 1 then
        let some y ← look g.find alt.key | continue
        if (← refs g y) == 0 then continue
      assign g x alt
    | .letE =>
      -- In particular, the dummy binders introduced by alignment do not
      -- depend on a value. Never abstract a proof relying on a let equation.
      if (← at! g.free n.c) &&& 1 != 0 then continue
      let f : Node := { kind := .lam, a := n.a, b := n.c }
      let some y ← look g.find f.key | continue
      if (← refs g y) == 0 then continue
      assign g x { kind := .app, a := y, b := n.b }
    | _ => pure ()
  return

/-! ### Instances

The same instance can be found along several paths, for example the addition of the real
numbers as an additive monoid or as a ring. Such terms agree by computation. Here all of
them become the one which is used most. A term with variables is treated as a closed
function of these. -/

/-- Whether a constant is an instance or the projection to one, after all its arguments. -/
partial def isInstance (env : Environment) : Expr → Bool
  | .forallE _ _ b _ => isInstance env b
  | t => match t.getAppFn with
    | .const n _ => isClass env n
    | _ => false

/-- The types of the free variables of a term of the given type, as far as the types of the
constants tell, with holes for the other variables. -/
partial def varTypes (env : Environment) (e type : Expr) (r : Array (Option Expr)) :
    Option (Array (Option Expr)) := do
  if !e.hasLooseBVars then return r
  match e with
  | .bvar i =>
    let r := r ++ Array.replicate (i + 1 - r.size) none
    return if r[i]!.isSome then r else r.set! i (some type)
  | .app .. =>
    let .const n us := e.getAppFn | none
    let mut t := (← env.find? n).instantiateTypeLevelParams us
    let mut r := r
    for a in e.getAppArgs do
      let .forallE _ d b _ := t | none
      r ← varTypes env a d r
      t := b.instantiate1 a
    return r
  | _ => none

open Meta in
/-- A term as a closed function of its free variables, the type of this function,
and the variables, the outer ones first. -/
def Meta.closed (e : Expr) : MetaM (Option (Expr × Expr × Array Nat)) := do
  if !e.hasLooseBVars then return some (e, ← inferType e, #[])
  let some types := varTypes (← getEnv) e default #[] | return none
  let hole := .const `hole []
  let rec go (i : Nat) (values fvars : Array Expr) (vars : Array Nat) := do
    match i with
    | 0 =>
      let f ← mkLambdaFVars fvars (e.instantiate values)
      return some (f, ← inferType f, vars)
    | i + 1 =>
      let some type := types[i]! | go i values fvars vars
      let type := type.instantiate values
      if type.hasLooseBVars || (type.find? (· == hole)).isSome then return none
      withLocalDeclD `x type fun x => go i (values.set! i x) (fvars.push x) (vars.push i)
  go types.size (Array.replicate types.size hole) #[] #[]

/-- Choose one instance for each type. Returns the new node for each node. An
instance which cites declarations of the project can be used only after them, so we need
the position of each declaration, or 0 outside of the project, and that of the first one
with a given node, or 0 if we do not know this. -/
def oneInstance (place : Name → Nat) (origin roots : Array Nat)
    (closed : Expr → IO (Option (Expr × Expr × Array Nat))) : IO (Array Nat) := do
  let size ← count g.nodes
  -- A node comes after its parts.
  let order ← ordered g roots
  -- The nodes which are instances, and the number of terms which use them.
  let mut inst := Array.replicate size false
  let mut uses := Array.replicate size 0
  for x in order do
    let n ← node g x
    match n.kind with
    | .atom =>
      if let some (c, _) ← constant? g x then
        if isInstance g.env c.type then inst := inst.set! x true
    | .app =>
      if inst[n.a]! then inst := inst.set! x true
      if inst[n.b]! then uses := uses.modify n.b (· + 1)
    | _ =>
      let (a, b, c) := kids n
      for y in [a, b, c] do
        if inst[y]! then uses := uses.modify y (· + 1)
  let mut terms := #[]
  let mut total : Std.HashMap Expr Nat := {}
  let mut types : Std.HashMap Expr Expr := {}
  for x in order do
    if uses[x]! > 0 then
      let some (f, type, vars) ← closed (← toExpr g g.exprs {} x) | continue
      if type.getForallBody.isForall then continue
      terms := terms.push (x, f, vars)
      types := types.insert f type
      total := total.alter f fun n => some (n.getD 0 + uses[x]!)
  let mut groups : Std.HashMap Expr (Array Expr) := {}
  for (f, _) in total do
    groups := groups.alter types[f]! fun fs => some ((fs.getD #[]).push f)
  let mut sorted : Std.HashMap Expr (Array (Expr × Array Name)) := {}
  for (type, fs) in groups do
    if fs.size == 1 then continue
    let fs := fs.map fun f => (f, total[f]!)
    let fs := fs.qsort fun (e, m) (f, n) => m > n || m == n && e.lt f
    sorted := sorted.insert type <|
      fs.map fun (f, _) => (f, f.getUsedConstants.filter (place · > 0))
  let mut agree : Std.HashMap (Expr × Expr) Bool := {}
  let mut new := Array.range size
  for (x, f, vars) in terms do
    let some fs := sorted[types[f]!]? | continue
    let known := f.getUsedConstants
    for (e, own) in fs do
      if e == f then break
      unless own.all fun n => place n < origin[x]! || known.contains n do continue
      let same ← match agree[(e, f)]? with
        | some b => pure b
        | none => g.same f e
      agree := agree.insert (e, f) same
      if same then
        new := new.set! x (← ofExpr g (e.beta (vars.map .bvar)))
        break
  for x in order do
    if new[x]! != x then continue
    let n ← node g x
    if n.kind == .var || n.kind == .atom then continue
    let (a, b, c) := kids n
    let a' := new[a]!
    let b' := if n.kind == .proj then n.b else new[b]!
    let c' := new[c]!
    if a' != a || b' != b && n.kind != .proj || c' != c then
      new := new.set! x (← make g { n with a := a', b := b', c := c' })
  return new

/-! ### The command -/

inductive Pass | patterns | terms | order | prefixes | bundle | align | simplify (limit : Nat)

/-- Whether a module belongs to the project and not to Mathlib. -/
def isOwn (module : Name) : Bool :=
  #[`OAI, `Factor, `Endgame, `Height, `ShortFLT, `Stage, `FLT].contains module.getRoot

/-- The theorems among `names` whose proofs the kernel does not accept. Each proof is checked
under a second name, in the environment that already has all statements. -/
def rejected (names : Array Name) : CoreM (Array (Name × Kernel.Exception)) := do
  let env := (← getEnv).toKernelEnv
  let next ← IO.mkRef 0
  let work : IO (Array (Name × Kernel.Exception)) := do
    let mut bad := #[]
    repeat
      let some n := names[← next.modifyGet fun i => (i, i + 1)]? | break
      let some (.thmInfo a) := env.find? n | continue
      let name := `again ++ n
      let copy := Declaration.thmDecl { a with name, all := [name] }
      if let .error e := env.addDecl (maxHeartbeats.set {} 0) copy then
        bad := bad.push (n, e)
    return bad
  let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) work
  let mut bad := #[]
  for t in tasks do bad := bad ++ (← IO.ofExcept t.get)
  return bad

/-- Rewrite the proof `src` and its lemmas in the namespace `src`, and state everything
in that namespace again under `dest`. Definitions receive an equal value, and statements only
change their names and the paths to instances.
At the end, the declarations at the positions `folds` give way to their values, and so do the
local names that `lets` marks at each position. With `check`, the kernel looks at each new
proof here, and where it finds a mistake the old one stays. Otherwise that happens for the
theorems `known` only. The export is checked as a whole in any case. -/
def build (src dest : Name) (passes : List Pass) (check : Bool)
    (folds : Std.HashMap Nat String := {}) (lets : Std.HashMap Nat String := {})
    (known : List Name := []) (aligned : Array (Std.HashMap UInt64 (Nat × Nat)) := #[])
    (allow : Array (Std.HashSet UInt64 × Std.HashSet UInt64) := #[]) :
    CoreM (Array (Array UInt64 × Array UInt64) × Array (Array (UInt64 × Nat))) := do
  let started ← IO.monoMsNow
  let env ← getEnv
  let own := env.header.moduleNames.map isOwn
  let core ← read
  let state ← get
  -- Use little time on a comparison. A pattern is not worth more.
  let run {α : Type} (x : MetaM α) : IO (Option α) := do
    try
      let ctx := { core with maxHeartbeats := 1000000, initHeartbeats := ← IO.getNumHeartbeats }
      return some (← x.run'.toIO' ctx state)
    catch _ => return none
  let infer (e : Expr) := run (Meta.inferType e)
  let same (s t : Expr) := return (← run (Meta.isDefEq s t)) == some true
  let some (.thmInfo root) := env.find? src | throwError "expected a theorem"
  let old := reach env src
  let sorted := arrangeAll old src
  let fixed := sorted.fixed
  let free (n : Name) := !fixed.contains n
  let fresh (n : Name) : Name :=
    if n == src then dest else if old.contains (src ++ `base ++ n) then dest ++ `first ++ n
    else dest ++ `base ++ n.replacePrefix (src ++ `base) .anonymous
  -- The declarations of the previous stage in the order of their dependencies.
  let order := sorted.sorted.filterMap (old[·]?)
  let mut names : NameMap Name := {}
  for c in order do
    if free c.name && !(c matches .ctorInfo _ | .recInfo _) then
      names := names.insert c.name (fresh c.name)
      if let .inductInfo a := c then
        for k in (c.name ++ `rec) :: a.ctors do names := names.insert k (fresh k)
  let named := names
  let own (n : Name) := named.contains n
  -- The same names for the universes of every declaration.
  let universes (c : ConstantInfo) := (List.range c.levelParams.length).map (Name.num `u)
  let level (c : ConstantInfo) (e : Expr) :=
    if own c.name then e.instantiateLevelParams c.levelParams ((universes c).map .param) else e
  let g : Graph := {
    nodes := ← IO.mkRef #[default], refs := ← IO.mkRef #[0], range := ← IO.mkRef #[0]
    free := ← IO.mkRef #[0], applied := ← IO.mkRef #[], spines := ← IO.mkRef #[]
    changed := ← IO.mkRef #[]
    find := ← IO.mkRef {}, atoms := ← IO.mkRef #[], atomIds := ← IO.mkRef {}
    total := ← IO.mkRef 0, log := ← IO.mkRef #[], terms := ← IO.mkRef {}
    types := ← IO.mkRef {}, keep := ← IO.mkRef #[true], sums := ← IO.mkRef #[0]
    used := ← IO.mkRef #[], aligned := ← IO.mkRef #[]
    env, infer, same
    motives := fun f n => run (Meta.motives f n), packing := fun a => run (Meta.packing a)
    exprs := ← IO.mkRef {} }
  -- The nodes of the statements and values. The position of a declaration is also that
  -- of all nodes which occur there first.
  let mut types : NameMap Nat := {}
  let mut values : NameMap Nat := {}
  let mut places : NameMap Nat := {}
  let mut last := 0
  let mut origin := #[0]
  for c in order do
    last := last + 1
    let place := last
    places := places.insert c.name place
    if let .inductInfo a := c then
      for k in (c.name ++ `rec) :: a.ctors do places := places.insert k place
    types := types.insert c.name (← ofExpr g (level c c.type))
    if let .inductInfo a := c then
      for k in a.ctors do types := types.insert k (← ofExpr g (level c old[k]!.type))
    else if let some v := c.value? (allowOpaque := true) then
      values := values.insert c.name (← ofExpr g (level c v))
    origin := origin ++ Array.replicate ((← count g.nodes) - origin.size) place
  let place (n : Name) := if own n then places.getD n (last + 1) else 0
  -- With the same form for the parts of instances, more of these agree in a second round.
  for _ in [0:2] do
    let roots := types.valuesArray ++ values.valuesArray
    let new ← oneInstance g place origin roots fun e => return (← run (Meta.closed e)).join
    types := types.foldl (init := types) fun r n x =>
      if n == src || !own n then r else r.insert n new[x]!
    values := values.foldl (init := values) fun r n x =>
      if own n then r.insert n new[x]! else r
    -- A form which was chosen brings its parts to earlier declarations.
    origin := Array.replicate (← count g.nodes) 0
    for c in order do
      let mut todo := #[c.name]
      if let .inductInfo a := c then todo := todo ++ a.ctors
      let mut nodes := (todo.filterMap types.find?) ++ (values.find? c.name).toArray
      while h : nodes.size > 0 do
        let x := nodes[nodes.size - 1]
        nodes := nodes.pop
        if x != 0 && origin[x]! == 0 then
          origin := origin.set! x (places.getD c.name 0)
          let (a, b, c) := kids (← node g x)
          nodes := ((nodes.push a).push b).push c
  -- Keep all nodes of the statements and of the declarations outside of the project.
  let mut kept : Array Nat := types.valuesArray
  let mut proofs : Array (Name × Nat) := #[]
  for c in order do
    if let some x := values.find? c.name then
      if own c.name then proofs := proofs.push (c.name, x) else kept := kept.push x
  let mut todo := kept
  while h : todo.size > 0 do
    let x := todo[todo.size - 1]
    todo := todo.pop
    unless ← at! g.keep x do
      g.keep.modify (·.set! x true)
      let (a, b, c) := kids (← node g x)
      todo := ((todo.push a).push b).push c
  for x in kept do inc g x
  for (_, x) in proofs do inc g x
  let start ← g.total.get
  let mut state : State := {}
  let mut sizes := #[start]
  let mut times := #[((← IO.monoMsNow) - started) / 1000]
  let roots := kept ++ proofs.map (·.2)
  for pass in passes do
    match pass with
    | .simplify limit => simplify g roots limit
    | .patterns => state ← round g state (allow[(← g.used.get).size]?)
    | .terms => shareTerms g roots
    | .order => reorderAll g
    | .prefixes => reorderAll g true
    | .bundle => bundle g
    | .align => align g (proofs.map (·.2)) (aligned[(← g.aligned.get).size]?)
    sizes := sizes.push (← g.total.get)
    times := times.push (((← IO.monoMsNow) - started) / 1000)
  logInfo m!"{proofs.size} proofs, bytes {sizes}, seconds {times}"
  compactBindings g roots
  let memo ← IO.mkRef {}
  let new (c : ConstantInfo) (e : Expr) : CoreM Expr := do
    toExpr g memo names (← ofExpr g (level c e))
  let typeOf (n : Name) : CoreM Expr := toExpr g memo names (types.find? n).get!
  let value (n : Name) : CoreM Expr := toExpr g memo names (values.find? n).get!
  -- Declare everything first. Afterwards the kernel checks the proofs, several at a time.
  let declare (d : Declaration) : CoreM Unit :=
    withOptions (debug.skipKernelTC.set · true) (addDecl d)
  let declareAll (asBefore : NameSet) : CoreM Unit := do
    let mut tab : Proofs.Repl := {}
    for c in order, position in [0:order.size] do
      if !own c.name then
        if folds.contains position then
          let some a := c.value? (allowOpaque := true) | continue
          tab := tab.insert c.name (c.levelParams, swapAll tab (← new c a))
        continue
      let name := (names.find? c.name).get!
      let levelParams := universes c
      let type := swapAll tab (← typeOf c.name)
      let final (e : Expr) : Expr :=
        let e := swapAll tab e
        match lets[position]? with
        | some bits => expandLets e bits
        | none => e
      if folds.contains position then
        let value := final (← value c.name)
        tab := tab.insert name (levelParams, ShareCommon.shareCommon' value)
        continue
      match c with
      | .thmInfo a =>
        let value ← if asBefore.contains name then swapAll tab <$> new c a.value else
          final <$> value c.name
        for n in value.getUsedConstants do
          unless (← getEnv).contains n do throwError "{name} cites {n} too early"
        declare <| .thmDecl { a with name, levelParams, type, value, all := [name] }
      | .defnInfo a =>
        let add (value : Expr) :=
          (if check then addDecl else declare) <|
            .defnDecl { a with name, levelParams, type, value, all := [name] }
        let env ← getEnv
        try add (final (← value c.name)) catch e =>
          setEnv env
          logInfo m!"{name} keeps its value: {e.toMessageData}"
          add (swapAll tab (← new c a.value))
      | .opaqueInfo a =>
        addDecl <| .opaqueDecl
          { a with name, levelParams, type, value := final (← value c.name), all := [name] }
      | .inductInfo a =>
        let ctors ← a.ctors.mapM fun k => do
          return { name := (names.find? k).get!, type := swapAll tab (← typeOf k) }
        addDecl <| .inductDecl levelParams a.numParams [{ name, type, ctors }] false
      | .ctorInfo _ | .recInfo _ => continue
      | _ => throwError "unexpected declaration {c.name}"
  if !check then
    declareAll (known.foldl (fun s n => s.insert ((names.find? n).getD n)) {})
    return (← g.used.get, ← g.aligned.get)
  declareAll {}
  let env' ← getEnv
  let theorems := (proofs.filterMap fun (n, _) => names.find? n).filter env'.contains
  let bad ← rejected theorems
  for (n, e) in bad do logInfo m!"{n} keeps its proof: {e.toMessageData {}}"
  if !bad.isEmpty then
    setEnv env
    declareAll (bad.foldl (fun s x => s.insert x.1) {})
    for (n, e) in ← rejected (bad.map (·.1)) do throwError "{n}: {e.toMessageData {}}"
  return (← g.used.get, ← g.aligned.get)

def passList : List Pass :=
  [.simplify 300000, .terms, .align, .patterns, .patterns, .order, .simplify 64, .align, .prefixes]

open Lean.Elab.Command in
/-- Share the repeated patterns of a compacted proof. -/
elab "share_patterns " dest:ident " from " src:ident : command => do
  let src ← resolveGlobalConstNoOverload src
  let dest := (← getCurrNamespace) ++ dest.getId
  liftCoreM <| discard <| build src dest passList false (entries (String.join folds))
    (entries (String.join lets)) known (aligned.map readAligned) <|
    keys.map fun (a, b) => (readKeys a, readKeys b)

end ShortFLT.Patterns
