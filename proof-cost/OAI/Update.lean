import OAI.Recipes
import OAI.Data.Updates

/-!
Decode proof replacements relative to the subterms of a declaration.
A row records the original dictionary size and the encoding of its changes.
The last two indices select the resulting type and value. The existing recipe
decoder builds the terms. The result is submitted to Lean through addDecl.
-/
open Lean
namespace OAI.Update

structure Row where
  initial : Nat
  extra : Nat
  start : Nat
  stop : Nat
  deriving Inhabited

structure Schedule where
  data : ByteArray
  book : Std.HashMap Name Row

private def symbol (key : Nat) : Name :=
  if key == 0 then `fermatLastTheorem else
    .num (if key % 4 == 1 then `x else if key % 4 == 2 then `common else `reuse) (key / 4)

def read (data : ByteArray) : Schedule := Id.run do
  let mut book := {}
  let mut i := 0
  let next := Recipes.readNat data
  while i < data.size do
    let (key,j) := next.run i
    let (initial,j) := next.run j
    let (extra,j) := next.run j
    let (size,j) := next.run j
    i := j + size
    book := Std.HashMap.insert book (symbol key) ⟨initial, extra, j, i⟩
  return ⟨data, book⟩

private def dictionary (t v : Expr) : Array Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut xs := #[]
  for e in (Recipes.number t v).terms do
    if seen.contains e then continue
    xs := xs.push e
    seen := seen.insert e
  return xs

private def clean (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    match t with
    | .letE _ a v b true => return .done (t.updateLet! a v b false)
    | .mdata _ b => return .done b
    | _ => return .done t)

private def node (next : StateM Nat Nat) (xs : Array Expr) : StateM Nat Expr := do
  let start ← get
  let tag ← next
  if tag < 129 then
    set start
    return ← Recipes.node next xs OAI.Data.updateSymbols
  let name := OAI.Data.updateSymbols[← next]!.constName!
  let k ← next
  let value := do
    let i ← next
    pure xs[xs.size - 1 - i]!
  if tag == 131 then return mkLet name (← value) (← value) (← value) (k == 1)
  let info := #[BinderInfo.default, .implicit, .instImplicit, .strictImplicit][k]!
  if tag == 129 then return mkLambda name info (← value) (← value)
  return mkForall name info (← value) (← value)

/-- Rebuild parents in the original postorder unless the row gives an explicit replacement. -/
private def rebuild (m : Std.HashMap Expr Expr) (e : Expr) : Expr :=
  let get := fun x => m.getD x x
  match e with
  | .app f a => e.updateApp! (get f) (get a)
  | .lam _ t b _ => e.updateLambdaE! (get t) (get b)
  | .forallE _ t b _ => e.updateForallE! (get t) (get b)
  | .proj _ _ x => e.updateProj! (get x)
  | .letE _ t v b flag => e.updateLet! (get t) (get v) (get b) flag
  | _ => e

private def extend (next : StateM Nat Nat) (xs : Array Expr) (n : Nat) :
    StateM Nat (Array Expr) := do
  let mut ys := xs
  for _ in [:n] do
    let v ← node next ys
    ys := ys.push v
  return ys

private def contract (e : Expr) (k : Nat) : Expr := Id.run do
  if let .letE _ t v b _ := e then
    if k == 2 then return mkApp (mkLambda .anonymous .default t b) v
    return b.instantiate1 v
  let args := e.getAppArgs
  let mut body := e.getAppFn
  if k == 2 then
    return mkAppN (mkLet .anonymous body.bindingDomain! args[0]! body.bindingBody!)
      (args.extract 1 args.size)
  let mut n := 0
  while body.isLambda && n < args.size && (k == 1 || n < k - 2) do
    body := body.bindingBody!
    n := n + 1
  return mkAppN (body.instantiateRevRange 0 n args) (args.extract n args.size)

private def reduce (next : StateM Nat Nat) (xs : Array Expr) (len : Nat) :
    StateM Nat (Array Expr) := do
  let mut ys := #[]
  let mut changes := {}
  let mut count := len
  let mut k ← next
  for j in [:xs.size] do
    let e := xs[j]!
    let mut r := rebuild changes e
    if j == k then
      r := contract r (← next)
      count := count - 1
      if count > 0 then k := j + 1 + (← next)
    if e != r then changes := changes.insert e r
    ys := ys.push r
  return ys

/-- The low bits select explicit terms, sparse edits or local reductions. -/

private def decode (next : StateM Nat Nat) (xs : Array Expr) (code : Nat) :
    StateM Nat (Array Expr) := do
  let mut count := code / 4
  if code % 4 == 2 then return ← reduce next xs count
  if code % 4 == 0 then return ← extend next xs count
  let mut ys := xs
  let mut changes : Std.HashMap Expr Expr := {}
  let mut k ← if count == 0 then pure xs.size else next
  for j in [:xs.size] do
    let e := xs[j]!
    let mut r := e
    if j == k then
      ys ← extend next ys (← next)
      let i ← next
      r := ys[ys.size - 1 - i]!
      count := count - 1
      if count > 0 then k := j + 1 + (← next)
    else r := rebuild changes e
    if e != r then changes := changes.insert e r
    ys := ys.push r
  return ys

def apply (schedule : Schedule) (d : Declaration) (t v : Expr) : CoreM Declaration := do
  let name := d.getNames.head!
  let some row := schedule.book[name]? | return Recipes.put d t v
  let xs := dictionary (← clean t) (← clean v)
  unless xs.size == row.initial do
    throwError "unexpected number of subterms in {name}, got {xs.size}, expected {row.initial}"
  let next := Recipes.readNat schedule.data
  let (xs,i) := (decode next xs row.extra).run row.start
  let (a,j) := next.run i
  let (b,j) := next.run j
  unless j == row.stop && a < xs.size && b < xs.size do
    throwError "invalid edit for {name}"
  return Recipes.put d xs[a]! xs[b]!

end OAI.Update
