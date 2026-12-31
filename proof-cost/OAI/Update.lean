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

def dictionary (t v : Expr) : Array Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut xs := #[]
  for e in (Recipes.number t v).terms do
    if seen.contains e then continue
    xs := xs.push e
    seen := seen.insert e
  return xs

def clean (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    match t with
    | .letE _ a v b true => return .done (t.updateLet! a v b false)
    | .mdata _ b => return .done b
    | _ => return .done t)

def node (syms : Array Expr) (next : StateM Nat Nat) (xs : Array Expr) : StateM Nat Expr := do
  let start ← get
  let tag ← next
  if tag < 129 then
    set start
    return ← Recipes.node next xs syms
  let name := syms[← next]!.constName!
  let k ← next
  let value := do
    let i ← next
    pure xs[xs.size - 1 - i]!
  if tag == 131 then return mkLet name (← value) (← value) (← value) (k == 1)
  let info := #[BinderInfo.default, .implicit, .instImplicit, .strictImplicit][k]!
  if tag == 129 then return mkLambda name info (← value) (← value)
  return mkForall name info (← value) (← value)

/-- Rebuild parents in the original postorder unless the row gives an explicit replacement. -/
def rebuild (m : Std.HashMap Expr Expr) (e : Expr) : Expr :=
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
    let v ← node OAI.Data.updateSymbols next ys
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

/-- A subterm may have different images at two occurrences. Each row lists the
insertions, and only the exceptions to taking the first image of every child. -/
private def restore (next : StateM Nat Nat) (xs : Array Expr) (t v : Expr) (len : Nat) :
    StateM Nat (Expr × Expr) := do
  let mut changes : Std.HashMap Expr Expr := {}
  let mut variants : Std.HashMap Expr (Array Expr) := {}
  let mut left := len
  let mut tag ← next
  let mut index := tag / 4
  for j in [:xs.size] do
    let e := xs[j]!
    let mut r := rebuild changes e
    if j == index then
      let mode := tag % 4
      let count ← if mode == 0 then next else pure 1
      let mut images := #[]
      for _ in [:count] do
        let width ← match mode with
          | 0 => next
          | 3 => do pure (3 + (← next))
          | _ => pure mode
        if mode == 0 then
          let image := fun (x : Expr) (i : Nat) =>
            if i == 0 then changes.getD x x else variants[x]![i]!
          let a ← next
          let b ← next
          let c ← next
          r := match e with
            | .app f x => e.updateApp! (image f a) (image x b)
            | .lam _ t x _ => e.updateLambdaE! (image t a) (image x b)
            | .forallE _ t x _ => e.updateForallE! (image t a) (image x b)
            | .proj _ _ x => e.updateProj! (image x a)
            | .letE _ t v x f => e.updateLet! (image t a) (image v c) (image x b) f
            | _ => e
        if width > 0 then
          r := r.liftLooseBVars 0 width
          for _ in [:width] do
            r := mkLet .anonymous (mkConst ``True) (mkConst ``True.intro) r false
        images := images.push r
      r := images[0]!
      if count > 1 then variants := variants.insert e images
      left := left - 1
      if left > 0 then
        tag ← next
        index := j + 1 + tag / 4
    if e != r then changes := changes.insert e r
  let pick := fun (x : Expr) (i : Nat) =>
    if i == 0 then changes.getD x x else variants[x]![i]!
  return (pick t (← next), pick v (← next))

def insertions (schedule : Schedule) (d : Declaration) : CoreM Declaration := do
  let name := d.getNames.head!
  let some row := schedule.book[name]? | return d
  let some (t, v) := Recipes.parts d | throwError "missing term in {name}"
  let t ← clean t
  let v ← clean v
  let xs := dictionary t v
  unless xs.size == row.initial do
    throwError "unexpected subterm count for {name}, got {xs.size}, expected {row.initial}"
  let next := Recipes.readNat schedule.data
  let ((t, v), j) := (restore next xs t v row.extra).run row.start
  unless j == row.stop do throwError "invalid insertions in {name}"
  return Recipes.put d t v

def cutBinder (e : Expr) (x : Expr) : Nat → Expr
  | 0 => e.bindingBody!.instantiate1 x
  | k+1 =>
    let b := cutBinder e.bindingBody! x k
    if e.isLambda then e.updateLambdaE! e.bindingDomain! b
    else e.updateForallE! e.bindingDomain! b

end OAI.Update
