import OAI.FastOrder
import OAI.Recipes

/-!
Represent selected records by Subtype. Their first field is the value, and their second
field is a proof about that value. Projecting either field then requires only two parameters,
even for a record whose constructor takes many parameters before its fields.
-/

open Lean
/-!
Use one parameter for the selected records. It stores all parameters of the
original type. The original constructor is a definition using the new one.
-/
namespace OAI.Repack
open OAI.VerifiedFold

def reprName (s : Name) := Name.str s "repr"
def record (n c : Name) (m : Nat) (t b : Expr) : Declaration :=
  .inductDecl [] m [⟨n,t,[⟨c,b⟩]⟩] false

structure Input where
  n : Name
  c : Name
  p : Binders
  fields : Binders
  sort : Expr
  original : Expr
  cons : Expr

def splitBinders (m : Nat) (t : InductiveType) (c : Constructor) :
    Except String Input := do
  let mut ty := c.type
  let mut hp := #[]
  let mut fields := #[]
  let mut j := 0
  while ty.isForall do
    let v := hole (10+j)
    if j < m then hp := hp.push (v,ty.bindingDomain!)
    else fields := fields.push (v,ty.bindingDomain!)
    ty := ty.bindingBody!.instantiate1 v
    j := j+1
  let body := mkAppN (mkConst t.name) (vals hp)
  unless ty == body do throw s!"indices {t.name}"
  let mut sort := t.type
  for (v,_) in hp do
    unless sort.isForall do throw "ill-formed type"
    sort := sort.bindingBody!.instantiate1 v
  unless sort.isSort do throw s!"unhandled sort {t.name} {sort}"
  return ⟨t.name,c.name,hp,fields,sort,t.type,c.type⟩

def declarations (x : Input) (initial : Array Declaration) (bs args : Binders)
    (t : Array Expr) : Array Declaration := Id.run do
  let s := reprName x.n
  let k := Name.str s "mk"
  let typ := pi bs x.sort
  let ctor := pi (bs++args) (mkAppN (mkConst s) (vals bs))
  let actual := mkAppN (mkConst s) t
  let call := mkAppN (mkConst k) t
  return initial ++ #[record s k bs.size typ ctor,
    defn x.n x.original (close x.p actual),defn x.c x.cons (close x.p call)]

def context (x : Input) : Array Declaration := Id.run do
  let n := Name.str x.n "context"
  let c := Name.str n "mk"
  let s := mkSort (.succ (.succ (.succ .one)))
  let dom := mkConst n
  let t := mkAppN (mkConst c) (vals x.p)
  let first := record n c 0 s (pi x.p dom)
  let a := hole 500
  let ps := x.p.zipIdx.map fun (_,i) => mkProj n i a
  let fs := x.fields.map fun (v,f) => (v,f.replaceFVars (vals x.p) ps)
  return declarations x #[first] #[(a,dom)] fs #[t]

def chosen : NameSet := Id.run do
  let mut names : NameSet := {}
  for i in [
    81, 467, 1429, 3416, 4182, 4420, 4425, 6685, 10277, 24513, 24515,
    24592, 24630, 24632, 26249, 27807, 28561, 29678, 29753, 32925, 33120,
    33122, 33368, 33490, 33726, 33788, 34099, 34101, 34446, 34980, 36744,
    36970, 3858] do
    names := names.insert (.num `x i)
  return names

/-- Elimination of a single-constructor record via its projections. -/
def eliminator (x : Input) : Declaration := Id.run do
  let dom := mkAppN (mkConst x.n) (vals x.p)
  let whole := mkAppN (mkConst x.c) (vals (x.p ++ x.fields))
  let motive := hole 910
  let branch := hole 911
  let major := hole 912
  let codomain := mkSort (.param `u)
  let args := x.p ++ #[(motive, pi #[(major,dom)] codomain),
    (branch, pi x.fields (mkApp motive whole)), (major,dom)]
  let fields := x.fields.zipIdx.map fun (_,i) => mkProj (reprName x.n) i major
  let n := Name.str x.n "rec"
  return .defnDecl {
    name := n, type := pi args (mkApp motive major), value := close args (mkAppN branch fields),
    levelParams := [`u], all := [n], hints := .abbrev, safety := .safe}


def prepare (n : Nat) (t : InductiveType) : CoreM Unit := do
  let [c] := t.ctors | throwError "expected a single constructor for {t.name}"
  match splitBinders n t c with
  | .ok q =>
    for d in context q do addDecl d
    if q.n == .num `x 3858 then
      addDecl (eliminator q)
  | .error message => throwError message

end OAI.Repack

/-!
A projection substitutes the parameters into the whole constructor type.
Delay substitution into selected field types by applying a closed lambda to
the variables they use. Check that beta reduction recovers the field type.
-/
namespace OAI.FieldType
open OAI.VerifiedFold OAI.Repack
def compress (ctx : Binders) (t : Expr) : Expr × Nat := Id.run do
  if !t.hasFVar then return (t,0)
  let mut deps := #[t]
  let mut bs : Binders := #[]
  for (x,a) in ctx.reverse do
    if deps.any (fun b => b.containsFVar x.fvarId!) then
      bs := bs.push (x,a)
      deps := deps.push a
  bs := bs.reverse
  if bs.isEmpty then return (t,0)
  let f := close bs t
  return (mkAppN f (vals bs),bs.size)

def mask (x : Input) (chosen : Array Nat) : Except String (Expr × Nat) := do
  let mut bs := x.p
  let mut doms := #[]
  let mut arity := 0
  for j in [:x.fields.size] do
    let (v,t) := x.fields[j]!
    let (s,width) := if chosen.contains j then compress bs t else (t,0)
    if width>0 then
      unless s.headBeta == t do throw s!"could not recover field {j} of {x.n}"
    doms := doms.push (v,s)
    bs := bs.push (v,t)
    arity := arity+width
  let ctor := pi (x.p++doms) (mkAppN (mkConst x.n) (vals x.p))
  return (ctor,arity)


private def selected : NameMap (Array Nat) := Id.run do
  let mut table : NameMap (Array Nat) := {}
  for (k,js) in [
    (386, #[4, 6]),
    (891, #[5]),
    (911, #[6, 7]),
    (2074, #[0]),
    (2296, #[1]),
    (2934, #[2]),
    (2959, #[1, 2]),
    (3345, #[2]),
    (3363, #[1, 2]),
    (4246, #[0]),
    (4251, #[1, 2]),
    (4257, #[0]),
    (6592, #[5]),
    (6627, #[1, 2]),
    (6687, #[6, 7]),
    (6961, #[0, 1, 2]),
    (7219, #[2]),
    (7787, #[1]),
    (12637, #[1]),
    (15081, #[1]),
    (24255, #[2]),
    (27803, #[3]),
    (28953, #[1]),
    (29651, #[3]),
    (36740, #[3, 4, 5])] do
    table := table.insert (.num `x k) js
  return table

def change (m : Nat) (t : InductiveType) : CoreM InductiveType := do
  let some js := selected.find? t.name | return t
  let [c] := t.ctors | throwError "expected a single constructor for {t.name}"
  let result := do
    let args ← splitBinders m t c
    let (ctor,_) ← mask args js
    pure {t with ctors := [{c with type := ctor}]}
  match result with
  | .ok val => return val
  | .error msg => throwError msg

end OAI.FieldType

namespace OAI.Records

private def chosen : NameSet := Id.run do
  let mut names : NameSet := {}
  for i in [
    3379, 7453, 14519] do
    names := names.insert (.num `x i)
  return names

def project (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    if let .proj n i v := t then
      if chosen.contains n then return .done (mkProj `Subtype i v)
      if Repack.chosen.contains n then return .done (mkProj (Repack.reprName n) i v)
    return .done t)

private def define (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name, levelParams := [], type, value, hints := .abbrev
    safety := .safe, all := [name] })

private def record (n : Nat) (t : InductiveType) : CoreM Unit := do
  let [c] := t.ctors | throwError "expected one constructor for {t.name}"
  let mut params := #[]
  let mut b := c.type
  for _ in [:n] do
    let .forallE _ d rest _ := b | throwError "missing record parameter at {t.name}"
    params := params.push d
    b := rest
  let .forallE _ a (.forallE _ h _ _) _ := b | throwError "missing field at {t.name}"
  let p := mkLambda .anonymous .default a h
  let mut typ := mkApp2 (mkConst `Subtype [.succ .zero]) a p
  let applied := mkApp4 (mkConst `Subtype.mk [.succ .zero])
    (a.liftLooseBVars 0 2) (p.liftLooseBVars 0 2) (mkBVar 1) (mkBVar 0)
  let mut val := mkLambda .anonymous .default a (mkLambda .anonymous .default h applied)
  for d in params.reverse do
    typ := mkLambda .anonymous .default d typ
    val := mkLambda .anonymous .default d val
  define t.name t.type typ
  define c.name c.type val

def add (next : Declaration → CoreM Unit) (d : Declaration) : CoreM Unit := do
  if let some (t, v) := Recipes.parts d then
    next (Recipes.put d (← project t) (← project v))
  else if let .inductDecl ls n ts unsafeFlag := d then
    let ts ← ts.mapM fun t => do
      let ctors ← t.ctors.mapM fun c => do return {c with type := ← project c.type}
      return {t with type := ← project t.type, ctors}
    if let [t] := ts then
      if chosen.contains t.name then
        record n t
        return
      if Repack.chosen.contains t.name then
        Repack.prepare n t
        return
    let ts ← ts.mapM (FieldType.change n)
    addDecl (.inductDecl ls n ts unsafeFlag)
  else
    addDecl d

end OAI.Records
