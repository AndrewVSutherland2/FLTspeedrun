import OAI.Recipes

open Lean
namespace OAI.VerifiedFold

def hole (i : Nat) := mkFVar ⟨.num `a i⟩
abbrev Binders := Array (Expr × Expr)
def close (args : Binders) (p : Expr) (lam := true) : Expr :=
  args.foldr (fun (v,t) e =>
    let body := e.abstract #[v]
    if lam then mkLambda .anonymous .default t body else mkForall .anonymous .default t body) p
def pi (args : Binders) (p : Expr) := close args p false
def vals (args : Binders) := args.map Prod.fst
def equ (u : Level) (t l r : Expr) := mkApp3 (mkConst ``Eq [u]) t l r
abbrev Targets := Std.HashMap Name (Name × Array Nat)

end OAI.VerifiedFold

open Lean OAI.VerifiedFold
namespace OAI.Roles

/-- Only a unique match may be used when constructing a proof term. -/
def unique {α : Type} [Inhabited α] (label : String) (xs : Array α) : Except String α :=
  if xs.size == 1 then .ok xs[0]!
  else .error s!"{label}, expected one candidate, found {xs.size}"

def eqTrue (t : Expr) := equ .one (mkConst ``Bool) t (mkConst ``Bool.true)

structure Order where
  test : Name
  use : Name
  domain : Expr
  decide : Name
  decideTrue : Name
  lt : Name
  beqTrue : Name
  bleTrue : Name
  deriving Inhabited

private def compound? (decide : Name) (d : Declaration) : Option (Name × Expr) := do
  let .defnDecl r := d | none
  let .forallE _ t (.forallE _ u b _) _ := r.type | none
  guard (b.isConstOf ``Bool && t == u)
  let mut v := r.value.beta #[hole 0,hole 1]
  while v.isLet do v := v.letBody!.instantiate1 v.letValue!
  guard (v.isAppOfArity decide 2)
  let p := v.appFn!.appArg!
  guard (p.isAppOf ``Or || p.isAppOf ``And)
  return (r.name,t)

private def use? (test : Name) (domain : Expr) (d : Declaration) : Option Name := do
  let .defnDecl r := d | none
  let .forallE _ a (.forallE _ b (.forallE _ p _ _) _) _ := r.type | none
  let condition := eqTrue (mkApp2 (mkConst test) (mkBVar 0) (mkBVar 1))
  guard (domain == a && a == b && p == condition)
  return r.name

def order (ds : Array Declaration) : Except String Order := do
  let find := fun label (t : Expr) => unique label (ds.filterMap fun d => do
    let .defnDecl r := d | none
    guard (r.type == t)
    return r.name)
  let a := hole 0
  let b := hole 1
  let h := hole 2
  let ps := #[(a,mkSort .zero),(b,mkApp (mkConst ``Decidable) a)]
  let decide ← find "decision" (pi ps (mkConst ``Bool))
  let decideTrue ← find "positive decision"
    (pi (ps.push (h,a)) (eqTrue (mkApp2 (mkConst decide) a b)))
  let n := mkConst ``Nat
  let ns := #[(a,n),(b,n)]
  let law := fun op prop => pi (ns.push (h,eqTrue (mkApp2 (mkConst op) a b))) prop
  let beqTrue ← find "equality test" (law ``Nat.beq (equ .one n a b))
  let bleTrue ← find "order test" (law ``Nat.ble (mkApp2 (mkConst ``Nat.le) a b))
  let lt ← unique "strict order" (ds.filterMap fun d => do
    let .defnDecl r := d | none
    guard (r.type == pi ns (mkSort .zero))
    guard (r.value.beta #[a,b] == mkApp2 (mkConst ``Nat.le) (mkApp (mkConst ``Nat.succ) a) b)
    return r.name)
  let (test,domain) ← unique "compound test" (ds.filterMap (compound? decide))
  let use ← unique "consumer" (ds.filterMap (use? test domain))
  return {test,use,domain,decide,decideTrue,lt,beqTrue,bleTrue}

private def syntax? (d : Declaration) : Option Name := do
  let .inductDecl [] 0 [s] _ := d | none
  guard (s.ctors.length == 6)
  let t := mkConst s.name
  let n := mkConst ``Nat
  let arrow := fun a b => mkForall .anonymous .default a b
  let leaf := arrow n t
  let bin := arrow t (arrow t t)
  let unary := arrow n (arrow n (arrow t t))
  guard (s.ctors.map (·.type) == [leaf,leaf,bin,bin,bin,unary])
  return s.name

def patterns (ds : Array Declaration) : Except String (Name × Array Name × Targets) := do
  let srcName ← unique "polynomial syntax" (ds.filterMap syntax?)
  let syntaxType := mkConst srcName
  let n := mkConst ``Nat
  let arrow := fun a b => mkForall .anonymous .default a b
  let eqType := fun width => Id.run do
    let mut t := arrow syntaxType (arrow syntaxType (mkConst ``Bool))
    for _ in [:width] do t := arrow n t
    return arrow (arrow n n) t
  let checks ← #[4,6].mapM fun width => do
    let expected := eqType width
    unique "polynomial test" (ds.filterMap fun d => do
      let .defnDecl r := d | none
      guard (r.type == expected)
      return r.name)
  let mut table : Targets := {}
  for d in ds do
    let some (ty,_) := OAI.Recipes.parts d | continue
    if !ty.getUsedConstants.any (checks.contains ·) then continue
    let mut t := ty.replace fun a =>
      if a.isApp && a.getAppFn.isLambda then some a.headBeta else none
    let mut j := 0
    let mut used := #[]
    while t.isForall do
      if t.bindingDomain! == syntaxType then used := used.push j
      j := j+1
      t := t.bindingBody!
    if !used.isEmpty then
      let k := d.getNames.head!
      table := table.insert k (.str k "fold",used)
  return (srcName,checks,table)

structure Poly where
  typeName : Name
  ctors : Array Name
  eval : Array Name
  checks : Array Name
  wrappers : Array Name
  targets : Targets
  deriving Inhabited

def poly (ds : Array Declaration) : Except String Poly := do
  let (typeName,checks,targets) ← patterns ds
  let ctors ← unique "constructors" (ds.filterMap fun d => do
    let .inductDecl [] 0 [s] _ := d | none
    guard (s.name == typeName)
    return (s.ctors.map (·.name)).toArray)
  let syntaxType := mkConst typeName
  let recName := Name.str typeName "rec"
  let mut candidates := #[]
  for d in ds do
    let .defnDecl r := d | continue
    if !r.type.getUsedConstants.contains typeName then continue
    let mut t := r.type
    let mut args := #[]
    while t.isForall && t.bindingDomain! != syntaxType do
      args := args.push (hole args.size)
      t := t.bindingBody!
    if t.isForall then
      let result := t.bindingBody!
      if result.isConstOf ``Nat || result == mkBVar args.size then
        candidates := candidates.push (r.name,args,r.value)
  let eval ← #[3,4,1].mapM fun width => do
    unique "polynomial evaluator" (candidates.filterMap fun (n,args,v) => do
      guard (args.size == width && (v.beta (args.push (hole width))).isAppOfArity recName 8)
      return n)
  let wrappers ← #[false,true].mapM fun projected => do
    unique "evaluation wrapper" (candidates.filterMap fun (n,args,v) => do
      guard (args.size == 3)
      let t := v.beta (args.push (hole 3))
      guard (t.isAppOfArity eval[1]! 5 && t.getAppArgs[1]!.isProj == projected)
      return n)
  return {typeName,ctors,eval,checks,wrappers,targets}
end OAI.Roles
