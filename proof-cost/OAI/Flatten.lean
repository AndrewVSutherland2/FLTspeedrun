import OAI.Records

open Lean Meta
namespace OAI.Flatten

private def chosen : NameSet := Id.run do
  let mut s : NameSet := {}
  for k in [3345,2959,2934,4251,6627,6961,24255,3363,7219] do s := s.insert (.num `x k)
  return s

private def build (n : Nat) (t : InductiveType) (c : Constructor) :
    MetaM (InductiveType × Declaration × Declaration) := do
  let leader := t.name
  let packed := Name.str leader "flat"
  let project := Name.str leader "view"
  forallBoundedTelescope c.type (some n) fun ps outer => do
    let .forallE _ sub tail _ := outer | throwError "no first field"
    let inner ← whnf sub
    let .const s [] := inner.getAppFn | throwError "expected an inner structure, got {sub}"
    let .inductInfo iv ← getConstInfo s | throwError "not inductive {s}"
    let [sc] := iv.ctors | throwError "not a record {s}"
    let ctr ← getConstInfo sc
    let a := inner.getAppArgs
    let make := mkAppN (mkConst sc) a
    let typ := a.foldl (fun t v => t.bindingBody!.instantiate1 v) ctr.type
    let q ← forallBoundedTelescope typ (some 2) fun fs _ => do
      unless fs.size == 2 do throwError "fields of {s}"
      let result := tail.instantiate1 (mkAppN make fs)
      mkForallFVars (ps ++ fs) result
    let typ' := {t with ctors := [{name := packed, type := q}]}
    let abbrevDecl := fun name type value => Declaration.defnDecl {
      name, type, value, levelParams := [], hints := .abbrev, safety := .safe, all := [name] }
    let value ← forallBoundedTelescope outer (some 2) fun fs _ => do
      let data := mkProj s 0 fs[0]!
      let valid := mkProj s 1 fs[0]!
      let v := mkApp3 (mkAppN (mkConst packed) ps) data valid fs[1]!
      mkLambdaFVars (ps ++ fs) v
    let old := abbrevDecl c.name c.type value
    let get ← withLocalDeclD .anonymous (mkAppN (mkConst leader) ps) fun r => do
      let value := mkApp2 make (mkProj leader 0 r) (mkProj leader 1 r)
      let xs := ps.push r
      return abbrevDecl project (← mkForallFVars xs sub) (← mkLambdaFVars xs value)
    return (typ',old,get)

private def mark (n : Name) := Name.str n "unpacked"
private def marker (n : Name) : Option Name := do
  let .str s "unpacked" := n | none
  if chosen.contains s then some s else none

private def edit (x : Expr) : CoreM Expr := do
  if (x.find? (fun e => match e with
      | .proj n _ _ => chosen.contains n
      | _ => false)).isNone then return x
  let r ← Core.transform x (post := fun e => do
    if let .proj n i v := e then
      if chosen.contains n then
        return .done (if i == 0 then mkProj (mark n) 0 v else mkProj n 2 v)
      if let .proj m _ b := v then
        if let some s := marker m then return .done (mkProj s i b)
    return .done e)
  let pending := fun e => match e with
    | Expr.proj m _ _ => (marker m).isSome
    | _ => false
  if (r.find? pending).isNone then return r
  let r ← Records.project r
  MetaM.run' do
    Meta.transform r (post := fun e => do
      if let .proj m _ a := e then
        if let some s := marker m then
          let some ty ← whnfUntil (← inferType a) s | throwError "receiver of {s}"
          let getter := mkConst (.str s "view")
          return .done (mkApp (mkAppN getter ty.getAppArgs) a)
      return .done e)

def add (d : Declaration) : CoreM Unit := do
  if let some (t,v) := Recipes.parts d then
    OAI.Records.add (Recipes.put d (← edit t) (← edit v))
  else if let .inductDecl ls n ts flag := d then
    let ts ← ts.mapM fun t => do
      let ctors ← t.ctors.mapM fun c => do return {c with type := ← edit c.type}
      return {t with type := ← edit t.type, ctors}
    if let [t] := ts then
      if chosen.contains t.name then
        let [c] := t.ctors | throwError "constructor of {t.name}"
        let (t',old,get) ← MetaM.run' (build n t c)
        OAI.Records.add (.inductDecl ls n [t'] flag)
        OAI.Records.add old
        OAI.Records.add get
        return
    OAI.Records.add (.inductDecl ls n ts flag)
  else
    OAI.Records.add d

end OAI.Flatten
