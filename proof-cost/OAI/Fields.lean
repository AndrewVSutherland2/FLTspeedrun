import OAI.Recipes
import OAI.Data.Fields

/-!
For a frequently used projection of a function result, define the projected function once.
Each row of the second table gives the function, argument count, projections, arguments to
retain, and the type and value of the new definition. Expressions in the first table refer
only to earlier expressions. Their constructors are ordinary Lean expression constructors.
-/

open Lean
namespace OAI.Fields
private def numbers (data : String) : Array Nat :=
  ((data.replace "\n" " ").splitOn " ").filterMap String.toNat? |>.toArray

private def terms : Array Expr := Id.run do
  let ns := OAI.Data.fieldNames
  let a := numbers OAI.Data.fieldTerms
  let mut xs := #[]
  let mut i := 0
  while i < a.size do
    let tag := a[i]!
    let j := a[i+1]!
    i := i + 2
    let e ← match tag with
    | 0 => pure (mkBVar j)
    | 1 => do
      let n := a[i]!
      let us := (a.extract (i+1) (i+1+n)).toList.map fun l => Level.ofNat l
      i := i + n + 1
      pure (mkConst ns[j]! us)
    | 2 => pure (mkSort (Level.ofNat j))
    | 8 => pure (mkRawNatLit j)
    | 4 => do
      i := i+2
      pure (mkProj ns[a[i-2]!]! a[i-1]! xs[j]!)
    | 7 => do
      i := i+2
      pure (mkLet .anonymous xs[j]! xs[a[i-2]!]! xs[a[i-1]!]!)
    | _ => do
      i := i+1
      let y := xs[a[i-1]!]!
      if tag == 3 then pure (mkApp xs[j]! y)
      else if tag == 5 then pure (mkLambda .anonymous .default xs[j]! y)
      else pure (mkForall .anonymous .default xs[j]! y)
    xs := xs.push e
  return xs

private structure Rule where
  decl : Declaration
  arity : Nat
  path : List (Name × Nat)
  keep : Array Nat

private def table : Std.HashMap Name (Array Rule) := Id.run do
  let ns := OAI.Data.fieldNames
  let a := numbers OAI.Data.fieldRules
  let mut i := 0
  let mut m := {}
  while i < a.size do
    let n := ns[a[i]!]!
    let name := ns[a[i+1]!]!
    let type := terms[a[i+2]!]!
    let value := terms[a[i+3]!]!
    let arity := a[i+4]!
    let p := a[i+5]!
    let k := a[i+6]!
    i := i + 7
    let mut path := #[]
    for _ in [:p] do
      path := path.push (ns[a[i]!]!, a[i+1]!)
      i := i + 2
    let keep := a.extract i (i+k)
    i := i + k
    let decl := Declaration.defnDecl {
      name, type, value, levelParams := [], safety := .safe, all := [name], hints := .abbrev }
    let rules := m.getD n #[]
    m := m.insert n (rules.push {decl, arity, path := path.toList, keep})
  return m

private def replace? (x : Expr) : Option Expr := Id.run do
  let .proj .. := x | return none
  let mut path := []
  let mut z := x
  while let .proj s i b := z do
    path := (s, i) :: path
    z := b
  let .const n [] := z.getAppFn | return none
  let some rules := table[n]? | return none
  let args := z.getAppArgs
  for r in rules do
    if r.arity == args.size && r.path == path then
      let f := mkConst r.decl.getNames.head!
      return some (mkAppN f (r.keep.map fun j => args[j]!))
  return none

private def change (x : Expr) : CoreM Expr := do
  if !x.getUsedConstants.any table.contains then return x
  Core.transform x (pre := fun t => return .continue (replace? t))

def apply (add : Declaration → CoreM Unit) (d : Declaration) : CoreM Unit := do
  if let some (t,v) := Recipes.parts d then
    add (Recipes.put d (← change t) (← change v))
  else
    add d
  if let some rules := table[d.getNames.head!]? then
    for r in rules do add r.decl

end OAI.Fields
