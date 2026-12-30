import OAI.Fold

/-!
Compile the order on four natural numbers to Boolean comparisons. Prove
once that a successful test implies the original condition. Only the
lemma using the definition of the test needs the implication.
-/

open Lean

namespace OAI.FastOrder

-- Only the forward implication is needed to use the result of a test.
theorem falseEqTrue (h : Bool.false = Bool.true) : False :=
  @Eq.rec Bool Bool.false
    (fun b _ => @Bool.rec (fun _ => Prop) True False b) True.intro Bool.true h

theorem both (p q : Prop) (a b : Bool) (x : a = Bool.true → p) (y : b = Bool.true → q)
    (h : @Bool.rec (fun _ => Bool) Bool.false b a = Bool.true) : And p q :=
  @Bool.rec (fun t => (t = Bool.true → p) →
    @Bool.rec (fun _ => Bool) Bool.false b t = Bool.true → And p q)
    (fun _ e => @False.rec (fun _ => And p q) (falseEqTrue e))
    (fun u e => And.intro (u (Eq.refl Bool.true)) (y e)) a x h

theorem either (p q : Prop) (a b : Bool) (x : a = Bool.true → p) (y : b = Bool.true → q)
    (h : @Bool.rec (fun _ => Bool) b Bool.true a = Bool.true) : Or p q :=
  @Bool.rec (fun t => (t = Bool.true → p) →
    @Bool.rec (fun _ => Bool) b Bool.true t = Bool.true → Or p q)
    (fun _ e => Or.inr (y e)) (fun u _ => Or.inl (u (Eq.refl Bool.true))) a x h

end OAI.FastOrder

namespace OAI.FastOrder
open OAI.VerifiedFold

def original : Name := .str (x 23617) "original"
def sound : Name := .str (x 23617) "sound"
def eqTrue (v : Expr) := equ .one (mkConst ``Bool) v (mkConst ``Bool.true)

/-- Return a test and a proof that its success implies the given proposition. -/
partial def compileTest (p : Expr) : Except String (Expr × Expr) := do
  let n := p.getAppFn
  let b := p.appArg!
  let a := p.appFn!.appArg!
  if n.isConstOf ``And || n.isConstOf ``Or then
    let (u,s) ← compileTest a
    let (v,t) ← compileTest b
    let both := n.isConstOf ``And
    let op := if both then `OAI.FastOrder.both else `OAI.FastOrder.either
    let f := if both then mkConst ``Bool.false else v
    let g := if both then v else mkConst ``Bool.true
    let motive := mkLambda .anonymous .default (mkConst ``Bool) (mkConst ``Bool)
    return (mkApp4 (mkConst ``Bool.rec [.one]) motive f g u,
      mkAppN (mkConst op) #[a,b,u,v,s,t])
  if p.isAppOfArity ``Eq 3 && p.getAppArgs[0]! == mkConst ``Nat then
    return (mkApp2 (mkConst ``Nat.beq) a b,mkApp2 (mkConst (x 142)) a b)
  if n.isConstOf ``Nat.le || n.isConstOf (x 156) then
    let u := if n.isConstOf ``Nat.le then a else mkApp (mkConst ``Nat.succ) a
    return (mkApp2 (mkConst ``Nat.ble) u b,mkApp2 (mkConst (x 268)) u b)
  throw s!"unexpected comparison {p}"

def order (d : Declaration) : Except String (Array Declaration) := do
  let .defnDecl r := d | throw "expected the order definition"
  let a := hole 991
  let b := hole 992
  let h := hole 993
  let ty := mkConst (x 23606)
  let vs := #[(a,ty),(b,ty)]
  let mut t := r.value.beta #[a,b]
  while t.isLet do t := t.letBody!.instantiate1 t.letValue!
  unless t.isAppOfArity (x 110) 2 do throw s!"expected a decision {t}"
  let p := t.appFn!.appArg!
  let (test,proof) ← compileTest p
  let slow := defn original r.type r.value
  let fast := Declaration.defnDecl {r with value:=close vs test}
  let params := vs.push (h,eqTrue (mkApp2 (mkConst r.name) a b))
  let result := eqTrue (mkApp2 (mkConst original) a b)
  let body := mkApp3 (mkConst (x 793)) p t.appArg! (mkApp proof h)
  let check := defn sound (pi params result) (close params body)
  return #[slow,fast,check]

def consume (d : Declaration) : Except String Declaration := do
  let .defnDecl r := d | throw "expected the order lemma"
  let a := hole 991
  let b := hole 992
  let h := hole 993
  let ty := mkConst (x 23606)
  let vs := #[(a,ty),(b,ty),(h,eqTrue (mkApp2 (mkConst (x 23617)) b a))]
  let old := r.value.replace fun e =>
    if e.isConstOf (x 23617) then some (mkConst original) else none
  let before := mkApp3 (mkConst sound) b a h
  return .defnDecl {r with value:=close vs (old.beta #[a,b,before])}


def add (d : Declaration) : CoreM Unit := do
  let n := d.getNames.head!
  if n == x 23617 then
    match order d with
    | .ok ds => for v in ds do addDecl v
    | .error msg => throwError msg
  else if n == x 23630 then
    match consume d with
    | .ok v => addDecl v
    | .error msg => throwError msg
  else
    VerifiedFold.add d

end OAI.FastOrder
