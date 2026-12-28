import Lean
import OAI.Data.Sequence

/-!
# Proof recipes

First come the positions and names of new helper definitions. A helper is built from
a closed type and value. For each ordinary edit, the declaration number determines
which earlier type and value to read before reconstructing their replacements.
Numbers in the dictionary refer to terms already present in this declaration. In left-to-right
postorder an application, for example, follows its function and argument. New expressions
are appended in this order as well. A reference to the two resulting expressions follows.
The file stores neither the elaborator state nor the result of any check.
-/
open Lean
namespace OAI.Recipes

/-- A recipe changes only a declaration's type and body. -/
def parts : Declaration → Option (Expr × Expr)
  | .defnDecl d => some (d.type, d.value)
  | .thmDecl d => some (d.type, d.value)
  | .opaqueDecl d => some (d.type, d.value)
  | _ => none

def put (d : Declaration) (t v : Expr) : Declaration := match d with
  | .defnDecl a => .defnDecl { a with type := t, value := v }
  | .thmDecl a => .thmDecl { a with type := t, value := v }
  | .opaqueDecl a => .opaqueDecl { a with type := t, value := v }
  | _ => d

/-- Index all exact subterms of this type and value, children before parents.
    Matching includes binder names and annotations. No numerical hash is a term identifier. -/
structure Book where
  terms : Array Expr := #[]
  index : ExprStructMap Nat := {}
  deriving Inhabited

def Book.includeTerm (b : Book) (e : Expr) : Book :=
  let idx := b.index.insert e b.terms.size
  ⟨b.terms.push e, idx⟩

partial def visit (b : Book) (e : Expr) : Book := Id.run do
  if b.index.contains e then return b
  let b := match e with
    | .app x y | .lam _ x y _ | .forallE _ x y _ => visit (visit b x) y
    | .letE _ t v x _ => visit (visit (visit b t) v) x
    | .proj _ _ x | .mdata _ x => visit b x
    | _ => b
  return b.includeTerm e

def number (t v : Expr) : Book := visit (visit {} t) v

/-- One byte per seven data bits. Bit seven marks a continuation. -/
def readNat (data : ByteArray) : StateM Nat Nat := do
  let mut n := 0
  let mut shift := 0
  for _ in [:8] do
    let i ← get
    let a := data[i]!.toNat
    set (i + 1)
    n := n + ((a % 128) <<< shift)
    if a < 128 then break
    shift := shift + 7
  return n

/-- The symbol table is made from the names of the original declarations.
    It also includes the most common universe instances of equality. -/
def symbols (ds : Array Declaration) : Array Expr := Id.run do
  let mut xs := #[mkSort .zero, mkSort (.succ .zero)]
  for i in [:5] do
    let l := List.range i |>.foldl (fun l _ => Level.succ l) Level.zero
    for n in [`Eq, `Eq.refl, `Eq.symm, `Eq.trans] do xs := xs.push (mkConst n [l])
  for n in [`And, `Subtype, `Prod, `PProd, `Exists, `Iff, `PSigma, `Fin,
      `Decidable, `Nat, `Nat.le] do
    xs := xs.push (mkConst n)
  xs := xs.push (mkSort (.succ (.succ .zero)))
  for d in ds do
    for n in d.getNames do xs := xs.push (mkConst n)
  -- Primitive arithmetic may occur in the type or body of a new helper.
  for n in [`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod,
      `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight] do
    xs := xs.push (mkConst n)
  for n in [`False, `Or, `True, `Bool, `Bool.true, `Bool.false, `Nat.zero, `Nat.succ,
      `Nat.le.refl, `Nat.le.step, `Unit, `String, `propext, `And.intro, `Iff.intro] do
    xs := xs.push (mkConst n)
  for i in [:5] do
    let l := List.range i |>.foldl (fun l _ => Level.succ l) Level.zero
    for n in [`HEq, `HEq.refl, `Subtype, `Nonempty, `Exists, `Classical.choice, `List] do
      xs := xs.push (mkConst n [l])
  xs := xs.push (mkConst `PUnit.unit [Level.succ Level.zero])
  xs := xs.push (mkConst `Nonempty.intro [Level.succ Level.zero])
  return xs

def binderName : Name :=
  .num (.str (.str (.str `a "_@") "_internal") "_hyg") 0

def node (read : StateM Nat Nat) (xs syms : Array Expr) : StateM Nat Expr := do
  let getTerm := do
    let delta ← read
    pure xs[xs.size - 1 - delta]!
  let tag ← read
  match tag with
  | 0 => return mkApp (← getTerm) (← getTerm)
  | 1 => return mkLambda .anonymous .default (← getTerm) (← getTerm)
  | 2 => return mkForall .anonymous .default (← getTerm) (← getTerm)
  | 3 | 4 => return mkLet .anonymous (← getTerm) (← getTerm) (← getTerm) (tag == 4)
  | 5 => return mkBVar (← read)
  | 6 => return syms[← read]!
  | 8 => return mkProj syms[← read]!.constName! (← read) (← getTerm)
  | 7 => return mkRawNatLit (← read)
  | 128 => return mkForall binderName .default (← getTerm) (← getTerm)
  | _ => return mkApp (← getTerm) xs[xs.size - 1 - (tag - 9)]!

/-- Every extra declaration is a closed ordinary definition. Its type and value
    are both read below and its place among the earlier declarations is fixed. -/
structure Header where
  slot : Nat
  name : Name
  hint : ReducibilityHints
  deriving Inhabited

def roots : Array Name := #[`lemma76,`field72,`reuse]

def decode (data : ByteArray) (ds : Array Declaration) :
    StateM Nat (Array Declaration) := do
  let mut syms := symbols ds
  let read := readNat data
  let mut rows : Array Header := #[]
  for _ in [:(← read)] do
    let i ← read
    let n := Name.num roots[← read]! (← read)
    let hint ← read
    let h := if hint==0 then ReducibilityHints.abbrev
      else if hint==1 then .opaque else .regular (hint-2).toUInt32
    syms := syms.push (mkConst n)
    rows := rows.push ⟨i,n,h⟩
  let mut changed := ds
  let mut added := #[]
  for _ in [:(← read)] do
    let i ← read
    let mut xs := #[]
    if i < ds.size then
      let some (t,v) := parts ds[i]! | return #[]
      xs := (number t v).terms
    for _ in [:(← read)] do
      let term ← node read xs syms
      xs := xs.push term
    let a := xs[← read]!
    let b := xs[← read]!
    if i < ds.size then
      changed := changed.set! i (put ds[i]! a b)
    else
      if i != ds.size+added.size || added.size>=rows.size then return #[]
      let h := rows[added.size]!
      let d : Declaration := .defnDecl
        {name:=h.name,type:=a,value:=b,levelParams:=[],safety:=.safe,hints:=h.hint,all:=[h.name]}
      added := added.push d
  if added.size != rows.size then return #[]
  let mut result := #[]
  let mut j := 0
  for i in [:changed.size+added.size] do
    if j<rows.size && rows[j]!.slot==i then
      result := result.push added[j]!
      j := j+1
    else
      if i-j>=changed.size then return #[]
      result := result.push changed[i-j]!
  if j != rows.size then return #[]
  return result

/-- The recipe was written in dependency order. Resolve its indices by declaration name.
The order returned by the reader need not be the order of a traversal of the proof. -/
def inProofOrder (ds : Array Declaration) : CoreM (Array Declaration) := do
  let mut table : Std.HashMap Name Declaration := {}
  for d in ds do
    let n := d.getNames.head!
    if table.contains n then throwError "duplicate declaration {n}"
    table := table.insert n d
  let mut result := #[]
  for row in OAI.Data.sequence.splitOn "\n" do
    for col in row.splitOn " " do
      if col.isEmpty then continue
      let some i := col.toNat? | throwError "invalid entry in the proof order"
      let n := if i == 0 then `fermatLastTheorem
        else Name.num (if i % 2 == 1 then `x else `common) (i / 2)
      let some d := table[n]? | throwError "unknown or repeated declaration {n}"
      table := table.erase n
      result := result.push d
  unless table.isEmpty do throwError "incomplete proof order"
  return result

def replay (data : ByteArray) (ds : Array Declaration) : CoreM (Array Declaration) := do
  let ordered ← inProofOrder ds
  let (result,stop) := decode data ordered 0
  unless stop==data.size && result.size>=ds.size do throwError "incomplete proof recipe"
  return result

end OAI.Recipes
