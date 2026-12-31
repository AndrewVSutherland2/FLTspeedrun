import OAI.Shapes

/-!
Store polynomial evaluations with proofs that each field agrees with
the corresponding fold of the original tree. Store the tree and the equality
proofs in a separate field to delay substitution when computing the values.
The list of patterns gives a shared constructor for each frequent subtree.
-/

open Lean
namespace OAI.VerifiedFold
open OAI.Roles (Poly)

-- The numeric suffixes of generated definitions retain their original spelling.
-- The input names and the positions of polynomial arguments come from their types.
def packName := `ClosedFold
def packType := mkConst packName
def ctor := Name.str packName "mk"
def proj (i : Nat) (a : Expr) := Expr.proj packName i a
def field (n : Nat) : Name := .num packName n
def refl (u : Level) (t l : Expr) := mkApp2 (mkConst ``Eq.refl [u]) t l
def defn (n : Name) (t v : Expr) : Declaration :=
  .defnDecl {
    name := n, type := t, value := v, levelParams := [], all := [n], hints := .abbrev
    safety := .safe }

structure Change where
  lev : Level
  ty : Expr
  lhs : Expr
  rhs : Expr
  proof : Expr
deriving Inhabited

-- Rewrite the arguments of a proposition using the supplied equalities.
def liftProof (v : Array Change) (predicate : Array Expr → Expr) (p : Expr) : Expr := Id.run do
  let mut args := v.map Change.lhs
  let mut h := p
  for i in [:v.size] do
    let r := v[i]!
    let a := hole (510+i)
    let z := predicate (args.set! i a)
    args := args.set! i r.rhs
    if !z.containsFVar a.fvarId! then continue
    let eq := equ r.lev r.ty r.lhs a
    let motive := close #[(a,r.ty),(hole (550+i),eq)] z
    h := mkAppN (mkConst ``Eq.rec [.zero,r.lev]) #[r.ty,r.lhs,motive,h,r.rhs,r.proof]
  return h

structure Fold where
  source : Name
  index : Nat
  lev : Level
  inputs : Binders
  bundled : Bool
  fixed : Bool
  args : Binders
  res : Expr
  recfn : Expr
  deriving Inhabited
def evaluatorInput (k : Nat) := Name.num `EvalInput k
def evalCtor (k : Nat) := Name.str (evaluatorInput k) "mk"
def idCode := mkLambda .anonymous .default (mkConst ``Nat) (mkBVar 0)

def Fold.originalArgs (f : Fold) : Array Expr := Id.run do
  if f.fixed then return #[idCode]
  if f.bundled then
    return (Array.range f.inputs.size).map fun i =>
      mkProj (evaluatorInput f.index) i f.args[0]!.1
  return vals f.args
def Fold.atArgs (f : Fold) (g : Expr) (vs : Array Expr) : Expr :=
  if f.fixed then g else if f.bundled then mkApp g (mkAppN (mkConst (evalCtor f.index)) vs)
  else mkAppN g vs
def Fold.environment (f : Fold) : Declaration :=
  let nm := evaluatorInput f.index
  let u := if f.index == 1684 then Level.succ .one else .one
  let ct : Constructor := ⟨evalCtor f.index,pi f.inputs (mkConst nm)⟩
  .inductDecl [] 0 [⟨nm,mkSort u,[ct]⟩] false

def Fold.ty (f : Fold) := pi f.args f.res
def Fold.run (f : Fold) (tree : Expr) :=
  close f.args (mkApp (mkAppN (mkConst f.source) f.originalArgs)
    (tree.liftLooseBVars 0 f.args.size))

def foldOf (poly : Poly) (profile : Nat) (env : Environment) (k : Nat) : Except String Fold := do
  let src := mkConst poly.typeName
  let some i := #[1676,1684,1686].idxOf? k | throw "evaluator label"
  let source := poly.eval[i]!
  let some (.defnInfo r) := env.find? source | throw s!"no evaluator {source}"
  let mut t := r.type
  let mut input := #[]
  for i in [:8] do
    let .forallE _ dom rng _ := t | throw "telescope"
    if dom == src then
      let fixed := k == 1686 && profile &&& 4 != 0
      let bundled := (k == 1676 && profile &&& 1 != 0) || (k == 1684 && profile &&& 2 != 0)
      let args := if fixed then #[] else if bundled then
        #[(hole 161,mkConst (evaluatorInput k))] else input
      let f : Fold := ⟨source,k, if k == 1684 then .succ .one else .one, input,
        bundled,fixed,args,rng,r.value⟩
      let v := r.value.beta f.originalArgs
      unless v.getAppFn.isConstOf (Name.str poly.typeName "rec") && v.getAppNumArgs == 7 do
        throw s!"recursor {k} {v}"
      unless !rng.hasLooseBVars do throw s!"tree-dependent result {k}"
      let res := rng.replaceFVars (vals input) f.originalArgs
      return {f with res,recfn:=v}
    let a := hole (120+i)
    t := rng.instantiate1 a
    input := input.push (a,dom)
  throw "length"

def certificate := Name.str packName "certificate"
def validate := Name.str certificate "mk"
def proofPart (n : Nat) (t : Expr) := proj n t
def original (n : Nat) (t : Expr) := mkProj certificate 0 (proofPart n t)

def cacheTypes (src : Expr) (fs : Array Fold) : Array Declaration := Id.run do
  let raw := hole 0
  let mut params := #[]
  let mut proofs := #[(raw,src)]
  for i in [:fs.size] do
    let f := fs[i]!
    let a := hole (i+1)
    params := params.push (a,f.ty)
    proofs := proofs.push (hole (i+20),equ f.lev f.ty (f.run raw) a)
  let cert := mkAppN (mkConst certificate) (vals params)
  let u := mkSort (.succ .one)
  let ty := pi params u
  let inner := pi (params++proofs) cert
  let inside : Declaration := .inductDecl [] fs.size [⟨certificate,ty,[⟨validate,inner⟩]⟩] false
  let outer := pi (params.push (hole 211,cert)) packType
  return #[inside,.inductDecl [] 0 [⟨packName,u,[⟨ctor,outer⟩]⟩] false]

def alter (fs : Array Fold) (i : Nat) (t : Expr) : Change :=
  let f := fs[i]!
  ⟨f.lev,f.ty,f.run (original fs.size t),proj i t,mkProj certificate (i+1) (proofPart fs.size t)⟩


def deferField (vs : Binders) (e : Expr) : Except String Expr := do
  let f := close vs e
  let args := vals vs
  unless f.beta args == e do throw "failed round trip"
  return mkAppN f args

def builder (poly : Poly) (mode : Nat) (env : Environment) (fs : Array Fold) (k : Nat) :
    Except String Declaration := do
  let src := mkConst poly.typeName
  let name := poly.ctors[k-1670]!
  let some (.ctorInfo r) := env.find? name | throw "constructor"
  let mut t := r.type
  let mut vs := #[]
  let mut sub := #[]
  let mut raw := #[]
  for j in [:4] do
    let .forallE _ dom bod _ := t | break
    let a := hole (60+j)
    vs := vs.push (a,if dom == src then packType else dom)
    if dom == src then sub := sub.push a
    raw := raw.push (if dom == src then original fs.size a else a)
    t := bod
  unless t == src do throw "constructor result"
  let tree := mkAppN (mkConst name) raw
  let mut fields := #[tree]
  let mut proofs := #[]
  for i in [:fs.size] do
    let f := fs[i]!
    let steps := sub.map (alter fs i)
    let action := f.recfn.getAppArgs[k-1669]!
    let compute := fun (ys : Array Expr) =>
      let terms := ys.map fun y => y.beta (vals f.args)
      close f.args (action.beta (raw ++ terms))
    let lhs := f.run tree
    let predicate := fun ys => equ f.lev f.ty lhs (compute ys)
    fields := fields.push (compute (steps.map Change.rhs))
    proofs := proofs.push (liftProof steps predicate (refl f.lev f.ty lhs))
  fields := fields.extract 1 fields.size
  let cert := mkAppN (mkConst validate) (fields ++ #[tree] ++ proofs)
  let cert ← if mode &&& 1 != 0 then deferField vs cert else pure cert
  if mode &&& 2 != 0 then fields ← fields.mapM (deferField vs)
  let body := mkAppN (mkConst ctor) (fields.push cert)

  return defn (field k) (pi vs packType) (close vs body)

def core (poly : Poly) (profile mode : Nat) (env : Environment) (keys : Array Nat) :
    Except String (Array Fold × Array Declaration) := do
  let fs ← keys.mapM (foldOf poly profile env)
  let mut ds := (fs.filter (·.bundled)).map Fold.environment ++
    cacheTypes (mkConst poly.typeName) fs
  for k in [1670:1676] do ds := ds.push (← builder poly mode env fs k)
  return (fs,ds)



def bodyOf (env : Environment) (k : Name) : Except String DefinitionVal := do
  let some (.defnInfo r) := env.find? k | throw s!"absent function {k}"
  return r

def prepared (poly : Poly) (env : Environment) (f : Fold) (k : Nat) :
    Except String Declaration := do
  let src := mkConst poly.typeName
  let some i := #[1682,4549].idxOf? k | throw "test label"
  let r ← bodyOf env poly.checks[i]!
  let map := fun (t : Expr) => t.replace fun a =>
    if a == src then some f.ty
    else if a.isAppOfArity f.source 4 then
      let args := a.getAppArgs
      some (f.atArgs args.back! args.pop)
    else none
  return defn (field k) (map r.type) (map r.value)

structure Gate where
  key : Name
  tag : Name
  positions : Array Nat
  d : Declaration

def gate (poly : Poly) (env : Environment) (fs : Array Fold) (key : Name) : Except String Gate := do
  let src := mkConst poly.typeName
  let some ty := (env.find? key).map ConstantInfo.type | throw s!"theorem {key}"
  let ty := ty.replace fun e =>
    if e.isApp && e.getAppFn.isLambda then some e.headBeta else none
  let some (_,used) := poly.targets[key]? | throw s!"unknown polynomial test {key}"
  let mut t := ty
  let mut bs := #[]
  let mut trees := #[]
  let mut args := #[]
  for j in [:used.back!+1] do
    let .forallE _ dom b _ := t | throw s!"parameter {j}"
    let v := hole (222+j)
    bs := bs.push (v,if dom == src then packType else dom)
    if dom == src then trees := trees.push v
    args := args.push (if dom == src then original fs.size v else v)
    t := b.instantiate1 v
  let mut edits := #[]
  let mut slots := #[]
  for tree in trees do
    for j in [:fs.size] do
      edits := edits.push (alter fs j tree)
      slots := slots.push (hole (420+slots.size))
  let lookup := fun (j : Nat) (a : Expr) =>
    if let some h := trees.idxOf? a then slots[h*fs.size+j]! else fs[j]!.run a
  if let some j := fs.findIdx? (·.index == 1686) then
    t := t.replace fun a =>
      if a.isAppOfArity fs[j]!.source 2 then
        if fs[j]!.fixed && a.appFn!.appArg! != idCode then none
        else some (fs[j]!.atArgs (lookup j a.appArg!) #[a.appFn!.appArg!])
      else none
  if let some j := fs.findIdx? (·.index == 1676) then
    for (code,key,arity) in [(1682,poly.checks[0]!,7),(4549,poly.checks[1]!,9)] do
      t := t.replace fun a =>
        if a.isAppOfArity key arity then
          let p := a.getAppArgs
          let p := p.pop.pop ++ #[lookup j p[arity-2]!,lookup j p[arity-1]!]
          some (mkAppN (mkConst (field code)) p)
        else none
  if let some j := fs.findIdx? (·.index == 1684) then
    for code in poly.wrappers do
      if !t.getUsedConstants.contains code then continue
      let orig ← bodyOf env code
      t := t.replace fun a =>
        if a.isAppOfArity code 4 then
          let b := orig.value.beta a.getAppArgs
          if b.isAppOfArity fs[j]!.source 5 then
            some (fs[j]!.atArgs (lookup j b.appArg!) b.appFn!.getAppArgs)
          else none
        else none
  let pattern := t.replaceFVars trees (trees.map (original fs.size))
  let predicate := fun ys => pattern.replaceFVars slots ys
  let old := mkAppN (mkConst key) args
  let newType := pi bs (predicate (edits.map Change.rhs))
  let newValue := close bs (liftProof edits predicate old)
  let tag := Name.str key "fold"
  return ⟨key,tag,used,defn tag newType newValue⟩

structure Rule where
  name : Name
  shape : Expr
  xs : Binders
  deriving Inhabited

def normalise (ds : Array Declaration) (t : Expr) : Expr := Id.run do
  let mut r := t
  for _ in [:24] do
    let u := r.replace fun a => Id.run do
      if a.isApp && a.getAppFn.isLambda then return some a.headBeta
      if let .proj p k q := a then
        if p == packName then
          if let .const (.num fam j) [] := q.getAppFn then
            if fam == packName && j ≥ 1670 && j ≤ 1675 then
              if let some (.defnDecl d) := ds.find? (fun d => d.getNames.head! == field j) then
                let y := d.value.beta q.getAppArgs
                if y.isAppOf ctor then return y.getAppArgs[k]?
      if a.isAppOfArity ``Nat.rec 4 then
        let args := a.getAppArgs
        if let some n := args[3]!.rawNatLit? then
          if n == 0 then return some args[1]!
          if n < 64 then
            let pred := mkRawNatLit (n-1)
            return some (args[2]!.beta #[pred, mkApp a.appFn! pred])
      if a.isAppOfArity ``Nat.succ 1 then
        if let some i := a.appArg!.rawNatLit? then return some (mkRawNatLit (i+1))
      return none
    if u == r then break
    r := u
  return r

def makeRule (ds : Array Declaration) (size : Nat) (p : Rule) : Declaration := Id.run do
  let old := p.shape
  let mut fields := #[]
  for j in [:size] do
    fields := fields.push (normalise ds (proj j old))
  let body := mkAppN (mkConst ctor) (fields.push (proofPart size old))

  return defn p.name (pi p.xs packType) (close p.xs body)

-- Read a preorder template. Zero is a free subtree, 1 and 2 take a Nat.
-- Codes 3 to 5 are binary, 6 to 11 unary, larger codes constant leaves.
private def bindInput (xs : Binders) (t : Expr) : Expr × Binders :=
  let a := hole (600+xs.size)
  (a,xs.push (a,t))

private partial def part (rule : Array Nat) (index : Nat) (xs : Binders) :
    Expr × Nat × Binders := Id.run do
  let k := rule[index]!
  let next := index+1
  let op := fun i => mkConst (field i)
  if k == 0 then
    let (a,bs) := bindInput xs packType
    return (a,next,bs)
  if k ≥ 16 then
    let (i,n) := if k ≥ 32 then (1670,k-32) else (1671,k-16)
    return (mkApp (op i) (mkRawNatLit n),next,xs)
  if k < 3 then
    let (a,bs) := bindInput xs (mkConst ``Nat)
    return (mkApp (op (k+1669)) a,next,bs)
  if k ≤ 5 then
    let (a,j,bs) := part rule next xs
    let (b,m,cs) := part rule j bs
    return (mkApp2 (op (k+1669)) a b,m,cs)
  let tag := if k==6 then 0 else if k==8 || k==11 then 2 else 1
  let (c,bs) := if k==7 || k==8 then bindInput xs (mkConst ``Nat) else
    (mkRawNatLit (if k==6 then 0 else if k==10 then 3 else 2),xs)
  let (a,j,cs) := part rule next bs
  return (mkApp3 (op 1675) (mkRawNatLit tag) c a,j,cs)

def compileGrammar (spec : Array (Array Nat)) : Array Rule :=
  spec.zipIdx.map fun (v,i) =>
    let (r,j,xs) := part v 0 #[]
    assert! j == v.size
    ⟨.num `Merged i,r,xs⟩

private def rules := compileGrammar #[
    #[4, 0, 1],
    #[4, 2, 1],
    #[3, 3, 0, 0, 0],
    #[4, 1, 1],
    #[5, 1, 1],
    #[7, 1],
    #[4, 2, 0],
    #[6, 0],
    #[3, 1, 0],
    #[4, 1, 0],
    #[8, 0],
    #[5, 0, 1],
    #[5, 1, 0],
    #[3, 1, 1],
    #[3, 0, 1],
    #[4, 2, 2],
    #[3, 0, 2],
    #[6, 1],
    #[7, 0],
    #[5, 2, 1],
    #[8, 1],
    #[3, 1, 2],
    #[5, 3, 0, 0, 3, 0, 0],
    #[4, 4, 2, 1, 0],
    #[3, 0, 4, 2, 0],
    #[6, 2],
    #[5, 0, 4, 2, 1],
    #[8, 2],
    #[4, 4, 1, 1, 1],
    #[4, 4, 2, 1, 1],
    #[5, 2, 0],
    #[3, 0, 4, 1, 1],
    #[3, 0, 4, 1, 0],
    #[5, 1, 2],
    #[3, 0, 4, 2, 1],
    #[5, 4, 2, 1, 0],
    #[3, 0, 4, 0, 0],
    #[5, 4, 1, 1, 0],
    #[3, 2, 1],
    #[16],
    #[4, 4, 1, 1, 0],
    #[5, 0, 2],
    #[4, 0, 4, 17, 1],
    #[3, 3, 0, 1, 1]
  ]

partial def getArgs (p x : Expr) (xs : Array Expr) : Option (Array Expr) := do
  if p.isFVar then return xs.push x
  if p == x then return xs
  let .app f a := p | none
  let .app g b := x | none
  getArgs a b (← getArgs f g xs)

-- Minimize the number of constructors. Break ties by the total argument count.
-- For equal counts, prefer the first matching template to the bare constructor.
private abbrev Covers := Std.HashMap ExprStructEq (Expr × Nat × Nat)

private partial def best (ps : Array Rule) (a : Expr) : StateM Covers (Expr × Nat × Nat) := do
  let key := ExprStructEq.mk a
  if let some r := (← get)[key]? then return r
  let .const (.num p k) [] := a.getAppFn | return (a,0,0)
  if p != packName || k < 1670 || k > 1675 then return (a,0,0)
  let join := fun (head : Expr) (xs : Array Expr) => do
    let mut body := head
    let mut nodes := 1
    let mut args := xs.size
    for x in xs do
      let (e,n,m) ← best ps x
      body := mkApp body e
      nodes := nodes + n
      args := args + m
    return (body,nodes,args)
  let mut out ← join a.getAppFn a.getAppArgs
  let mut base := true
  for r in ps do
    if let some args := getArgs r.shape a #[] then
      if args.size != r.xs.size || r.shape.replaceFVars (vals r.xs) args != a then continue
      let opt ← join (mkConst r.name) args
      let (_,n,m) := opt
      let (_,u,v) := out
      if n < u || (n == u && (m < v || (m == v && base))) then
        base := false
        out := opt
  modify (·.insert key out)
  return out

def merge (ps : Array Rule) (a : Expr) : Expr := ((best ps a).run {}).1.1

-- Convert exactly the six constructors. Any partially open syntax is left alone.
partial def convert? (poly : Poly) (e : Expr) : Option Expr := do
  let .const n [] := e.getAppFn | none
  let some i := poly.ctors.idxOf? n | none
  let k := i + 1670
  let p := e.getAppArgs
  if k ≤ 1671 then
    guard (p.size == 1)
    return mkApp (mkConst (field k)) p[0]!
  if k ≤ 1674 then
    guard (p.size == 2)
    return mkApp2 (mkConst (field k)) (← convert? poly p[0]!) (← convert? poly p[1]!)
  guard (p.size == 3)
  return mkApp3 (mkConst (field k)) p[0]! p[1]! (← convert? poly p[2]!)

structure Edits where
  cache : Std.HashMap ExprStructEq Expr := {}
  eligible : Nat := 0
  applied : Nat := 0
  hits : NameSet := {}
  deriving Inhabited

def gate? (poly : Poly) (rules : Array Rule) (a : Expr) (tag : Name) (ps : Array Nat) :
    Option Expr := do
  let mut out := a.getAppArgs
  for j in ps do out := out.set! j (merge rules (← convert? poly out[j]!))
  return mkAppN (mkConst tag) out

partial def transform (poly : Poly) (rules : Array Rule) (a : Expr) : StateM Edits Expr := do
  let g := poly.targets
  if let some v := (← get).cache[ExprStructEq.mk a]? then return v
  let change := transform poly rules
  let v ← match a with
    | .lam _ t b _ => do pure (a.updateLambdaE! (← change t) (← change b))
    | .forallE _ t b _ => do pure (a.updateForallE! (← change t) (← change b))
    | .app f y => do
      let b := a.updateApp! (← change f) (← change y)
      if let .const n [] := b.getAppFn then
        if let some (k,qs) := g[n]? then
          if b.getAppNumArgs == qs.back!+1 then
            modify fun s => {s with eligible := s.eligible+1}
            if let some z := gate? poly rules b k qs then
              modify fun s => {s with applied := s.applied+1, hits := s.hits.insert n}
              pure z
            else pure b
          else pure b
        else pure b
      else pure b
    | .letE _ t y b bit => do pure (a.updateLet! (← change t) (← change y) (← change b) bit)
    | .proj _ _ t => do pure (a.updateProj! (← change t))
    | _ => pure a
  modify fun s => {s with cache := s.cache.insert (ExprStructEq.mk a) v}
  return v
private def folds : Array Nat := #[1676,1684,1686]
private def timing : Nat := 1

-- The original theorems are checked first. Their versions with stored evaluations
-- are derived by equality induction from the fields proved in each constructor.
private def requireResult {α : Type} (v : Except String α) : CoreM α := do
  match v with
  | .ok a => return a
  | .error m => throwError m

private def prepare (poly : Poly) (k : Name) : CoreM Unit := do
  let env ← getEnv
  let fs ← requireResult (folds.mapM (foldOf poly 5 env))
  unless env.contains packName do
    let (_,ds) ← requireResult (core poly 5 timing env folds)
    for d in ds do addDecl d
    for r in rules do addDecl (makeRule ds fs.size r)
    if let some f := fs.find? (·.index == 1676) then
      for j in [1682,4549] do addDecl (← requireResult (prepared poly env f j))
  let g ← requireResult (gate poly env fs k)
  unless poly.targets[k]? == some (g.tag,g.positions) do
    throwError "unexpected argument order at {k}"
  addDecl g.d

def add (poly : Poly) (d : Declaration) : CoreM Unit := do
  let table := poly.targets
  let k := d.getNames.head!
  if let some (t,v) := OAI.Recipes.parts d then
    if t.getUsedConstants.any table.contains || v.getUsedConstants.any table.contains then
      let (u,s) := (transform poly rules t).run {}
      let (w,_) := (transform poly rules v).run s
      addDecl (OAI.Recipes.put d u w)
    else
      addDecl d
  else
    addDecl d
  if table.contains k then prepare poly k

end OAI.VerifiedFold
