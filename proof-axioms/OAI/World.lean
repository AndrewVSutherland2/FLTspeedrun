import OAI.Library
import OAI.Plan
import OAI.Proofs

/-!
# Compacting the whole proof, library included

On the board "from the axioms" every declaration that the theorem depends on is
charged, whether it comes from the library or from the project. The command
`compact_world` copies the whole dependency closure of a closed theorem under fresh
names. Only the declarations that the statement itself refers to, and the operations
that the kernel evaluates by name, keep their names.

The copy differs from the original in the following ways.

* Each proof takes one of several forms, made by the passes of `OAI.Proofs`. Which one is
  the shortest depends on the subterms that it shares with other proofs. So `search`
  chooses the forms for the whole closure at once, and `OAI.Plan` records its choices.
* Field functions become primitive projections, and a chain of projections between
  classes becomes the shortest one with the same ends.
* Universe parameters are replaced by the numerals at which the final theorem uses
  them. A declaration used at several levels is copied once for each.
* A lemma is then a closed term. In most places the term itself stands for the lemma:
  equal terms are charged once, and the statement of the lemma is not needed. Lemmas
  that many declarations share keep a name, so that the kernels do not check their
  proofs again and again.

A search lets the kernel check every proof that it chooses and every new declaration. With the
recorded choices the build does not repeat this: the kernels check the export as a whole, and a
mistake in a pass or in a record cannot pass there.
-/

namespace ShortFLT.World
open Lean ShortFLT.Library ShortFLT.Proofs

abbrev Consts := Std.HashMap Name ConstantInfo

/-- All declarations, read from the module data, which carries the proofs of theorems,
with the shorter library proofs in place. -/
def allConsts (env : Environment) : Consts := Id.run do
  let mut all : Consts := {}
  for md in env.header.moduleData do
    for c in md.constants do all := all.insert c.name c
  for (n, c) in env.constants.map₂ do all := all.insert n c
  for (n, m) in shorter do
    if let (some (.thmInfo a), some (.thmInfo b)) := (all[n]?, all[m]?) then
      if sameStatement a.toConstantVal b.toConstantVal then
        let value := rename a.toConstantVal b.toConstantVal b.value
        all := all.insert n (.thmInfo { a with value })
  return all

/-- The statement, and the constants that the kernel knows by name. -/
def roots : List Name :=
  [`FermatLastTheorem, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.gcd,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft,
    `Nat.shiftRight, `Nat.pow, `Nat.log2, `Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind,
    `propext, `Classical.choice, `Quot.sound, `Nat, `String, `List, `Char,
    `String.ofList, `Char.ofNat, `eagerReduce]

/-- The constants that a declaration refers to, with inductive blocks complete. -/
def references (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo v =>
    let recs := v.all.map (Name.str · "rec") ++
      (List.range v.numNested).map fun k => .str v.all.head! s!"rec_{k + 1}"
    return ds ++ v.all.toArray ++ v.ctors.toArray ++ recs.toArray
  | .ctorInfo v => return ds.push v.induct
  | .recInfo v => return ds ++ v.all.toArray
  | _ => return ds

/-- The library lemmas that the passes write into proofs. -/
def targets : List Name :=
  [`Eq.trans, `Eq.symm, `Eq.mpr, `Eq.mp, `Eq.subst, `Eq.substr, `Eq.ndrec, `Eq.ndrec_symm,
    `Iff.mpr, `Iff.mp, `Iff.intro, `Or.elim, `Exists.elim, `Nonempty.elim, `And.left,
    `And.right, `congr, `congrArg, `congrFun', `iff_of_eq, `eq_self, `eq_true, `of_eq_true,
    `Classical.em, `Classical.byCases, `Classical.byContradiction,
    `Classical.indefiniteDescription]

/-- Everything below the given declarations. -/
def closure (all : Consts) (roots : List Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := roots
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    let some c := all[n]? | continue
    seen := seen.insert n
    todo := (references c).toList ++ todo
  return seen

/-! ### Declarations at fixed universe levels -/

/-- The value of a level without parameters. -/
def levelVal : Level → Option Nat
  | .zero => some 0
  | .succ u => (levelVal u).map (· + 1)
  | .max u v => do return max (← levelVal u) (← levelVal v)
  | .imax u v => do
    let b ← levelVal v
    if b == 0 then return 0 else return max (← levelVal u) b
  | _ => none

def normLevel (l : Level) : Level := (levelVal l).elim l Level.ofNat

/-- The name of the copy of a declaration at the given levels. -/
def instName (n : Name) (us : List Level) : Name :=
  if us.isEmpty then `w ++ n
  else us.foldl (fun m u => .num m ((levelVal u).getD 0)) (.str (`w ++ n) "@")

/-- The declaration and the levels behind the name of a copy. For a constructor or a
recursor of a polymorphic type the answer is the type. -/
def decode (m : Name) : Name × List Level :=
  let rec strip (m : Name) (acc : List Level) : Option (Name × List Level) :=
    match m with
    | .num p k => strip p (Level.ofNat k :: acc)
    | .str p "@" => some (p.replacePrefix `w .anonymous, acc)
    | _ => none
  let plain := (m.replacePrefix `w .anonymous, [])
  match strip m [] with
  | some r => r
  | none => match m with
    | .str p _ => (strip p []).getD plain
    | _ => plain

structure Ctx where
  all : Consts
  /-- The declarations that keep their names. -/
  pinned : NameHashSet
  /-- The lemmas that the passes use. They stay as they are, since a pass would replace
  the proof of such a lemma by the lemma itself. -/
  basic : NameHashSet

/-- The copy that a constant refers to. The recursors keep the parameter for the level
of the motive, which comes first. -/
def mapConst (c : Ctx) (n : Name) (us : List Level) : Expr :=
  let us := us.map normLevel
  if c.pinned.contains n then .const n us else
  match c.all[n]? with
  | some (.ctorInfo v) => .const (n.replacePrefix v.induct (instName v.induct us)) []
  | some (.recInfo v) =>
    let ind := n.getPrefix
    let k := us.length - (c.all[v.all.head!]!).levelParams.length
    .const (n.replacePrefix ind (instName ind (us.drop k))) (us.take k)
  | _ => .const (instName n us) []

/-- Replace constants and levels, and drop the annotations for the elaborator in the
types of structure fields and hypotheses. Projections are resolved before. -/
partial def convert (c : Ctx) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (mapConst c n us)
    | .sort u => some (.sort (normLevel u))
    | .mdata _ e => some (convert c e)
    | .app (.app (.const `autoParam _) t) _ => some (convert c t)
    | .app (.app (.const `optParam _) t) _ => some (convert c t)
    | .app (.const `outParam _) t => some (convert c t)
    | _ => none

/-- Give the structure of each primitive projection the name of its copy. The levels
are those in the type of the structure. -/
partial def resolveProjs (c : Ctx) (e : Expr) : CoreM Expr := do
  if (e.find? (·.isProj)).isNone then return e
  let polymorphic := e.find? fun
    | .proj s _ _ => !c.pinned.contains s && ((c.all[s]?.map (·.levelParams)).getD []) != []
    | _ => false
  if polymorphic.isNone then return plain e
  (Meta.transform e (pre := step)).run'
where
  step (e : Expr) : MetaM TransformStep := do
    let .proj s i x := e | return .continue
    if c.pinned.contains s then return .continue
    let ty ← Meta.withTransparency .all <| Meta.whnf (← Meta.inferType x)
    let .const s' us := ty.getAppFn | throwError "no structure behind a projection of {s}"
    unless s' == s do throwError "expected {s}, found {s'}"
    return .continue (some (.proj (instName s (us.map normLevel)) i x))
  plain (e : Expr) : Expr :=
    e.replace fun
      | .proj s i x =>
        some (.proj (if c.pinned.contains s then s else instName s []) i (plain x))
      | _ => none

/-- A copied declaration. The constants in its terms are copies too. An inductive block
is one item, under the name of its first type. -/
structure Item where
  src : ConstantInfo
  type : Expr := default
  value : Expr := default
  block : List InductiveType := []
  deps : Array Name := #[]
  deriving Inhabited

def Item.exprs (i : Item) : List Expr :=
  if i.src.isInductive then i.block.flatMap fun t => t.type :: t.ctors.map (·.type)
  else [i.type, i.value]

def Item.map (i : Item) (f : Expr → Expr) : Item :=
  { i with
    type := f i.type
    value := f i.value
    block := i.block.map fun t =>
      { t with type := f t.type, ctors := t.ctors.map fun k => { k with type := f k.type } } }

structure State where
  items : Std.HashMap Name Item := {}
  /-- The items, each after those it refers to. -/
  order : Array Name := #[]
  deriving Inhabited

/-- The item that contains the copy `m`, with its original and its levels. -/
def itemOf (c : Ctx) (m : Name) : Name × Name × List Level :=
  let (s, us) := decode m
  let first (t : Name) : Name × Name × List Level :=
    let s := match c.all[t]? with
      | some (.inductInfo v) => v.all.head!
      | _ => t
    (instName s us, s, us)
  match c.all[s]? with
  | some (.ctorInfo v) => first v.induct
  | some (.recInfo v) => first v.all.head!
  | _ => first s

/-- The items that the terms of an item refer to. -/
def Item.references (c : Ctx) (i : Item) (self : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut out := #[]
  for e in i.exprs do
    for n in e.getUsedConstants do
      if n.getRoot != `w then continue
      let (k, _, _) := itemOf c n
      if k == self || seen.contains k then continue
      seen := seen.insert k
      out := out.push k
  return out

/-- The declarations with a value below the theorem `src`. -/
def closureValues (c : Ctx) (src : Name) : Array ConstantInfo := Id.run do
  let mut seen : NameHashSet := {}
  let mut out := #[]
  let mut todo := [src]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n || c.pinned.contains n then continue
    let some i := c.all[n]? | continue
    seen := seen.insert n
    if i.hasValue (allowOpaque := true) then out := out.push i
    todo := (references i).toList ++ todo
  return out

/-! ### Tasks -/

section
variable {α β : Type}

/-- Run a computation in a task of its own, with a copy of the current state. -/
def spawn (x : CoreM α) : CoreM (Task (Except Exception α)) := do
  EIO.asTask (x.run' (← read) (← get))

def await (t : Task (Except Exception α)) : CoreM α := do
  match ← IO.wait t with
  | .ok a => return a
  | .error e => throw e

/-- Apply `f` to all elements, in blocks that run in parallel. -/
def parMap [Inhabited β] (xs : Array α) (f : α → CoreM β) (block := 64) : CoreM (Array β) := do
  let mut ts := #[]
  let mut i := 0
  while i < xs.size do
    let part := xs.extract i (i + block)
    ts := ts.push (← spawn (part.mapM f))
    i := i + block
  let mut out := #[]
  for t in ts do out := out ++ (← await t)
  return out

end

/-! ### The copy -/

/-- Copy the declaration `s` at the levels `us`. The functions give the form in which a
type or a value appears in the copy. -/
def makeItem (c : Ctx) (type : Name → Expr → CoreM Expr) (value : ConstantInfo → CoreM Expr)
    (s : Name) (us : List Level) : CoreM Item := do
  let some info := c.all[s]? | throwError "unknown constant {s}"
  let inst (e : Expr) : CoreM Expr := do
    return convert c (← resolveProjs c (e.instantiateLevelParams info.levelParams us))
  let item : Item ← match info with
    | .inductInfo v =>
      let block ← v.all.mapM fun n => do
        let some (ConstantInfo.inductInfo t) := c.all[n]? | throwError "no inductive type {n}"
        let ctors ← t.ctors.mapM fun k => do
          return { name := k.replacePrefix t.name (instName t.name us)
                   type := ← inst (← type v.name c.all[k]!.type) }
        return { name := instName t.name us, type := ← inst (← type v.name t.type), ctors }
      pure { src := info, block }
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      pure { src := info, type := ← inst (← type s info.type)
             value := ← inst (← value info) }
    | _ => throwError "unexpected declaration {s}"
  let item := item.map ShareCommon.shareCommon'
  return { item with deps := item.references c (instName s us) }

/-- Copy everything that the item `root` depends on. -/
def copyAll (c : Ctx) (type : Name → Expr → CoreM Expr) (value : ConstantInfo → CoreM Expr)
    (root : Name) : CoreM State := do
  let mut items : Std.HashMap Name Item := {}
  let mut seen : NameHashSet := .insert {} root
  let mut front := #[root]
  while !front.isEmpty do
    let made ← parMap (block := 16) front fun m => do
      let (_, s, us) := itemOf c m
      makeItem c type value s us
    let mut next := #[]
    for m in front, i in made do
      items := items.insert m i
      for d in i.deps do
        unless seen.contains d do
          seen := seen.insert d
          next := next.push d
    front := next
  -- Put every item after those it refers to.
  let mut order := #[]
  let mut opened : NameHashSet := {}
  let mut todo := [(root, false)]
  while let (m, post) :: rest := todo do
    todo := rest
    if post then
      order := order.push m
      continue
    if opened.contains m then continue
    opened := opened.insert m
    todo := items[m]!.deps.foldl (init := (m, true) :: todo) fun t d =>
      if opened.contains d then t else (d, false) :: t
  return { items, order }

/-- The place of every declaration below `src` in an order that respects dependence. -/
def ranks (c : Ctx) (src : Name) : Std.HashMap Name Nat := Id.run do
  let mut seen : NameHashSet := {}
  let mut rank : Std.HashMap Name Nat := {}
  let mut todo := [(src, false)]
  while let (n, post) :: rest := todo do
    todo := rest
    if post then
      rank := rank.insert n rank.size
      continue
    if seen.contains n then continue
    let some i := c.all[n]? | continue
    seen := seen.insert n
    todo := (references i).foldl (init := (n, true) :: todo) fun t d =>
      if seen.contains d then t else (d, false) :: t
  return rank

/-! ### Steps that hold by definition -/

/-- Whether a proof of an equation or an equivalence shows two sides that are equal by
definition, judging by its form. `lemmas` are the theorems known to be of this kind. -/
partial def definitional (lemmas : NameHashSet) (h : Expr) : Bool :=
  let h := h.consumeMData
  if h.approxDepth > 60 then false else
  let k := h.getAppNumArgs
  let last := if h.isApp then h.appArg! else h
  let arg (i : Nat) := definitional lemmas (h.getArg! i)
  match h.getAppFn, k with
  | .const ``Eq.refl _, _ | .const ``rfl _, _ | .const ``Iff.refl _, _ | .const ``Iff.rfl _, _
  | .const ``HEq.refl _, _ => true
  | .const ``congrArg _, 6 | .const ``Eq.symm _, 4 | .const ``Iff.symm _, 3
  | .const ``propext _, 3 | .const ``iff_of_eq _, 3 | .const ``Eq.to_iff _, 3
  | .const ``id _, 2 => definitional lemmas last
  | .const ``congrFun' _, 6 | .const ``congrFun _, 6 => arg 4
  | .const ``congr _, 8 => arg 6 && arg 7
  | .const ``Eq.trans _, 6 | .const ``implies_congr _, 6 => arg 4 && arg 5
  | .const ``Iff.trans _, 5 => arg 3 && arg 4
  | .const ``funext _, 5 | .const ``forall_congr _, 4 =>
    last.isLambda && definitional lemmas last.bindingBody!
  | .const n _, _ => lemmas.contains n
  | _, _ => false

/-- The theorems whose proof is of this kind. -/
def definitionalLemmas (infos : Array ConstantInfo) : NameHashSet := Id.run do
  let mut found : NameHashSet := {}
  -- A lemma may rest on others. These come later in the list.
  for _ in [:2] do
    for i in infos.reverse do
      let .thmInfo a := i | continue
      let mut v := a.value
      while v.isLambda do v := v.bindingBody!
      if definitional found v then found := found.insert a.name
  return found

/-- Leave out the steps between propositions or terms that are equal by definition. The
kernel sees this when it compares the types. -/
def dropDefinitional (lemmas : NameHashSet) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    let .const n _ := t.getAppFn | return .done t
    let args := t.getAppArgs
    -- The arguments from `i` on, applied to those after the `k`-th.
    let rest (i k : Nat) := TransformStep.done (mkAppRange args[i]! k args.size args)
    let holds (i : Nat) := i < args.size && definitional lemmas args[i]!
    match n with
    | ``Eq.mpr | ``Eq.mp | ``cast | ``Iff.mp | ``Iff.mpr =>
      return if args.size ≥ 4 && holds 2 then rest 3 4 else .done t
    | ``Eq.subst | ``Eq.substr =>
      return if args.size ≥ 6 && holds 4 then rest 5 6 else .done t
    | ``Eq.ndrec | ``Eq.rec =>
      return if args.size ≥ 6 && holds 5 then rest 3 6 else .done t
    | ``Eq.trans =>
      if args.size == 6 then
        if holds 4 then return .done args[5]!
        if holds 5 then return .done args[4]!
      return .done t
    | ``Iff.trans =>
      if args.size == 5 then
        if holds 3 then return .done args[4]!
        if holds 4 then return .done args[3]!
      return .done t
    | _ => return .done t)

/-! ### Instances

An instance argument is often a chain of projections from one class to the next, such as
the addition of a field seen through its ring, additive group and semigroup. There are
many such chains with the same ends, and the tactics leave all of them in the proofs. We
write every chain as the shortest path between its ends. -/

/-- A constant that makes an instance of the class `target` from one of `source`. Its
parameters are those of the source and the instance. -/
structure Step where
  name : Name
  source : Name
  target : Name
  params : Nat
  deriving Inhabited

abbrev Path := List Step

structure Hierarchy where
  steps : Std.HashMap Name Step := {}
  /-- The steps from a class, the most common ones first. -/
  up : Std.HashMap Name (Array Step) := {}

/-- Read a constant as a step of the hierarchy. -/
def step? (env : Environment) (i : ConstantInfo) : Option Step := do
  guard (i.isDefinition && (env.isProjectionFn i.name || Meta.isInstanceCore env i.name))
  let mut t := i.type
  let mut k := 0
  let mut last := t
  while t.isForall do
    last := t.bindingDomain!
    t := t.bindingBody!
    k := k + 1
  let .const target _ := t.getAppFn | none
  let .const source us := last.getAppFn | none
  guard (k > 0 && isClass env target && isClass env source && source != target)
  guard (us == i.levelParams.map Level.param && last.getAppNumArgs == k - 1)
  -- A type that mentions the instance itself, as in the action of a field on itself,
  -- would contain chains that begin at the same place.
  guard (!t.hasLooseBVar 0)
  for j in [:k - 1] do guard (last.getArg! j == .bvar (k - 2 - j))
  return { name := i.name, source, target, params := k - 1 }

def hierarchy (env : Environment) (infos : Array ConstantInfo) : Hierarchy := Id.run do
  let mut steps : Std.HashMap Name Step := {}
  let mut count : Std.HashMap Name Nat := {}
  for i in infos do
    if let some s := step? env i then steps := steps.insert i.name s
  for i in infos do
    for n in references i do
      if steps.contains n then count := count.insert n (count.getD n 0 + 1)
  let mut up : Std.HashMap Name (Array Step) := {}
  let order := steps.toArray.map (·.2) |>.qsort fun a b =>
    let (x, y) := (count.getD a.name 0, count.getD b.name 0)
    x > y || x == y && a.name.quickLt b.name
  for s in order do up := up.insert s.source ((up.getD s.source #[]).push s)
  return { steps, up }

/-- The shortest path between two classes. -/
def Hierarchy.path? (h : Hierarchy) (a b : Name) : Option Path := Id.run do
  let mut seen : NameHashSet := .insert {} a
  let mut front : Array (Name × Path) := #[(a, [])]
  while !front.isEmpty do
    let mut next := #[]
    for (c, p) in front do
      for s in h.up.getD c #[] do
        if seen.contains s.target then continue
        let q := s :: p
        if s.target == b then return some q.reverse
        seen := seen.insert s.target
        next := next.push (s.target, q)
    front := next
  return none

structure Chains where
  all : Consts
  h : Hierarchy
  paths : IO.Ref (Std.HashMap (Name × Name) (Option Path))
  rank : Std.HashMap Name Nat

/-- The class arguments and the levels of the instance that a step yields. -/
def Chains.result (c : Chains) (s : Step) (us : List Level) (args : Array Expr) :
    List Level × Array Expr :=
  let i := c.all[s.name]!
  let t := (i.type.instantiateLevelParams i.levelParams us)
  let rec body (k : Nat) (t : Expr) : Expr :=
    match k with
    | 0 => t
    | k + 1 => body k t.bindingBody!
  let t := (body (s.params + 1) t).instantiateRev args
  (t.getAppFn.constLevels!, t.getAppArgs)

/-- Replace a chain of steps at the root of `e`. The arguments are in order already, so
the terms that turn up in the types of the steps need this at their root only. -/
partial def Chains.shorten (c : Chains) (limit : Nat) (e : Expr) : CoreM Expr := do
  let .const n us := e.getAppFn | return e
  let some top := c.h.steps[n]? | return e
  unless e.getAppNumArgs == top.params + 1 do return e
  -- Walk down to the instance at which the chain begins.
  let mut old : Path := [top]
  let mut base := e.appArg!
  let mut levels := us
  let mut args := e.getAppArgs.pop
  while true do
    let .const m vs := base.getAppFn | break
    let some s := c.h.steps[m]? | break
    unless base.getAppNumArgs == s.params + 1 do break
    old := s :: old
    levels := vs
    args := base.getAppArgs.pop
    base := base.appArg!
  let ends := (old.head!.source, top.target)
  let new? ← match (← c.paths.get)[ends]? with
    | some p => pure p
    | none => do
      let p := c.h.path? ends.1 ends.2
      c.paths.modify (·.insert ends p)
      pure p
  let some new := new? | return e
  if new.map (·.name) == old.map (·.name) then return e
  -- A declaration cannot refer to one that is built on it.
  unless new.all fun s => c.rank.getD s.name 0 < limit do return e
  let mut cur := base
  for s in new do
    unless args.size == s.params do return e
    let all := args.push cur
    cur := mkAppN (.const s.name levels) all
    let (vs, as) := c.result s levels all
    levels := vs
    args ← as.mapM (c.shorten limit)
  -- Two paths can end in the same class for different types.
  let (vs, as) := c.result top us e.getAppArgs
  if vs == levels && (← as.mapM (c.shorten limit)) == args then return cur else return e

/-- Shorten all chains in a term of the declaration `n`. -/
def Chains.normalize (c : Chains) (n : Name) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => return .done (← c.shorten (c.rank.getD n 1000000000) t))

/-! ### The passes on one value -/

/-- Check a declaration in a thread of its own, where the counter of the kernel starts at
zero, so that the limit on its work is exact. Also returns the work. -/
def kernelCheck (d : Unit → Declaration) (limit : Nat) : CoreM (Bool × Nat) := do
  let env ← getEnv
  let t ← IO.asTask (prio := .dedicated) do
    let start ← IO.getNumHeartbeats
    let ok := (env.addDeclCore limit.toUSize 4096 (d ()) none).isOk
    let work := (← IO.getNumHeartbeats) - start
    return (ok, work)
  IO.ofExcept (← IO.wait t)

/-- The work that the kernel should need at most for a declaration with `size` nodes. -/
def fairWork (size : Nat) : Nat := 100000000 + 100 * size

/-- A bound on the work for a single declaration. -/
def maxWork : Nat := 2000000000

/-- What the kernel says about the simplified proofs. -/
structure Verdicts where
  /-- Theorems whose old proof stays. -/
  rejected : IO.Ref NameHashSet
  /-- Theorems whose proof takes much work to check. They keep a name. -/
  heavy : IO.Ref NameHashSet

/-- The number of the first of the candidates that the kernel accepts as a proof of the theorem
with moderate effort. Some proofs rely on an order of comparison that a pass may change. If no
candidate is accepted then the old proof stays, and the answer is `none`. -/
def checked (info : ConstantInfo) (candidates : List (Nat × CoreM Expr)) (r : Verdicts) :
    CoreM (Option Nat) := do
  let .thmInfo a := info | return candidates.head!.1
  let check (v : Expr) (limit : Nat) := kernelCheck (fun _ => .thmDecl
    { a with name := `candidate, all := [`candidate], value := v }) limit
  let mut last := (0, a.value)
  for (k, x) in candidates do
    let v ← x
    last := (k, v)
    let fair := fairWork (← weight v)
    let (ok, work) ← check v fair
    if ok && work ≤ 2 * fair then
      if work > 1000000 then r.heavy.modify (·.insert info.name)
      return k
  -- Some proofs, by computation for example, take much work in any form.
  r.heavy.modify (·.insert info.name)
  let (_, work) ← check a.value maxWork
  if (← check last.2 (work + work / 2)).1 then return last.1
  r.rejected.modify (·.insert info.name)
  return none

/-- The p-adic constructions, where local names make the kernel's comparison of
typeclass arguments expensive. -/
def isJets (n : Name) : Bool := (`OAI.NumberTheory.Beal.Jets).isPrefixOf (privateToUserName n)

/-- Whether a declaration comes from the project. -/
def isOurs (n : Name) : Bool := (`OAI).isPrefixOf (privateToUserName n)

/-- What an earlier search over the whole closure found. Without it, `compact` searches. -/
structure Plan where
  /-- A letter for the form of each value, or `!` where the kernel accepts the old proof only. -/
  forms : Array Char := #[]
  /-- The comparisons that succeed, for the values where they matter. -/
  drops : Std.HashMap Nat (Array Nat) := {}
  /-- Theorems whose proof takes much work to check. They keep a name. -/
  heavy : NameHashSet := {}
  /-- Items in which all lemmas keep a name, because the kernel needs much work otherwise. -/
  split : NameHashSet := {}

/-- Form `k` of a value, for `k` from 1 to 8. Each form is made from earlier ones, which are
kept in `done`. Form 0 is what they start from. -/
partial def form (jets data : Bool) (done : IO.Ref (Std.HashMap Nat Expr)) (k : Nat) :
    CoreM Expr := do
  if let some e := (← done.get)[k]? then return e
  let a := form jets data done
  let opened (e : Expr) : CoreM Expr := if e.approxDepth ≤ 700 then openBlocks e else pure e
  let e ← match k with
    | 1 => do clean (← a 0)
    | 2 => do reduce (← a 1) true
    | 3 => do opened (← a 2)
    | 4 => do packProof (← a 3)
    | 5 => do unifyAll (← a 4)
    | 6 => do
      let e ← smaller (← a 1) (← a 2)
      packProof (← smaller e (← opened e))
    | 7 => do unifyAll (← a 6)
    | _ => do
      let e ← a (if data then 2 else 7)
      if jets || e.approxDepth > 700 then pure e else (shareTheorem e).run'
  done.modify (·.insert k e)
  return e

/-- The proof from which the forms are made: as it is, without the steps that hold by definition
judging by their form, or without all steps that hold by computation. The numbers of the
comparisons that succeed are known, or `found` receives them. -/
def dropped (rfls : NameHashSet) (v : Expr) (level : Nat) (known : Option (Array Nat))
    (found : IO.Ref (Array Nat)) : CoreM Expr := do
  if level == 0 then return v
  let v ← dropDefinitional rfls v
  if level == 1 then return v
  try (dropSteps v known found).run' catch _ => return v

/-- The forms of a proof are numbered `9 * level + k`. -/
def formOf (rfls : NameHashSet) (info : ConstantInfo) (k : Nat) (known : Option (Array Nat)) :
    CoreM Expr := do
  let some v := info.value? (allowOpaque := true) | throwError "no value: {info.name}"
  if k == 0 then return v
  let v ← dropped rfls v (k / 9) known (← IO.mkRef #[])
  form (isJets info.name) info.isDefinition (← IO.mkRef (.insert {} 0 v)) (k % 9)

/-- Whether the passes leave a value alone. -/
def plain (c : Ctx) (info : ConstantInfo) : Bool :=
  c.basic.contains info.name || (`ShortFLT.Proofs).isPrefixOf info.name ||
    !(info.isTheorem || info.isDefinition) ||
    -- The lemmas on their large recursions check for one form of these definitions only.
    info.isDefinition && (`Lean).isPrefixOf info.name

/-- The numbers of all forms, with the terms, and the comparisons that succeed. -/
def allForms (c : Ctx) (rfls : NameHashSet) (info : ConstantInfo) :
    CoreM (Array (Nat × Expr) × Array Nat) := do
  let some v := info.value? (allowOpaque := true) | throwError "no value: {info.name}"
  let found ← IO.mkRef #[]
  let mut out := #[(0, v)]
  if plain c info then return (out, #[])
  let jets := isJets info.name
  for level in [0:if info.isTheorem then 3 else 1] do
    let v ← dropped rfls v level none found
    let done ← IO.mkRef (.insert {} 0 v)
    if level > 0 then out := out.push (9 * level, v)
    for k in (if info.isTheorem then [1, 2, 3, 4, 5, 6, 7, 8] else [1, 2, 8]) do
      let e ← form jets info.isDefinition done k
      unless out.any (·.2 == e) do out := out.push (9 * level + k, e)
  return (out, ← found.get)

/-- Terms in which each distinct subterm occurs once, with the number of its parents. -/
structure Dag where
  ids : IO.Ref (Std.HashMap UInt64 Nat)
  refs : IO.Ref (Array Nat)
  cost : IO.Ref (Array Nat)
  a : IO.Ref (Array Nat)
  b : IO.Ref (Array Nat)
  c : IO.Ref (Array Nat)
  total : IO.Ref Nat

namespace Dag

@[noinline] def at! (r : IO.Ref (Array Nat)) (i : Nat) : IO Nat := return (← r.get)[i]!
@[noinline] def look (r : IO.Ref (Std.HashMap UInt64 Nat)) (k : UInt64) : IO (Option Nat) :=
  return (← r.get)[k]?
@[noinline] def lookE (r : IO.Ref (Std.HashMap Expr Nat)) (k : Expr) : IO (Option Nat) :=
  return (← r.get)[k]?

def make (g : Dag) (key : UInt64) (cost a b c : Nat) : IO Nat := do
  if let some x := ← look g.ids key then return x
  let x := (← g.refs.get).size
  g.ids.modify (·.insert key x)
  g.refs.modify (·.push 0)
  g.cost.modify (·.push cost)
  g.a.modify (·.push a)
  g.b.modify (·.push b)
  g.c.modify (·.push c)
  return x

partial def ofExpr (g : Dag) (memo : IO.Ref (Std.HashMap Expr Nat)) (e : Expr) : IO Nat := do
  match e with
  | .bvar i => g.make (mixHash 1 (hash i)) 5 0 0 0
  | .const n us => g.make (mixHash (mixHash 2 (hash n)) (hash us)) (9 + 4 * us.length) 0 0 0
  | .sort u => g.make (mixHash 3 (hash u)) 5 0 0 0
  | .lit l => g.make (mixHash 4 (hash l)) 11 0 0 0
  | .mdata _ e => ofExpr g memo e
  | _ =>
    if let some x := ← lookE memo e then return x
    let node (k : UInt64) (cost a b c : Nat) : IO Nat :=
      g.make (mixHash (mixHash (mixHash k (hash a)) (hash b)) (hash c)) cost a b c
    let x ← match e with
      | .app f x => node 5 9 (← ofExpr g memo f) (← ofExpr g memo x) 0
      | .lam _ t b _ => node 6 9 (← ofExpr g memo t) (← ofExpr g memo b) 0
      | .forallE _ t b _ => node 7 9 (← ofExpr g memo t) (← ofExpr g memo b) 0
      | .letE _ t v b _ => node 8 13 (← ofExpr g memo t) (← ofExpr g memo v) (← ofExpr g memo b)
      | .proj s i x => do
        let x ← ofExpr g memo x
        g.make (mixHash (mixHash (mixHash 9 (hash s)) (hash i)) (hash x)) 13 x 0 0
      | _ => pure 0
    memo.modify (·.insert e x)
    return x

partial def inc (g : Dag) (x : Nat) : IO Unit := do
  if x == 0 then return
  let r ← at! g.refs x
  g.refs.modify (·.set! x (r + 1))
  if r == 0 then
    let k ← at! g.cost x
    g.total.modify (· + k)
    let a ← at! g.a x
    let b ← at! g.b x
    let c ← at! g.c x
    inc g a; inc g b; inc g c

partial def dec (g : Dag) (x : Nat) : IO Unit := do
  if x == 0 then return
  let r ← at! g.refs x
  g.refs.modify (·.set! x (r - 1))
  if r == 1 then
    let k ← at! g.cost x
    g.total.modify (· - k)
    let a ← at! g.a x
    let b ← at! g.b x
    let c ← at! g.c x
    dec g a; dec g b; dec g c

end Dag

/-! ### Inlining -/

abbrev Terms := Std.HashMap Name Expr

/-- Put terms in the places of copies. -/
def subst (tab : Terms) (e : Expr) : Expr :=
  e.replace fun
    | .const n _ => tab[n]?
    | _ => none

/-- An item after inlining, and whether its value replaces it in its only caller. -/
abbrev Outcome := Except Exception (Item × Bool)

/-- Expand the lemmas with one caller there, when they are not cited by a definition.
Every item runs in a task that waits for the lemmas to be expanded in it. -/
def inlineSingles (c : Ctx) (w : State) (frozen heavy : NameHashSet) (root : Name) :
    CoreM State := do
  let mut uses : Std.HashMap Name Nat := {}
  let mut data : NameHashSet := {}
  for n in w.order do
    let i := w.items[n]!
    for d in i.deps do
      uses := uses.insert d (uses.getD d 0 + 1)
      if !i.src.isTheorem || frozen.contains i.src.name then data := data.insert d
  let ctx ← read
  let st ← get
  let candidate (n : Name) (i : Item) : Bool :=
    let s := i.src.name
    n != root && uses.getD n 0 == 1 && !frozen.contains s && !heavy.contains s &&
      ((i.src.isTheorem && !data.contains n) ||
        (i.src.isDefinition && isOurs s && !isJets s))
  let step (n : Name) (i : Item) (inner : List (Name × Outcome)) : CoreM (Item × Bool) := do
    let mut tab : Terms := {}
    for (d, r) in inner do
      let (j, single) ← ofExcept (r.mapError fun _ => "inlining failed")
      if single then tab := tab.insert d j.value
    let i := i.map (subst tab)
    let s := i.src.name
    if frozen.contains s then return (i, false)
    let mut v := i.value
    let mut limit := 0
    if i.src.isTheorem then
      limit := 12000
      unless tab.isEmpty do v ← smaller v (← reduce v false)
      unless isJets s do v ← pruneLets v
    else if i.src.isDefinition && isOurs s && !isJets s then
      limit := 800
      if v.approxDepth ≤ 320 then
        unless tab.isEmpty do v ← smaller v (← reduce v false)
        v ← pruneLets v
    let i := { i with value := v }.map ShareCommon.shareCommon'
    let single ← if candidate n i then pure (decide ((← weight v) ≤ limit)) else pure false
    return ({ i with deps := i.references c n }, single)
  let mut tasks : Std.HashMap Name (Task Outcome) := {}
  for n in w.order do
    let i := w.items[n]!
    let ds := i.deps.toList.filter fun d => candidate d w.items[d]!
    let t ← BaseIO.mapTasks (tasks := ds.map (tasks[·]!)) fun rs =>
      ((step n i (ds.zip rs)).run' ctx st).toBaseIO
    tasks := tasks.insert n t
  let mut items : Std.HashMap Name Item := {}
  let mut order := #[]
  for n in w.order do
    let (i, single) ← await tasks[n]!
    if single then continue
    items := items.insert n i
    order := order.push n
  return { items, order }

/-! ### Which declarations keep a name -/

/-- The number of distinct subterms of the type of a lemma that its proof lacks. -/
def statementSize (type value : Expr) : CoreM Nat := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  value.forEach fun t => seen.modify (·.insert t)
  let k ← IO.mkRef 0
  let s ← seen.get
  type.forEach fun t => unless s.contains t do k.modify (· + 1)
  k.get

/-- Whether a definition was generated for pattern matching or structural recursion. -/
def isAuxiliary (n : Name) : Bool :=
  match n with
  | .str p s => s.startsWith "match_" || s == "_f" || s == "casesOn" || s == "recOn" ||
      s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" || s == "brecOn" ||
      s == "below" || s == "go" && p.getString! == "brecOn"
  | .num p _ => isAuxiliary p
  | _ => false

/-- The number of nodes that the kernel may check again for the sake of one byte. -/
def price : Nat := 1000

/-- The largest proof written in place, counted with everything written in place in it. -/
def largest : Nat := 1000000

/-- The largest proof written in place inside a definition. -/
def largestInData : Nat := 100000

/-- The largest one inside a definition for a completed field. There the kernel compares instances
with all their parts, and a statement is easier to read off than the type of a proof. -/
def largestInFields : Nat := 250

/-- Names of the completed fields and of what is built on them. -/
def isDelicate (n : Name) : Bool :=
  let s := n.toString
  ["Padic", "WittVector", "Completion", "AlgebraicClosure", "Jets.", "Valued", "Perfection",
    "PreTilt", "spectral", "Fontaine"].any fun t => (s.splitOn t).length > 1

/-- Whether a definition belongs to a decision procedure. Its functions count their steps down from
a large number, and the kernel must not unroll that when it compares two terms. -/
def isProcedure (n : Name) : Bool :=
  [`Lean, `Int.Internal, `Nat.Internal].any (·.isPrefixOf (privateToUserName n))

/-- The items that stay declarations. A lemma keeps a name when checking its proof again
for every caller would cost much more than its statement, or when the proof is too large
for one declaration. Small definitions with few callers are written in place. -/
def declared (w : State) (frozen heavy : NameHashSet) (root : Name) : CoreM NameHashSet := do
  let sizes ← parMap w.order fun n => do
    let i := w.items[n]!
    let mut s := 0
    for e in i.exprs do s := s + (← weight e)
    return (s, ← if i.src.isTheorem then statementSize i.type i.value else pure 0)
  let mut uses : Std.HashMap Name Nat := {}
  let mut forced : NameHashSet := .insert {} root
  let mut data : NameHashSet := {}
  let mut fields : NameHashSet := {}
  for n in w.order do
    let i := w.items[n]!
    for d in i.deps do
      uses := uses.insert d (uses.getD d 0 + 1)
      unless i.src.isTheorem do
        data := data.insert d
        if isDelicate i.src.name then fields := fields.insert d
      if frozen.contains i.src.name then forced := forced.insert d
    if frozen.contains i.src.name || heavy.contains i.src.name then forced := forced.insert n
  let mut kept : NameHashSet := {}
  let mut size : Std.HashMap Name Nat := {}
  for n in w.order, (own, statement) in sizes do
    let i := w.items[n]!
    let mut s := own
    for d in i.deps do
      unless kept.contains d do s := s + size.getD d 0
    size := size.insert n s
    let u := uses.getD n 0
    let keep := match i.src with
      | .thmInfo _ =>
        -- A name costs about 22 bytes, and a node of the statement 9.
        u > 1 && (u - 1) * s > price * (9 * statement + 22) || s > largest ||
          data.contains n && s > largestInData || fields.contains n && s > largestInFields
      | .defnInfo a =>
        if isAuxiliary a.name then s > 2000
        else if isProcedure a.name then s > 800 || u > 1
        else isDelicate a.name || s > 3000 || u > (if isOurs a.name then 24 else 5)
      | _ => true
    if keep || forced.contains n then kept := kept.insert n
  return kept

/-! ### Assembly -/

/-- An item as a declaration under the given name. -/
def Item.declaration (i : Item) (name : Name) : Declaration :=
  let (type, value) := (i.type, i.value)
  match i.src with
  | .thmInfo a => .thmDecl { a with name, all := [name], levelParams := [], type, value }
  | .defnInfo a => .defnDecl { a with name, all := [name], levelParams := [], type, value }
  | .opaqueInfo a => .opaqueDecl { a with name, all := [name], levelParams := [], type, value }
  | .inductInfo a => .inductDecl [] a.numParams i.block false
  | _ => .quotDecl

/-- Add a declaration that `kernelCheck` has accepted. There is no need for the kernel to
check it a second time. -/
def commit (d : Declaration) : CoreM Unit :=
  withOptions (fun o => warn.sorry.set (debug.skipKernelTC.set o true) false) (addDecl d)

/-- Add the items to the environment, `root` under the name `dest`. The values of the items
that are not `kept` replace them everywhere. When the kernel needs too much work for a
declaration, the lemmas in it get a name after all: their statements are often easier to
compare than the types that the kernel finds for their proofs. These items are in `split`, or
the kernel finds them here if `check` is set. Returns the number of declarations and the items
with named lemmas. -/
def declare (w : State) (kept split : NameHashSet) (check : Bool) (root dest : Name) :
    CoreM (Nat × Array Name) := do
  let mut tab : Terms := {}
  let mut count := 0
  let mut found := #[]
  for n in w.order do
    let i := w.items[n]!
    unless kept.contains n do
      tab := tab.insert n (subst tab i.value)
      continue
    let make (tab : Terms) : Declaration :=
      (i.map (subst tab)).declaration (if n == root then dest else n)
    let (ok, work) ← if check then kernelCheck (fun _ => make tab) maxWork else pure (true, 0)
    let mut good := ok
    if split.contains n || !ok || work > fairWork (← weight (subst tab i.value)) then
      let mut named := tab
      let mut new := 0
      for d in i.deps do
        let some value := tab[d]? | continue
        let j := w.items[d]!
        unless j.src.isTheorem do continue
        -- An earlier attempt may have declared it already.
        unless (← getEnv).contains d do
          let lemma_ := { j with type := subst tab j.type, value }.declaration d
          if check then
            let (true, _) ← kernelCheck (fun _ => lemma_) maxWork | continue
          commit lemma_
        named := named.erase d
        new := new + 1
      let (ok', work') ← if check then kernelCheck (fun _ => make named) maxWork else pure (true, 0)
      if split.contains n || ok' && (!ok || 2 * work' < work) then
        good := true
        tab := named
        count := count + new
        found := found.push n
    unless good do throwError "the kernel does not accept {n}"
    commit (make tab)
    count := count + 1
  return (count, found)

/-- All levels at which the declarations are used in the copy. -/
def levelsOf (c : Ctx) (w : State) : Std.HashMap Name (Array (List Level)) := Id.run do
  let mut r : Std.HashMap Name (Array (List Level)) := {}
  for n in w.order do
    let (_, s, us) := itemOf c n
    r := r.alter s fun a => some ((a.getD #[]).push us)
  return r

def letter (k : Nat) : Char := Char.ofNat (48 + k)

/-- Choose the forms of all values together, such that the closure has the fewest bytes. -/
def search (c : Ctx) (rfls : NameHashSet) (infos : Array ConstantInfo) (root : Name)
    (uniform : Name → Expr → CoreM Expr) : CoreM Plan := do
  -- One form first, to find the levels and the lemmas which keep a name.
  let usual (i : ConstantInfo) : Nat := if plain c i then 0 else if i.isTheorem then 16 else 2
  let first ← parMap infos fun i => do
    return ShareCommon.shareCommon' (← uniform i.name (← formOf rfls i (usual i) none))
  let mut table : Terms := {}
  for i in infos, v in first do table := table.insert i.name v
  let value (table : Terms) (i : ConstantInfo) : CoreM Expr := do
    if let some v := table[i.name]? then return v
    uniform i.name (i.value! (allowOpaque := true))
  let w ← copyAll c uniform (value table) root
  let kept ← declared w {} {} root
  let levels := levelsOf c w
  let g : Dag := { ids := ← IO.mkRef {}, refs := ← IO.mkRef #[0], cost := ← IO.mkRef #[0],
                   a := ← IO.mkRef #[0], b := ← IO.mkRef #[0], c := ← IO.mkRef #[0],
                   total := ← IO.mkRef 0 }
  -- Statements of named lemmas and inductive types do not change.
  for n in w.order do
    let i := w.items[n]!
    let memo ← IO.mkRef {}
    if i.src.isInductive then for e in i.exprs do g.inc (← g.ofExpr memo e)
    else if !i.src.isTheorem || kept.contains n then g.inc (← g.ofExpr memo i.type)
  -- The roots of each form of each value, one for each choice of levels.
  let mut jobs := #[]
  let mut at_ := 0
  while at_ < infos.size do
    let part := infos.extract at_ (at_ + 32)
    at_ := at_ + 32
    jobs := jobs.push (← spawn <| part.mapM fun i => do
      let (fs, found) ← allForms c rfls i
      let us := levels.getD i.name #[]
      let mut out : Array (Nat × Array Expr) := #[]
      for (k, f) in fs do
        let f ← uniform i.name f
        let mut row := #[]
        for u in us do
          let e ← resolveProjs c (f.instantiateLevelParams i.levelParams u)
          row := row.push (ShareCommon.shareCommon' (convert c e))
        out := out.push (k, row)
      return (out, found))
  let mut cands : Array (Array (Nat × Array Nat)) := #[]
  let mut founds : Array (Array Nat) := #[]
  for job in jobs do
    for (rows, found) in ← await job do
      founds := founds.push found
      let memo ← IO.mkRef {}
      let mut out := #[]
      for (k, row) in rows do
        let mut ids := #[]
        for e in row do ids := ids.push (← g.ofExpr memo e)
        out := out.push (k, ids)
      cands := cands.push out
  -- Start with the form that is best by itself.
  let mut choice : Array Nat := #[]
  for rows in cands do
    let mut best := (0, 0)
    for h : j in [:rows.size] do
      if rows[j].2.isEmpty then continue
      let t ← g.total.get
      g.inc rows[j].2[0]!
      let s := (← g.total.get) - t
      g.dec rows[j].2[0]!
      if best.1 == 0 || s < best.1 then best := (s, j)
    choice := choice.push best.2
  for rows in cands, j in choice do
    if h : j < rows.size then for x in rows[j].2 do g.inc x
  for round in [0:6] do
    let before ← g.total.get
    for h : i in [0:cands.size] do
      let rows := cands[i]
      if rows.size ≤ 1 then continue
      let j := choice[i]!
      for x in rows[j]!.2 do g.dec x
      let base ← g.total.get
      let mut best := (0, rows.size)
      for h : m in [:rows.size] do
        for x in rows[m].2 do g.inc x
        let s := (← g.total.get) - base
        for x in rows[m].2 do g.dec x
        if best.2 == rows.size || s < best.1 || s == best.1 && m == j then best := (s, m)
      for x in rows[best.2]!.2 do g.inc x
      if best.2 != j then
        choice := choice.set! i best.2
    if before - (← g.total.get) < 5000 then break
  -- Let the kernel look at the proofs.
  let picks := choice.mapIdx fun i j => (cands[i]!)[j]!.1
  let founds' := founds
  let verdicts : Verdicts := { rejected := ← IO.mkRef {}, heavy := ← IO.mkRef {} }
  let final ← parMap (Array.range infos.size) fun p => do
    let i := infos[p]!
    let k := picks[p]!
    if plain c i then return some 0
    let others := [k, 16, 7].eraseDups
    checked i (others.map fun k => (k, formOf rfls i k (some founds'[p]!))) verdicts
  let mut forms := #[]
  let mut drops : Std.HashMap Nat (Array Nat) := {}
  for h : p in [0:final.size] do
    match final[p] with
    | none => forms := forms.push '!'
    | some k =>
      forms := forms.push (letter k)
      if k ≥ 18 then drops := drops.insert p founds'[p]!
  return { forms, drops, heavy := ← verdicts.heavy.get }

/-- Give the theorem `src` a compact proof under the name `dest`. -/
def compact (src dest : Name) (plan : Plan) (check : Bool) : CoreM Plan := do
  let env ← getEnv
  for (n, m) in shorter do
    unless sameStatement (← getConstInfo n).toConstantVal (← getConstInfo m).toConstantVal do
      throwError "{m} does not have the statement of {n}"
  let all := allConsts env
  let c : Ctx := { all, pinned := closure all roots, basic := closure all targets }
  let infos := closureValues c src
  let rfls := definitionalLemmas infos
  -- Projections of structures become primitive, in statements and definitions as well:
  -- a mixture of both forms makes the kernel unfold what it compares.
  let mut fields : Fields := {}
  for (n, _) in all do
    let some f := env.getProjectionFnInfo? n | continue
    if f.numParams == 0 || isJets n then continue
    let some (.ctorInfo k) := all[f.ctorName]? | continue
    fields := fields.insert n (f.numParams, k.induct, f.i)
  let chains : Chains :=
    { all, h := hierarchy env infos, paths := ← IO.mkRef {}, rank := ranks c src }
  let uniform (fields : Fields) (n : Name) (e : Expr) : CoreM Expr := do
    project fields (← chains.normalize n e)
  let uniform := uniform fields
  let root := instName src ((← getConstInfo src).levelParams.map fun _ => .zero)
  let plan ← if plan.forms.isEmpty then search c rfls infos root uniform else pure plan
  unless plan.forms.size == infos.size do
    throwError "{plan.forms.size} forms for {infos.size} values"
  let values ← parMap (Array.range infos.size) fun p => do
    let i := infos[p]!
    let k := plan.forms[p]!
    let v ← formOf rfls i (if k == '!' then 0 else k.toNat - 48) (some (plan.drops.getD p #[]))
    return ShareCommon.shareCommon' (← uniform i.name v)
  let mut table : Terms := {}
  let mut frozen : NameHashSet := {}
  for i in infos, v in values, k in plan.forms do
    table := table.insert i.name v
    if k == '!' then frozen := frozen.insert i.name
  let value (table : Terms) (i : ConstantInfo) : CoreM Expr := do
    if let some v := table[i.name]? then return v
    -- The passes introduce lemmas that the source does not mention.
    uniform i.name (i.value! (allowOpaque := true))
  let w ← copyAll c uniform (value table) root
  let w ← inlineSingles c w frozen plan.heavy root
  let kept ← declared w frozen plan.heavy root
  let (count, split) ← declare w kept plan.split check root dest
  logInfo m!"Added {count} declarations; {w.order.size - kept.size} more are written in place."
  return { plan with split := split.foldl (·.insert ·) {} }

open Lean.Elab.Command

/-- A plan as text, one line for each part. -/
def Plan.describe (plan : Plan) : List String :=
  let names (s : NameHashSet) := " ".intercalate (s.toList.map toString)
  let drops := (List.range plan.forms.size).filterMap fun p => do
    let d ← plan.drops[p]?
    guard !d.isEmpty
    return s!"{p}:{",".intercalate (d.toList.map toString)}"
  ["forms " ++ String.ofList plan.forms.toList, "drops " ++ " ".intercalate drops,
    "heavy " ++ names plan.heavy, "split " ++ names plan.split]

/-- A name from its text. -/
def readName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun n p =>
    if p.isNat then .num n p.toNat! else .str n (String.ofList (p.toList.filter (!"«»".contains ·)))

/-- The choices recorded in `OAI.Plan`. -/
def recorded : Plan := Id.run do
  let names (l : List String) : NameHashSet :=
    ((String.join l).splitOn " ").foldl (fun s n => s.insert (readName n)) {}
  let mut found : Std.HashMap Nat (Array Nat) := {}
  for s in (String.join Recorded.drops).splitOn " " do
    if let [p, l] := s.splitOn ":" then
      found := found.insert p.toNat! ((l.splitOn ",").map (·.toNat!)).toArray
  return {
    forms := (String.join Recorded.forms).toList.toArray, drops := found
    heavy := names Recorded.heavy, split := names Recorded.split }

open Lean.Elab.Command in
/-- `compact_world a from b` gives the theorem `b` a compact proof under the name `a`, with the
choices in `OAI.Plan`. With `searching` at the end, the command looks for the best choices
instead. With `checking` it only lets the kernel look at the result, to find the declarations
whose lemmas need names. Both log the plan. -/
elab "compact_world " dest:ident " from " src:ident mode:(ppSpace ident)? : command => do
  let f ← resolveGlobalConstNoOverload src
  let mode := (mode.map (·.getId)).getD .anonymous
  unless [.anonymous, `searching, `checking].contains mode do throwError "unknown mode {mode}"
  let start := if mode == `searching then {} else recorded
  let plan ← liftCoreM <|
    compact f ((← getCurrNamespace) ++ dest.getId) start (mode != .anonymous)
  if mode != .anonymous then for s in plan.describe do logInfo s

end ShortFLT.World
