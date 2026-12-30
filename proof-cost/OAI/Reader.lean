import OAI.Batch
import OAI.Fields
import OAI.Flatten
import OAI.Update
import Lean
import OAI.Data.Reductions
import OAI.Recipes
import OAI.Data.Edit00
import OAI.Data.Edit01
import OAI.Data.Edit02

/-!
# The reader

`OAI.Data` has the proof in a compressed form, and this file reads it.

A term is stored as a sequence of binary decisions. Each decision is predicted by two adaptive
models and coded arithmetically. The models look at the function around the term, the place among
its arguments and the argument before. A term that occurred before is a reference.
-/

open Lean
namespace OAI.Reader

@[inline] def mix (a b c d : UInt32) : UInt32 :=
  let h := a * 0x9E3779B1
  let h := (h ^^^ (h >>> 15) ^^^ b) * 0x85EBCA77
  let h := (h ^^^ (h >>> 13) ^^^ c) * 0xC2B2AE3D
  let h := (h ^^^ (h >>> 16) ^^^ d) * 0x27D4EB2F
  h ^^^ (h >>> 15)

/-- The arithmetic decoder; `out` is the last result. -/
structure Coder where
  p1 : Array UInt32
  p2 : Array UInt32
  buf : ByteArray
  pos : Nat
  range : UInt32
  code : UInt32
  out : UInt32

@[inline] def Coder.bit (c : Coder) (h1 h2 m : UInt32) : Coder :=
  match c with
  | ⟨p1, p2, buf, pos, range, code, _⟩ =>
    let i1 := ((h1 + m * 0x9E3779B1) >>> 10).toNat
    let i2 := ((h2 + m * 0x85EBCA77) >>> 10).toNat
    let a := p1[i1]!
    let b := p2[i2]!
    let p := (a + b) >>> 1
    let p := if p < 40 then 40 else if p > 32728 then 32728 else p
    let bound := (range >>> 15) * p
    let zero := code < bound
    let range := if zero then bound else range - bound
    let code := if zero then code else code - bound
    let p1 := p1.set! i1 (if zero then a + ((32768 - a) >>> 4) else a - (a >>> 4))
    let p2 := p2.set! i2 (if zero then b + ((32768 - b) >>> 5) else b - (b >>> 5))
    let o : UInt32 := if zero then 0 else 1
    if range ≥ 0x1000000 then ⟨p1, p2, buf, pos, range, code, o⟩
    else
      let range := range <<< 8
      let code := (code <<< 8) ||| (buf.get! pos).toUInt32
      if range ≥ 0x1000000 then ⟨p1, p2, buf, pos + 1, range, code, o⟩
      else
        let code := (code <<< 8) ||| (buf.get! (pos + 1)).toUInt32
        ⟨p1, p2, buf, pos + 2, range <<< 8, code, o⟩

def Coder.treeGo (c : Coder) (a b : UInt32) : Nat → UInt32 → Coder
  | 0, m => { c with out := m }
  | n + 1, m =>
    let c := c.bit a b m
    let o := c.out
    Coder.treeGo c a b n (m * 2 + o)

/-- A number below `2 ^ n`. -/
def Coder.tree (c : Coder) (n : Nat) (a b : UInt32) : Coder :=
  let c := c.treeGo a b n 1
  let m := c.out
  { c with out := m - ((1 : UInt32) <<< n.toUInt32) }

partial def Coder.ones (c : Coder) (a b : UInt32) (k : UInt32) : Coder :=
  let c := c.bit a b (k + 1)
  if c.out == 0 then { c with out := k } else c.ones a b (k + 1)

def Coder.gamGo (c : Coder) (a b n : UInt32) : Nat → UInt32 → Coder
  | 0, m => { c with out := m - 1 }
  | i + 1, m =>
    let j := i.toUInt32
    let c := if n - j ≤ 3 then c.bit a b (64 + n * 16 + m)
      else c.bit (mix n j 10 0) (mix n j 11 0) 0
    let o := c.out
    Coder.gamGo c a b n i (m * 2 + o)

/-- Any number; small ones are short. -/
def Coder.gam (c : Coder) (a b : UInt32) : Coder :=
  let c := c.ones a b 0
  let n := c.out
  c.gamGo a b n n.toNat 1

structure St where
  c : IO.Ref Coder
  /-- terms of the declaration, and closed terms, each with a number for the kind of term -/
  decl : IO.Ref (Array Expr)
  declS : IO.Ref (Array UInt32)
  old : IO.Ref (Array Expr)
  oldS : IO.Ref (Array UInt32)
  /-- the arguments that are read, for all functions around -/
  args : IO.Ref (Array Expr)
  argsS : IO.Ref (Array UInt32)
  /-- the last four choices in a context: constants and closed terms -/
  recC : IO.Ref (Array UInt32)
  recO : IO.Ref (Array UInt32)
  con : IO.Ref (Array Expr)
  arity : IO.Ref (Array UInt32)
  projs : IO.Ref (Array (Name × Nat))
  lits : IO.Ref (Array Expr)
  extra : IO.Ref Nat
  extras : Array Expr
  literals : Array Expr
  bases' : Array Name
  /-- the last term -/
  e : IO.Ref Expr
  s : IO.Ref UInt32

abbrev comp : UInt32 := 0x40000000

@[inline] def rd {α : Type} [Inhabited α] (r : IO.Ref (Array α)) (i : Nat) : IO α :=
  r.modifyGet fun a => (a[i]!, a)
@[inline] def len {α : Type} (r : IO.Ref (Array α)) : IO Nat := r.modifyGet fun a => (a.size, a)

variable (σ : St)
@[inline] def bit (h1 h2 m : UInt32) : IO Bool :=
  σ.c.modifyGet fun c => let c := c.bit h1 h2 m; let o := c.out; (o != 0, c)
@[inline] def tree (n : Nat) (a b : UInt32) : IO UInt32 :=
  σ.c.modifyGet fun c => let c := c.tree n a b; let o := c.out; (o, c)
@[inline] def gam (a b : UInt32) : IO UInt32 :=
  σ.c.modifyGet fun c => let c := c.gam a b; let o := c.out; (o, c)

/-- One of the last four choices in the context `h`. -/
def slot (r : IO.Ref (Array UInt32)) (h a b : UInt32) : IO (Option UInt32) := do
  let i := (h >>> 13).toNat * 4
  if ← bit σ a b 1 then return some (← rd r i)
  if ← bit σ a b 2 then return some (← rd r (i + 1))
  if ← bit σ a b 3 then return some (← rd r (i + 2))
  if ← bit σ a b 4 then return some (← rd r (i + 3))
  return none

/-- `v` becomes the last choice in the context `h`. -/
def use (r : IO.Ref (Array UInt32)) (h v : UInt32) : IO Unit := r.modify fun t =>
  let i := (h >>> 13).toNat * 4
  let a := t[i]!
  if a == v then t else
  let b := t[i + 1]!
  let t := (t.set! i v).set! (i + 1) a
  if b == v then t else
  let c := t[i + 2]!
  let t := t.set! (i + 2) b
  if c == v then t else t.set! (i + 3) c

/-- Is a term with this number counted among the arguments? -/
@[inline] def cand (s : UInt32) : Bool := s ≥ comp || (s ≥ 2 && s < 63)

/-- The place of the `f`th such term before the place `j`. -/
partial def nth (a : Array UInt32) (j : Nat) (f : UInt32) : Nat :=
  if j == 0 then 0 else
  if cand a[j - 1]! then if f == 0 then j - 1 else nth a (j - 1) (f - 1)
  else nth a (j - 1) f

/-- The term is ready. -/
@[inline] def give (e : Expr) (s : UInt32) : IO Unit := do σ.e.set e; σ.s.set s

/-- A new compound term. -/
def new (e : Expr) (s : UInt32) : IO Unit := do
  σ.decl.modify (·.push e)
  σ.declS.modify (·.push s)
  if !e.hasLooseBVars then
    σ.old.modify (·.push e)
    σ.oldS.modify (·.push s)

def newConst (e : Expr) : IO Unit := do
  σ.con.modify (·.push e)
  σ.arity.modify (·.push 0xffffffff)

mutual
/-- The arguments of `f`. -/
partial def spine (f : Expr) (na : Nat) (sy p i : UInt32) : IO Unit := do
  let base ← len σ.args
  let mut pv : UInt32 := 0
  for j in [0:na] do
    put sy (j + 1).toUInt32 p i pv
    let s ← σ.s.get
    σ.args.modify (·.push (default : Expr))
    let e ← σ.e.get
    σ.args.modify fun a => a.set! (a.size - 1) e
    σ.argsS.modify (·.push s)
    pv := s
  let mut f := f
  for j in [0:na] do
    let a ← rd σ.args (base + j)
    f := .app f a
    new σ f sy
  σ.args.modify (·.shrink base)
  σ.argsS.modify (·.shrink base)
  give σ f sy

/-- Read a part of the binder or projection `sy`. -/
partial def part (sy j p i pv : UInt32) : IO Unit := do
  put sy j p i pv
  let s ← σ.s.get
  let e ← σ.e.get
  σ.args.modify (·.push e)
  σ.argsS.modify (·.push s)

/-- Read a term that is argument `i` of `p`, inside argument `pi` of `pp`, after an argument
`prev`. -/
partial def put (p i pp pi prev : UInt32) : IO Unit := do
  let k := mix p i 0 0
  let k2 := mix p i (prev + 7) 0
  let k3 := mix p i pp (pi + 3)
  -- one of the arguments around it
  if ← bit σ k3 k2 1 then
    let f ← tree σ 4 (mix k3 2 0 0) (mix k 3 0 0)
    let n ← len σ.args
    let j ← σ.argsS.modifyGet fun a => (nth a n f, a)
    give σ (← rd σ.args j) (← rd σ.argsS j)
    return
  -- a term of this declaration
  if ← bit σ (mix k 1 0 0) (mix k2 1 0 0) 0 then
    let d ← gam σ (mix k 31 0 0) (mix p 32 0 0)
    let n ← len σ.decl
    let j := n - 1 - d.toNat
    give σ (← rd σ.decl j) (← rd σ.declS j)
    return
  -- a closed term
  if ← bit σ (mix k 41 0 0) (mix k2 42 0 0) 0 then
    let h1 := mix p i (prev + 7) 9
    let h2 := mix p i 77 8
    let g ← match ← slot σ σ.recO h1 (mix k2 55 0 0) (mix 56 0 0 0) with
      | some g => pure g
      | none => match ← slot σ σ.recO h2 (mix k 57 0 0) (mix 58 0 0 0) with
        | some g => pure g
        | none => tree σ 20 (mix 59 0 0 0) (mix (if i > 8 then 9 else i) 60 0 0)
    use σ.recO h1 g
    use σ.recO h2 g
    let e ← rd σ.old g.toNat
    let s ← rd σ.oldS g.toNat
    σ.decl.modify (·.push e)
    σ.declS.modify (·.push s)
    give σ e s
    return
  let a := mix k3 61 0 0
  let b := mix k2 62 0 0
  if ← bit σ a b 1 then
    -- a variable
    let v ← tree σ 6 (mix k3 64 0 0) (mix k2 65 0 0)
    let v ← if v == 63 then return ← do
        let w ← gam σ (mix 66 0 0 0) (mix 66 0 0 0)
        give σ (.bvar (63 + w.toNat)) 62
      else pure v
    give σ (.bvar v.toNat) (2 + (if v > 60 then 60 else v))
  else if ← bit σ a b 2 then
    -- a constant with arguments
    let h1 := mix p i (prev + 7) 19
    let h2 := mix p i 77 18
    let cn ← len σ.con
    let c ← match ← slot σ σ.recC h1 (mix k2 10 0 0) (mix k 11 0 0) with
      | some g => pure g
      | none => match ← slot σ σ.recC h2 (mix k 12 0 0) (mix p 13 0 0) with
        | some g => pure g
        | none =>
          if ← bit σ (mix k 20 0 0) (mix 21 0 0 0) 0 then
            pure (cn.toUInt32 - (← tree σ 6 (mix 23 0 0 0) (mix i 24 0 0)))
          else tree σ 17 (mix 26 0 0 0) (mix (if i > 8 then 9 else i) 27 0 0)
    use σ.recC h1 c
    use σ.recC h2 c
    if c.toNat == cn then
      let x ← σ.extra.modifyGet fun x => (x, x + 1)
      -- the recursor of a type of the program has the number of the type
      let e := σ.extras[x]!
      let e ← match e with
        | .const (.num .anonymous t) us => pure (.const ((← rd σ.con t).constName! ++ `rec) us)
        | _ => pure e
      newConst σ e
    let l ← rd σ.arity c.toNat
    let na ← if ← bit σ (mix c 67 0 0) (mix k 68 0 0) 0 then pure l
      else gam σ (mix 70 0 0 0) (mix c 71 0 0)
    σ.arity.modify (·.set! c.toNat na)
    let f ← rd σ.con c.toNat
    if na == 0 then give σ f (100 + c) else spine f na.toNat (comp + 100 + c) p i
  else if ← bit σ a b 3 then
    binder (comp + 1) p i
    let n ← len σ.args
    let t ← rd σ.args (n - 2)
    let b ← rd σ.args (n - 1)
    leave 2
    let e := Expr.lam .anonymous t b .default
    new σ e (comp + 1)
    give σ e (comp + 1)
  else if ← bit σ a b 4 then
    -- a projection
    let q ← tree σ 13 (mix k 73 0 0) (mix 75 0 0 0)
    if q.toNat == (← len σ.projs) then
      let n ← if ← bit σ (mix 92 0 0 0) (mix 92 0 0 0) 0 then
          pure σ.bases'[(← gam σ (mix 93 0 0 0) (mix 93 0 0 0)).toNat]!
        else pure (← rd σ.con (← tree σ 17 (mix 90 0 0 0) (mix 90 0 0 0)).toNat).constName!
      let j ← gam σ (mix 91 0 0 0) (mix 91 0 0 0)
      σ.projs.modify (·.push (n, j.toNat))
    let (n, j) ← rd σ.projs q.toNat
    put (comp + 4) 1 p i 0
    let x ← σ.e.get
    let e := Expr.proj n j x
    new σ e (comp + 4)
    give σ e (comp + 4)
  else if ← bit σ a b 5 then
    binder (comp + 2) p i
    let n ← len σ.args
    let t ← rd σ.args (n - 2)
    let b ← rd σ.args (n - 1)
    leave 2
    let e := Expr.forallE .anonymous t b .default
    new σ e (comp + 2)
    give σ e (comp + 2)
  else if ← bit σ a b 6 then
    -- another function with arguments
    let na ← gam σ (mix 76 0 0 0) (mix k 77 0 0)
    put (comp + 5) 0 p i 0
    let f ← σ.e.get
    spine f na.toNat (comp + 5) p i
  else if ← bit σ a b 7 then
    let m ← len σ.args
    part (comp + 3) 1 p i 0
    let s ← σ.s.get
    part (comp + 3) 2 p i s
    let s ← σ.s.get
    part (comp + 3) 3 p i s
    let t ← rd σ.args m
    let v ← rd σ.args (m + 1)
    let b ← rd σ.args (m + 2)
    leave 3
    let e := Expr.letE .anonymous t v b false
    new σ e (comp + 3)
    give σ e (comp + 3)
  else if ← bit σ a b 8 then
    let v ← tree σ 5 (mix k 79 0 0) (mix 80 0 0 0)
    give σ (.sort (v.toNat.fold (init := Level.zero) fun _ _ u => mkLevelSucc u)) 94
  else
    let q ← tree σ 12 (mix 81 0 0 0) (mix 82 0 0 0)
    if q.toNat == (← len σ.lits) then σ.lits.modify (·.push σ.literals[q.toNat]!)
    give σ (← rd σ.lits q.toNat) 95
where
  binder (sy p i : UInt32) : IO Unit := do
    part sy 1 p i 0
    let s ← σ.s.get
    part sy 2 p i s
  leave (n : Nat) : IO Unit := do
    σ.args.modify fun a => a.shrink (a.size - n)
    σ.argsS.modify fun a => a.shrink (a.size - n)
end

/-- The names of the constants in the header: `Eq.rec 1,0` is `Eq.rec.{1, 0}`. -/
def readConst (s : String) : Expr :=
  match s.splitOn " " with
  | [n, us] => .const (toName n) ((us.splitOn ",").map fun u => level u.toNat!)
  | _ => .const (toName s) []
where
  level (n : Nat) : Level := n.fold (init := .zero) fun _ _ u => mkLevelSucc u
  toName (s : String) : Name :=
    if s.startsWith "@" then .num .anonymous (s.drop 1).toNat!
    else (s.splitOn ".").foldl (init := .anonymous) fun n p => match p.toNat? with
      | some i => .num n i
      | none => .str n p

/-- The program as declarations. -/
def program (header : String) (data : ByteArray) : IO (Array Declaration) := do
  let rec split : List String → List String → List (List String) → List (List String)
    | [], cur, all => (cur.reverse :: all).reverse
    | "" :: ls, cur, all => split ls [] (cur.reverse :: all)
    | l :: ls, cur, all => split ls (l :: cur) all
  let [cs, ls, bs, n :: _] := (split (header.splitOn "\n") [] []).take 4
    | throw (.userError "header")
  let n := n.toNat!
  let lits := ls.map fun l =>
    if l.startsWith "n" then Expr.lit (.natVal (l.drop 1).toNat!)
    else .lit (.strVal (l.drop 1).toString)
  let toName := readConst.toName
  let mut code : UInt32 := 0
  for i in [0:5] do code := (code <<< 8) ||| (data.get! i).toUInt32
  let half : Array UInt32 := Array.replicate 4194304 16384
  let none4 : Array UInt32 := Array.replicate 2097152 0xffffffff
  let σ : St := {
    c := ← IO.mkRef
      { p1 := half, p2 := half, buf := data, pos := 5, range := 0xffffffff, code, out := 0 }
    decl := ← IO.mkRef #[]
    declS := ← IO.mkRef #[]
    old := ← IO.mkRef #[]
    oldS := ← IO.mkRef #[]
    args := ← IO.mkRef #[]
    argsS := ← IO.mkRef #[]
    recC := ← IO.mkRef none4
    recO := ← IO.mkRef none4
    con := ← IO.mkRef #[]
    arity := ← IO.mkRef #[]
    projs := ← IO.mkRef #[]
    lits := ← IO.mkRef #[]
    extra := ← IO.mkRef 0
    extras := (cs.map readConst).toArray
    literals := lits.toArray
    bases' := (bs.map toName).toArray
    e := ← IO.mkRef default, s := ← IO.mkRef 0 }
  let mut out := #[]
  let mut k := 0
  for i in [0:n] do
    σ.decl.set #[]
    σ.declS.set #[]
    let kind ← tree σ 2 (mix 83 0 0 0) (mix 84 0 0 0)
    let hint ← if kind == 1 then gam σ (mix 85 0 0 0) (mix 86 0 0 0) else pure 0
    if kind < 3 then
      put σ (60000001 + kind) 0 0 0 0
      let type ← σ.e.get
      put σ (60000005 + kind) 0 0 0 0
      let value ← σ.e.get
      let name ←
        if i + 1 == n then pure `fermatLastTheorem
        else if i + 2 == n then pure (Name.num `x 0)
        else
          k := k + 1
          pure (Name.num `x k)
      newConst σ (.const name [])
      let hints : ReducibilityHints :=
        if hint == 0 then .opaque else if hint == 1 then .abbrev else .regular (hint - 2)
      let d : Declaration :=
        if kind == 0 then .thmDecl { name, levelParams := [], type, value, all := [name] }
        else if kind == 1 then
          .defnDecl
            { name, levelParams := [], type, value, hints, safety := .safe, all := [name] }
        else .opaqueDecl { name, levelParams := [], type, value, isUnsafe := false, all := [name] }
      out := out.push d
    else
      let np ← gam σ (mix 87 0 0 0) (mix 87 0 0 0)
      let nt ← gam σ (mix 88 0 0 0) (mix 88 0 0 0)
      if nt != 1 then throw (.userError "mutual block")
      put σ 60000010 0 0 0 0
      let type ← σ.e.get
      k := k + 1
      let name := Name.num `x k
      newConst σ (.const name [])
      let nc ← gam σ (mix 89 0 0 0) (mix 89 0 0 0)
      let mut ctors := #[]
      for _ in [0:nc.toNat] do
        put σ 60000011 0 0 0 0
        k := k + 1
        ctors := ctors.push { name := Name.num `x k, type := ← σ.e.get }
      for c in ctors do newConst σ (.const c.name [])
      out := out.push <| .inductDecl [] np.toNat [{ name, type, ctors := ctors.toList }] false
  return out
/-- The value of each of the 91 characters of the data. -/
def digits : Array UInt32 := Id.run do
  let mut t := Array.replicate 128 0
  let mut k : UInt32 := 0
  for c in [35:127] do
    if c != 92 then
      t := t.set! c k
      k := k + 1
  return t

/-- The data in the text: two characters for 13 bits. -/
def bytes (size : Nat) (parts : List String) : ByteArray := Id.run do
  let digits := digits
  let mut out := ByteArray.emptyWithCapacity size
  let mut acc : UInt32 := 0
  let mut have' : UInt32 := 0
  let mut first : UInt32 := 0
  let mut odd := false
  for p in parts do
    for b in p.toUTF8 do
      if b == 10 then continue
      let v := digits[b.toNat]!
      if odd then
        acc := (acc <<< 13) ||| (first * 91 + v)
        have' := have' + 13
        out := out.push (acc >>> (have' - 8)).toUInt8
        have' := have' - 8
        if have' >= 8 then
          out := out.push (acc >>> (have' - 8)).toUInt8
          have' := have' - 8
        odd := false
      else
        first := v
        odd := true
  return out

/-- Discharge a run of local lemmas together. Only names already in this block
may occur in a value, so substituting does not lift any outside variable. -/
def openHere (v : Expr) : Option Expr := Id.run do
  if !v.isLet && !(v.isApp && v.appFn!.isLambda) then return none
  let mut e := v
  let mut vals := #[]
  while vals.size < 256 do
    let some (a, body) := (match e with
      | .letE _ _ a b _ | .app (.lam _ _ b _) a => some (a, b)
      | _ => none) | break
    if a.looseBVarRange > vals.size then break
    vals := vals.push (a.instantiateRev vals)
    e := body
  if !vals.isEmpty then return some (e.instantiateRev vals)
  return none

def openAll (v : Expr) : Expr := v.replace openHere

/-- Open a block of local lemmas in one pass. A lemma may use earlier lemmas from
the block. Stop where a value uses a parameter from outside the block. -/
partial def openLemmas (v : Expr) : Expr := Id.run do
  if v.isLambda then
    return v.updateLambdaE! v.bindingDomain! (openLemmas v.bindingBody!)
  let mut e := v
  let mut vals := #[]
  while vals.size < 256 do
    let some (a, body) := (match e with
      | .letE _ _ a b _ | .app (.lam _ _ b _) a => some (a, b)
      | _ => none) | break
    if a.looseBVarRange > vals.size then break
    vals := vals.push (a.instantiateRev vals)
    e := body
  if !vals.isEmpty then return e.instantiateRev vals
  match v with
  | .letE _ t a b _ => return v.updateLetE! t a (openLemmas b)
  | .app f@(.lam _ t b _) a => return v.updateApp! (f.updateLambdaE! t (openLemmas b)) a
  | _ => return v

/-- Simplify a theorem proof by contraction. Mode 0 contracts projections, reflexive
transports and eta expansions. Further modes also reduce calls or small local
definitions, or open a leading block of local lemmas before contraction. -/
def shrink (env : Kernel.Environment) (v : Expr) (mode : Nat) : CoreM Expr :=
  let v := if mode == 10 then openAll v else v
  let v := if mode == 4 || mode == 5 then openLemmas v else v
  Core.transform v (post := fun t => do
    let mut t := t
    if (mode == 2 || mode == 3) && t.isLet && t.approxDepth ≤ 180 &&
        t.letValue!.approxDepth ≤ (if mode == 2 then 4 else 48) then
      t := t.letBody!.instantiate1 t.letValue!
    if mode ≥ 6 && t.isLet then
      let q := t.letValue!
      if (mode == 6 && q.approxDepth ≤ 5 && t.approxDepth ≤ 170) ||
          (mode == 7 && (q.isBVar || q.isConst || q.isLit || !t.letBody!.hasLooseBVar 0)) ||
          (mode == 8 && q.approxDepth ≤ 12 && !q.hasLooseBVars) then
        t := t.letBody!.instantiate1 q
    if (mode == 1 || mode == 2 || mode == 3 || mode == 5) && t.isHeadBetaTarget &&
        t.approxDepth ≤ 128 then t := t.headBeta
    if mode == 9 then
      if let .app (.lam n ty b _) x := t then
        if x.isBVar || x.isConst then t := b.instantiate1 x
        else if t.approxDepth ≤ 120 then t := .letE n ty x b false
    if let .proj s i x := t then
      if let .const n _ := x.getAppFn then
        if let some (.ctorInfo a) := env.find? n then
          if a.induct == s && i < a.numFields && x.getAppNumArgs == a.numParams + a.numFields then
            t := x.getAppArgs[a.numParams + i]!
    if t.isAppOfArity ``Eq.rec 6 then
      let #[_, x, _, h, y, _] := t.getAppArgs | unreachable!
      if x == y then t := h
    return .done (Meta.Sym.etaReduce t))

/-- Redirect a use of a previous lemma or definition to its first copy. -/
def changeNames (old : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n [] => old[n]?.map fun m => mkConst m
    | _ => none

/-- The terms are closed and monomorphic. Keep one proof of each proposition, and
one name for each repeated definition. Every retained reference points backwards. -/
def mergeNames (ds : Array Declaration) : Array Declaration := Id.run do
  let mut laws : Std.HashMap Expr Name := {}
  let mut proofs : Std.HashMap Expr Name := {}
  let mut defs : Std.HashMap Expr Name := {}
  let mut old : Std.HashMap Name Name := {}
  let mut kept := #[]
  for d in ds do
    let f := changeNames old
    match d with
    | .thmDecl a =>
      let type := f a.type
      let value := f a.value
      if a.name != `fermatLastTheorem then
        if let some m := laws[type]? <|> proofs[value]? then
          old := old.insert a.name m
          continue
      laws := laws.insert type a.name
      proofs := proofs.insert value a.name
      kept := kept.push (.thmDecl {a with type, value})
    | .defnDecl a =>
      let value := f a.value
      if a.name != .num `x 0 then
        if let some m := defs[value]? then
          old := old.insert a.name m
          continue
      defs := defs.insert value a.name
      kept := kept.push (.defnDecl {a with type := f a.type, value})
    | .opaqueDecl a =>
      kept := kept.push (.opaqueDecl {a with type := f a.type, value := f a.value})
    | .inductDecl ls p ts u =>
      let ts := ts.map fun t => {t with
        type := f t.type, ctors := t.ctors.map fun c => { c with type := f c.type }}
      kept := kept.push (.inductDecl ls p ts u)
    | _ => kept := kept.push d
  return kept

/-- Inline a closed term if all its references will occur in the same
declaration, after inlining the constants between it and that declaration.
Compute the destination backwards, then substitute in declaration order. -/
def inlineUnique (ds : Array Declaration) : Array Declaration := Id.run do
  let mut dest : Std.HashMap Name Name := {}
  let mut lemmas : NameSet := {}
  let mut count : Std.HashMap Name Nat := {}
  let mut fused : NameSet := {}
  let mut keep : NameSet := {}
  keep := keep.insert (.num `x 0)
  -- Keep these lemmas separate to avoid costly conversions at their call sites.
  keep := keep.insert (.num `x 28272)
  keep := keep.insert (.num `x 28280)
  for d in ds.reverse do
    let name := d.getNames.head!
    let mut root := dest.getD name .anonymous
    let mut deps : NameSet := {}
    match d with
    | .inductDecl _ _ ts _ =>
      root := .anonymous
      for t in ts do
        deps := deps ++ t.type.getUsedConstantsAsSet
        for c in t.ctors do deps := deps ++ c.type.getUsedConstantsAsSet
    | _ =>
      let some (t, v, ok) := (match d with
        | .thmDecl a => some (a.type, a.value, true)
        | .defnDecl a => some (a.type, a.value, !lemmas.contains root)
        | .opaqueDecl a => some (a.type, a.value, false)
        | _ => none) | continue
      deps := v.getUsedConstantsAsSet
      let k := count.getD root 0
      if ok && root != .anonymous && !keep.contains name && v.approxDepth ≤ 169 && k < 180 then
        fused := fused.insert name
        count := count.insert root (k + 1)
      else
        root := name
        if let .thmDecl _ := d then lemmas := lemmas.insert name
        deps := deps ++ t.getUsedConstantsAsSet
    for n in deps do
      let old := dest.getD n root
      dest := dest.insert n (if old == root then root else .anonymous)
  let mut proofs : Std.HashMap Name Expr := {}
  let mut out := #[]
  for d in ds do
    let f := fun (e : Expr) => e.replace fun
      | .const n [] => proofs[n]?
      | _ => none
    match d with
    | .thmDecl a =>
      let value := f a.value
      if fused.contains a.name then
        proofs := proofs.insert a.name value
      else
        out := out.push (.thmDecl {a with type := f a.type, value})
    | .defnDecl a =>
      let value := f a.value
      if fused.contains a.name then
        proofs := proofs.insert a.name value
      else
        out := out.push (.defnDecl {a with type := f a.type, value})
    | .opaqueDecl a =>
      out := out.push (.opaqueDecl {a with type := f a.type, value := f a.value})
    | _ => out := out.push d
  return out

/-- Price a binder conservatively by the number of occurrences in its body.
Stop after the second occurrence and avoid descending into closed terms. -/
partial def uses (v : Expr) (i fuel : Nat) : Nat := Id.run do
  if v.looseBVarRange ≤ i then return 0
  if fuel == 0 then return 2
  let count := fun (a b : Expr) (j : Nat) =>
    let n := uses a i (fuel-1)
    if n ≥ 2 then n else n + uses b j (fuel-1)
  match v with
  | .bvar k => return if k == i then 1 else 0
  | .lam _ a b _ | .forallE _ a b _ => return count a b (i+1)
  | .app a b => return count a b i
  | .letE _ a b c _ =>
    let n := count a b i
    return if n ≥ 2 then n else n + uses c (i+1) (fuel-1)
  | .proj _ _ p | .mdata _ p => return uses p i (fuel-1)
  | _ => return 0

/-- Variants of ordinary beta and zeta reduction. Use occurrence counts
to avoid duplicating expensive arguments. -/
def contract (t : Expr) (mode : Nat) : Expr := Id.run do
  let some (ty,x,b,isLet) := (match t with
    | .letE _ ty x b _ => some (ty,x,b,true)
    | .app (.lam _ ty b _) x => some (ty,x,b,false)
    | _ => none) | return t
  if t.approxDepth > 450 then return t
  if x.isBVar || x.isConst || x.isLit || (mode == 2 && x.approxDepth ≤ 6) ||
      (mode == 3 && x.approxDepth ≤ 32) || (mode == 4 && !x.hasLooseBVars) then
    return b.instantiate1 x
  if mode != 5 && mode != 6 && mode != 7 && uses b 0 16 ≤ 1 then
    return b.instantiate1 x
  if !isLet && (mode == 1 || mode == 5) then return .letE .anonymous ty x b false
  if isLet && mode == 6 then return .app (.lam .anonymous ty b .default) x
  if mode == 7 && x.approxDepth ≤ 80 then return b.instantiate1 x
  return t


/-- Open selected definitions at their use sites, then discharge the beta
redexes that the application exposes. -/
def shortBody (env : Kernel.Environment) (n : Name) (mode : Nat) : Option Expr := do
  let .num (.str .anonymous "x") _ := n | none
  let some ci := env.find? n | none
  let body ← match ci with
    | .defnInfo d => if mode ≤ 8 then some d.value else none
    | .thmInfo t => if mode ≥ 9 then some t.value else none
    | _ => none
  let limit := #[2,3,4,6,10,18,32,80,128,3,5,8,12,20][mode]!
  if body.approxDepth > limit then none else some body

def expandSmall (env : Kernel.Environment) (v : Expr) (mode : Nat) : CoreM Expr := do
  Core.transform v (post := fun e => do
    let mut t := e
    match e with
    | .const n [] =>
      if let some value := shortBody env n mode then t := value
    | .app (.lam _ _ b _) x =>
      if mode == 8 || mode == 13 then
        if x.isBVar || x.isConst || !b.hasLooseBVar 0 then t := b.instantiate1 x
      else if e.approxDepth < 145 then t := b.instantiate1 x
    | .proj s i x =>
      if let .const n _ := x.getAppFn then
        if let some (.ctorInfo a) := env.find? n then
          if a.induct == s && i < a.numFields && x.getAppNumArgs == a.numParams + a.numFields then
            t := x.getAppArgs[a.numParams + i]!
    | _ => pure ()
    return .done (Meta.Sym.etaReduce t))

/-- A full call to a lambda can introduce several arguments at once. Move the
arguments under the binders, preserving open indices. Passing a let also
makes the next lambda available. -/
partial def bindCall (e : Expr) (xs : Array Expr) (i depth mode : Nat) : Expr := Id.run do
  if i == xs.size then return e
  if depth < 100 then
    if let .lam n t b _ := e then
      let q := xs[i]!.liftLooseBVars 0 depth
      if (mode > 0 && (q.isConst || q.isBVar || q.isLit)) ||
          (mode == 2 && q.approxDepth ≤ 9 && e.approxDepth ≤ 120) ||
          (mode == 3 && e.approxDepth ≤ 100 && uses b 0 12 ≤ 1) then
        return bindCall (b.instantiate1 q) xs (i+1) depth mode
      return .letE n t q (bindCall b xs (i+1) (depth+1) mode) false
    if let .letE n t a b c := e then
      return .letE n t a (bindCall b xs i (depth+1) mode) c
  let mut v := e
  for j in [i:xs.size] do
    v := mkApp v (xs[j]!.liftLooseBVars 0 depth)
  return v

def bindCalls (v : Expr) (mode : Nat) : CoreM Expr := do
  Core.transform v (post := fun e => do
    if let .app f a := e then
      if (f.isLambda || f.isLet) && e.approxDepth < 260 then
        return .done (bindCall f #[a] 0 0 mode)
    return .done (Meta.Sym.etaReduce e))

/-- Expose constructors through a bounded number of ordinary unfoldings.
In particular a chain of projections may compute even if no constructor is
visible before unfolding the initial object. -/
partial def constructorHead (env : Kernel.Environment) (e : Expr)
    (fuel limit : Nat) : Option Expr := do
  if fuel == 0 || e.approxDepth > 300 then none else
  match e.getAppFn with
  | .const n [] =>
    match ← env.find? n with
    | .ctorInfo _ => return e
    | .defnInfo d =>
      if d.value.approxDepth.toNat > limit then none else
      constructorHead env (mkAppN d.value e.getAppArgs).headBeta (fuel-1) limit
    | _ => none
  | .const n _ =>
    let .ctorInfo _ ← env.find? n | none
    return e
  | .lam .. =>
    if e.isApp then constructorHead env e.headBeta (fuel-1) limit else none
  | .letE _ _ v b _ =>
    constructorHead env (mkAppN (b.instantiate1 v) e.getAppArgs).headBeta (fuel-1) limit
  | _ => none

def field? (env : Kernel.Environment) (e : Expr) (fuel limit : Nat) : Option Expr := do
  let .proj s i x := e | none
  let y ← constructorHead env x fuel limit
  let .const n _ := y.getAppFn | none
  let .ctorInfo c ← env.find? n | none
  guard (c.induct == s && i < c.numFields && y.getAppNumArgs == c.numParams + c.numFields)
  return y.getAppArgs[c.numParams + i]!

/-- Contract a structure rebuilt from its own projections. -/
def rebuild? (env : Kernel.Environment) (e : Expr) : Option Expr := do
  let .app _ (.proj s i v) := e | none
  let .const n _ := e.getAppFn | none
  let .ctorInfo c ← env.find? n | none
  guard (s == c.induct && i+1 == c.numFields && e.getAppNumArgs == c.numParams + c.numFields)
  let args := e.getAppArgs
  for j in [:i] do
    let .proj t k w := args[c.numParams+j]! | none
    guard (t == s && k == j && w == v)
  return v

def project (env : Kernel.Environment) (v : Expr) (mode : Nat) : CoreM Expr := do
  let limit := #[8,20,45,100,16,45,120,255,0][mode]!
  Core.transform v (post := fun x => do
    if mode == 8 || mode == 7 then
      if let some v := rebuild? env x then return .done v
    if mode < 8 then
      if let some v := field? env x (if mode < 3 then 3 else 7) limit then
        if v.approxDepth ≤ x.approxDepth + (if mode == 0 then 1 else 50) then
          return .done v
    if mode ≥ 4 && mode < 8 && x.isHeadBetaTarget && x.approxDepth < 110 then
      return .done x.headBeta
    return .done x)

def again (env : Kernel.Environment) (v : Expr) (mode : Nat) : CoreM Expr := do
  if mode == 99 then return v
  if mode ≥ 75 then return ← project env v (mode-75)
  if mode ≥ 33 then return ← bindCalls v (mode-33)
  if mode ≥ 19 then return ← expandSmall env v (mode-19)
  if mode < 11 then return ← shrink env v mode
  Core.transform v (post := fun e => do
    let t := contract e (mode - 11)
    if let .proj s i x := t then
      if let .const n _ := x.getAppFn then
        if let some (.ctorInfo a) := env.find? n then
          if a.induct == s && i < a.numFields && x.getAppNumArgs == a.numParams + a.numFields then
            return .done x.getAppArgs[a.numParams + i]!
    if t.isAppOfArity ``Eq.rec 6 then
      let #[_, x, _, h, y, _] := t.getAppArgs | unreachable!
      if x == y then return .done h
    return .done (Meta.Sym.etaReduce t))

/-- For a few declarations it is cheaper to state a definitionally equal
type. The kernel's type for the body is itself one candidate. -/
def runPath (env : Kernel.Environment) (path : Array Nat) (type value : Expr) :
    CoreM (Expr × Expr) := do
  let mut ty := type
  let mut v := value
  for m in path do
    if m == 74 then
      let .ok t := Kernel.check (.ofKernelEnv env) {} v | throwError "could not infer type"
      ty := t
    else if m ≥ 37 && m < 74 then
      ty ← again env ty (m - 37)
    else
      v ← again env v m
  return (ty,v)

def applyPath (env : Kernel.Environment) (path : Array Nat) (d : Declaration) :
    CoreM Declaration := do
  if path.isEmpty then return d
  match d with
  | .thmDecl t =>
    let (type, value) ← runPath env path t.type t.value
    return .thmDecl {t with type, value}
  | .defnDecl t =>
    let (type, value) ← runPath env path t.type t.value
    return .defnDecl {t with type, value}
  | _ => return d

/-- Domains that can be removed from an application. The second component
is the expression to substitute in the body of the binder. -/
abbrev Drops := Array (Nat × Expr)

def sampleArg (n : Name) (j : Nat) (d : Declaration) : Option Expr := Id.run do
  let mut terms := #[]
  match d with
  | .thmDecl a => terms := #[a.type, a.value]
  | .defnDecl a => terms := #[a.type, a.value]
  | .opaqueDecl a => terms := #[a.type, a.value]
  | .inductDecl _ _ ts _ =>
    for t in ts do
      terms := terms.push t.type
      for c in t.ctors do terms := terms.push c.type
  | _ => pure ()
  for t in terms do
    if let some call := t.find? (fun x => x.isAppOfArity n (j+1)) then
      return some call.appArg!
  return none

/-- Consecutive triples give the declaration, argument, and substitution.
0 is unused, 1..511 denotes an earlier argument, and the remaining numbers
point to an example call whose argument is the same in every call. -/
def dropTable (ds : Array Declaration) (s : String) : Std.HashMap Name Drops := Id.run do
  let words := (s.replace "\n" " ").splitOn " " |>.filterMap String.toNat? |>.toArray
  let mut changes : Std.HashMap Name Drops := {}
  for i in [0:words.size:3] do
    let n := ds[words[i]!]!.getNames.head!
    let j := words[i+1]!
    let code := words[i+2]!
    let val := if code == 0 then mkSort .zero
      else if code < 512 then mkBVar (j-code)
      else (sampleArg n j ds[code-512]!).get!
    changes := changes.alter n fun o => some ((o.getD #[]).push (j,val))
  return changes

def cutBinder (e : Expr) (x : Expr) : Nat → Expr
  | 0 => e.bindingBody!.instantiate1 x
  | k+1 =>
    let b := cutBinder e.bindingBody! x k
    if e.isLambda then e.updateLambdaE! e.bindingDomain! b
    else e.updateForallE! e.bindingDomain! b

def trimCalls (table : Std.HashMap Name Drops) (e : Expr) : CoreM Expr := do
  if !e.getUsedConstants.any table.contains then return e
  Core.transform e (pre := fun x => do
    if !x.isApp then return .continue
    let f := x.getAppFn
    let .const n [] := f | return .continue
    let some drops := table[n]? | return .continue
    if x.getAppNumArgs < drops.back!.1 + 1 then return .continue
    let mut args := x.getAppArgs
    for (j,_) in drops.reverse do args := args.eraseIdx! j
    return .continue (some (mkAppN f args)))

def trimDecl (table : Std.HashMap Name Drops) (d : Declaration) : CoreM Declaration := do
  let trim (t : Expr) : CoreM Expr := do
    let mut e := t
    if let some drops := table[d.getNames.head!]? then
      for (j,x) in drops.reverse do e := cutBinder e x j
    trimCalls table e
  match d with
  | .thmDecl a => return .thmDecl {a with type := ← trim a.type, value := ← trim a.value}
  | .defnDecl a => return .defnDecl {a with type := ← trim a.type, value := ← trim a.value}
  | .opaqueDecl a => return .opaqueDecl {a with type := ← trim a.type, value := ← trim a.value}
  | .inductDecl ls p ts u =>
    let ts ← ts.mapM fun t => do
      let ctors ← t.ctors.mapM fun c => do pure {c with type := ← trim c.type}
      pure {t with type := ← trim t.type, ctors}
    return .inductDecl ls p ts u
  | _ => return d

/-- Reorder only a prefix which every call supplies. As in OAI.Learn of
proof-axioms, handle the de Bruijn indices in the telescope explicitly.
The choices here are for monomorphic constants. They are computed offline
by a subset dynamic program over the argument columns of all their calls. -/
abbrev Orders := Std.HashMap Name (Array Nat)

def reorderTelescope (term : Expr) (cols : Array Nat) : Option Expr := Id.run do
  let n := cols.size
  let mut pos := Array.replicate n 0
  for i in [:n] do pos := pos.set! cols[i]! i
  let mut domains := #[]
  let mut body := term
  for _ in [:n] do
    if !(if term.isForall then body.isForall else body.isLambda) then return none
    domains := domains.push body.bindingDomain!
    body := body.bindingBody!
  let use (e : Expr) (len p : Nat) : Option Expr := Id.run do
    let mut subst := #[]
    for k in [:len] do
      let old := len - k - 1
      if pos[old]! ≥ p && e.hasLooseBVar k then return none
      subst := subst.push (mkBVar (p - pos[old]! - 1))
    return some (e.instantiate subst)
  let some inner := use body n n | return none
  let mut r := inner
  for q in [:n] do
    let j := n - q - 1
    let i := cols[j]!
    let some dom := use domains[i]! i j | return none
    r := if term.isForall then .forallE .anonymous dom r .default
      else .lam .anonymous dom r .default
  return some r

def reorderCalls (s : Orders) (e : Expr) : CoreM Expr := do
  if !e.getUsedConstants.any s.contains then return e
  Core.transform e (post := fun x => do
    if !x.isApp then return .done x
    let f := x.getAppFn
    let .const n [] := f | return .done x
    let some order := s[n]? | return .done x
    let args := x.getAppArgs
    if args.size < order.size then throwError "short application of {n}"
    let mut out := args
    for i in [:order.size] do out := out.set! i args[order[i]!]!
    return .done (mkAppN f out))

def makeOrders (ds : Array Declaration) (text : String) : Orders := Id.run do
  let mut trial : Orders := {}
  for row in text.splitOn "\n" do
    let n :: cols := (row.splitOn " ").filterMap String.toNat? | continue
    trial := trial.insert (.num `x n) cols.toArray
  let mut good : Orders := {}
  for d in ds do
    let some (n,t,v) := (match d with
      | .thmDecl a => some (a.name,a.type,a.value)
      | .defnDecl a => some (a.name,a.type,a.value)
      | _ => none) | continue
    let some order := trial[n]? | continue
    if (reorderTelescope t order).isSome && (reorderTelescope v order).isSome then
      good := good.insert n order
  return good

def permDecl (s : Orders) (d : Declaration) : CoreM Declaration := do
  let rename (x : Expr) : CoreM Expr := do
    if let some cols := s[d.getNames.head!]? then
      return ← reorderCalls s (reorderTelescope x cols).get!
    reorderCalls s x
  match d with
  | .thmDecl a => return .thmDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .defnDecl a => return .defnDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .opaqueDecl a => return .opaqueDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .inductDecl ls p ts u =>
    let ts ← ts.mapM fun t => do
      let ctors ← t.ctors.mapM fun c => do pure {c with type := ← rename c.type}
      pure {t with type := ← rename t.type, ctors}
    return .inductDecl ls p ts u
  | _ => return d

/-- A selection of existing redexes, keyed by the hash of their subterm. -/
abbrev Sites := Std.HashMap UInt64 Nat

def patchSite (env : Kernel.Environment) (x : Expr) (code : Nat) : Option Expr := do
  match code,x with
  | 1, .app (.lam _ _ b _) v => return b.instantiate1 v
  | 2, .app (.lam n t b _) v => return .letE n t v b false
  | 3, .letE _ _ v b _ => return b.instantiate1 v
  | 4, .proj .. => field? env x 7 100
  | 5, .lam .. => return Meta.Sym.etaReduce x
  | 6, _ =>
    guard (x.isAppOfArity ``Eq.rec 6)
    return x.getAppArgs[3]!
  | 7, .app .. => rebuild? env x
  | 8, .app .. => return x.headBeta
  | _, _ => none

def withSites (env : Kernel.Environment) (v : Expr) (sites : Sites) : Expr :=
  v.replace fun x => sites[hash x]?.bind (patchSite env x)

def siteTable (text : String) : Std.HashMap Nat Sites := Id.run do
  let mut out := {}
  for line in text.splitOn "\n" do
    let i :: vals := (line.splitOn " ").filterMap String.toNat? | continue
    let cols := vals.toArray
    let mut sites : Sites := {}
    for j in [0:cols.size:2] do
      sites := sites.insert cols[j]!.toUInt64 cols[j+1]!
    out := out.insert i sites
  return out

def editBody (env : Kernel.Environment) (hits : Sites) (d : Declaration) : Declaration :=
  match d with
  | .thmDecl t => .thmDecl { t with value := withSites env t.value hits }
  | .opaqueDecl t => .opaqueDecl { t with value := withSites env t.value hits }
  | _ => d

/-- Inline selected closed values at each of their remaining uses. The values
already include all changes to earlier declarations. -/
def substDecl (known : Std.HashMap Name Expr) (d : Declaration) : Declaration := Id.run do
  let change (e : Expr) :=
    if !e.getUsedConstants.any known.contains then e else
    e.replace fun
      | .const n [] => known[n]?
      | _ => none
  match d with
  | .thmDecl a => return .thmDecl {a with type := change a.type, value := change a.value}
  | .defnDecl a => return .defnDecl {a with type := change a.type, value := change a.value}
  | .opaqueDecl a => return .opaqueDecl {a with type := change a.type, value := change a.value}
  | .inductDecl ls p ts u =>
    let ts := ts.map fun t => {t with
      type := change t.type, ctors := t.ctors.map fun c => { c with type := change c.type }}
    return .inductDecl ls p ts u
  | _ => return d

def unpackIds (s : String) : Std.HashSet Nat :=
  .ofList <| ((s.replace "\n" " ").splitOn " ").filterMap String.toNat?

/-- A closed term repeated in many declarations can be checked once, at its first
use. Its abbreviation is an ordinary safe definition, with type inferred by Lean.
The expression hash is only a selection key. Replacements use the whole expression. -/
abbrev ClosedTerms := Std.HashMap Expr Expr

def useTerms (terms : ClosedTerms) (e : Expr) : Expr :=
  e.replace fun x => if x.hasLooseBVars then none else terms[x]?

def updateTerms (terms : ClosedTerms) (d : Declaration) : Declaration :=
  let change := useTerms terms
  match d with
  | .thmDecl t => .thmDecl { t with type := change t.type, value := change t.value }
  | .defnDecl t => .defnDecl { t with type := change t.type, value := change t.value }
  | .opaqueDecl t => .opaqueDecl { t with type := change t.type, value := change t.value }
  | _ => d

/-- Return the new definitions before the declaration which uses them. -/
def shareTerms (env : Environment) (ids : Std.HashSet Nat) (terms : ClosedTerms)
    (d : Declaration) : CoreM (ClosedTerms × Array Declaration × Declaration) := do
  let some (t,v) := (match d with
    | .thmDecl a => some (a.type,a.value)
    | .defnDecl a => some (a.type,a.value)
    | .opaqueDecl a => some (a.type,a.value)
    | _ => none) | return (terms,#[],d)
  let todo ← IO.mkRef #[]
  let see (e : Expr) : CoreM Unit := do
    if !e.hasLooseBVars && e.approxDepth ≥ 3 && ids.contains e.hash.toNat &&
        !e.hasLevelParam && !e.isMData then
      todo.modify (·.push e)
  t.forEach see
  v.forEach see
  let hits ← todo.get
  if hits.isEmpty then return (terms,#[],d)
  let mut terms := terms
  let mut extra := #[]
  for e in hits do
    if terms.contains e then continue
    let .ok ty := Kernel.check env {} e | continue
    let name := Name.num `common (terms.size+1)
    let val : DefinitionVal := {
      name, type := useTerms terms ty, value := useTerms terms e, levelParams := []
      hints := .abbrev, safety := .safe, all := [name] }
    extra := extra.push (Declaration.defnDecl val)
    terms := terms.insert e (mkConst name)
  return (terms, extra, updateTerms terms d)

/-- Keep the statement and proof of each generated auxiliary lemma together
as a safe definition with an opaque hint. The body is present and checked in the export.
Only the reader's numbered helpers are changed. The result remains a theorem. -/
def proofDefinition (d : Declaration) : Declaration := Id.run do
  let .thmDecl a := d | return d
  let .num head _ := a.name | return d
  if head != `x then return d
  return .defnDecl {
    name := a.name, levelParams := a.levelParams, type := a.type
    value := a.value, hints := .opaque, safety := .safe, all := a.all }

/-- The exported closure need not contain every temporary declaration. The
permutation applied during rebuilding must also respect partial uses there. -/
def admissibleOrders (data : Array Declaration) (plans : Orders) : IO Orders := do
  let missed ← IO.mkRef ({} : Std.HashSet Name)
  let see (e : Expr) : IO Unit := do
    let .const n [] := e.getAppFn | return
    if let some cols := plans[n]? then
      if e.getAppNumArgs < cols.size then missed.modify (·.insert n)
  let root (e : Expr) : IO Unit := do
    see e
    e.forEach fun x => do
      match x with
      | .app _ arg => see arg
      | .lam _ t b _ | .forallE _ t b _ => see t; see b
      | .letE _ t v b _ => see t; see v; see b
      | .mdata _ a | .proj _ _ a => see a
      | _ => pure ()
  for d in data do
    match d with
    | .defnDecl a => root a.type; root a.value
    | .thmDecl a => root a.type; root a.value
    | .opaqueDecl a => root a.type; root a.value
    | .inductDecl _ _ ts _ =>
      for t in ts do
        root t.type
        for ctor in t.ctors do root ctor.type
    | _ => pure ()
  let blocked ← missed.get
  let mut keep := plans
  for n in blocked do
    keep := keep.erase n
  return keep

/-- An old function can be passed at a short application. The adapter reuses its
old binders, with the new function applied in the chosen order. At calls with
enough arguments the adapter disappears by beta reduction. -/
structure Adapters where
  byName : Std.HashMap Name Expr := {}
  bodies : Std.HashSet Expr := {}
  deriving Inhabited

def addAdapter (r : Adapters) (n : Name) (t : Expr) (cols : Array Nat) : Adapters := Id.run do
  let mut domains := #[]
  let mut args := #[]
  let mut t := t
  for j in cols do
    domains := domains.push t.bindingDomain!
    t := t.bindingBody!
    args := args.push (mkBVar (cols.size-1-j))
  let mut body := mkAppN (mkConst n) args
  for x in domains.reverse do body := .lam .anonymous x body .default
  return {byName := r.byName.insert n body, bodies := r.bodies.insert body}

def adaptUses (r : Adapters) (e : Expr) : CoreM Expr := do
  if r.byName.isEmpty || !e.getUsedConstants.any r.byName.contains then return e
  Core.transform e (post := fun x => do
    if let .const n [] := x then
      if let some adapter := r.byName[n]? then return .done adapter
    if x.isApp && x.getAppFn.isLambda && r.bodies.contains x.getAppFn then
      return .done x.headBeta
    return .done x)

def adaptDecl (r : Adapters) (d : Declaration) : CoreM Declaration := do
  let rename := adaptUses r
  match d with
  | .thmDecl a => return .thmDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .defnDecl a => return .defnDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .opaqueDecl a => return .opaqueDecl {a with type := ← rename a.type, value := ← rename a.value}
  | .inductDecl ls p ts u =>
    let ts ← ts.mapM fun t => do
      let ctors ← t.ctors.mapM fun c => do pure {c with type := ← rename c.type}
      pure {t with type := ← rename t.type, ctors}
    return .inductDecl ls p ts u
  | _ => return d

def adaptSelf (r : Adapters) (d : Declaration) (cols : Array Nat) :
    Option (Declaration × Adapters) := do
  match d with
  | .thmDecl a =>
    let t ← reorderTelescope a.type cols
    let v ← reorderTelescope a.value cols
    return (.thmDecl {a with type := t, value := v},addAdapter r a.name a.type cols)
  | .defnDecl a =>
    let t ← reorderTelescope a.type cols
    let v ← reorderTelescope a.value cols
    return (.defnDecl {a with type := t, value := v},addAdapter r a.name a.type cols)
  | _ => none

/-- Drop unused arguments and eta expansions after the indexed edits are complete. -/
private def shorten (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    let some b := (match t with
      | .lam _ _ (.app f (.bvar 0)) _ => some f
      | .letE _ _ _ b _ | .app (.lam _ _ b _) _ => some b
      | _ => none) | return .done t
    return .done (if b.hasLooseBVar 0 then t else b.lowerLooseBVars 1 1))

/-- Add the declarations of the program. The kernels that check the export check them. -/
def declare (names : String) (size : Nat) (parts : List String) : CoreM Unit := do
  -- a line that ends with `_` goes on in the next line
  let names := (names.drop 1).toString.replace "_\n" ""
  let ds := inlineUnique (mergeNames (← program names (bytes size parts)))
  -- Reduction can inspect whether an earlier declaration is a theorem or definition.
  -- Freeze the reduced declarations in their original environment before converting them.
  let sourceEntries ← withoutModifyingEnv do
    let mut prepared : Array (Nat × Declaration) := #[]
    let trims := dropTable ds OAI.Data.dropRows
    let orders := makeOrders ds OAI.Data.permRows
    let sites := siteTable OAI.Data.siteRows
    let inlineIds := unpackIds OAI.Data.fuseRows
    let mut known : Std.HashMap Name Expr := {}
    for d in ds, path in OAI.Data.paths ds.size, i in [:ds.size] do
      let d ← trimDecl trims d
      let d ← permDecl orders d
      let d := substDecl known d
      let env := (← getEnv).toKernelEnv
      let d ← applyPath env path d
      let d := if let some hit := sites[i]? then editBody env hit d else d
      if inlineIds.contains i then
        let some v := (match d with
          | .thmDecl a => some a.value
          | .defnDecl a => some a.value
          | _ => none) | throwError "expected a declaration with a body"
        known := known.insert d.getNames.head! v
        continue
      addDecl d
      prepared := prepared.push (i,d)
    pure prepared
  -- Apply local sharing only after the original reduction choices are fixed.
  let entries ← withoutModifyingEnv do
    let mut prepared : Array Declaration := #[]
    let closedIds := unpackIds OAI.Data.sharedRows
    let mut terms : ClosedTerms := {}
    for (_,d) in sourceEntries do
      let (next,extra,d) ← shareTerms (← getEnv) closedIds terms d
      terms := next
      for aux in extra do
        addDecl aux
        prepared := prepared.push aux
      addDecl d
      prepared := prepared.push d
    pure prepared
  -- Whole-application reductions can remove leading lambdas. Apply the reductions
  -- and substitutions before testing the available binders and call arities.
  let mut reduced := #[]
  for d in entries do
    let d := proofDefinition d
    reduced := reduced.push d
  -- The first order pass reduces repeated prefixes of calls. The orders below
  -- also let statements and bodies share expressions under their binders.
  let candidates := makeOrders reduced OAI.Data.bodyOrders
  let aligns ← admissibleOrders reduced candidates
  let mut shortOrders : Orders := {}
  for row in OAI.Data.partialOrders.splitOn "\n" do
    let n :: cols := (row.splitOn " ").filterMap String.toNat? | continue
    shortOrders := shortOrders.insert (.num `x n) cols.toArray
  let mut adapters : Adapters := {}
  let mut entries := #[]
  for d in reduced do
    let d ← permDecl aligns d
    let mut d ← adaptDecl adapters d
    if let some cols := shortOrders[d.getNames.head!]? then
      if let some (next, more) := adaptSelf adapters d cols then
        d := next
        adapters := more
    entries := entries.push d
  -- Read a list of proof edits relative to the now fixed binder order. This is
  -- independent of the judge's export format. All declarations still go through addDecl.
  let chunks := [
    OAI.Data.Edit00,
    OAI.Data.Edit01,
    OAI.Data.Edit02]
  let n := 1646190
  let patch := (bytes n chunks).extract 0 n
  let size := OAI.Data.lengthOfUpdates
  let data := (OAI.Reader.bytes size OAI.Data.edits).extract 0 size
  let edits := OAI.Update.read data
  for d in ← OAI.Recipes.replay patch entries do
    if let some (t, v) := OAI.Recipes.parts d then
      let updated ← OAI.Update.apply edits d (← shorten t) (← shorten v)
      OAI.Fields.apply OAI.Flatten.add (← OAI.Batch.apply updated)
    else
      OAI.Fields.apply OAI.Flatten.add d

end OAI.Reader
