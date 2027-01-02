import OAI.Reduce
import OAI.Reductions0
import OAI.Types
import OAI.Share

/-!
# The reader

This is the arithmetic decoder from the checking-cost records, adapted to support
polymorphic declarations in the axioms proof. The file `OAI.Types` contains a
universe table, including the parameters bound by each declaration. For constants in
the program the header may refer back to a previous type (`@` for its recursor) or
constant (`!` for a new universe instance). No proof depends on the decoder.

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
        | .const (.num (.str .anonymous "prev") t) us =>
          pure (.const (← rd σ.con t).constName! us)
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
    let v ← tree σ 9 (mix k 79 0 0) (mix 80 0 0 0)
    give σ (.sort Universes.levels[v.toNat]!) 94
  else
    let q ← tree σ 16 (mix 81 0 0 0) (mix 82 0 0 0)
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

/-- The names in the header, with indices into the universe table. -/
def readConst (s : String) : Expr :=
  match s.splitOn " " with
  | [n, us] => .const (toName n) ((us.splitOn ",").map fun u => Universes.levels[u.toNat!]!)
  | _ => .const (toName s) []
where
  toName (s : String) : Name :=
    if s.startsWith "@" then .num .anonymous (s.drop 1).toNat!
    else if s.startsWith "!" then .num `prev (s.drop 1).toNat!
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
    let params := Universes.params i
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
      -- Substitute short, monomorphic definitions at their uses.
      let inlineValue := kind == 1 && params.isEmpty && value.approxDepth <= 18
      newConst σ (if inlineValue then value else .const name [])
      let hints : ReducibilityHints :=
        if hint == 0 then .opaque else if hint == 1 then .abbrev else .regular (hint - 2)
      let d : Declaration :=
        if kind == 0 then .thmDecl { name, levelParams := params, type, value, all := [name] }
        else if kind == 1 then
          .defnDecl { name, levelParams := params, type, value, hints, safety := .safe,
                      all := [name] }
        else .opaqueDecl { name, levelParams := params, type, value, isUnsafe := false,
                                all := [name] }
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
      out := out.push <| .inductDecl params np.toNat [{ name, type, ctors := ctors.toList }] false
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

/-- Read the proof and add its declarations in dependency order. -/
def declare (names : String) (size : Nat) (parts : List String) : CoreM Unit := do
  let names := (names.drop 1).toString.replace "_\n" ""
  let ds ← program names (bytes size parts)
  Share.declare (← Reduce.reduce ds (Reduce.Reductions0))

end OAI.Reader
