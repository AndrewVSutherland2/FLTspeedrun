import OAI.Terms

/-!
# Learning abbreviations from a finished proof

The score counts every distinct subterm of the proof once. The same few steps, however, occur
in thousands of places with different arguments or below different numbers of binders, and
there every copy is charged. This file takes a finished proof, looks for such repetitions, and
states the proof again with shorter terms.

`Graph` holds all terms of the proof, with one node for each distinct term and the number of
references to it, so the price of a change in the whole proof is known exactly. The passes are:

* `mergeClosed`: one term for each instance and each proof of a closed proposition.
* `dropBinders`, `project`, `contract`: `f` for `fun x => f x`, a primitive projection for a
  projection function, and the value of a function that is hardly ever called.
* `round`: abbreviations. We look for applications with a frequent head in one of the
  arguments, for projections in the middle of an application, and for functions with a frequent
  head. The most specific pattern that covers all places becomes a closed function
  `fun x₁ … xₖ => pattern`, and the places apply it to what differs between them. Such a
  function is written out only once, and it needs neither a name nor a statement.
* `reuse`: calls of closed functions that occur in the proof anyway.
* `shareAll`: local names for terms that recur under different numbers of binders.
* `align`: unused local names around a term, which make it equal to a copy further inside.
* `mergeLemmas`: one proof for each lemma that is written out.
* `finishBinders`: eta contraction across whole argument lists (by Deicyde, as the search for
  prefixes in `pairs`).
* `reorder`: parameters that take few different values come first, so that calls share more.
* `nameTerms`, as the last step: names in front of a term, which make it equal to a term that
  occurs elsewhere below more binders.

The results are ordinary declarations, so every kernel can check them.
-/

namespace ShortFLT.Learn
open Lean Meta
open ShortFLT.Terms (Store)

unsafe def addrImpl (e : Expr) : Nat := (ptrAddrUnsafe e).toNat

/-- The address of an expression. The graph keeps the expressions of its nodes alive. -/
@[implemented_by addrImpl] opaque addr (e : Expr) : Nat

/-! ### Recorded decisions

Most of the time goes into attempts that do not pay. A search therefore writes down what it did,
and the build does only that. `OAI.Found` has one string for each pass of this kind, with six
bits in a letter. A term is given by the last bits of a hash, or by its number in the graph at
that time. A wrong record gives a longer proof or one that a kernel rejects, never an accepted
wrong one. -/

/-- The last bits of a number as `n` letters. -/
def letters (k n : Nat) : String := String.ofList <|
  (List.range n).reverse.map fun i => Char.ofNat (k / 64 ^ i % 64 + 40)

/-- The number in the `n` letters from position `i` on. -/
def number (s : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut k := 0
  for j in [i:i + n] do k := k * 64 + (s[j]!.toNat - 40)
  return k

/-- The part of a hash that is written down for a term, as seven letters. -/
@[inline] def key (h : UInt64) : Nat := h.toNat % 4398046511104

/-- For a term inside of a region, four letters are enough. -/
@[inline] def shortKey (h : UInt64) : Nat := h.toNat % 16777216

def writeKeys (l : Array Nat) : String := String.join (l.toList.map (letters · 7))

def readKeys (s : String) : Std.HashSet Nat := Id.run do
  let s := s.toUTF8
  let mut r := {}
  for i in [0:s.size / 7] do r := r.insert (number s (7 * i) 7)
  return r

/-- A number in digits of five bits, the last digit first. All written digits but the last have 32
more. -/
partial def digits (n : Nat) (s : String) : String :=
  if n < 32 then s.push (Char.ofNat (40 + n)) else
    digits (n / 32) (s.push (Char.ofNat (72 + n % 32)))

/-- Read a number from position `i` on. Returns it with the position behind it. -/
partial def readDigits (s : ByteArray) (i shift acc : Nat) : Nat × Nat :=
  let d := s[i]!.toNat - 40
  if d < 32 then (acc + (d <<< shift), i + 1) else
    readDigits s (i + 1) (shift + 5) (acc + ((d - 32) <<< shift))

/-- The places of patterns, as in `pairs`: for each pattern the argument with its link, the number
of places, and the distance of each term to the one before. -/
def writePlaces (l : Array (Array Nat)) : String := Id.run do
  let mut s := ""
  for a in l do
    s := digits a.size (digits (a[0]! % 4096) s)
    let mut last := 0
    for p in a do
      s := digits (p / 4096 - last) s
      last := p / 4096
  return s

def readPlaces (text : String) : Array (Array Nat) := Id.run do
  let s := text.toUTF8
  let mut out := #[]
  let mut i := 0
  while i < s.size do
    let (link, j) := readDigits s i 0 0
    let (n, j) := readDigits s j 0 0
    let mut a := Array.mkEmpty n
    let mut last := 0
    i := j
    for _ in [0:n] do
      let (d, j) := readDigits s i 0 0
      last := last + d
      i := j
      a := a.push (4096 * last + link)
    out := out.push a
  return out

/-- Pairs of nodes, which are ordered by the first one. -/
def writePairs (l : Array (Nat × Nat)) : String := Id.run do
  let mut s := ""
  let mut last := 0
  for (e, r) in l do
    s := digits r (digits (e - last) s)
    last := e
  return s

def readPairs (text : String) : Array (Nat × Nat) := Id.run do
  let s := text.toUTF8
  let mut out := #[]
  let mut i := 0
  let mut e := 0
  while i < s.size do
    let (d, j) := readDigits s i 0 0
    let (r, j) := readDigits s j 0 0
    e := e + d
    i := j
    out := out.push (e, r)
  return out

/-- The local names that a search has introduced in a region: the terms for each turn. -/
abbrev Names := Array (Array Nat)

/-- For each region its key, the number of turns, and the length of each turn before its keys. -/
def writeNames (l : Array (Nat × Names)) : String := String.join <| l.toList.map fun (r, turns) =>
  letters r 7 ++ letters turns.size 1 ++ String.join (turns.toList.map fun t =>
    letters t.size 2 ++ String.join (t.toList.map (letters · 4)))

def readNames (s : String) : Std.HashMap Nat Names := Id.run do
  let s := s.toUTF8
  let mut r := {}
  let mut i := 0
  while i + 8 ≤ s.size do
    let k := number s i 7
    let n := number s (i + 7) 1
    i := i + 8
    let mut turns := #[]
    for _ in [0:n] do
      let m := number s i 2
      turns := turns.push ((Array.range m).map fun j => number s (i + 2 + 4 * j) 4)
      i := i + 2 + 4 * m
    r := r.insert k turns
  return r

/-! ### The graph

A node is a number: four bits for the kind of the term, then two numbers for its parts.
Kinds: 0 bound variable, 1 sort, 2 constant, 3 application, 4 lambda, 5 function type,
6 let (type, and a node of kind 9 for value and body), 7 projection, 8 literal. -/

@[inline] def pack (t a b : Nat) : Nat := t ||| (a <<< 4) ||| (b <<< 33)
@[inline] def kind (k : Nat) : Nat := k &&& 15
@[inline] def fst (k : Nat) : Nat := (k >>> 4) &&& 536870911
@[inline] def snd (k : Nat) : Nat := k >>> 33

/-- The kernel compares instances for the completions of the algebraic numbers and for tensor
products by unfolding them, unless both sides are written in the same way. Their types and
instances therefore stay as they are, with the proofs that a number is prime on which they
depend. -/
def isDelicate (n : Name) : Bool :=
  let s := n.toString
  ["Padic", "Witt", "Completion", "AlgebraicClosure", "Jets.", "Valued", "Perfection",
    "PreTilt", "instFact", "fact_prime", "Fact.mk", "TensorProduct"].any fun t =>
      (s.splitOn t).length > 1

/-- Whether a type is a class, or a copy of a class that `OAI.World` has made. The name of a copy
has the original one after `w`, and then `@` with the levels. -/
def isClassLike (t : Expr) : MetaM Bool := do
  if (← isClass? t).isSome then return true
  let some n := t.getForallBody.getAppFn.constName? | return false
  let parts := (n.components.dropWhile (· != `w)).drop 1
  let original := (parts.takeWhile (· != .mkSimple "@")).foldl (· ++ ·) .anonymous
  return isClass (← getEnv) original

/-- Whether a term is a calculation of `OAI.Congruence`. To know its type, one has to carry it
out. The kernels do that quickly, but `whnf` does not. -/
def isCalc (e : Expr) : Bool := match e.getAppFn with
  | .const (.str (.str _ "Tab") "calc") _ => true
  | _ => false

/-- Whether the proof in a function is a calculation. -/
def endsInCalc : Expr → Bool
  | .lam _ _ b _ | .letE _ _ _ b _ => endsInCalc b
  | e => isCalc e

def maxSize : Nat := 1152921504606846976

structure Graph where
  /-- The nodes. The number 0 is not used. -/
  key : Array Nat := #[0]
  tab : Std.HashMap Nat Nat := {}
  /-- One more than the largest index of a variable that is free in the term. -/
  range : Array Nat := #[0]
  expr : Array Expr := #[default]
  /-- The size of the term when it is written out without sharing, up to `maxSize`. -/
  size : Array Nat := #[0]
  /-- Whether the term mentions one of the completed fields, see `isDelicate`. -/
  delicate : Array Bool := #[false]
  ids : Std.HashMap Nat Nat := {}
  leaves : Array Expr := #[]
  prices : Array Nat := #[]
  leafId : Std.HashMap Expr Nat := {}
  leafDelicate : Array Bool := #[]
  /-- A hash for each leaf. That of an expression has 32 bits only. -/
  leafCode : Array UInt64 := #[]
  /-- The number of references to a node. -/
  rc : Array Nat := #[0]
  /-- A node with an equal term that is written in place of this one, or 0. -/
  rep : Array Nat := #[0]
  cost : Nat := 0
  deriving Inhabited

namespace Graph

@[inline] def exprOf (g : Graph) (k : Nat) : Expr :=
  match kind k with
  | 0 => .bvar (fst k)
  | 3 => .app g.expr[fst k]! g.expr[snd k]!
  | 4 => .lam `x g.expr[fst k]! g.expr[snd k]! .default
  | 5 => .forallE `x g.expr[fst k]! g.expr[snd k]! .default
  | 6 => let p := g.key[snd k]!; .letE `x g.expr[fst k]! g.expr[fst p]! g.expr[snd p]! false
  | 7 => match g.leaves[fst k]! with
    | .proj s i _ => .proj s i g.expr[snd k]!
    | e => e
  | 9 => default
  | _ => g.leaves[fst k]!

@[inline] def delicateOf (g : Graph) (k : Nat) : Bool :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => g.delicate[fst k]! || g.delicate[snd k]!
  | 7 => g.delicate[snd k]!
  | 2 => g.leafDelicate[fst k]!
  | _ => false

@[inline] def rangeOf (g : Graph) (k : Nat) : Nat :=
  match kind k with
  | 0 => fst k + 1
  | 3 | 6 => max g.range[fst k]! g.range[snd k]!
  | 4 | 5 | 9 => max g.range[fst k]! (g.range[snd k]! - 1)
  | 7 => g.range[snd k]!
  | _ => 0

@[inline] def sizeOf (g : Graph) (k : Nat) : Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => min maxSize (g.size[fst k]! + g.size[snd k]! + 1)
  | 7 => min maxSize (g.size[snd k]! + 1)
  | _ => 1

/-- The node for a term, given by its parts. -/
def node (g : Graph) (k : Nat) : Nat × Graph :=
  let i := g.key.size
  let tab := g.tab
  let g := { g with tab := {} }
  match tab.getThenInsertIfNew? k i with
  | (some i, tab) => (i, { g with tab })
  | (none, tab) =>
    let s := g.sizeOf k
    let e := g.exprOf k
    let r := g.rangeOf k
    let d := g.delicateOf k
    (i, { g with
      delicate := g.delicate.push d, size := g.size.push s
      key := g.key.push k, tab, range := g.range.push r
      expr := g.expr.push e, ids := g.ids.insert (addr e) i
      rc := g.rc.push 0, rep := g.rep.push 0 })

@[inline] def app (g : Graph) (f a : Nat) : Nat × Graph := g.node (pack 3 f a)

/-- A sort, a constant, a literal, or the field name of a projection. -/
def leaf (g : Graph) (e : Expr) : Nat × Graph :=
  match g.leafId[e]? with
  | some i => (i, g)
  | none =>
    let i := g.leaves.size
    let p := match e with
      | .const _ us => 9 + 4 * us.length
      | .lit (.natVal n) => 5 + (max (Nat.log2 n + 1) 1 + 7) / 8
      | .lit (.strVal s) => 5 + s.utf8ByteSize
      | _ => 5
    let d := match e with
      | .const n _ => isDelicate n
      | _ => false
    let c := match e with
      | .const n us => us.foldl (fun h u => mixHash h (hash u)) (mixHash 2 (hash n))
      | .proj n i _ => mixHash (hash n) (hash i)
      | .lit (.natVal n) => mixHash 4 (hash (toString n))
      | .lit (.strVal s) => mixHash 5 (hash s)
      | e => mixHash 1 e.hash
    (i, { g with
      leaves := g.leaves.push e, prices := g.prices.push p, leafId := g.leafId.insert e i
      leafDelicate := g.leafDelicate.push d, leafCode := g.leafCode.push c })

/-- The canonical bytes of a node. -/
@[inline] def price (prices : Array Nat) (k : Nat) : Nat :=
  match kind k with
  | 0 => 5
  | 3 | 4 | 5 => 9
  | 6 | 7 => 13
  | 9 => 0
  | _ => prices[fst k]!

@[inline] def pushKids (st : Array Nat) (k : Nat) : Array Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => (st.push (fst k)).push (snd k)
  | 7 => st.push (snd k)
  | _ => st

partial def incGo (key rep prices : Array Nat) (st rc : Array Nat) (cost : Nat) :
    Array Nat × Nat :=
  if st.size == 0 then (rc, cost) else
  let e := st.back!
  let st := st.pop
  let r := rc[e]!
  let rc := rc.set! e (r + 1)
  if r > 0 then incGo key rep prices st rc cost else
  let p := rep[e]!
  if p != 0 then incGo key rep prices (st.push p) rc cost else
  let k := key[e]!
  incGo key rep prices (pushKids st k) rc (cost + price prices k)

partial def decGo (key rep prices : Array Nat) (st rc : Array Nat) (cost : Nat) :
    Array Nat × Nat :=
  if st.size == 0 then (rc, cost) else
  let e := st.back!
  let st := st.pop
  let r := rc[e]! - 1
  let rc := rc.set! e r
  if r > 0 then decGo key rep prices st rc cost else
  let p := rep[e]!
  if p != 0 then decGo key rep prices (st.push p) rc cost else
  let k := key[e]!
  decGo key rep prices (pushKids st k) rc (cost - price prices k)

/-- Add a reference to each of the nodes. -/
def inc (g : Graph) (es : Array Nat) : Graph :=
  let rc := g.rc
  let g := { g with rc := #[] }
  let (rc, cost) := incGo g.key g.rep g.prices es rc g.cost
  { g with rc, cost }

/-- Drop a reference to each of the nodes. -/
def dec (g : Graph) (es : Array Nat) : Graph :=
  let rc := g.rc
  let g := { g with rc := #[] }
  let (rc, cost) := decGo g.key g.rep g.prices es rc g.cost
  { g with rc, cost }

/-- Write the node `s` in place of the node `e`, where `s = 0` stands for `e` itself. -/
def replace (g : Graph) (e s : Nat) : Graph :=
  let old := g.rep[e]!
  if g.rc[e]! == 0 then { g with rep := g.rep.set! e s } else
  let k := g.key[e]!
  let g := if s == 0 then
      let g := g.inc (pushKids #[] k)
      { g with cost := g.cost + price g.prices k }
    else g.inc #[s]
  let g := if old == 0 then
      let g := g.dec (pushKids #[] k)
      { g with cost := g.cost - price g.prices k }
    else g.dec #[old]
  { g with rep := g.rep.set! e s }

/-- The parts of the term that is written for a node. -/
partial def view (g : Graph) (e : Nat) : Nat :=
  let r := g.rep[e]!
  if r == 0 then g.key[e]! else g.view r

/-- A hash of a closed term which does not depend on the numbers of nodes. -/
@[inline] def codeOf (g : Graph) (e : Nat) : UInt64 :=
  mixHash g.expr[e]!.hash (hash g.size[e]!)

/-- The way from a term to its head: through functions of applications, and through the terms
that open projections are taken of. All arguments on the way are listed, the first one first. The
number `form` stands for the positions of the projections, and is 0 if there are none. -/
structure Spine where
  head : Nat
  form : UInt64
  args : List Nat
  deriving Inhabited

partial def spineGo (g : Graph) (e : Nat) (args : List Nat) (form : UInt64) (n : Nat) : Spine :=
  let k := g.view e
  if g.range[e]! == 0 then ⟨e, form, args⟩ else
  if kind k == 3 then g.spineGo (fst k) (snd k :: args) form (n + 1) else
  if kind k == 7 then g.spineGo (snd k) args (mixHash form (mixHash g.leafCode[fst k]! (hash n))) n
  else ⟨e, form, args⟩

@[inline] def spine (g : Graph) (e : Nat) : Spine := g.spineGo e [] 0 0

/-- The body of a function or product where the variable occurs as an argument of the head only.
The arguments are those that do not mention it, and `form` has the positions of the others. -/
def spineBelow (g : Graph) (e : Nat) : Option Spine := Id.run do
  let k := g.view e
  let b := snd k
  if (kind k != 4 && kind k != 5) || g.range[b]! == 0 then return none
  let s := g.spineGo b [] 0 0
  let mut form := mixHash s.form (hash (kind k))
  let mut args := []
  let mut found := false
  for a in s.args do
    if g.view a == 0 then
      form := mixHash form 1
      found := true
    else
      if g.range[a]! != 0 && g.expr[a]!.hasLooseBVar 0 then return none
      form := mixHash form 2
      args := a :: args
  if !found then return none
  return some { s with form, args := args.reverse }

/-- Terms with more symbols than this are changed and compared with a memory. They can have the same
part so often that it takes for ever otherwise. -/
def large : Nat := 2000

/-- The term `e` with every free variable from `c` on lowered by one, for large terms. -/
partial def lowerLarge (e c : Nat) (memo : Std.HashMap Nat Nat) (g : Graph) :
    Nat × Std.HashMap Nat Nat × Graph :=
  if g.range[e]! ≤ c then (e, memo, g) else
  if let some r := memo[e * 4096 + c]? then (r, memo, g) else
  let k := g.view e
  let q := kind k
  let (r, memo, g) := if q == 0 then
      let (r, g) := g.node (pack 0 (fst k - 1) 0)
      (r, memo, g)
    else
      let (i, memo, g) := if q == 7 then (fst k, memo, g) else lowerLarge (fst k) c memo g
      let (j, memo, g) :=
        lowerLarge (snd k) (if q == 4 || q == 5 || q == 9 then c + 1 else c) memo g
      let (r, g) := g.node (pack q i j)
      (r, memo, g)
  (r, memo.insert (e * 4096 + c) r, g)

/-- The term `e` with every free variable from `c` on lowered by one. -/
partial def lowerNode (g : Graph) (e c : Nat) : Nat × Graph :=
  if g.range[e]! ≤ c then (e, g) else
  if g.size[e]! > large then (let (r, _, g) := lowerLarge e c {} g; (r, g)) else
  let k := g.view e
  match kind k with
  | 0 => g.node (pack 0 (fst k - 1) 0)
  | 7 =>
    let (j, g) := g.lowerNode (snd k) c
    g.node (pack 7 (fst k) j)
  | q =>
    let (i, g) := g.lowerNode (fst k) c
    let (j, g) := g.lowerNode (snd k) (if q == 4 || q == 5 || q == 9 then c + 1 else c)
    g.node (pack q i j)

/-- Whether a node can be the head of a pattern. -/
def isHead (g : Graph) (h : Nat) : Bool :=
  g.range[h]! == 0 && (let t := kind (g.view h); t == 2 || t == 3 || t == 4 || t == 7) &&
    !isCalc g.expr[h]!

partial def loadGo (st : Array Expr) (loc : Std.HashMap Nat Nat) (g : Graph) :
    Std.HashMap Nat Nat × Graph :=
  if st.size == 0 then (loc, g) else
  let e := st.back!
  let look (loc : Std.HashMap Nat Nat) (g : Graph) (e : Expr) : Nat :=
    match g.ids[addr e]? with
    | some i => i
    | none => loc.getD (addr e) 0
  if look loc g e != 0 then loadGo st.pop loc g else
  let two (st : Array Expr) (loc : Std.HashMap Nat Nat) (g : Graph) (t : Nat) (a b : Expr) :=
    let i := look loc g a
    let j := look loc g b
    if i != 0 && j != 0 then
      let (n, g) := g.node (pack t i j)
      loadGo st.pop (loc.insert (addr e) n) g
    else
      let st := if j == 0 then st.push b else st
      loadGo (if i == 0 then st.push a else st) loc g
  match e with
  | .app f a => two st loc g 3 f a
  | .lam _ a b _ => two st loc g 4 a b
  | .forallE _ a b _ => two st loc g 5 a b
  | .letE _ a v b _ =>
    let i := look loc g a
    let j := look loc g v
    let l := look loc g b
    if i != 0 && j != 0 && l != 0 then
      let (p, g) := g.node (pack 9 j l)
      let (n, g) := g.node (pack 6 i p)
      loadGo st.pop (loc.insert (addr e) n) g
    else
      let st := if l == 0 then st.push b else st
      let st := if j == 0 then st.push v else st
      loadGo (if i == 0 then st.push a else st) loc g
  | .proj s i x =>
    let j := look loc g x
    if j == 0 then loadGo (st.push x) loc g else
    let (l, g) := g.leaf (.proj s i (.sort .zero))
    let (n, g) := g.node (pack 7 l j)
    loadGo st.pop (loc.insert (addr e) n) g
  | .mdata _ x =>
    let j := look loc g x
    if j == 0 then loadGo (st.push x) loc g else loadGo st.pop (loc.insert (addr e) j) g
  | .bvar i =>
    let (n, g) := g.node (pack 0 i 0)
    loadGo st.pop (loc.insert (addr e) n) g
  | _ =>
    let t := match e with | .sort _ => 1 | .const .. => 2 | _ => 8
    let (l, g) := g.leaf e
    let (n, g) := g.node (pack t l 0)
    loadGo st.pop (loc.insert (addr e) n) g

/-- Read expressions into the graph. -/
def load (g : Graph) (es : Array Expr) : Array Nat × Graph :=
  let (loc, g) := loadGo es.reverse {} g
  (es.map fun e => match g.ids[addr e]? with
    | some i => i
    | none => loc.getD (addr e) 0, g)

/-- A new graph with the terms of the given nodes, all replacements carried out. -/
partial def rebuildGo (g : Graph) (st mp : Array Nat) (h : Graph) : Array Nat × Graph :=
  if st.size == 0 then (mp, h) else
  let e := st.back!
  if mp[e]! != 0 then g.rebuildGo st.pop mp h else
  let r := g.rep[e]!
  if r != 0 then
    let m := mp[r]!
    if m != 0 then g.rebuildGo st.pop (mp.set! e m) h else g.rebuildGo (st.push r) mp h
  else
  let k := g.key[e]!
  match kind k with
  | 3 | 4 | 5 | 6 | 9 =>
    let i := mp[fst k]!
    let j := mp[snd k]!
    if i != 0 && j != 0 then
      let (n, h) := h.node (pack (kind k) i j)
      g.rebuildGo st.pop (mp.set! e n) h
    else
      let st := if j == 0 then st.push (snd k) else st
      g.rebuildGo (if i == 0 then st.push (fst k) else st) mp h
  | 7 =>
    let j := mp[snd k]!
    if j == 0 then g.rebuildGo (st.push (snd k)) mp h else
    let (n, h) := h.node (pack 7 (fst k) j)
    g.rebuildGo st.pop (mp.set! e n) h
  | _ =>
    let (n, h) := h.node k
    g.rebuildGo st.pop (mp.set! e n) h

def rebuild (g : Graph) (roots : Array Nat) : Array Nat × Graph :=
  -- Tables of the final size need not grow.
  let n := g.key.size
  let one {α : Type} (x : α) : Array α := (Array.mkEmpty n).push x
  let h : Graph := {
    key := one 0, range := one 0, expr := one default, size := one 0, delicate := one false
    rc := one 0, rep := one 0, tab := .emptyWithCapacity n, ids := .emptyWithCapacity n
    leaves := g.leaves, prices := g.prices, leafId := g.leafId, leafDelicate := g.leafDelicate
    leafCode := g.leafCode }
  let (mp, h) := g.rebuildGo roots.reverse (Array.replicate g.key.size 0) h
  let rs := roots.map (mp[·]!)
  (rs, h.inc rs)

/-- Whether `e` is `a` with its free variables raised by `d`, below `c` binders, for large terms.
The memory has what is compared already. -/
partial def isLiftLarge (g : Graph) (a e d c : Nat) (seen : Std.HashSet (Nat × Nat)) :
    Bool × Std.HashSet (Nat × Nat) :=
  if g.range[a]! ≤ c then (a == e, seen) else
  let m := (a * 4096 + c, e)
  if seen.contains m then (true, seen) else
  let k := g.key[a]!
  let l := g.key[e]!
  let q := kind k
  if q != kind l then (false, seen) else
  if q == 0 then (fst l == fst k + d, seen) else
  if q == 7 && fst k != fst l then (false, seen) else
  let (r, seen) := if q == 7 then (true, seen) else isLiftLarge g (fst k) (fst l) d c seen
  if !r then (false, seen) else
  let (r, seen) :=
    isLiftLarge g (snd k) (snd l) d (if q == 4 || q == 5 || q == 9 then c + 1 else c) seen
  (r, seen.insert m)

/-- Whether `e` is `a` with its free variables raised by `d`, below `c` binders. -/
partial def isLift (g : Graph) (a e d c : Nat) : Bool :=
  if g.range[a]! ≤ c then a == e else
  if g.size[a]! > large then (isLiftLarge g a e d c {}).1 else
  let k := g.key[a]!
  let l := g.key[e]!
  kind k == kind l && match kind k with
    | 0 => fst l == fst k + d
    | 3 | 6 => g.isLift (fst k) (fst l) d c && g.isLift (snd k) (snd l) d c
    | 4 | 5 | 9 => g.isLift (fst k) (fst l) d c && g.isLift (snd k) (snd l) d (c + 1)
    | 7 => fst k == fst l && g.isLift (snd k) (snd l) d c
    | _ => false

/-- Whether the pattern `p`, whose `n` outer variables stand for `args`, is `e`, for large terms. -/
partial def fitsLarge (g : Graph) (n : Nat) (args : Array Nat) (p e d : Nat)
    (seen : Std.HashSet (Nat × Nat)) : Bool × Std.HashSet (Nat × Nat) :=
  if g.range[p]! ≤ d then (p == e, seen) else
  let m := (p * 4096 + d, e)
  if seen.contains m then (true, seen) else
  let k := g.view p
  let q := kind k
  if q == 0 then
    let a := args[n - 1 - (fst k - d)]!
    (if d == 0 then a == e else g.isLift a e d 0, seen)
  else
  let l := g.view e
  if q != kind l || q == 7 && fst k != fst l then (false, seen) else
  let (r, seen) := if q == 7 then (true, seen) else fitsLarge g n args (fst k) (fst l) d seen
  if !r then (false, seen) else
  let (r, seen) :=
    fitsLarge g n args (snd k) (snd l) (if q == 4 || q == 5 || q == 9 then d + 1 else d) seen
  (r, seen.insert m)

/-- Whether the pattern `p`, whose `n` outer variables stand for `args`, is `e`. -/
partial def fits (g : Graph) (n : Nat) (args : Array Nat) (p e d : Nat) : Bool :=
  if g.range[p]! ≤ d then p == e else
  if g.size[p]! > large then (fitsLarge g n args p e d {}).1 else
  let k := g.view p
  if kind k == 0 then
    let a := args[n - 1 - (fst k - d)]!
    if d == 0 then a == e else g.isLift a e d 0
  else
  let l := g.view e
  kind k == kind l && match kind k with
    | 3 | 6 => g.fits n args (fst k) (fst l) d && g.fits n args (snd k) (snd l) d
    | 4 | 5 | 9 => g.fits n args (fst k) (fst l) d && g.fits n args (snd k) (snd l) (d + 1)
    | 7 => fst k == fst l && g.fits n args (snd k) (snd l) d
    | _ => false

end Graph

/-! ### The declarations -/

/-- The terms of a declaration that are charged, and the charge for the declaration. -/
def termsOf (p : Store) (n : Name) : Array Expr × Nat :=
  match p[n]! with
  | .inductInfo a =>
    (#[a.type] ++ (a.ctors.map fun k => p[k]!.type).toArray, 21 + 4 * a.ctors.length)
  | .thmInfo a => (#[a.type, a.value], 13)
  | .defnInfo a => (#[a.type, a.value], 18)
  | .opaqueInfo a => (#[a.type, a.value], 13)
  | _ => (#[], 0)

/-- Universe parameters by position, as in the score. -/
def levelName (i : Nat) : Name := (`u).appendIndexAfter i

def canonicalLevels (ps : List Name) (e : Expr) : Expr :=
  if ps.isEmpty then e else
    e.instantiateLevelParams ps ((List.range ps.length).map fun i => .param (levelName i))

/-! ### Patterns -/

/-- An abbreviation, with the values of its parameters at every place that it covers. -/
structure Pattern where
  fn : Expr
  args : Array (Array Nat)

abbrev Types := IO.Ref (Std.HashMap Nat Expr)

def typeOfHead (g : Graph) (types : Types) (h : Nat) : MetaM Expr := do
  if let some t := (← types.get)[h]? then return t
  let t ← inferType g.expr[h]!
  types.modify (·.insert h t)
  return t

/-- The term `e` with unknowns for the arguments on the way to its head. The result has the
unknowns, the term and its type. -/
def unknowns (g : Graph) (types : Types) (e : Nat) (below := false) :
    MetaM (Option (Array Expr × Expr × Expr)) := do
  -- With `below`, the term is the body of a function, and its variable gets the name `z`.
  let z := Expr.fvar (← mkFreshFVarId)
  let mut domain : Option Expr := none
  -- The way from the head to `e`: arguments, and the fields of projections.
  let mut way : List (Option Expr) := []
  let mut h := e
  let mut k := g.view h
  while g.range[h]! != 0 && (kind k == 3 || kind k == 7) do
    if kind k == 3 then
      way := (if below && g.view (snd k) == 0 then some z else none) :: way
      h := fst k
    else
      way := some g.leaves[fst k]! :: way
      h := snd k
    k := g.view h
  let mut t := g.expr[h]!
  let mut ty ← typeOfHead g types h
  let mut xs := #[]
  let mut j := 0
  for f in way do
    match f with
    | none =>
      unless ty.isForall do
        ty ← whnf (ty.instantiateRevRange j xs.size xs)
        j := xs.size
        unless ty.isForall do return none
      let d := ty.bindingDomain!.instantiateRevRange j xs.size xs
      if d.hasFVar then return none
      let x ← mkFreshExprMVar d
      xs := xs.push x
      t := .app t x
      ty := ty.bindingBody!
    | some (.fvar _) =>
      ty := ty.instantiateRevRange j xs.size xs
      j := xs.size
      unless ty.isForall do ty ← whnf ty
      unless ty.isForall do return none
      let d := ty.bindingDomain!
      if d.hasFVar then return none
      match domain with
      | none => domain := some d
      | some d' => unless ← isDefEq d d' do return none
      t := .app t z
      ty := ty.bindingBody!.instantiate1 z
    | some f =>
      let .proj s i _ := f | return none
      t := .proj s i t
      ty ← inferType t
      j := xs.size
  ty := ty.instantiateRevRange j xs.size xs
  match domain with
  | none => return some (xs, t, ty)
  | some d => return some (xs, .lam `x d (t.abstract #[z]) .default, .sort .zero)

/-- If all entries of a column have the same head and the same projections on the way to it, the
columns of the arguments. -/
def commonHead (g : Graph) (c : Array Nat) : Option (Array (Array Nat)) := Id.run do
  let s := g.spine c[0]!
  if s.args.isEmpty || !g.isHead s.head then return none
  let r := s.args.length
  let mut cols := Array.replicate r (Array.mkEmpty c.size)
  for e in c do
    let s' := g.spine e
    if s'.head != s.head || s'.form != s.form || s'.args.length != r then return none
    let mut j := 0
    for a in s'.args do
      cols := cols.modify j (·.push a)
      j := j + 1
  return some cols

def isConstant (g : Graph) (c : Array Nat) : Bool :=
  let a := c[0]!
  g.range[a]! == 0 && c.all (· == a)

/-- The number of different entries. -/
def variety (c : Array Nat) : Nat :=
  (c.foldl (fun (s : Std.HashSet Nat) a => s.insert a) {}).size

/-- What the places of a pattern have in common, apart from the head and the number of its
arguments: one argument has the same head as the node `a`, or it is the closed term `f`, or it is
equal to the argument with number `f`. A term with projections can be a pattern by itself, and so
can a function or product. For these, `lowered` has the arguments as they are outside of it. -/
inductive Link where
  | head (a : Nat)
  | closed (f : Nat)
  | equal (f : Nat)
  | alone
  | below
  deriving BEq

/-- The most specific pattern for the places `occ`, all of which have the same head, where the
argument with number `i` is as given by the link. -/
def findPattern (g : Graph) (types : Types) (i : Nat) (link : Link) (occ : Array Nat)
    (lowered : Array (List Nat)) : MetaM (Option Pattern) := do
  let top := g.view occ[0]!
  let below := link == .below
  let some (xs, whole, _) ← unknowns g types (if below then snd top else occ[0]!) below
    | return none
  let whole := match whole with
    | .lam x d b i => if kind top == 5 then .forallE x d b i else whole
    | _ => whole
  let n := xs.size
  let i := if link == .alone || below then n else i
  let mut ys := #[]
  match link with
  | .head a =>
    let some (zs, t, res) ← unknowns g types a | return none
    unless ← isDefEq (← inferType xs[i]!) res do return none
    unless ← isDefEq xs[i]! t do return none
    ys := zs
  | .closed f => unless ← isDefEq xs[i]! g.expr[f]! do return none
  | .equal j => unless ← isDefEq xs[i]! xs[j]! do return none
  | .alone | .below => pure ()
  let m := ys.size
  let mut cols := Array.replicate (n + m) (Array.mkEmpty occ.size)
  for e in occ, l in [0:occ.size] do
    let mut j := 0
    for a in if below then lowered[l]! else (g.spine e).args do
      if j == i then
        if m != 0 then
          let mut l := n
          for b in (g.spine a).args do
            cols := cols.modify l (·.push b)
            l := l + 1
      else cols := cols.modify j (·.push a)
      j := j + 1
  -- Equal columns share an unknown, and constant ones need none.
  let mut table : Std.HashMap (Array Nat) Expr := {}
  let mut todo : Array (Expr × Array Nat) := #[]
  let mut open_ : Array (Expr × Array Nat) := #[]
  let mut next : Array (Expr × Array Nat) := #[]
  for j in [0:n] do if j != i then next := next.push (xs[j]!, cols[j]!)
  for j in [0:m] do next := next.push (ys[j]!, cols[n + j]!)
  let mut fuel := 40
  repeat
    for (y, c) in next do
      if ← y.mvarId!.isAssigned then continue
      if isConstant g c && !isCalc g.expr[c[0]!]! then
        if ← isDefEq y g.expr[c[0]!]! then continue
      match table[c]? with
      | some z => if ← isDefEq y z then continue
      | none => table := table.insert c y
      todo := todo.push (y, c)
      open_ := open_.push (y, c)
    next := #[]
    -- Expand a column whose entries begin in the same way, if that needs no more unknowns.
    while todo.size > 0 && next.isEmpty && fuel > 0 do
      let (y, c) := todo.back!
      todo := todo.pop
      if ← y.mvarId!.isAssigned then continue
      let some sub := commonHead g c | continue
      let fresh := sub.foldl (init := 0) fun s c =>
        if isConstant g c || table.contains c then s else s + 1
      if fresh > 1 then continue
      let some (zs, t, _) ← unknowns g types c[0]! | continue
      unless ← isDefEq y t do continue
      fuel := fuel - 1
      table := table.erase c
      next := zs.zip sub
    if next.isEmpty then break
  -- Collect the unknowns that are left, with those in their types.
  let body ← instantiateMVars whole
  let mut colOf : Std.HashMap MVarId (Array Nat) := {}
  for (y, c) in open_ do
    unless ← y.mvarId!.isAssigned do colOf := colOf.insert y.mvarId! c
  let mut ids := (body.collectMVars {}).result
  let mut tys : Array Expr := #[]
  let mut j := 0
  while j < ids.size do
    let t ← instantiateMVars (← ids[j]!.getType)
    tys := tys.push t
    for d in (t.collectMVars {}).result do
      unless ids.contains d do ids := ids.push d
    j := j + 1
  if ids.isEmpty || ids.size > 40 then return none
  -- Parameters with few different values come first, so that applications share prefixes.
  let mut rest : Array (Nat × MVarId × Expr) := #[]
  for d in ids, t in tys do
    let some c := colOf[d]? | return none
    rest := rest.push (variety c, d, t)
  let mut ps := #[]
  let mut types' := #[]
  let mut args := #[]
  while rest.size > 0 do
    let mut best : Option Nat := none
    for l in [0:rest.size] do
      let (v, _, t) := rest[l]!
      let free := rest.all fun (_, d, _) => (t.findMVar? (· == d)).isNone
      if free && (match best with | none => true | some b => v < rest[b]!.1) then best := some l
    let some b := best | return none
    let (_, d, t) := rest[b]!
    ps := ps.push (mkMVar d)
    types' := types'.push t
    args := args.push colOf[d]!
    rest := rest.eraseIdx! b
  let ty ← whnfCore (← instantiateMVars (← inferType body))
  -- An instance has to look the same in the statements for all rings and in the proofs that use
  -- them for the rings of `isDelicate`.
  if ← isClassLike ty then
    if (body.find? fun e => match e with
        | .const n _ => ((toString n).splitOn "toSeminormedCommRing").length > 1
        | _ => false).isSome then return none
  let mut fn := body.abstract ps
  for q in [0:ps.size] do
    let l := ps.size - 1 - q
    fn := .lam `x (types'[l]!.abstractRange l ps) fn .default
  if fn.hasMVar || fn.hasLooseBVars then return none
  return some { fn, args }

/-- `findPattern`, limited in effort and without effects. -/
def findPattern? (g : Graph) (types : Types) (i : Nat) (link : Link) (occ : Array Nat)
    (lowered : Array (List Nat)) : MetaM (Option Pattern) := do
  let mctx ← getMCtx
  let r ← try
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) <|
        Core.withCurrHeartbeats <| tryCatchRuntimeEx (findPattern g types i link occ lowered)
          fun _ => return none
    catch _ => pure none
  setMCtx mctx
  return r

namespace Graph

/-- The price of the nodes of a term that are not in use, and the nodes that they refer to. -/
partial def newCost (g : Graph) (st : Array Nat) (seen held : Std.HashSet Nat) (c : Nat) :
    Nat × Std.HashSet Nat :=
  if st.size == 0 then (c, held) else
  let e := st.back!
  let st := st.pop
  if g.rc[e]! != 0 then g.newCost st seen (held.insert e) c else
  if seen.contains e then g.newCost st seen held c else
  let seen := seen.insert e
  let r := g.rep[e]!
  if r != 0 then g.newCost (st.push r) seen held c else
  let k := g.key[e]!
  g.newCost (pushKids st k) seen held (c + price g.prices k)

/-- The price of all nodes that lose their last reference. -/
partial def dying (g : Graph) (held : Std.HashSet Nat) (st : Array Nat)
    (lost : Std.HashMap Nat Nat) (c : Nat) : Std.HashMap Nat Nat × Nat :=
  if st.size == 0 then (lost, c) else
  let e := st.back!
  let st := st.pop
  if held.contains e then g.dying held st lost c else
  let d := lost.getD e 0 + 1
  let lost := lost.insert e d
  if d != g.rc[e]! then g.dying held st lost c else
  let r := g.rep[e]!
  if r != 0 then g.dying held (st.push r) lost c else
  let k := g.key[e]!
  g.dying held (pushKids st k) lost (c + price g.prices k)

/-- What the proof saves when the places `occ` apply `m` to the given arguments. -/
def gain (g : Graph) (m : Nat) (occ : Array Nat) (args : Array (Array Nat)) : Int := Id.run do
  let mut held : Std.HashSet Nat := {}
  for e in occ do held := held.insert e
  for c in args do
    for a in c do held := held.insert a
  -- Arguments of a function can be new terms, since outside of it their variables are lower.
  let mut fresh := #[m]
  for c in args do
    for a in c do if g.rc[a]! == 0 then fresh := fresh.push a
  let (c, held') := g.newCost fresh {} held 0
  let mut new : Std.HashMap Nat Nat := {}
  for j in [0:occ.size] do
    let mut s := 0
    for c in args do
      let k := s * 536870912 + c[j]!
      match new[k]? with
      | some i => s := i
      | none =>
        let i := new.size + 1
        new := new.insert k i
        s := i
  let mut lost : Std.HashMap Nat Nat := {}
  let mut saved := 0
  for e in occ do
    let r := g.rep[e]!
    let k := g.key[e]!
    if r == 0 then saved := saved + price g.prices k
    let (l, s) := g.dying held' (if r == 0 then pushKids #[] k else #[r]) lost saved
    lost := l
    saved := s
  return (saved : Int) - (c + 9 * new.size : Nat)

/-- The nodes of an abbreviation that are not closed terms. -/
partial def inner (g : Graph) (st : Array Nat) (seen : Std.HashSet Nat) : Std.HashSet Nat :=
  if st.size == 0 then seen else
  let e := st.back!
  let st := st.pop
  if g.range[e]! == 0 || seen.contains e then g.inner st seen else
  g.inner (pushKids st g.key[e]!) (seen.insert e)

/-- Below the first `n` binders. -/
def bodyOf (g : Graph) : Nat → Nat → Nat
  | 0, e => e
  | n + 1, e => g.bodyOf n (snd g.key[e]!)

end Graph

/-- The graph with the state of the search. -/
structure State where
  g : Graph
  /-- Nodes inside of abbreviations. They are not replaced, so no abbreviation is circular. -/
  frozen : Std.HashSet Nat := {}
  /-- Pairs that were not worth it, with the number of places and what they would save. -/
  failed : Std.HashMap Nat (Nat × Int) := {}

/-- Whether the way to the head of a term leads through a node of this kind. -/
@[inline] def isPath (t : Nat) : Bool := t == 3 || t == 7

/-- Places of patterns. A place is the number of a term, that of an argument, and that of an equal
argument or one of these: 63 for a closed argument, 62 for one that has a head itself, 61 for a term
with projections, 60 for a function. Places with the same key can have a pattern in common. -/
structure Places where
  place : Array Nat := #[]
  code : Array Nat := #[]
  /-- The number of places with each key. -/
  count : Std.HashMap Nat Nat := {}

@[inline] def Places.add (p : Places) (h : UInt64) (e i q : Nat) : Places :=
  let c := key h
  { place := p.place.push ((e * 64 + i) * 64 + q), code := p.code.push c
    count := p.count.insert c (p.count.getD c 0 + 1) }

/-- All pairs of a head and a head in one of its arguments with at least `least` places, and the
other patterns of a `Link`. If the keys are known, only those. With `fixed`, look for
partial applications that can free their immediate prefix or last argument. Keep the terms
of statements and definitions fixed during this search. -/
def pairs (g : Graph) (roots : Array Nat) (least : Nat) (fixed : Option (Array Bool)) :
    Array (Nat × Array Nat) := Id.run do
  let size := g.key.size
  let mut inArg := Array.replicate size false
  if let some keep := fixed then
    for e in [1:size] do
      let k := g.key[e]!
      if kind k == 3 && !keep[e]! && !g.delicate[e]! then
        let a := snd k
        if g.rc[fst k]! == 1 || (g.rc[a]! == 1 && kind g.key[a]! == 3 && g.range[a]! != 0) then
          inArg := inArg.set! e true
  else
    for e in roots do inArg := inArg.set! e true
    for e in [1:size] do
      if g.rc[e]! != 0 && g.rep[e]! == 0 then
        let k := g.key[e]!
        match kind k with
        | 3 | 7 => inArg := inArg.set! (snd k) true
        | 4 | 5 | 6 | 9 => inArg := (inArg.set! (fst k) true).set! (snd k) true
        | _ => pure ()
  let mut p : Places := {}
  for e in [1:size] do
    if !inArg[e]! || g.rc[e]! == 0 || g.range[e]! == 0 then continue
    if let some { head, form, args } := g.spineBelow e then
      if g.isHead head && args.length < 60 then
        p := p.add (mixHash (mixHash form (g.codeOf head)) 9) e 0 60
    unless isPath (kind (g.view e)) do continue
    let { head, form, args } := g.spine e
    let n := args.length
    unless g.isHead head && n < 60 do continue
    if fixed.isSome && (n < 1 || n > 8) then continue
    let h := mixHash (mixHash form (g.codeOf head)) (hash n)
    if form != 0 || fixed.isSome then p := p.add (mixHash h 5) e 0 61
    let mut i := 0
    let mut later := args
    for a in args do
      later := later.tail
      let h := mixHash h (hash i)
      if g.range[a]! == 0 then
        unless isCalc g.expr[a]! do p := p.add (mixHash h (g.codeOf a)) e i 63
      else
        if let some j := later.idxOf? a then
          p := p.add (mixHash h (hash (i + j + 3))) e i (i + j + 1)
        if isPath (kind (g.view a)) then
          let s := g.spine a
          if g.isHead s.head && !s.args.isEmpty then
            let f := mixHash (mixHash s.form (g.codeOf s.head)) (hash s.args.length)
            p := p.add (mixHash h f) e i 62
      i := i + 1
  let mut groups : Std.HashMap Nat (Array Nat) := {}
  for j in [0:p.place.size] do
    let c := p.code[j]!
    if p.count.getD c 0 ≥ least then
      groups := groups.alter c fun
        | some a => some (a.push p.place[j]!)
        | none => some #[p.place[j]!]
  return groups.toArray

/-- Remove the nodes just loaded for a rejected pattern. None has acquired a reference.
Keep the table of leaves, which is shared with all later patterns. (By Deicyde.) -/
def Graph.rewind (g : Graph) (start : Nat) : Graph := Id.run do
  if start == g.key.size then return g
  let mut tab := g.tab
  let mut ids := g.ids
  let g := { g with tab := {}, ids := {} }
  for i in [start:g.key.size] do
    tab := tab.erase g.key[i]!
    ids := ids.erase (addr g.expr[i]!)
  return { g with
    tab, ids, key := g.key.shrink start, range := g.range.shrink start
    expr := g.expr.shrink start, size := g.size.shrink start, delicate := g.delicate.shrink start
    rc := g.rc.shrink start, rep := g.rep.shrink start }

/-- One round of the search. An abbreviation must save at least `profit` bytes. Returns the places
of the patterns that saved enough for themselves. If these are known, no others are tried. A
rejected pattern leaves no trace in the graph, so that the nodes have the same numbers in both
cases. -/
def round (types : Types) (roots : Array Nat) (least profit : Nat)
    (known : Option (Array (Array Nat))) (s : State) (fixed : Option (Array Bool) := none) :
    MetaM (State × Array (Array Nat)) := do
  let mut { g, frozen, failed } := s
  let ps := match known with
    | some l => l.map (0, ·)
    | none => (pairs g roots least fixed).qsort fun a b =>
      a.2.size > b.2.size || a.2.size == b.2.size && a.1 < b.1
  let mut good : Array (Int × Nat × Nat × Nat × Array Nat × Array (Array Nat)) := #[]
  let mut found := #[]
  -- As a reference this number is computed before the graph changes. Otherwise the compiler moves
  -- it to the places that use it, and has to copy the graph for that.
  let start ← IO.mkRef 0
  for (code, places) in ps do
    if known.isNone then
      if let some (k, v) := failed[code]? then
        if places.size ≤ k && v < profit then continue
    start.set g.key.size
    let i := places[0]! / 64 % 64
    let occ := places.map (· / 4096)
    let as := (g.spine occ[0]!).args
    let link := match places[0]! % 64 with
      | 63 => Link.closed as[i]!
      | 62 => Link.head as[i]!
      | 61 => Link.alone
      | 60 => Link.below
      | j => Link.equal j
    let mut lowered := #[]
    if link == .below then
      for e in occ do
        let mut as := []
        for a in ((g.spineBelow e).map (·.args)).getD [] do
          let (a, g') := g.lowerNode a 0
          g := g'
          as := a :: as
        lowered := lowered.push as.reverse
    let mut value : Int := 0
    if let some p ← findPattern? g types i link occ lowered then
      let (ids, g') := g.load #[p.fn]
      g := g'
      let fn := ids[0]!
      let k := p.args.size
      let body := g.bodyOf k fn
      unless g.delicate[fn]! do
        -- Keep the places where the pattern gives the very same term. Where a term has fewer
        -- arguments than the first one there is no entry, and node 0 does not fit.
        let mut occ' := #[]
        let mut args := Array.replicate k #[]
        for j in [0:occ.size] do
          let e := occ[j]!
          let as := p.args.map (·.getD j 0)
          if e != body && !frozen.contains e && !as.any (g.delicate[·]!) &&
              g.fits k as body e 0 then
            occ' := occ'.push e
            for l in [0:k] do args := args.modify l (·.push as[l]!)
        value := g.gain fn occ' args
        if value ≥ profit then
          good := good.push (value, good.size, fn, k, occ', args)
          found := found.push places
    if value < profit then
      failed := failed.insert code (places.size, value)
      g := g.rewind (← start.get)
  for (_, _, fn, k, occ, args) in good.qsort fun a b =>
      a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    let body := g.bodyOf k fn
    let mut occ' := #[]
    let mut args' := Array.replicate k #[]
    for j in [0:occ.size] do
      let e := occ[j]!
      let as := args.map (·[j]!)
      if g.rc[e]! != 0 && !frozen.contains e && g.fits k as body e 0 then
        occ' := occ'.push e
        for l in [0:k] do args' := args'.modify l (·.push as[l]!)
    if g.gain fn occ' args' < profit then continue
    frozen := g.inner #[fn, body] frozen
    for j in [0:occ'.size] do
      let mut s := fn
      for c in args' do
        let (n, g') := g.app s c[j]!
        g := g'
        s := n
      g := g.replace occ'[j]! s
  return ({ g, frozen, failed }, found)

/-! ### Equal instances and proofs -/

/-- For each term the position of the last declaration that it needs. -/
def latest (g : Graph) (names : Array Name) : Array Nat := Id.run do
  -- The last declaration that a term mentions: a replacement must not need a later one.
  let mut place : Std.HashMap Name Nat := {}
  for n in names, i in [1:names.size + 1] do place := place.insert n i
  let mut late := Array.replicate g.key.size 0
  for e in [1:g.key.size] do
    let k := g.key[e]!
    let leafPlace (n : Name) := place.getD n 0
    late := late.set! e <| match kind k with
      | 3 | 4 | 5 | 6 | 9 => max late[fst k]! late[snd k]!
      | 7 => match g.leaves[fst k]! with
        | .proj s _ _ => max (leafPlace s) late[snd k]!
        | _ => late[snd k]!
      | 2 => match g.leaves[fst k]! with
        | .const n _ => leafPlace n
        | _ => 0
      | _ => 0
  return late

/-- Rewriting leaves the same operation behind along many paths through the algebraic
hierarchy, and then no term that contains it is shared. Among instances of the same type that
are equal by definition, and among proofs of the same proposition, keep the smallest one.
This looks at closed terms only, so no variables are involved. -/
def mergeClosed (g : Graph) (names : Array Name) : MetaM (Array (Nat × Nat)) := do
  let late := latest g names
  let mut groups : Std.HashMap Expr (Array Nat) := {}
  for e in [1:g.key.size] do
    let t := kind g.key[e]!
    if g.rc[e]! != 0 && g.range[e]! == 0 && (t == 2 || t == 3 || t == 7) && !g.delicate[e]! &&
        !isCalc g.expr[e]! then
      let ty? ← try
          let ty ← inferType g.expr[e]!
          if ty.isForall then pure none
          else if ← isClassLike ty then pure (some ty)
          else if ← isProp ty then pure (some ty) else pure none
        catch _ => pure none
      if let some ty := ty? then
        groups := groups.alter ty fun | some a => some (a.push e) | none => some #[e]
  let mut found := #[]
  for (ty, es) in groups do
    if es.size > 1 then
      let proof ← isProp ty
      let sized := (es.map fun e => (g.size[e]!, e)).qsort fun a b =>
        a.1 < b.1 || a.1 == b.1 && a.2 < b.2
      let mut kept : Array Nat := #[]
      for (_, e) in sized do
        let mut done := false
        for r in kept do
          if !done && late[r]! ≤ late[e]! then
            let same ← if proof then pure true else
              try
                withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) <|
                  Core.withCurrHeartbeats <| tryCatchRuntimeEx
                    (withTransparency .default <| isDefEq g.expr[e]! g.expr[r]!)
                    fun _ => return false
              catch _ => pure false
            if same then
              found := found.push (e, r)
              done := true
        if !done && kept.size < 6 then kept := kept.push e
  return found

/-- A lemma that was written out is a closed function. Of all functions that prove the same
proposition only the first one stays. Instances with a proof inside, like that for a prime number,
then look the same everywhere, which saves the kernel a lot of work. -/
def mergeLemmas (g : Graph) (names : Array Name) : MetaM (Array (Nat × Nat)) := do
  let late := latest g names
  let mut first : Std.HashMap Expr (Array Nat) := {}
  let mut found := #[]
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.range[e]! == 0 && kind g.key[e]! == 4 && !endsInCalc g.expr[e]! then
      let ty? ← try
          let ty ← inferType g.expr[e]!
          pure (if ← isProp ty then some ty else none)
        catch _ => pure none
      if let some ty := ty? then
        let rs := first.getD ty #[]
        match rs.find? fun r => late[r]! ≤ late[e]! with
        | none => first := first.insert ty (rs.push e)
        | some r => found := found.push (e, r)
  return found

/-- Write `f` for `fun x => f x`. -/
def dropBinders (g : Graph) (skip : Std.HashSet Nat) : Graph := Id.run do
  let mut g := g
  for e in [1:g.key.size] do
    let k := g.key[e]!
    if g.rc[e]! != 0 && g.rep[e]! == 0 && kind k == 4 && !skip.contains e then
      let b := g.key[snd k]!
      if kind b == 3 && g.key[snd b]! == pack 0 0 0 && !g.expr[fst b]!.hasLooseBVar 0 then
        let (ids, g') := g.load #[g.expr[fst b]!.lowerLooseBVars 1 1]
        g := g'
        let before := g.cost
        g := g.replace e ids[0]!
        if g.cost ≥ before then g := g.replace e 0
  return g

/-! ### Calls of functions that are written out -/

/-- Which nodes occur other than as the function of an application. -/
def inArgument (g : Graph) (roots : Array Nat) : Array Bool := Id.run do
  let mut inArg := Array.replicate g.key.size false
  for e in roots do inArg := inArg.set! e true
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.rep[e]! == 0 then
      let k := g.key[e]!
      match kind k with
      | 3 | 7 => inArg := inArg.set! (snd k) true
      | 4 | 5 | 6 | 9 => inArg := (inArg.set! (fst k) true).set! (snd k) true
      | _ => pure ()
  return inArg

partial def headOf (g : Graph) (e : Nat) : Nat :=
  let k := g.key[e]!
  if kind k == 3 then headOf g (fst k) else e

/-- Whether a term has more than `most` nodes that are not closed. -/
def isLarge (g : Graph) (e most : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[e]
  while todo.size > 0 && seen.size ≤ most do
    let e := todo.back!
    todo := todo.pop
    if (g.range[e]! != 0 || kind g.key[e]! == 9) && !seen.contains e then
      seen := seen.insert e
      todo := Graph.pushKids todo g.key[e]!
  return seen.size > most

/-- Below all binders at the beginning. -/
partial def bodyBelow (g : Graph) (e : Nat) : Nat :=
  let k := g.key[e]!
  if kind k == 4 then bodyBelow g (snd k) else e

/-- Count the different terms in `e` that contain one of the variables `vs`, below `d` binders.
The result says whether `e` itself does. -/
partial def dependents (g : Graph) (vs : Array Bool) (e d : Nat)
    (s : Std.HashMap Nat Bool × Nat) : Bool × Std.HashMap Nat Bool × Nat :=
  if g.range[e]! ≤ d then (false, s) else
  match s.1[e * 4096 + d]? with
  | some b => (b, s)
  | none =>
    let k := g.key[e]!
    let t := kind k
    if t == 0 then (vs.getD (fst k - d) false, s) else
    let (a, s) := if t == 7 then (false, s) else dependents g vs (fst k) d s
    let (b, s) := dependents g vs (snd k) (if t == 4 || t == 5 || t == 9 then d + 1 else d) s
    let r := a || b
    (r, s.1.insert (e * 4096 + d) r, if r then s.2 + 1 else s.2)

/-- How many terms in the body of the function `h` are different for each of the calls `es`. -/
def varying (g : Graph) (h : Nat) (es : List Nat) : Nat := Id.run do
  let rows := es.map fun e => Id.run do
    let mut args := #[]
    let mut e := e
    while kind g.key[e]! == 3 do
      args := args.push (snd g.key[e]!)
      e := fst g.key[e]!
    return args.reverse
  let mut b := h
  let mut n := 0
  while kind g.key[b]! == 4 do
    b := snd g.key[b]!
    n := n + 1
  let vs := (Array.range n).map fun i =>
    rows.any fun r => r[n - 1 - i]? != rows.head![n - 1 - i]?
  return (dependents g vs b 0 ({}, 0)).2.2

/-- A lemma that was inlined is a function `fun x₁ … xₖ => proof` with a few calls. Where that
is cheaper, write the proof with the arguments in place of the variables, and with `lets` do the
same for local definitions. Long proofs keep their variables if little of them would be shared:
this is rarely worth it, and in the completed fields the kernel would unfold the arguments. What
was not worth it is in `failed` and will not be tried again. If it is known what is worth it, only
that is done. The last result has the keys of the functions that gave way. -/
def contract (g : Graph) (roots : Array Nat) (skip : Std.HashSet Nat) (most : Nat) (lets : Bool)
    (failed : Std.HashSet UInt64) (known : Option (Std.HashSet Nat)) :
    Graph × Std.HashSet UInt64 × Array Nat := Id.run do
  let inArg := inArgument g roots
  let mut calls : Std.HashMap Nat (List Nat) := {}
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && !skip.contains e then
      if kind g.key[e]! == 6 && lets then calls := calls.insert e [e]
      else if kind g.key[e]! == 3 && inArg[e]! then
        let h := headOf g e
        if kind g.key[h]! == 4 && !inArg[h]! then calls := calls.insert h (e :: calls.getD h [])
  let mut g := g
  let mut failed := failed
  let mut won := #[]
  for (h, es) in calls.toArray.qsort fun a b => a.1 < b.1 do
    let code := mixHash (g.codeOf h) (hash es.length)
    if let some s := known then unless s.contains (key code) do continue
    if es.length > most || failed.contains code || es.any (g.rc[·]! == 0) then continue
    let k := g.key[h]!
    let body := if kind k == 6 then snd g.key[snd k]! else bodyBelow g h
    if known.isNone && (es.length > 1 && es.length * varying g h es > 600 || isLarge g body 2000 ||
        es.any (g.delicate[·]!) && isLarge g body 1000) then continue
    let before := g.cost
    let mut done := []
    for e in es do
      let value := match g.expr[e]! with
        | .letE _ _ v b _ => b.instantiate1 v
        | v => v.headBeta
      let (ids, g') := g.load #[value]
      g := g'
      if ids[0]! != e then
        g := g.replace e ids[0]!
        done := e :: done
    if g.cost ≥ before then
      for e in done do g := g.replace e 0
      failed := failed.insert code
    else won := won.push (key code)
  return (g, failed, won)

/-! ### The order of the parameters

Calls of a function share the part up to the first argument in which they differ. So parameters
that take few different values should come first. -/

/-- The new places of the variables of the parameters after `p` of them, where the old parameter
`i` is now at `at_[i]`. -/
def placed (at_ : Array Nat) (j p : Nat) : Array Expr :=
  (Array.range j).map fun k => .bvar (p - 1 - at_[j - 1 - k]!)

/-- Change the order of the first parameters of a function or a statement. -/
def permute (e : Expr) (order : Array Nat) : Option Expr := Id.run do
  let m := order.size
  let mut ts := #[]
  let mut e := e
  let mut lam := true
  for _ in [0:m] do
    match e with
    | .lam _ t b _ => ts := ts.push t; e := b
    | .forallE _ t b _ => ts := ts.push t; e := b; lam := false
    | _ => return none
  let mut at_ := Array.replicate m 0
  for i in order, p in [0:m] do at_ := at_.set! i p
  let mut r := e.instantiate (placed at_ m m)
  for i in order.reverse, q in [0:m] do
    let p := m - 1 - q
    let t := ts[i]!.instantiate (placed at_ i p)
    r := if lam then .lam `x t r .default else .forallE `x t r .default
  return some r

/-- Which of the first `m` parameters have a type that needs the parameter `i`, as bits. -/
def needs (e : Expr) (m : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut e := e
  for j in [0:m] do
    match e with
    | .lam _ t b _ | .forallE _ t b _ =>
      let mut s := 0
      for k in [0:j] do if t.hasLooseBVar k then s := s ||| (1 <<< (j - 1 - k))
      out := out.push s
      e := b
    | _ => return out
  return out

/-- An order for the parameters of calls, where always the one comes next that takes the fewest
values together with the ones before. -/
def bestOrder (rows : Array (Array Nat)) (m : Nat) (deps : Array Nat) :
    Array Nat × Nat × Nat := Id.run do
  let step (cls : Array Nat) (q : Nat) : Array Nat × Nat := Id.run do
    let mut ids : Std.HashMap (Nat × Nat) Nat := {}
    let mut out := Array.mkEmpty cls.size
    for c in cls, r in rows do
      let key := (c, r[q]!)
      match ids[key]? with
      | some i => out := out.push i
      | none =>
        out := out.push ids.size
        ids := ids.insert key ids.size
    return (out, ids.size)
  let start := rows.map fun r => r[m]!
  let mut old := 0
  let mut cls := start
  for q in [0:m] do
    let (c, n) := step cls q
    cls := c
    old := old + n
  let mut order := #[]
  let mut done := 0
  let mut new := 0
  cls := start
  for _ in [0:m] do
    let mut best := (m, rows.size + 1, #[])
    for q in [0:m] do
      if (done >>> q) % 2 == 0 && deps[q]! &&& done == deps[q]! then
        let (c, n) := step cls q
        if n < best.2.1 then best := (q, n, c)
    if best.1 == m then return ((Array.range m), old, old)
    order := order.push best.1
    done := done ||| (1 <<< best.1)
    new := new + best.2.1
    cls := best.2.2
  return (order, old, new)

/-- Put the parameters of functions that are written out in the order that makes their calls the
shortest, where this lowers the price. -/
def reorder (g : Graph) (roots : Array Nat) (skip : Std.HashSet Nat) : Graph := Id.run do
  let inArg := inArgument g roots
  let mut calls : Std.HashMap Nat (Array Nat) := {}
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.rep[e]! == 0 && kind g.key[e]! == 3 && inArg[e]! then
      let h := headOf g e
      if kind g.key[h]! == 4 && g.range[h]! == 0 && !inArg[h]! && !skip.contains h then
        calls := calls.insert h ((calls.getD h #[]).push e)
  let mut g := g
  -- inner functions first
  for (h, es) in calls.toArray.qsort fun a b => a.1 < b.1 do
    if es.size < 2 then continue
    let rows := es.map fun e => Id.run do
      let mut args := []
      let mut x := e
      while kind g.key[x]! == 3 do
        args := snd g.key[x]! :: args
        x := fst g.key[x]!
      return args.toArray
    let mut n := 0
    let mut b := h
    while kind g.key[b]! == 4 do
      b := snd g.key[b]!
      n := n + 1
    let m := min 24 (rows.foldl (fun m r => min m r.size) n)
    if m < 2 then continue
    let deps := needs g.expr[h]! m
    let (order, old, new) := bestOrder (rows.map fun r => (r.extract 0 m).push 0) m deps
    if new ≥ old then continue
    let some f := permute g.expr[h]! order | continue
    let before := g.cost
    let mut done := []
    for e in es do
      if g.rc[e]! == 0 || g.rep[e]! != 0 then continue
      let args := g.expr[e]!.getAppArgs
      let e' := mkAppN f (order.map (args[·]!) ++ args.extract m args.size)
      let (ids, g') := g.load #[e']
      g := g'
      if ids[0]! != e then
        g := g.replace e ids[0]!
        done := e :: done
    if g.cost ≥ before then for e in done do g := g.replace e 0
  return g

/-! ### Local names

A variable is written as the number of binders between it and its use. A term that occurs
at different depths is therefore charged several times. We bind such a term by `let` as far
outside as possible if that lowers the price of the whole proof. The candidates are found in
one region at a time: a closed term, without the closed terms inside. -/

/-- For each node its shape, that is a hash of the term up to the names of its free
variables, and these variables in the order of their first occurrence. -/
structure Shapes where
  shape : Array UInt64 := #[0]
  free : Array (Array Nat) := #[#[]]
  /-- How many terms in use have each shape, by the last bits of the hash. -/
  often : Array Nat := #[]

/-- Merge the variables of a subterm below `d` binders. -/
@[inline] def mergeFree (l r : Array Nat) (d : Nat) (h : UInt64) : Array Nat × UInt64 := Id.run do
  let mut l := l
  let mut h := h
  for v in r do
    if v < d then h := mixHash h 7
    else
      let v := v - d
      match l.idxOf? v with
      | some i => h := mixHash h (UInt64.ofNat (i + 11))
      | none =>
        h := mixHash h (UInt64.ofNat (l.size + 11))
        l := l.push v
  return (l, h)

def shapeBits : Nat := 8388608

/-- Add the nodes that are new since the last time, and with `counts` count all terms again. -/
def Shapes.update (s : Shapes) (g : Graph) (counts : Bool) : Shapes := Id.run do
  let mut { shape, free, .. } := s
  for e in [shape.size:g.key.size] do
    let k := g.key[e]!
    let t := kind k
    match t with
    | 0 =>
      shape := shape.push 5
      free := free.push #[fst k]
    | 1 | 2 | 8 =>
      shape := shape.push (mixHash 3 g.leafCode[fst k]!)
      free := free.push #[]
    | 7 =>
      shape := shape.push (mixHash g.leafCode[fst k]! shape[snd k]!)
      free := free.push free[snd k]!
    | _ =>
      let d := if t == 4 || t == 5 || t == 9 then 1 else 0
      let h := mixHash (hash t) (mixHash shape[fst k]! shape[snd k]!)
      let (l, h) := mergeFree free[fst k]! free[snd k]! d h
      shape := shape.push h
      free := free.push l
  let mut often := #[]
  if counts then
    often := Array.replicate shapeBits 0
    for e in [1:g.key.size] do
      if g.rc[e]! != 0 then often := often.modify (shape[e]!.toNat % shapeBits) (· + 1)
  return { shape, free, often }

/-- The part of the graph that belongs to one region: nodes that are new, with numbers from
`newBase` on, and the references to the nodes that only this region uses. Regions are treated
independently of each other, so this can be done in parallel. -/
structure Region where
  tab : Std.HashMap Nat Nat := {}
  key : Array Nat := #[]
  range : Array Nat := #[]
  expr : Array Expr := #[]
  delicate : Array Bool := #[]
  shape : Array UInt64 := #[]
  free : Array (Array Nat) := #[]
  /-- The references to nodes that regions before this one have changed. -/
  held : Std.HashMap Nat Nat := {}
  /-- The shapes of new nodes in these regions. -/
  shapes : Std.HashSet UInt64 := {}
  /-- How often the region refers to a node in the beginning, and now. -/
  lost : Std.HashMap Nat Nat := {}
  count : Std.HashMap Nat Nat := {}
  cost : Int := 0

def newBase : Nat := 268435456

/-- A graph that is only read, with the shapes of its nodes. -/
structure Ground where
  g : Graph
  sh : Shapes

namespace Region

@[inline] def keyAt (l : Region) (w : Ground) (e : Nat) : Nat :=
  if e < newBase then w.g.key[e]! else l.key[e - newBase]!

@[inline] def rangeAt (l : Region) (w : Ground) (e : Nat) : Nat :=
  if e < newBase then w.g.range[e]! else l.range[e - newBase]!

@[inline] def exprAt (l : Region) (w : Ground) (e : Nat) : Expr :=
  if e < newBase then w.g.expr[e]! else l.expr[e - newBase]!

@[inline] def delicateAt (l : Region) (w : Ground) (e : Nat) : Bool :=
  if e < newBase then w.g.delicate[e]! else l.delicate[e - newBase]!

@[inline] def shapeAt (l : Region) (w : Ground) (e : Nat) : UInt64 :=
  if e < newBase then w.sh.shape[e]! else l.shape[e - newBase]!

@[inline] def freeAt (l : Region) (w : Ground) (e : Nat) : Array Nat :=
  if e < newBase then w.sh.free[e]! else l.free[e - newBase]!

/-- The node for a term, given by its parts. -/
def node (l : Region) (w : Ground) (k : Nat) : Nat × Region :=
  match w.g.tab[k]? with
  | some i => (i, l)
  | none => match l.tab[k]? with
    | some i => (i, l)
    | none =>
      let i := newBase + l.key.size
      let t := kind k
      let e : Expr := match t with
        | 0 => .bvar (fst k)
        | 3 => .app (l.exprAt w (fst k)) (l.exprAt w (snd k))
        | 4 => .lam `x (l.exprAt w (fst k)) (l.exprAt w (snd k)) .default
        | 5 => .forallE `x (l.exprAt w (fst k)) (l.exprAt w (snd k)) .default
        | 6 =>
          let p := l.keyAt w (snd k)
          .letE `x (l.exprAt w (fst k)) (l.exprAt w (fst p)) (l.exprAt w (snd p)) false
        | 7 => match w.g.leaves[fst k]! with
          | .proj s j _ => .proj s j (l.exprAt w (snd k))
          | e => e
        | 9 => default
        | _ => w.g.leaves[fst k]!
      let r := match t with
        | 0 => fst k + 1
        | 3 | 6 => max (l.rangeAt w (fst k)) (l.rangeAt w (snd k))
        | 4 | 5 | 9 => max (l.rangeAt w (fst k)) (l.rangeAt w (snd k) - 1)
        | 7 => l.rangeAt w (snd k)
        | _ => 0
      let (f, h) := match t with
        | 0 => (#[fst k], 5)
        | 1 | 2 | 8 => (#[], mixHash 3 w.g.leafCode[fst k]!)
        | 7 => (l.freeAt w (snd k), mixHash w.g.leafCode[fst k]! (l.shapeAt w (snd k)))
        | _ => mergeFree (l.freeAt w (fst k)) (l.freeAt w (snd k))
            (if t == 4 || t == 5 || t == 9 then 1 else 0)
            (mixHash (hash t) (mixHash (l.shapeAt w (fst k)) (l.shapeAt w (snd k))))
      let d := match t with
        | 3 | 4 | 5 | 6 | 9 => l.delicateAt w (fst k) || l.delicateAt w (snd k)
        | 7 => l.delicateAt w (snd k)
        | 2 => w.g.leafDelicate[fst k]!
        | _ => false
      (i, { l with
        delicate := l.delicate.push d
        tab := l.tab.insert k i, key := l.key.push k, range := l.range.push r
        expr := l.expr.push e, shape := l.shape.push h, free := l.free.push f })

/-- The number of references to a node before this region. -/
@[inline] def refs (l : Region) (w : Ground) (e : Nat) : Nat :=
  match l.held[e]? with
  | some n => n
  | none => if e < newBase then w.g.rc[e]! else 0

/-- Whether a node is in use without this region. -/
@[inline] def outside (l : Region) (w : Ground) (e : Nat) : Bool :=
  l.lost.getD e 0 < l.refs w e

/-- Add a reference to each of the nodes. -/
partial def inc (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then l else
  let e := st.back!
  let st := st.pop
  let c := l.count.getD e 0
  let l := { l with count := l.count.insert e (c + 1) }
  if c != 0 || l.outside w e then l.inc w st else
  let k := l.keyAt w e
  { l with cost := l.cost + Graph.price w.g.prices k }.inc w (Graph.pushKids st k)

/-- Drop a reference to each of the nodes. -/
partial def dec (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then l else
  let e := st.back!
  let st := st.pop
  let c := l.count.getD e 0 - 1
  let l := { l with count := l.count.insert e c }
  if c != 0 || l.outside w e then l.dec w st else
  let k := l.keyAt w e
  { l with cost := l.cost - Graph.price w.g.prices k }.dec w (Graph.pushKids st k)

/-- Start with the region that has the given parts: find the nodes that only it uses. -/
partial def enter (l : Region) (w : Ground) (st : Array Nat) : Region :=
  if st.size == 0 then { l with count := l.lost } else
  let e := st.back!
  let st := st.pop
  let d := l.lost.getD e 0 + 1
  let l := { l with lost := l.lost.insert e d }
  if d != l.refs w e then l.enter w st else
  let k := l.keyAt w e
  { l with cost := l.cost + Graph.price w.g.prices k }.enter w (Graph.pushKids st k)

/-- Keep the changes of the region, and forget the region. -/
def leave (l : Region) (w : Ground) : Region := Id.run do
  let mut held := l.held
  let mut shapes := l.shapes
  for (e, c) in l.count do
    let n := l.refs w e
    let n' := n + c - l.lost.getD e 0
    if n' != n then held := held.insert e n'
    if e ≥ newBase && c != 0 then shapes := shapes.insert l.shape[e - newBase]!
  return { l with held, shapes, lost := {}, count := {}, cost := 0 }

/-- The term `e` with every free variable from `c` on lowered by `d`. -/
partial def lower (w : Ground) (d e c : Nat) (memo : Std.HashMap Nat Nat) (l : Region) :
    Nat × Std.HashMap Nat Nat × Region :=
  if l.rangeAt w e ≤ c then (e, memo, l) else
  let m := e * 4096 + c
  match memo[m]? with
  | some r => (r, memo, l)
  | none =>
    let k := l.keyAt w e
    let (r, memo, l) := match kind k with
      | 0 =>
        let (r, l) := l.node w (pack 0 (fst k - d) 0)
        (r, memo, l)
      | 7 =>
        let (j, memo, l) := lower w d (snd k) c memo l
        let (r, l) := l.node w (pack 7 (fst k) j)
        (r, memo, l)
      | q =>
        let (i, memo, l) := lower w d (fst k) c memo l
        let (j, memo, l) :=
          lower w d (snd k) (if q == 4 || q == 5 || q == 9 then c + 1 else c) memo l
        let (r, l) := l.node w (pack q i j)
        (r, memo, l)
    (r, memo.insert m r, l)

/-- Put a new variable for the places in `named`, given by term and depth, and make room
for it among the outer variables. -/
partial def abstract (w : Ground) (named : Std.HashSet Nat) (e d : Nat)
    (memo : Std.HashMap Nat Nat) (l : Region) : Nat × Std.HashMap Nat Nat × Region :=
  if l.rangeAt w e ≤ d then (e, memo, l) else
  let m := e * 4096 + d
  match memo[m]? with
  | some r => (r, memo, l)
  | none =>
    let k := l.keyAt w e
    let (r, memo, l) :=
      if named.contains m then
        let (r, l) := l.node w (pack 0 d 0)
        (r, memo, l)
      else match kind k with
      | 0 =>
        let (r, l) := l.node w (pack 0 (fst k + 1) 0)
        (r, memo, l)
      | 7 =>
        let (j, memo, l) := abstract w named (snd k) d memo l
        let (r, l) := l.node w (pack 7 (fst k) j)
        (r, memo, l)
      | q =>
        let (i, memo, l) := abstract w named (fst k) d memo l
        let d' := if q == 4 || q == 5 || q == 9 then d + 1 else d
        let (j, memo, l) := abstract w named (snd k) d' memo l
        let (r, l) := l.node w (pack q i j)
        (r, memo, l)
    (r, memo.insert m r, l)

/-- The term `e` with the node `b` replaced, where `memo` starts with that replacement and
`above` contains all nodes that have `b` as a subterm. -/
partial def substitute (w : Ground) (above : Std.HashSet Nat) (e : Nat)
    (memo : Std.HashMap Nat Nat) (l : Region) : Nat × Std.HashMap Nat Nat × Region :=
  match memo[e]? with
  | some r => (r, memo, l)
  | none =>
    if !above.contains e then (e, memo, l) else
    let k := l.keyAt w e
    match kind k with
    | 7 =>
      let (j, memo, l) := substitute w above (snd k) memo l
      let (r, l) := l.node w (pack 7 (fst k) j)
      (r, memo.insert e r, l)
    | q =>
      let (i, memo, l) := substitute w above (fst k) memo l
      let (j, memo, l) := substitute w above (snd k) memo l
      let (r, l) := l.node w (pack q i j)
      (r, memo.insert e r, l)

/-- Read an expression. The result is 0 if it has a leaf that the graph lacks. An expression can
have the same part many times, so there is a memory for the parts, by their addresses. -/
partial def readGo (w : Ground) (e : Expr) (memo : Std.HashMap Nat Nat) (l : Region) :
    Nat × Std.HashMap Nat Nat × Region :=
  match w.g.ids[addr e]? with
  | some i => (i, memo, l)
  | none =>
    let atom (q : Nat) (e : Expr) : Nat × Std.HashMap Nat Nat × Region :=
      match w.g.leafId[e]? with
      | some i =>
        let (r, l) := l.node w (pack q i 0)
        (r, memo, l)
      | none => (0, memo, l)
    let two (q : Nat) (a b : Expr) : Nat × Std.HashMap Nat Nat × Region :=
      match memo[addr e]? with
      | some r => (r, memo, l)
      | none =>
        let (i, memo, l) := readGo w a memo l
        let (j, memo, l) := readGo w b memo l
        let (r, l) := if i == 0 || j == 0 then (0, l) else l.node w (pack q i j)
        (r, memo.insert (addr e) r, l)
    match e with
    | .bvar i =>
      let (r, l) := l.node w (pack 0 i 0)
      (r, memo, l)
    | .app f a => two 3 f a
    | .lam _ a b _ => two 4 a b
    | .forallE _ a b _ => two 5 a b
    | .letE _ a v b _ =>
      let (i, memo, l) := readGo w a memo l
      let (j, memo, l) := readGo w v memo l
      let (q, memo, l) := readGo w b memo l
      if i == 0 || j == 0 || q == 0 then (0, memo, l) else
      let (p, l) := l.node w (pack 9 j q)
      let (r, l) := l.node w (pack 6 i p)
      (r, memo, l)
    | .proj s i x =>
      match w.g.leafId[Expr.proj s i (.sort .zero)]? with
      | some f =>
        let (j, memo, l) := readGo w x memo l
        if j == 0 then (0, memo, l) else
        let (r, l) := l.node w (pack 7 f j)
        (r, memo, l)
      | none => (0, memo, l)
    | .mdata _ x => readGo w x memo l
    | .sort _ => atom 1 e
    | .const .. => atom 2 e
    | .lit _ => atom 8 e
    | _ => (0, memo, l)

def read (l : Region) (w : Ground) (e : Expr) : Nat × Region :=
  let (r, _, l) := readGo w e {} l
  (r, l)

end Region

/-- The binders around a place in a region. The first entry is the outside. -/
structure Scopes where
  /-- The names of the variables start with this. They must not occur anywhere else, since Lean
  remembers the types that it has found for terms. -/
  stamp : Name
  binder : Array Nat := #[0]
  /-- The scopes around each scope, from the outside to the scope itself. -/
  path : Array (Array Nat) := #[#[0]]
  index : Std.HashMap Nat Nat := {}
  /-- The scopes that a binder opens. -/
  opened : Std.HashMap Nat (List Nat) := {}
  /-- The type of the variable of a scope, and its value or 0. -/
  bound : Array (Nat × Nat) := #[(0, 0)]
  /-- The variables that have been declared so far. -/
  known : Std.HashMap Nat Expr := {}
  lctx : LocalContext := {}

namespace Scopes

/-- Enter the binder `b`, which has the type `t` and, for a let, the value `v`. -/
def enter (s : Scopes) (c b t v : Nat) : Nat × Scopes :=
  let q := c * newBase * 4 + b
  match s.index[q]? with
  | some i => (i, s)
  | none =>
    let i := s.binder.size
    (i, { s with
      binder := s.binder.push b, path := s.path.push (s.path[c]!.push i)
      index := s.index.insert q i
      opened := s.opened.insert b (i :: s.opened.getD b [])
      bound := s.bound.push (t, v) })

/-- The variables that are bound in a scope. -/
def vars (s : Scopes) (l : Region) (w : Ground) (c : Nat) : Array Expr × Scopes := Id.run do
  let mut s := s
  let mut xs := #[]
  let p := s.path[c]!
  for j in [1:p.size] do
    let i := p[j]!
    match s.known[i]? with
    | some x => xs := xs.push x
    | none =>
      let id : FVarId := ⟨.num s.stamp i⟩
      let (t, v) := s.bound[i]!
      let ty := (l.exprAt w t).instantiateRev xs
      let lctx := if v == 0 then s.lctx.mkLocalDecl id `x ty
        else s.lctx.mkLetDecl id `x ty ((l.exprAt w v).instantiateRev xs)
      s := { s with lctx, known := s.known.insert i (.fvar id) }
      xs := xs.push (.fvar id)
  return (xs, s)

end Scopes

/-- A region as a list of nodes, each before its parts. -/
structure Frame where
  nodes : Array Nat := #[]
  /-- The position of each node. -/
  place : Std.HashMap Nat Nat := {}
  /-- The positions of both parts plus 1, or 0 for parts outside of the region. -/
  left : Array Nat := #[]
  right : Array Nat := #[]
  /-- The uses of each node: twice the position of the parent, plus 1 if the parent binds a
  variable in it. -/
  uses : Array (List Nat) := #[]
  count : Array Nat := #[]
  /-- Whether a node is also in use without the region. -/
  outside : Array Bool := #[]
  /-- Whether several nodes of the region have the same shape. -/
  dup : Array Bool := #[]
  /-- Whether several nodes of the whole proof have the same shape. -/
  common : Array Bool := #[]
  /-- An interval for each term `2 * i` and each scope `2 * i + 1`. The interval of a term is
  inside of the interval of a scope if every way to the term leads through the scope. -/
  first : Array Nat := #[]
  last : Array Nat := #[]
  /-- The number of such scopes. -/
  depth : Array Nat := #[]

/-- Whether the second part of a node of this kind is below a binder. -/
@[inline] def binds (t : Nat) : Bool := t == 4 || t == 5 || t == 9

/-- Whether a node belongs to the region of a closed term that has it as a part. -/
@[inline] def Region.isOpen (l : Region) (w : Ground) (e : Nat) : Bool :=
  l.rangeAt w e != 0 || kind (l.keyAt w e) == 9

/-- The region of the term `top`. Without `prices`, all that only the prices need is left out. -/
def Frame.of (l : Region) (w : Ground) (top : Nat) (prices : Bool) : Frame := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut order := #[]
  let mut todo := #[2 * top]
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    let e := c / 2
    if c % 2 == 1 then order := order.push e
    else if !seen.contains e then
      seen := seen.insert e
      todo := todo.push (c + 1)
      for x in Graph.pushKids #[] (l.keyAt w e) do
        if l.isOpen w x && !seen.contains x then todo := todo.push (2 * x)
  let nodes := order.reverse
  let n := nodes.size
  let mut place : Std.HashMap Nat Nat := {}
  let mut shapes : Std.HashMap UInt64 Nat := {}
  let mut outside := Array.mkEmpty n
  let mut i := 0
  for e in nodes do
    place := place.insert e i
    let h := l.shapeAt w e
    shapes := shapes.insert h (shapes.getD h 0 + 1)
    if prices then outside := outside.push (l.outside w e)
    i := i + 1
  let mut left := Array.mkEmpty n
  let mut right := Array.mkEmpty n
  let mut dup := Array.mkEmpty n
  let mut common := Array.mkEmpty n
  let mut uses := Array.replicate n []
  let mut count := Array.replicate n 0
  -- The last term or scope that every way to a term leads through.
  let mut dom := Array.replicate n 0
  let mut depth := Array.replicate (2 * n) 0
  i := 0
  for e in nodes do
    if prices then
      let mut d := 0
      let mut start := true
      for u in uses[i]! do
        if start then
          d := u
          start := false
        else
          let mut a := u
          while a != d do
            if a > d then a := if a % 2 == 1 then a - 1 else dom[a / 2]!
            else d := if d % 2 == 1 then d - 1 else dom[d / 2]!
      dom := dom.set! i d
      let q := depth[d]!
      depth := (depth.set! (2 * i) q).set! (2 * i + 1) (q + 1)
    let k := l.keyAt w e
    let t := kind k
    let a := if (3 ≤ t && t ≤ 6 || t == 9) && l.isOpen w (fst k) then place[fst k]! + 1 else 0
    let b := if (3 ≤ t && t ≤ 7 || t == 9) && l.isOpen w (snd k) then place[snd k]! + 1 else 0
    left := left.push a
    right := right.push b
    if a != 0 then
      uses := uses.modify (a - 1) (2 * i :: ·)
      count := count.modify (a - 1) (· + 1)
    if b != 0 then
      uses := uses.modify (b - 1) ((if binds t then 2 * i + 1 else 2 * i) :: ·)
      count := count.modify (b - 1) (· + 1)
    let h := l.shapeAt w e
    let two := decide (shapes.getD h 0 > 1)
    dup := dup.push two
    if prices then common := common.push <|
      two || decide (w.sh.often[h.toNat % shapeBits]! > 1) || l.shapes.contains h
    i := i + 1
  if !prices then
    return { nodes, place, left, right, uses, count, outside, dup, common
             first := #[], last := #[], depth := #[] }
  -- Number the tree.
  let mut size := Array.replicate (2 * n) 1
  for j in [1:2 * n] do
    let c := 2 * n - j
    let u := if c % 2 == 1 then c - 1 else dom[c / 2]!
    let s := size[c]!
    size := size.modify u (· + s)
  let mut first := Array.replicate (2 * n) 0
  let mut next := Array.replicate (2 * n) 1
  let mut last := Array.replicate (2 * n) size[0]!
  for c in [1:2 * n] do
    let u := if c % 2 == 1 then c - 1 else dom[c / 2]!
    let a := next[u]!
    let s := size[c]!
    next := (next.set! u (a + s)).set! c (a + 1)
    first := first.set! c a
    last := last.set! c (a + s)
  return { nodes, place, left, right, uses, count, outside, dup, common, first, last, depth }

/-- All terms around some nodes. -/
partial def Frame.above (f : Frame) (st : List Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match st with
  | [] => acc
  | i :: st => Id.run do
    let mut st := st
    let mut acc := acc
    for u in f.uses[i]! do
      let e := f.nodes[u / 2]!
      if !acc.contains e then
        acc := acc.insert e
        st := (u / 2) :: st
    return f.above st acc

/-- The node with the given parts, or 0. -/
@[inline] def Region.find (l : Region) (w : Ground) (k : Nat) : Nat :=
  match w.g.tab[k]? with
  | some i => i
  | none => l.tab.getD k 0

/-- A new binder raises the numbers of the outer variables below it by one, so a term with such
variables gets a new form there. This is the node for the new form of the term at position `i`,
if the binder is `d` levels further out, or 0 if there is no such node. -/
partial def Frame.form (f : Frame) (w : Ground) (l : Region) (i d : Nat)
    (memo : Std.HashMap Nat Nat) : Nat × Std.HashMap Nat Nat :=
  let e := f.nodes[i]!
  if l.rangeAt w e ≤ d then (e, memo) else
  let k := l.keyAt w e
  let t := kind k
  if t == 0 then (l.find w (pack 0 (fst k + 1) 0), memo) else
  if !f.common[i]! then (0, memo) else
  let m := i * 4096 + d
  match memo[m]? with
  | some r => (r, memo)
  | none =>
    let (a, memo) := match f.left[i]! with
      | 0 => (fst k, memo)
      | j + 1 => f.form w l j d memo
    if a == 0 && t != 7 then (0, memo.insert m 0) else
    let (b, memo) := match f.right[i]! with
      | 0 => (snd k, memo)
      | j + 1 => f.form w l j (if binds t then d + 1 else d) memo
    let r := if b == 0 then 0 else l.find w (pack t a b)
    (r, memo.insert m r)

/-- Whether a node is in use without a scope, which is given by its interval. -/
@[inline] def Frame.alive (f : Frame) (w : Ground) (l : Region) (lo hi e : Nat) : Bool :=
  match f.place[e]? with
  | some i => f.outside[i]! || (let j := f.first[2 * i]!; j < lo || hi ≤ j)
  | none => l.outside w e

/-- The price of the parts of `e` that are not in use without the scope, once the variables of
`e` are lowered by `d`. The first result is the node of the lowered term, or 0. -/
partial def Frame.value (f : Frame) (w : Ground) (l : Region) (lo hi e d c : Nat)
    (memo : Std.HashMap Nat Nat) (cost : Nat) : Nat × Std.HashMap Nat Nat × Nat :=
  if l.rangeAt w e ≤ c then (e, memo, cost) else
  let m := e * 4096 + c
  match memo[m]? with
  | some r => (r, memo, cost)
  | none =>
    let k := l.keyAt w e
    let t := kind k
    let (r, memo, cost) :=
      if t == 0 then (l.find w (pack 0 (fst k - d) 0), memo, cost)
      else
        let (i, memo, cost) :=
          if t == 7 then (fst k, memo, cost) else f.value w l lo hi (fst k) d c memo cost
        let (j, memo, cost) :=
          f.value w l lo hi (snd k) d (if binds t then c + 1 else c) memo cost
        (if (i == 0 && t != 7) || j == 0 then 0 else l.find w (pack t i j), memo, cost)
    let cost := if r != 0 && f.alive w l lo hi r then cost else cost + Graph.price w.g.prices k
    (r, memo.insert m r, cost)

/-- The price of the parts of a term that are not in use without the scope. -/
partial def Frame.price (f : Frame) (w : Ground) (l : Region) (lo hi : Nat) (st : Array Nat)
    (seen : Std.HashSet Nat) (c : Nat) : Nat :=
  if st.size == 0 then c else
  let e := st.back!
  let st := st.pop
  if seen.contains e || f.alive w l lo hi e then f.price w l lo hi st seen c else
  let k := l.keyAt w e
  f.price w l lo hi (Graph.pushKids st k) (seen.insert e) (c + Graph.price w.g.prices k)

/-- For every scope, what a new binder at its beginning costs or saves: a term below it gets a
new form, which may be in use already or not, and the old form may still be needed or not.
Here `contexts` gives the scopes in which each term occurs, and `code` their numbers in the
frame. -/
def Frame.shifts (f : Frame) (w : Ground) (l : Region) (sc : Scopes) (code : Array Nat)
    (contexts : Array (List Nat)) (memo : Std.HashMap Nat Nat) :
    Array Int × Std.HashMap Nat Nat := Id.run do
  let mut sum : Array Int := Array.replicate sc.path.size 0
  let mut own : Array Int := Array.replicate f.nodes.size 0
  let mut memo := memo
  let mut i := 0
  for cs in contexts do
    let out := f.outside[i]!
    let common := f.common[i]!
    let e := f.nodes[i]!
    match cs with
    | [] => pure ()
    | [c] =>
      -- The result depends on the scope in few steps, so we add up differences along the
      -- scopes around the term.
      if common || out then
        let p : Int := Graph.price w.g.prices (l.keyAt w e)
        let path := sc.path[c]!
        let n := path.size - 1
        let mut last := n + 1
        for v in (l.freeAt w e).qsort (· < ·) do
          -- The scopes from `a` to `b` give the same form.
          let a := n - v
          let b := last - 1
          last := a
          let mut r := 0
          if common then
            let (r', memo') := f.form w l i v memo
            r := r'
            memo := memo'
          -- The new form has to be paid in the scopes up to `x`.
          let mut x := b
          if r != 0 then
            match f.place[r]? with
            | none => if l.outside w r then x := 0
            | some j =>
              if f.outside[j]! then x := 0 else
              let z := f.first[2 * j]!
              let mut lo := a - 1
              let mut hi := b
              while lo < hi do
                let m := (lo + hi + 1) / 2
                let s := code[path[m]!]!
                if f.first[s]! ≤ z && z < f.last[s]! then lo := m else hi := m - 1
              x := lo
          if out then
            if a ≤ x then
              sum := (sum.modify path[x]! (· + p)).modify path[a - 1]! (· - p)
          else if x < b then
            sum := (sum.modify path[b]! (· - p)).modify path[max x (a - 1)]! (· + p)
    | _ =>
      -- In a scope around several occurrences, equal forms count once.
      let p : Int := Graph.price w.g.prices (l.keyAt w e)
      let free := l.freeAt w e
      let far := free.foldl max 0
      let z := f.first[2 * i]!
      let mut seen : Std.HashSet Nat := {}
      let mut done : Std.HashSet Nat := {}
      for c in cs do
        let path := sc.path[c]!
        let n := path.size - 1
        for d in [0:far + 1] do
          let s := path[n - d]!
          -- From here on this is like an earlier occurrence.
          if done.contains (s * 4096 + d) then break
          done := done.insert (s * 4096 + d)
          let u := code[s]!
          -- The number of variables that change.
          let q := free.foldl (fun q v => if d ≤ v then q + 1 else q) 0
          if !seen.contains (u * 1024 + q) then
            seen := seen.insert (u * 1024 + q)
            if !out && !seen.contains (u * 1024) then
              seen := seen.insert (u * 1024)
              if f.first[u]! ≤ z && z < f.last[u]! then own := own.modify (u / 2) (· - p)
            let mut r := 0
            if common then
              let (r', memo') := f.form w l i d memo
              r := r'
              memo := memo'
            if r == 0 || !f.alive w l f.first[u]! f.last[u]! r then
              own := own.modify (u / 2) (· + p)
    i := i + 1
  for j in [1:sum.size] do
    let s := sum.size - j
    let path := sc.path[s]!
    let u := path[path.size - 2]!
    let x := sum[s]!
    sum := sum.modify u (· + x)
  return (sum.mapIdx fun s x => if s == 0 then x else x + own[code[s]! / 2]!, memo)

/-- What the proof costs more if the term at the given places, by position and depth below the
scope `at_`, gets a name there. Here `base` is the price of the new binder alone. The type of the
name is not included. -/
def Frame.forecast (f : Frame) (w : Ground) (l : Region) (sc : Scopes) (contexts : Array (List Nat))
    (at_ lo hi : Nat) (base : Int) (places : List (Nat × Nat)) (memo : Std.HashMap Nat Nat) :
    Int × Std.HashMap Nat Nat := Id.run do
  let mut c := base + 13
  let mut memo := memo
  -- The places disappear, with the parts that nothing else in the region needs.
  let mut gone : Std.HashSet Nat := {}
  let mut cut : Std.HashMap Nat Nat := {}
  let mut todo := #[]
  for (i, d) in places do
    gone := gone.insert i
    todo := todo.push (i, d)
  while todo.size > 0 do
    let (i, d) := todo.back!
    todo := todo.pop
    let e := f.nodes[i]!
    if l.rangeAt w e ≤ d then continue
    let k := l.keyAt w e
    if kind k == 0 then continue
    let (r, memo') := f.form w l i d memo
    memo := memo'
    if r == 0 || !f.alive w l lo hi r then c := c - Graph.price w.g.prices k
    for (j, d) in [(f.left[i]!, d), (f.right[i]!, if binds (kind k) then d + 1 else d)] do
      if j != 0 && !gone.contains (j - 1) then
        let n := cut.getD (j - 1) 0 + 1
        if n == f.count[j - 1]! then
          gone := gone.insert (j - 1)
          todo := todo.push (j - 1, d)
        else cut := cut.insert (j - 1) n
  -- The terms around them get other forms, from the inside to the outside.
  let start := sc.path[at_]!.size - 1
  let mut form : Std.HashMap Nat Nat := {}
  let mut near : Array Nat := #[]
  for (i, d) in places do
    form := form.insert (i * 4096 + d) (l.find w (pack 0 d 0))
    near := near.push (i * 4096 + d)
  near := near.qsort (· < ·)
  while near.size > 0 do
    let m := near.back!
    near := near.pop
    if near.back? == some m then continue
    let i := m / 4096
    let d := m % 4096
    let mut up := true
    if !form.contains m then
      let e := f.nodes[i]!
      let k := l.keyAt w e
      let t := kind k
      let mut parts := (fst k, snd k)
      if let j + 1 := f.left[i]! then
        match form[j * 4096 + d]? with
        | some r => parts := (r, parts.2)
        | none =>
          let (r, memo') := f.form w l j d memo
          memo := memo'
          parts := (r, parts.2)
      if let j + 1 := f.right[i]! then
        let d := if binds t then d + 1 else d
        match form[j * 4096 + d]? with
        | some r => parts := (parts.1, r)
        | none =>
          let (r, memo') := f.form w l j d memo
          memo := memo'
          parts := (parts.1, r)
      let r := if (t != 7 && parts.1 == 0) || parts.2 == 0 then 0
        else l.find w (pack t parts.1 parts.2)
      let (shifted, memo') := f.form w l i d memo
      memo := memo'
      let p := Graph.price w.g.prices k
      let new := r == 0 || !f.alive w l lo hi r
      let newShifted := shifted == 0 || !f.alive w l lo hi shifted
      if new && !newShifted then c := c + p
      if !new && newShifted then c := c - p
      form := form.insert m r
      up := r != 0 || shifted != 0
    if up then
      for u in f.uses[i]! do
        if u % 2 == 0 || d > 0 then
          let d' := if u % 2 == 1 then d - 1 else d
          -- The term has to occur at this depth in the scope.
          if contexts[u / 2]!.any fun c =>
              let p := sc.path[c]!
              p.size == start + d' + 1 && p[start]! == at_ then
            near := near.binInsert (· < ·) (u / 2 * 4096 + d')
  -- The value of the name.
  match places with
  | (i, d) :: _ => return (c + (f.value w l lo hi f.nodes[i]! d 0 {} 0).2.2, memo)
  | [] => return (c, memo)

/-- The outcome for some regions: the closed terms with new terms that say the same, the new nodes,
and the names for each of these terms with the key of its region. -/
structure Shared where
  terms : Array (Nat × Nat) := #[]
  key : Array Nat := #[]
  names : Array (Nat × Names) := #[]

/-- Introduce local names in the region of the closed term `r`. The result is the new term, with
the names in it. If the names are known, there is no need to compare any prices. -/
def shareRegion (w : Ground) (r : Nat) (known : Option Names) (l : Region) :
    MetaM (Nat × Names × Region) := do
  let g := w.g
  let search := known.isNone
  let mut found : Names := #[]
  let mut l := if !search then l else
    l.enter w (if g.rep[r]! == 0 then Graph.pushKids #[] g.key[r]! else #[g.rep[r]!])
  -- The root itself stays, but its parts are references from inside the region.
  let mut top := if g.rep[r]! == 0 then r else g.rep[r]!
  let mut failed : Std.HashSet UInt64 := {}
  for turn in [0:60] do
    let wanted := (known.getD #[]).getD turn #[]
    if !search && wanted.isEmpty then break
    let f := Frame.of l w top search
    -- Walk through the region and collect equal terms, up to the numbers of variables.
    let mut sc : Scopes := { stamp := .num (.num `share r) turn }
    let mut code := #[0]
    let mut seen : Std.HashSet Nat := {}
    let mut contexts : Array (List Nat) := Array.replicate f.nodes.size []
    let mut groups : Std.HashMap UInt64 (List (Nat × Nat)) := {}
    let mut full : Std.HashMap Nat UInt64 := {}
    let mut todo : Array (Nat × Nat) := #[(0, 0)]
    while todo.size > 0 do
      let (i, c) := todo.back!
      todo := todo.pop
      let e := f.nodes[i]!
      let k := l.keyAt w e
      let t := kind k
      if t == 0 then continue
      let pair := i * 1048576 + c
      if seen.contains pair then continue
      seen := seen.insert pair
      if search then contexts := contexts.modify i (c :: ·)
      if f.dup[i]! then
        let p := sc.path[c]!
        let mut h := l.shapeAt w e
        for v in l.freeAt w e do h := mixHash h (hash p[p.size - 1 - v]!)
        if search || wanted.contains (shortKey h) then
          match groups[h]? with
          | some a => if a.all (·.1 != i) then groups := groups.insert h ((i, c) :: a)
          | none =>
            groups := groups.insert h [(i, c)]
            if !search then full := full.insertIfNew (shortKey h) h
      let a := f.left[i]!
      let b := f.right[i]!
      if a != 0 then todo := todo.push (a - 1, c)
      match t with
      | 3 | 7 => if b != 0 then todo := todo.push (b - 1, c)
      | 4 | 5 =>
        if b != 0 then
          let (s, sc') := sc.enter c e (fst k) 0
          sc := sc'
          if s == code.size then code := code.push (2 * i + 1)
          todo := todo.push (b - 1, s)
      | 6 =>
        let v := f.left[b - 1]!
        let body := f.right[b - 1]!
        if v != 0 then todo := todo.push (v - 1, c)
        if body != 0 then
          let (s, sc') := sc.enter c e (fst k) (fst (l.keyAt w (snd k)))
          sc := sc'
          if s == code.size then code := code.push (2 * (b - 1) + 1)
          todo := todo.push (body - 1, s)
      | _ => pure ()
    if groups.isEmpty then break
    let mut cands : Array (Int × UInt64 × List (Nat × Nat)) := #[]
    for k in wanted do
      if let some h := full[k]? then cands := cands.push (0, h, groups.getD h [])
    -- Look for names that are worth it.
    let (shifts, memo') := if search then f.shifts w l sc code contexts {} else (#[], {})
    let mut memo := memo'
    for (h, places) in groups do
      if !search || places.length < 2 || failed.contains h then continue
      let (i, c) := places.head!
      -- The innermost of the binders that the term refers to.
      let p := sc.path[c]!
      let mut deep := 0
      for v in l.freeAt w f.nodes[i]! do deep := max deep (p.size - 1 - v)
      let scope := p[deep]!
      let b := sc.binder[scope]!
      let s := code[scope]!
      let mut base := shifts[scope]!
      if f.outside[s / 2]! then
        -- The binder is copied with the terms around it.
        for e in f.above [f.place[b]!] (({} : Std.HashSet Nat).insert b) do
          if l.outside w e then base := base + Graph.price g.prices (l.keyAt w e)
      let (price, memo') := f.forecast w l sc contexts scope f.first[s]! f.last[s]! base
        (places.map fun (i, c) => (i, sc.path[c]!.size - 1 - deep)) memo
      memo := memo'
      if price ≤ -5 then cands := cands.push (price, h, places)
    -- Take the best ones first.
    if search then cands := cands.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1
    let mut moved : Std.HashMap Nat Nat := {}
    let mut changed : List Nat := []
    let mut names := #[]
    for (price, h, places) in cands do
      let (i, c) := places.head!
      let e := f.nodes[i]!
      let p := sc.path[c]!
      let mut deep := 0
      for v in l.freeAt w e do deep := max deep (p.size - 1 - v)
      let scope := p[deep]!
      let b := sc.binder[scope]!
      -- The forecast is wrong if something has changed inside or around the binder.
      let path := sc.path[scope]!
      if search && changed.any fun s =>
          let q := sc.path[s]!
          q[deep]? == some scope || path[q.size - 1]? == some s then continue
      -- The type of the term has to be the same wherever the binder occurs.
      let d := p.size - 1 - deep
      let t0 := (l.exprAt w e).lowerLooseBVars d d
      if isCalc t0 then failed := failed.insert h; continue
      let mut ty? : Option Expr := none
      let mut bad := false
      let mut guarded := false
      for o in sc.opened.getD b [] do
        unless bad do
          let (xs, sc') := sc.vars l w o
          sc := sc'
          let t? ← try
              withLCtx sc.lctx {} do
                let t ← inferType (t0.instantiateRev xs)
                let g := t.isSort || t.isForall || (← isClassLike t)
                pure (some (t.abstract xs, g))
            catch _ => pure none
          match t?, ty? with
          | none, _ => bad := true
          | some (t, g), none =>
            ty? := some t
            guarded := g
          | some (t, _), some t' => if t != t' then bad := true
      let some ty := ty? | failed := failed.insert h; continue
      if bad then failed := failed.insert h; continue
      if ty.looseBVarRange > l.rangeAt w b + 1 then continue
      let (tyId, l1) := l.read w ty
      l := l1
      let s := code[scope]!
      if tyId == 0 || search && (guarded && (l.delicateAt w e || l.delicateAt w tyId) ||
          price + f.price w l f.first[s]! f.last[s]! #[tyId] {} 0 > -5) then
        failed := failed.insert h
        continue
      -- Write the new term.
      let mut named : Std.HashSet Nat := {}
      for (i, c) in places do
        named := named.insert (f.nodes[i]! * 4096 + (sc.path[c]!.size - 1 - deep))
      let k := l.keyAt w b
      let isLet := kind k == 6
      let body := if isLet then snd (l.keyAt w (snd k)) else snd k
      let (v, _, l2) := Region.lower w d e 0 {} l
      let (body', _, l3) := Region.abstract w named body 0 {} l2
      let (q, l4) := l3.node w (pack 9 v body')
      let (x, l5) := l4.node w (pack 6 tyId q)
      let (b', l6) := if isLet then
          let (q, l6) := l5.node w (pack 9 (fst (l5.keyAt w (snd k))) x)
          l6.node w (pack 6 (fst k) q)
        else l5.node w (pack (kind k) (fst k) x)
      let mut around : Std.HashSet Nat := {}
      for u in f.above [f.place[b]!] {} do
        let mut u := u
        around := around.insert u
        while moved.contains u do
          u := moved[u]!
          around := around.insert u
      let (new, subst, l7) := Region.substitute w around top
        (({} : Std.HashMap Nat Nat).insert b b') l6
      l := l7
      if new == top then continue
      if search then
        -- Compare the parts of both terms, since the root has the same price in any case.
        let old := l.cost
        let kNew := l.keyAt w new
        let kTop := l.keyAt w top
        l := l.inc w (Graph.pushKids #[] kNew)
        l := l.dec w (Graph.pushKids #[] kTop)
        let extra : Int := (Graph.price g.prices kNew : Int) - Graph.price g.prices kTop
        if l.cost + extra > old - 5 then
          l := l.inc w (Graph.pushKids #[] kTop)
          l := l.dec w (Graph.pushKids #[] kNew)
          failed := failed.insert h
          continue
      top := new
      names := names.push (shortKey h)
      changed := sc.opened.getD b [] ++ changed
      for (u, u') in subst do if u != u' then moved := moved.insert u u'
    if changed.isEmpty then break
    found := found.push names
  return (top, found, l)

/-- Introduce local names in several regions, one after the other. The known names are given by the
key of the region. -/
def shareRegions (w : Ground) (rs : Array Nat) (known : Option (Std.HashMap Nat Names)) :
    MetaM Shared := do
  let mut l : Region := {}
  let mut terms := #[]
  let mut names := #[]
  for r in rs do
    let code := key w.sh.shape[r]!
    let (new, found, l') ← shareRegion w r (known.map (·.getD code #[])) l
    l := if known.isNone then l'.leave w else l'
    if new != r then
      terms := terms.push (r, new)
      names := names.push (code, found)
  return { terms, key := l.key, names }

namespace Graph

/-- Take over the new nodes, and write each new term if that is an improvement. With `always` this
is known already, for all of them together. The second result says which terms were written. -/
def accept (g : Graph) (s : Shared) (always : Bool) : Graph × Array Bool := Id.run do
  let mut g := g
  let mut good := #[]
  let mut real : Array Nat := Array.replicate s.key.size 0
  for (root, new) in s.terms do
    -- Most of the new nodes belong to attempts that were given up.
    let mut need : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    let mut todo := #[new]
    while todo.size > 0 do
      let e := todo.back!
      todo := todo.pop
      if e ≥ newBase && real[e - newBase]! == 0 && !seen.contains e then
        seen := seen.insert e
        need := need.push (e - newBase)
        todo := pushKids todo s.key[e - newBase]!
    -- The parts of a node have smaller numbers.
    for i in need.qsort (· < ·) do
      let f (x : Nat) := if x < newBase then x else real[x - newBase]!
      let k := s.key[i]!
      let (n, g') := g.node <| match kind k with
        | 3 | 4 | 5 | 6 | 9 => pack (kind k) (f (fst k)) (f (snd k))
        | 7 => pack 7 (fst k) (f (snd k))
        | _ => k
      g := g'
      real := real.set! i n
    let new := if new < newBase then new else real[new - newBase]!
    let mut done := new != root
    if done then
      let old := g.rep[root]!
      let before := g.cost
      g := g.replace root new
      if !always && g.cost > before then
        g := g.replace root old
        done := false
    good := good.push done
  return (g, good)

end Graph

/-- Run a computation in a task of its own, with a copy of the current state. -/
def spawn {α : Type} (x : MetaM α) : MetaM (Task (Except Exception α)) := do
  let ctx ← readThe Meta.Context
  let st ← getThe Meta.State
  let cctx ← readThe Core.Context
  let cst ← getThe Core.State
  EIO.asTask ((x.run' ctx st).run' cctx cst)

def await {α : Type} (t : Task (Except Exception α)) : MetaM α := do
  match ← IO.wait t with
  | .ok a => return a
  | .error e => throw e

/-- Introduce local names in all regions, except in the types of constructors. Similar regions
have to see each other's names: two regions with the same term at different depths should not
both change to fit the other one. So regions that are close to each other are treated one after
the other, and there are several waves with a common state in between. If the names are known, one
wave is enough, which saves memory. -/
def shareAll (g : Graph) (skip : Std.HashSet Nat) (known : Option (Std.HashMap Nat Names))
    (length := 8000) : MetaM (Graph × Array (Nat × Names)) := do
  let mut names := #[]
  let waves := if known.isNone then 4 else 1
  let mut batches := #[]
  let mut part := #[]
  let mut deep := 0
  let mut start := 0
  for r in [1:g.key.size] do
    if r ≥ start + length && part.size > 0 then
      batches := batches.push (deep, part)
      part := #[]
      deep := 0
      start := r
    let k := g.key[r]!
    let t := kind k
    if g.range[r]! == 0 && g.rc[r]! != 0 && 3 ≤ t && t ≤ 7 && !skip.contains r then
      -- Only a region with a binder can have a term at several depths.
      if (Graph.pushKids #[] k).any (g.range[·]! != 0) || t == 6 then
        part := part.push r
        deep := max deep g.expr[r]!.approxDepth
  batches := (batches.push (deep, part)).filter (·.2.size > 0)
  let mut g := g
  let mut sh : Shapes := {}
  for wave in [0:waves] do
    sh := sh.update g known.isNone
    let w : Ground := { g, sh }
    -- The tasks only read the graph. Without reference counts they do not disturb each other.
    let w ← unsafe Runtime.markPersistent w
    g := w.g
    sh := w.sh
    let mut mine := #[]
    for q in [0:batches.size / waves + 1] do
      if let some b := batches[q * waves + wave]? then mine := mine.push b
    let mut tasks := #[]
    for (_, rs) in mine.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2[0]! < b.2[0]! do
      let rs := rs.filter fun r => w.g.rc[r]! != 0 && known.all (·.contains (key w.sh.shape[r]!))
      unless rs.isEmpty do tasks := tasks.push (← spawn (shareRegions w rs known))
    let mut results := #[]
    for t in tasks do results := results.push (← await t)
    for s in results do
      let (g', good) := g.accept s known.isSome
      g := g'
      for n in s.names, b in good do if b then names := names.push n
  return (g, names)

/-! ### Projections and functions that exist already -/

/-- All nodes of some terms. -/
def nodesOf (g : Graph) (roots : Array Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate g.key.size false
  let mut todo := roots
  while todo.size > 0 do
    let e := todo.back!
    todo := todo.pop
    if !seen[e]! then
      seen := seen.set! e true
      todo := Graph.pushKids todo g.key[e]!
  return seen

/-- If a function is `fun x₁ … xₖ => xₖ.i`, the number `k` and the field. -/
def projection? (store : Store) (env : Environment) (n : Name) : Option (Nat × Expr) := do
  let c ← match store[n]? with
    | some c => some c
    | none => env.find? n
  let mut v ← c.value? (allowOpaque := true)
  let mut k := 0
  for _ in [0:40] do
    if let .lam _ _ b _ := v then
      v := b
      k := k + 1
  match v with
  | .proj s i (.bvar 0) => some (k, .proj s i (.sort .zero))
  | _ => none

/-- Write a field of a structure as a primitive projection, without the parameters. -/
def project (g : Graph) (store : Store) (env : Environment) (fixed : Array Nat) :
    Graph := Id.run do
  let keep := nodesOf g fixed
  let fields := g.leaves.map fun e => match e with
    | .const n _ => projection? store env n
    | _ => none
  let mut g := g
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && g.rep[e]! == 0 && g.range[e]! != 0 && kind g.key[e]! == 3 &&
        !keep[e]! && !g.delicate[e]! then
      let mut h := e
      let mut n := 0
      while kind g.key[h]! == 3 do
        h := fst g.key[h]!
        n := n + 1
      if kind g.key[h]! == 2 then
        if let some (k, field) := fields[fst g.key[h]!]! then
          if k == n then
            let (l, g1) := g.leaf field
            let (s, g2) := g1.node (pack 7 l (snd g.key[e]!))
            g := g2
            let before := g.cost
            g := g.replace e s
            if g.cost ≥ before then g := g.replace e 0
  return g

/-- The free variables of a node, if they are all at least `d`, else none. -/
partial def Graph.above (g : Graph) (e d c : Nat) (seen : Std.HashSet Nat) :
    Bool × Std.HashSet Nat :=
  if g.range[e]! ≤ c || seen.contains (e * 4096 + c) then (true, seen) else
  let seen := seen.insert (e * 4096 + c)
  let k := g.key[e]!
  let t := kind k
  if t == 0 then (fst k ≥ c + d, seen) else
  let (a, seen) := if t == 7 then (true, seen) else g.above (fst k) d c seen
  if !a then (false, seen) else
  g.above (snd k) d (if t == 4 || t == 5 || t == 9 then c + 1 else c) seen

/-- Compare a term with the body of a function of `n` arguments, and find the arguments. -/
partial def Graph.arguments (n p e d : Nat) (vals : Array Nat) (g : Graph) :
    Option (Array Nat) × Graph :=
  if g.range[p]! ≤ d then (if p == e then some vals else none, g) else
  let k := g.key[p]!
  let t := kind k
  if t == 0 then
    let j := n - 1 - (fst k - d)
    let v := vals[j]!
    if v != 0 then (if (if d == 0 then v == e else g.isLift v e d 0) then some vals else none, g)
    else if d == 0 || g.range[e]! == 0 then (some (vals.set! j e), g)
    else if (g.above e d 0 {}).1 then
      let (ids, g) := g.load #[g.expr[e]!.lowerLooseBVars d d]
      (some (vals.set! j ids[0]!), g)
    else (none, g)
  else
  let l := g.key[e]!
  if kind l != t then (none, g) else
  if t == 7 then
    if fst k != fst l then (none, g) else Graph.arguments n (snd k) (snd l) d vals g
  else
    match Graph.arguments n (fst k) (fst l) d vals g with
    | (none, g) => (none, g)
    | (some vals, g) =>
      Graph.arguments n (snd k) (snd l) (if t == 4 || t == 5 || t == 9 then d + 1 else d) vals g

/-- The number of open nodes of a term, at most `most`. -/
def openSize (g : Graph) (e most : Nat) : Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[e]
  while todo.size > 0 && seen.size < most do
    let e := todo.back!
    todo := todo.pop
    if g.range[e]! != 0 && kind g.key[e]! != 0 && !seen.contains e then
      seen := seen.insert e
      todo := Graph.pushKids todo g.key[e]!
  return seen.size

/-- Whether each of the `n` variables of a function occurs as an argument in its body `b`. Then the
body gives the types of the variables: a term that is equal to the body for some arguments shows
that these have the right types. In `x.1` the variable could have any structure as its type. -/
def determined (g : Graph) (b n : Nat) : Bool := Id.run do
  let mut found := Array.replicate n false
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[(b, 0)]
  while todo.size > 0 do
    let (e, d) := todo.back!
    todo := todo.pop
    if g.range[e]! ≤ d || seen.contains (e * 4096 + d) then continue
    seen := seen.insert (e * 4096 + d)
    let k := g.key[e]!
    let t := kind k
    if t == 3 then
      let a := g.key[snd k]!
      if kind a == 0 && fst a ≥ d then found := found.set! (fst a - d) true
    if t != 7 && t != 0 then todo := todo.push (fst k, d)
    if t != 0 then todo := todo.push (snd k, if t == 4 || t == 5 || t == 9 then d + 1 else d)
  return found.all id

/-- Many closed functions occur in the proof already, for example the abbreviations and the
predicates of the statements. Call such a function wherever a term is a value of it. -/
def reuse (g : Graph) (roots fixed : Array Nat) (skip : Std.HashSet Nat) : Graph := Id.run do
  let keep := nodesOf g fixed
  let inArg := inArgument g roots
  -- The number of an application by its head and one closed argument.
  let code (h n i a : Nat) : Nat := (mixHash (hash (h * 64 + n)) (hash (a * 64 + i))).toNat
  let spine (e : Nat) : Nat × Array Nat := Id.run do
    let mut args := #[]
    let mut h := e
    while kind g.key[h]! == 3 && g.range[h]! != 0 do
      args := args.push (snd g.key[h]!)
      h := fst g.key[h]!
    return (h, args)
  let mut funs : Array (Nat × Nat × Nat × Nat × Array Nat) := #[]
  let mut wanted : Std.HashMap Nat (Array Nat) := {}
  for f in [1:g.key.size] do
    if g.rc[f]! != 0 && g.range[f]! == 0 && kind g.key[f]! == 4 && !g.delicate[f]! then
      let mut b := f
      let mut n := 0
      while kind g.key[b]! == 4 do
        b := snd g.key[b]!
        n := n + 1
      if g.range[b]! != 0 && n ≤ 12 && kind g.key[b]! == 3 && determined g b n then
        let (h, args) := spine b
        if g.range[h]! == 0 && args.size < 64 then
          let size := openSize g b 400
          if size ≥ 2 then
            let mut codes := #[]
            for i in [0:args.size] do
              if g.range[args[i]!]! == 0 then codes := codes.push (code h args.size i args[i]!)
            if codes.isEmpty then codes := #[code h args.size 63 0]
            for c in codes do wanted := wanted.insert c #[]
            funs := funs.push (size, f, b, n, codes)
  for e in [1:g.key.size] do
    if g.rc[e]! != 0 && inArg[e]! && g.range[e]! != 0 && kind g.key[e]! == 3 && !keep[e]! &&
        !skip.contains e && !g.delicate[e]! then
      let (h, args) := spine e
      if g.range[h]! == 0 && args.size < 64 then
        for i in [0:args.size] do
          if g.range[args[i]!]! == 0 then
            let c := code h args.size i args[i]!
            if wanted.contains c then wanted := wanted.modify c (·.push e)
        let c := code h args.size 63 0
        if wanted.contains c then wanted := wanted.modify c (·.push e)
  let mut g := g
  -- The bodies of functions that are in use now have to stay.
  let mut inUse : Std.HashSet Nat := {}
  for (_, f, b, n, codes) in funs.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    if g.rc[f]! == 0 || g.rep[b]! != 0 then continue
    let mut places := wanted.getD codes[0]! #[]
    for c in codes do
      let q := wanted.getD c #[]
      if q.size < places.size then places := q
    if places.size > 5000 then continue
    for e in places do
      if g.rc[e]! == 0 || g.rep[e]! != 0 || e == b || g.rep[b]! != 0 || inUse.contains e then
        continue
      let (vals?, g') := Graph.arguments n b e 0 (Array.replicate n 0) g
      g := g'
      let some vals := vals? | continue
      if vals.any fun v => v == 0 || g.delicate[v]! then continue
      let mut s := f
      let mut replaced := false
      for v in vals do
        let (x, g') := g.app s v
        g := g'
        s := x
        replaced := replaced || g.rep[x]! != 0
      -- A call that was contracted just before may be written as `e`: this would be a circle.
      if replaced then continue
      let before := g.cost
      g := g.replace e s
      if g.cost < before then inUse := inUse.insert b else g := g.replace e 0
  return g

/-! ### Unused names

The same term below two and below three more binders shares nothing, since the numbers of its
variables differ. With an unused local name around the first copy both are equal. -/

/-- Put unused names around terms that also occur deeper, where this is cheaper than a copy.
The terms that occur in `fixed` stay as they are. -/
def align (g : Graph) (fixed : Array Nat) : Graph := Id.run do
  let keep := nodesOf g fixed
  let sh := ({} : Shapes).update g false
  -- Two terms differ by a shift if they have the same shape and all variables differ by the
  -- same number.
  let code (e : Nat) : UInt64 :=
    let f := sh.free[e]!
    f.foldl (fun h v => mixHash h (hash (v + 65536 - f[0]!))) sh.shape[e]!
  let use (e : Nat) : Bool :=
    let t := kind g.key[e]!
    g.rc[e]! != 0 && g.range[e]! != 0 && 3 ≤ t && t ≤ 7 && !keep[e]! && !g.delicate[e]!
  let mut count : Std.HashMap UInt64 Nat := {}
  for e in [1:g.key.size] do
    if use e then count := count.alter (code e) fun n => some (n.getD 0 + 1)
  let mut groups : Std.HashMap UInt64 (Array (Nat × Nat)) := {}
  for e in [1:g.key.size] do
    if use e then
      let c := code e
      if count.getD c 0 > 1 then
        groups := groups.alter c fun a => some ((a.getD #[]).push (sh.free[e]![0]!, e))
  let mut cands : Array (Nat × Nat × Nat × Nat) := #[]
  for (_, a) in groups do
    let a := a.qsort fun x y => x.1 < y.1 || x.1 == y.1 && x.2 < y.2
    for i in [1:a.size] do
      let (v, e) := a[i - 1]!
      let (v', e') := a[i]!
      if v < v' then
        let k := g.key[e]!
        let (_, c) := g.dying {} (Graph.pushKids #[] k) {} (Graph.price g.prices k)
        if c > 13 * (v' - v) then cands := cands.push (c - 13 * (v' - v), e, e', v' - v)
  let mut g := g
  let (l, g1) := g.leaf (.const ``True [])
  let (type, g1) := g1.node (pack 2 l 0)
  let (l, g1) := g1.leaf (.const ``True.intro [])
  let (value, g1) := g1.node (pack 2 l 0)
  g := g1.inc #[type, value]
  for (_, e, e', n) in cands.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.1 < b.2.1 do
    if g.rc[e]! == 0 || g.rc[e']! == 0 then continue
    let mut s := e'
    for _ in [0:n] do
      let (p, g') := g.node (pack 9 value s)
      let (x, g') := g'.node (pack 6 type p)
      g := g'
      s := x
    let before := g.cost
    g := g.replace e s
    if g.cost ≥ before then g := g.replace e 0
  g := g.dec #[type, value]
  return g

/-- After learning, shorten `fun x₁ … xₙ => f x₁ … xₙ` to `f`.
Children come first. Look through their replacements to see shorter bodies.
Try a whole telescope even if contracting its inner part alone did not pay. -/
def finishBinders (g : Graph) (skip : Std.HashSet Nat) : Graph := Id.run do
  let mut g := g
  for e in [1:g.key.size] do
    let k := g.key[e]!
    if kind k != 4 || g.rc[e]! == 0 || g.rep[e]! != 0 || g.delicate[e]! || skip.contains e then
      continue
    let mut n := 1
    let mut b := g.view (snd k)
    while kind b == 4 && n < 20 do
      b := g.view (snd b)
      n := n + 1
    let mut f := 0
    for i in [0:n] do
      if kind b != 3 || g.key[snd b]! != pack 0 i 0 then
        f := 0
        break
      f := fst b
      b := g.view f
    if f == 0 then continue
    let mut s := f
    if g.range[f]! != 0 then
      if g.size[f]! > 500 && isLarge g f 300 then continue
      if (List.range n).any (g.expr[f]!.hasLooseBVar ·) then continue
      let (ids, g1) := g.load #[g.expr[f]!.lowerLooseBVars n n]
      g := g1
      s := ids[0]!
    let before := g.cost
    g := g.replace e s
    if g.cost ≥ before then g := g.replace e 0
  return g

/-! ### Writing the result -/

/-- The nodes that give the type of an inductive type or a constructor its form: the
kernel wants to see the function types and the applied inductive type at the end. -/
partial def outline (g : Graph) (e : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  let k := g.key[e]!
  match kind k with
  | 5 => outline g (snd k) (acc.insert e)
  | 3 => outline g (fst k) (acc.insert e)
  | _ => acc.insert e

/-- The declarations below a theorem, in order, and the nodes of their terms. -/
structure Program where
  store : Store
  names : Array Name
  /-- What the statement needs, and types that cannot be declared again. These stay. -/
  fixed : NameSet
  roots : Array Nat
  /-- The price of the declarations without their terms. -/
  base : Nat

/-- The functions that turn the number of a calculation into its statement. The kernels carry them
out quickly, but `whnf` should not even try. -/
def isStatement (n : Name) : Bool :=
  let parts := n.components.takeWhile (· != .mkSimple "@")
  [`Cc.Tab.St, `Arith.Sys.State].any fun s => s.components.isSuffixOf parts

/-- Read the declarations into a graph. -/
def readProgram (src : Name) : CoreM (Program × Graph) := do
  let store := Terms.reach (← getEnv) src
  let { sorted := names, fixed, .. } := Terms.arrangeAll store src
  for n in names do if isStatement n then setIrreducibleAttribute n
  let mut es := #[]
  let mut base := 0
  for n in names do
    let (ts, c) := termsOf store n
    es := es ++ ts.map (canonicalLevels store[n]!.levelParams)
    base := base + c
  let (roots, g) := ({} : Graph).load es
  return ({ store, names, fixed, roots, base }, g.inc roots)

/-- Add the declarations with the terms of the graph, under new names. -/
def writeProgram (p : Program) (g : Graph) (src dest : Name) : CoreM Unit := do
  let mut rename : Std.HashMap Name Name := {}
  for n in p.names do
    let c := p.store[n]!
    unless p.fixed.contains n || c matches .ctorInfo _ | .recInfo _ do
      let fresh (n : Name) := if n == src then dest else dest ++ n.replacePrefix src .anonymous
      rename := rename.insert n (fresh n)
      if let .inductInfo a := c then
        for k in (n ++ `rec) :: a.ctors do rename := rename.insert k (fresh k)
  -- Write constants and projections with the new names while the graph is copied.
  let g := { g with leaves := g.leaves.map fun (e : Expr) => match e with
    | .const n us => .const (rename.getD n n) us
    | .proj s i x => .proj (rename.getD s s) i x
    | e => e }
  let (roots, g) := g.rebuild p.roots
  let mut at_ := 0
  for n in p.names do
    let c := p.store[n]!
    if c matches .ctorInfo _ | .recInfo _ then continue
    if p.fixed.contains n then
      at_ := at_ + (termsOf p.store n).1.size
      continue
    let name := rename[n]!
    let levelParams := (List.range c.levelParams.length).map levelName
    let (type, value) := (g.expr[roots[at_]!]!, g.expr[roots[at_ + 1]!]!)
    match c with
    | .thmInfo a =>
      addDecl <| .thmDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .defnInfo a =>
      addDecl <| .defnDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .opaqueInfo a =>
      addDecl <| .opaqueDecl { a with name, levelParams, type, value, all := [name] }
      at_ := at_ + 2
    | .inductInfo a =>
      unless a.all == [n] && a.numNested == 0 do throwError "unsupported inductive block {n}"
      let mut ctors : List Constructor := []
      for k in a.ctors, j in [1:a.ctors.length + 1] do
        ctors := { name := rename.getD k (dest ++ k), type := g.expr[roots[at_ + j]!]! } :: ctors
      addDecl <| .inductDecl levelParams a.numParams [{ name, type, ctors := ctors.reverse }] false
      at_ := at_ + 1 + a.ctors.length
    | _ => pure ()

/-- The nodes that keep their form in the types of inductive types and constructors, and the
closed terms that are such types. -/
def outlines (p : Program) (g : Graph) (roots : Array Nat) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    if p.fixed.contains n then
      -- All terms of a fixed declaration stay.
      let mut todo := (List.range k).toArray.map fun i => roots[j + i]!
      while todo.size > 0 do
        let e := todo.back!
        todo := todo.pop
        if e != 0 && !out.contains e then
          out := out.insert e
          todo := Graph.pushKids todo g.key[e]!
    else if p.store[n]!.isInductive then
      for l in [j:j+k] do out := outline g roots[l]! out
    j := j + k
  return out

/-- The terms of the statements and definitions. -/
def fixedRoots (p : Program) (roots : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut j := 0
  for n in p.names do
    let k := (termsOf p.store n).1.size
    for i in [0:k] do
      if i == 0 || !(p.store[n]! matches .thmInfo _) then out := out.push roots[j + i]!
    j := j + k
  return out

inductive Pass
  | merge | binders | calls | abbreviations | functions | projections | names | align | lemmas
  | order | prefixes | contract

/-- State the proof `src` and everything that it needs again under the name `dest`, with the
shorter terms that the passes find. The passes of one group do not look at each other's
results, and after each group equal terms become one node again. With the records of an earlier
search in `known`, there is no search. Returns the records. -/
def learnProof (src dest : Name) (passes : List (List Pass)) (known : Option (Array String)) :
    MetaM (Array String) := do
  let (p, g) ← readProgram src
  -- The records of the passes so far. The next one of `known` is for the next such pass.
  let mut found : Array String := #[]
  let env ← getEnv
  let mut g := g
  let mut roots := p.roots
  let mut failed : Std.HashSet UInt64 := {}
  let mut sizes := #[g.cost + p.base]
  for group in passes do
    let skip := outlines p g roots
    for pass in group do
      match pass with
      | .merge | .lemmas =>
        let same ← match known with
          | some k => pure (readPairs (k.getD found.size ""))
          | none => if pass matches .merge then mergeClosed g p.names else mergeLemmas g p.names
        let same := same.qsort fun a b => a.1 < b.1
        for (e, r) in same do g := g.replace e r
        found := found.push (writePairs same)
      | .binders => g := dropBinders g skip
      | .calls =>
        -- Later on the local definitions are those of `shareAll`, which are worth their price.
        let lets := sizes.size ≤ 2
        let (g', failed', won) := contract g roots skip 4 lets failed
          (known.map fun k => readKeys (k.getD found.size ""))
        g := g'
        failed := failed'
        found := found.push (writeKeys won)
      | .abbreviations =>
        let types ← IO.mkRef {}
        let mut s : State := { g, frozen := skip }
        for profit in [200, 200, 200, 60, 60, 20] do
          let (s', places) ← round types roots 4 profit
            (known.map fun k => readPlaces (k.getD found.size "")) s
          s := s'
          found := found.push (writePlaces places)
        g := s.g
      | .prefixes =>
        let keep := if known.isSome then #[] else nodesOf g (fixedRoots p roots)
        let (s, places) ← round (← IO.mkRef {}) roots 3 9
          (known.map fun k => readPlaces (k.getD found.size "")) { g, frozen := skip } (some keep)
        g := s.g
        found := found.push (writePlaces places)
      | .contract => g := finishBinders g skip
      | .functions => g := reuse g roots (fixedRoots p roots) skip
      | .projections => g := project g p.store env (fixedRoots p roots)
      | .names =>
        let (g', names) ← shareAll g skip
          (known.map fun k => readNames (k.getD found.size ""))
        g := g'
        found := found.push (writeNames names)
      | .align => g := align g (fixedRoots p roots)
      | .order => g := reorder g roots skip
    let (rs, h) := g.rebuild roots
    roots := rs
    g := h
    sizes := sizes.push (g.cost + p.base)
  writeProgram { p with roots } g src dest
  logInfo m!"{p.names.size} declarations, bytes {sizes}"
  return found

/-- The passes in their order. After each group, equal terms become one node again. -/
def passList : List (List Pass) := [[.merge, .binders], [.calls], [.abbreviations],
  [.calls, .functions, .projections], [.names], [.abbreviations], [.calls], [.names], [.order],
  [.align], [.calls, .functions, .projections], [.align], [.lemmas], [.prefixes], [.contract],
  [.abbreviations], [.calls], [.contract]]

open Lean.Elab.Command in
/-- State a finished proof again with shorter terms. With `searching` at the end, the command looks
for them and logs what it did, one line for each pass that `OAI.Found` has a record of. -/
elab "learn_proof " dest:ident " from " src:ident mode:(ppSpace ident)? : command => do
  let src ← resolveGlobalConstNoOverload src
  let dest := (← getCurrNamespace) ++ dest.getId
  match mode.map (·.getId) with
  | none => discard <| liftTermElabM <| learnProof src dest passList (some ShortFLT.records)
  | some `searching =>
    for r in ← liftTermElabM <| learnProof src dest passList none do logInfo r
  | some mode => throwError "unknown mode {mode}"

/-! ### Names in front of terms

A variable is written as the number of binders between it and its use, so the same term, or two
terms that differ in one place, share nothing if they stand below different binders. A term `e`
can instead be written as `let x := t; b` with a term `b` that occurs elsewhere: below the new
name the numbers of all other variables are larger by one. This is the last step. -/

namespace Graph

/-- The term `e` with every free variable from `c` on raised by `n`, for large terms. -/
partial def raiseLarge (n e c : Nat) (memo : Std.HashMap Nat Nat) (g : Graph) :
    Nat × Std.HashMap Nat Nat × Graph :=
  if g.range[e]! ≤ c then (e, memo, g) else
  if let some r := memo[e * 4096 + c]? then (r, memo, g) else
  let k := g.key[e]!
  let q := kind k
  let (r, memo, g) := if q == 0 then
      let (r, g) := g.node (pack 0 (fst k + n) 0)
      (r, memo, g)
    else
      let (i, memo, g) := if q == 7 then (fst k, memo, g) else raiseLarge n (fst k) c memo g
      let (j, memo, g) :=
        raiseLarge n (snd k) (if q == 4 || q == 5 || q == 9 then c + 1 else c) memo g
      let (r, g) := g.node (pack q i j)
      (r, memo, g)
  (r, memo.insert (e * 4096 + c) r, g)

/-- The term `e` with every free variable from `c` on raised by `n`. -/
partial def raiseNode (g : Graph) (e n c : Nat) : Nat × Graph :=
  if n == 0 || g.range[e]! ≤ c then (e, g) else
  if g.size[e]! > large then (let (r, _, g) := raiseLarge n e c {} g; (r, g)) else
  let k := g.key[e]!
  match kind k with
  | 0 => g.node (pack 0 (fst k + n) 0)
  | 7 =>
    let (j, g) := g.raiseNode (snd k) n c
    g.node (pack 7 (fst k) j)
  | q =>
    let (i, g) := g.raiseNode (fst k) n c
    let (j, g) := g.raiseNode (snd k) n (if q == 4 || q == 5 || q == 9 then c + 1 else c)
    g.node (pack q i j)

/-- Which of the terms `ts` the node `e` is, below `c` binders. The numbers of `ts` below one
binder are in `us`. -/
@[inline] def slot (g : Graph) (ts us : Array Nat) (e c : Nat) : Nat :=
  if c == 0 then ts.idxOf e else if c == 1 then us.idxOf e else
    if g.range[e]! == 0 then ts.idxOf e else ts.size

/-- The term `e` below names for the terms `ts`, which are used in the outer part of `e`. -/
partial def nameNode (g : Graph) (ts us : Array Nat) (e c d : Nat) : Nat × Graph :=
  let i := g.slot ts us e c
  let n := ts.size
  if i < n then g.node (pack 0 (c + (n - 1 - i)) 0) else
  if d == 0 then g.raiseNode e n c else
  let k := g.key[e]!
  match kind k with
  | 0 => if fst k < c then (e, g) else g.node (pack 0 (fst k + n) 0)
  | 7 =>
    let (j, g) := g.nameNode ts us (snd k) c (d - 1)
    g.node (pack 7 (fst k) j)
  | 3 | 4 | 5 | 6 | 9 =>
    let q := kind k
    let (i, g) := g.nameNode ts us (fst k) c (d - 1)
    let (j, g) := g.nameNode ts us (snd k) (if q == 4 || q == 5 || q == 9 then c + 1 else c) (d - 1)
    g.node (pack q i j)
  | _ => (e, g)

end Graph

/-! ### Codes of terms -/

@[inline] def comb (t a b : Nat) : Nat :=
  ((mixHash (mixHash (UInt64.ofNat t) (UInt64.ofNat a)) (UInt64.ofNat b)) >>> 2).toNat

def cuts : Nat := 4

/-- For each node a hash of its term, and hashes of the term with its variables from `c` on raised
by `n`, at `raised[n - 1][4 * e + c]`. -/
structure Codes where
  code : Array Nat := #[]
  raised : Array (Array Nat) := #[]
  deriving Inhabited

def codesOf (g : Graph) (most : Nat) : Codes := Id.run do
  let n := g.key.size
  let mut code := Array.mkEmpty n
  code := code.push 0
  for e in [1:n] do
    let k := g.key[e]!
    let t := kind k
    let h := match t with
      | 0 => comb 0 (fst k) 1
      | 1 | 2 | 8 => comb t (fst k) 2
      | 7 => comb 7 (fst k) code[snd k]!
      | _ => comb t code[fst k]! code[snd k]!
    code := code.push h
  let mut raised := #[]
  for m in [1:most+1] do
    let mut up := Array.mkEmpty (cuts * n)
    for _ in [0:cuts] do up := up.push 0
    for e in [1:n] do
      let k := g.key[e]!
      let t := kind k
      let r := g.range[e]!
      for c in [0:cuts] do
        let h := if r ≤ c then code[e]! else
          let sub (x c : Nat) : Nat := if g.range[x]! ≤ c then code[x]! else
            if c < cuts then up[cuts * x + c]! else comb 99 x c
          match t with
          | 0 => comb 0 (fst k + m) 1
          | 7 => comb 7 (fst k) (sub (snd k) c)
          | _ => comb t (sub (fst k) c)
            (sub (snd k) (if t == 4 || t == 5 || t == 9 then c + 1 else c))
        up := up.push h
    raised := raised.push up
  return { code, raised }

/-- The code of the term that `Graph.nameNode` gives, or 0 if it is below too many binders. -/
partial def nameCode (g : Graph) (cs : Codes) (up : Array Nat) (ts us : Array Nat) (e c d : Nat) :
    Nat :=
  -- `us` has the codes of the terms below one binder
  let n := ts.size
  let i := if c == 0 then ts.idxOf e else if c == 1 then us.idxOf cs.code[e]! else
    if g.range[e]! == 0 then ts.idxOf e else n
  if i < n then comb 0 (c + (n - 1 - i)) 1 else
  let k := g.key[e]!
  let t := kind k
  if d == 0 || t < 3 || t == 8 then
    if g.range[e]! ≤ c then cs.code[e]! else up[cuts * e + c]!
  else if t == 7 then
    let a := nameCode g cs up ts us (snd k) c (d - 1)
    if a == 0 then 0 else comb 7 (fst k) a
  else
    let c' := if t == 4 || t == 5 || t == 9 then c + 1 else c
    if c' ≥ cuts then 0 else
    let a := nameCode g cs up ts us (fst k) c (d - 1)
    if a == 0 then 0 else
    let b := nameCode g cs up ts us (snd k) c' (d - 1)
    if b == 0 then 0 else comb t a b

/-! ### Types -/

/-- The type that a function has for its last argument: the head of the application `x`, how many
arguments it has before, and the binder type. Only for functions whose type is written out. -/
def binderOf (g : Graph) (types : Std.HashMap Name Nat) (x : Nat) : Option (Nat × Nat) := Id.run do
  let mut n := 0
  let mut f := fst g.key[x]!
  while kind g.key[f]! == 3 do
    f := fst g.key[f]!
    n := n + 1
  let k := g.key[f]!
  let mut ty := f
  let mut w := 4
  if kind k == 2 then
    let .const c _ := g.expr[f]! | return none
    let some t := types[c]? | return none
    ty := t
    w := 5
  else if kind k != 4 then return none
  if g.range[ty]! != 0 then return none
  for _ in [0:n] do
    let k := g.key[ty]!
    if kind k != w then return none
    ty := snd k
  let k := g.key[ty]!
  if kind k != w then return none
  return some (n, fst k)

/-- The type of the last argument of the application `x`. -/
def argumentType (g : Graph) (types : Std.HashMap Name Nat) (x : Nat) : Nat × Graph := Id.run do
  let some (n, b) := binderOf g types x | return (0, g)
  if g.range[b]! == 0 then return (b, g)
  let mut args := #[]
  let mut f := fst g.key[x]!
  for _ in [0:n] do
    args := args.push g.expr[snd g.key[f]!]!
    f := fst g.key[f]!
  let (ids, g) := g.load #[g.expr[b]!.instantiate args]
  return (ids[0]!, g)

/-- A name without the numbers for universe levels, which `OAI.World` has put behind `@`. -/
def withoutLevels : Name → Name
  | .num n _ => withoutLevels n
  | .str n "@" => n
  | n => n

/-- Whether a term is a prime number, or gives one, on which the types in `isDelicate` depend. With
a name for it or around it, these types and their instances would not be equal to their copies
elsewhere, and a kernel would unfold all of them. -/
def isPrimeOf (e : Expr) : Bool :=
  if let .const n _ := e.getAppFn then withoutLevels n matches .str _ "resPrime" else false

def isPrimes (t : Expr) : Bool :=
  if let .const n _ := t then withoutLevels n matches .str (.str _ "Nat") "Primes" else false

/-- The arguments of functions in the outer part of `e`, with the applications. These are the terms
that can get a name. -/
def partsOf (g : Graph) (types : Std.HashMap Name Nat) (e most depth : Nat) :
    Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut todo := #[(e, 0)]
  let mut i := 0
  while i < todo.size && todo.size < 400 do
    let (x, d) := todo[i]!
    i := i + 1
    if d ≥ depth then continue
    let k := g.key[x]!
    match kind k with
    | 3 =>
      let y := snd k
      -- The kernels calculate quickly with numbers, but not with names for them.
      if out.size < most && kind g.key[y]! != 8 && !out.any (·.1 == y) &&
          !isPrimeOf g.expr[y]! then
        if let some (_, t) := binderOf g types x then
          if !isPrimes g.expr[t]! then out := out.push (y, x)
      todo := (todo.push (fst k, d + 1)).push (y, d + 1)
    | 6 =>
      let p := g.key[snd k]!
      todo := (todo.push (fst k, d + 1)).push (fst p, d + 1)
    | 4 | 5 => todo := todo.push (fst k, d + 1)
    | 7 => todo := todo.push (snd k, d + 1)
    | _ => pure ()
  return out

/-! ### The search -/

/-- A way to write the node `e` with names. For each name the application whose argument it stands
for, or 0 for a name that is not used. -/
structure Choice where
  e : Nat
  xs : Array Nat
  deriving Inhabited

structure Limits where
  /-- How many arguments to look at, and how deep. -/
  most : Nat := 80
  depth : Nat := 12
  /-- For two names at once. -/
  two : Nat := 20
  three : Nat := 8
  least : Nat := 1
  /-- The size of the terms, written out without sharing. -/
  size : Nat := 20000
  /-- Whether delicate terms can get names, too. -/
  all : Bool := false
  deriving Inhabited

/-- All ways for the nodes from `lo` to `hi`: codes, and the choices packed. -/
def ways {α : Type} (g : Graph) (cs : Codes) (types : Std.HashMap Name Nat) (price : Array Nat)
    (l : Limits) (lo hi : Nat) (visit : Nat → Nat → Array Nat → Nat → α → α) (a : α) : α :=
    Id.run do
  let mut a := a
  let none : Array Nat := #[]
  for e in [lo:hi] do
    let c := price[e]!
    if c ≤ 13 || isPrimeOf g.expr[e]! then continue
    let ps := partsOf g types e l.most l.depth
    let look (ts : Array Nat) : Nat :=
      let us := ts.map fun t => if t == 0 then 0 else
        if g.range[t]! == 0 then cs.code[t]! else cs.raised[0]![cuts * t]!
      nameCode g cs cs.raised[ts.size - 1]! ts us e 0 l.depth
    -- a name that is not used
    if g.range[e]! != 0 then a := visit cs.raised[0]![cuts * e]! e none (c - 13) a
    for (t, x) in ps do
      let h := look #[t]
      if h != 0 then a := visit h e #[x] (c - 13) a
    if c > 26 then
      if g.range[e]! != 0 then a := visit cs.raised[1]![cuts * e]! e #[0, 0] (c - 26) a
      let qs := ps.extract 0 l.two
      for i in [0:qs.size] do
        let (t, x) := qs[i]!
        let h := look #[t, 0]
        if h != 0 then a := visit h e #[x, 0] (c - 26) a
        let h := look #[0, t]
        if h != 0 then a := visit h e #[0, x] (c - 26) a
        for j in [0:qs.size] do
          if i != j then
            let (u, y) := qs[j]!
            let h := look #[t, u]
            if h != 0 then a := visit h e #[x, y] (c - 26) a
    if c > 39 then
      if g.range[e]! != 0 then a := visit cs.raised[2]![cuts * e]! e #[0, 0, 0] (c - 39) a
      let vs := (ps.filter fun p => kind g.key[p.1]! == 0).extract 0 l.three
      if vs.size > 0 then
        let vs := vs.push (0, 0)
        for (t, x) in vs do
          for (u, y) in vs do
            for (v, z) in vs do
              if (x != 0 || y != 0 || z != 0) && (t != u || t == 0) && (u != v || u == 0) &&
                  (t != v || t == 0) then
                let h := look #[t, u, v]
                if h != 0 then a := visit h e #[x, y, z] (c - 39) a
  return a

/-- What the names in front of a term look like. Returns 0 if a type is not known. -/
def wrap (g : Graph) (types : Std.HashMap Name Nat) (e : Nat) (xs : Array Nat)
    (b dummyT dummyV : Nat) : Nat × Graph := Id.run do
  let _ := e
  let mut g := g
  let mut parts := #[]
  for i in [0:xs.size] do
    let x := xs[i]!
    if x == 0 then parts := parts.push (dummyT, dummyV) else
      let (t, g1) := argumentType g types x
      g := g1
      if t == 0 then return (0, g)
      let (t, g1) := g.raiseNode t i 0
      let (v, g1) := g1.raiseNode (snd g1.key[x]!) i 0
      g := g1
      parts := parts.push (t, v)
  let mut s := b
  for (t, v) in parts.reverse do
    let (p, g1) := g.node (pack 9 v s)
    let (q, g1) := g1.node (pack 6 t p)
    g := g1
    s := q
  return (s, g)

/-- The term below the names. -/
def under (g : Graph) (e : Nat) (xs : Array Nat) (depth : Nat) : Nat × Graph := Id.run do
  if xs.all (· == 0) then return g.raiseNode e (max 1 xs.size) 0
  let ts := xs.map fun x => if x == 0 then 0 else snd g.key[x]!
  let mut g := g
  let mut us := #[]
  for t in ts do
    if t == 0 then us := us.push 0 else
      let (u, g1) := g.raiseNode t 1 0
      g := g1
      us := us.push u
  return g.nameNode ts us e 0 depth

/-- One round of the search. The nodes in `skip` stay as they are. -/
def rebindRound (g : Graph) (types : Std.HashMap Name Nat) (skip : Std.HashSet Nat) (l : Limits)
    (say : String → IO Unit) : IO (Graph × Array Choice) := do
  let n := g.key.size
  let start := g.cost
  -- what vanishes with each node
  let mut g := g
  let mut worth := Array.mkEmpty n
  worth := worth.push 0
  for e in [1:n] do
    let k := g.key[e]!
    let t := kind k
    if g.rc[e]! == 0 || t < 3 || t > 7 || (g.delicate[e]! && !l.all) || skip.contains e ||
        g.size[e]! > l.size then
      worth := worth.push 0 else
    let before := g.cost
    g := g.dec (Graph.pushKids #[] k)
    worth := worth.push (before - g.cost + Graph.price g.prices k)
    g := g.inc (Graph.pushKids #[] k)
  say s!"prices, {← IO.monoMsNow}"
  let cs := codesOf g 3
  say s!"codes, {← IO.monoMsNow}"
  let shared ← unsafe Runtime.markPersistent (g, cs, worth, types)
  let (g0, cs, price, types) := shared
  let parts := 256
  let bound (i : Nat) := 1 + i * (n - 1) / parts
  -- count codes roughly, to forget those that occur once
  let bits := 268435456
  let tasks ← (Array.range parts).mapM fun i => IO.asTask (prio := .dedicated) do
    return ways g0 cs types price l (bound i) (bound (i + 1))
      (fun h _ _ _ (a : Array Nat) => a.push h) #[]
  let mut seen := ByteArray.mk (Array.replicate bits 0)
  let mut seen2 := ByteArray.mk (Array.replicate bits 0)
  let mut total := 0
  let mut live : Std.HashSet Nat := {}
  for e in [1:n] do
    if g0.rc[e]! != 0 then
      let j := cs.code[e]! % bits
      seen := seen.set! j 2
      seen2 := seen2.set! (cs.code[e]! / bits % bits) 2
  for t in tasks do
    let a ← IO.ofExcept (← IO.wait t)
    total := total + a.size
    for h in a do
      let j := h % bits
      let s := seen.get! j
      if s < 2 then seen := seen.set! j (s + 1)
      let j := h / bits % bits
      let s := seen2.get! j
      if s < 2 then seen2 := seen2.set! j (s + 1)
  say s!"{total} ways, {← IO.monoMsNow}"
  let often ← unsafe Runtime.markPersistent seen
  let often2 ← unsafe Runtime.markPersistent seen2
  let tasks ← (Array.range parts).mapM fun i => IO.asTask (prio := .dedicated) do
    return ways g0 cs types price l (bound i) (bound (i + 1))
      (fun h e xs w (a : Array (Nat × Nat × Array Nat × Nat)) =>
        if often.get! (h % bits) ≥ 2 && often2.get! (h / bits % bits) ≥ 2 then
          a.push (h, e, xs, w) else a) #[]
  let mut groups : Std.HashMap Nat (Array (Nat × Array Nat × Nat)) := {}
  let mut kept := 0
  for t in tasks do
    let a ← IO.ofExcept (← IO.wait t)
    kept := kept + a.size
    for (h, e, xs, w) in a do
      groups := groups.alter h fun o => some ((o.getD #[]).push (e, xs, w))
  let mut byCode : Std.HashMap Nat Nat := {}
  for e in [1:n] do
    if g0.rc[e]! != 0 && groups.contains cs.code[e]! then byCode := byCode.insert cs.code[e]! e
  live := {}
  let _ := live
  -- the largest gains first
  let mut order : Array (Nat × Nat × Nat) := #[]
  for (h, a) in groups do
    let s := a.foldl (fun s x => s + x.2.2) 0
    let s := if byCode.contains h then s else
      -- the new term has to be written once
      let m := a.foldl (fun m x => max m (x.2.2 + 13 * max 1 x.2.1.size)) 0
      if a.size < 2 then 0 else s - m
    if s > 0 then order := order.push (s, a[0]!.1, h)
  let sorted := order.qsort fun a b => a.1 > b.1 ||
    a.1 == b.1 && (a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2 < b.2.2)
  say s!"{kept} ways left, {groups.size} groups, {order.size} worth a try, {← IO.monoMsNow}"
  let (l0, g1) := g.leaf (.const ``True [])
  let (dT, g1) := g1.node (pack 2 l0 0)
  let (l0, g1) := g1.leaf (.const ``True.intro [])
  let (dV, g1) := g1.node (pack 2 l0 0)
  g := g1.inc #[dT, dV]
  let mut target : Std.HashSet Nat := {}
  let mut out : Array Choice := #[]
  let mut used := 0
  let mut fresh := 0
  for (_, _, h) in sorted do
    let es := groups[h]!.filter fun (e, _, _) =>
      g.rc[e]! != 0 && g.rep[e]! == 0 && !target.contains e
    if es.isEmpty then continue
    let before := g.cost
    let (e0, xs0, _) := es[0]!
    let (b, g1) := under g e0 xs0 l.depth
    g := g1
    if g.rep[b]! != 0 then continue
    let old := g.rc[b]! != 0
    if !old && es.size < 2 then continue
    g := g.inc #[b]
    let mut done := #[]
    let mut last := 0
    for (e, xs, _) in es do
      if e == b || e == last || g.rc[e]! == 0 || g.rep[e]! != 0 then continue
      -- the codes are only hashes
      let (b', g1) := under g e xs l.depth
      g := g1
      if b' != b then continue
      let (s, g1) := wrap g types e (if xs.isEmpty then #[0] else xs) b dT dV
      g := g1
      if s == 0 || g.rep[s]! != 0 then continue
      let now := g.cost
      g := g.replace e s
      if g.cost + (if old then l.least else 0) > now then g := g.replace e 0 else
        done := done.push { e, xs : Choice }
        last := e
    g := g.dec #[b]
    if done.isEmpty then continue
    if g.cost + l.least > before then
      for c in done.reverse do g := g.replace c.e 0
      continue
    target := target.insert b
    out := out ++ done
    used := used + 1
    unless old do fresh := fresh + 1
  g := g.dec #[dT, dV]
  say s!"{used} groups used, {fresh} with a new term, {out.size} places, {start} -> {g.cost}"
  return (g, out)

/-- The nodes that stay as they are: those of `outlines`, the statement of the theorem, and the
constructors of recursive types, where the kernel wants to see the type itself. -/
def fixedNodes (p : Program) (g : Graph) (roots : Array Nat) : Std.HashSet Nat := Id.run do
  let mut skip := outlines p g roots
  let mut todo := #[roots[roots.size - 2]!]
  let mut j := 0
  for n in p.names do
    let c := p.store[n]!
    let k := (termsOf p.store n).1.size
    if let .inductInfo a := c then
      if a.isRec then for i in [1:k] do todo := todo.push roots[j + i]!
    j := j + k
  let mut seen : Std.HashSet Nat := {}
  while todo.size > 0 do
    let e := todo.back!
    todo := todo.pop
    if e != 0 && !seen.contains e then
      seen := seen.insert e
      skip := skip.insert e
      todo := Graph.pushKids todo g.key[e]!
  return skip

/-- The types of the constants of the program, as nodes. -/
def typeNodes (p : Program) (roots : Array Nat) : Std.HashMap Name Nat := Id.run do
  let mut out := {}
  let mut j := 0
  for n in p.names do
    let c := p.store[n]!
    let k := (termsOf p.store n).1.size
    if k > 0 && c.levelParams.isEmpty then
      out := out.insert n roots[j]!
      if let .inductInfo a := c then
        for m in a.ctors, i in [1:a.ctors.length + 1] do out := out.insert m roots[j + i]!
    j := j + k
  return out

/-- The choices in the order of the nodes. A choice is the distance to the node before, the number
of names, and for each name the distance to the application whose argument it stands for, or 0. Four
names stand for a call of a function that is written out. -/
def writeChoices (cs : Array Choice) : String := Id.run do
  let cs := cs.qsort fun a b => a.e < b.e
  let mut s := ""
  let mut last := 0
  for c in cs do
    s := digits (c.e - last) s
    s := digits c.xs.size s
    for x in c.xs do s := digits (if x == 0 then 0 else c.e - x + 1) s
    last := c.e
  return s

def readChoices (text : String) : Array Choice := Id.run do
  let s := text.toUTF8
  let mut out := #[]
  let mut i := 0
  let mut last := 0
  while i < s.size do
    let (d, j) := readDigits s i 0 0
    let (n, j) := readDigits s j 0 0
    let mut j := j
    let mut xs := #[]
    let e := last + d
    for _ in [0:n] do
      let (x, k) := readDigits s j 0 0
      xs := xs.push (if x == 0 then 0 else e + 1 - x)
      j := k
    out := out.push { e, xs }
    last := e
    i := j
  return out

/-- Write the chosen terms with names. -/
def rebind (g : Graph) (types : Std.HashMap Name Nat) (cs : Array Choice) (depth : Nat) :
    Graph := Id.run do
  let mut g := g
  let (l0, g1) := g.leaf (.const ``True [])
  let (dT, g1) := g1.node (pack 2 l0 0)
  let (l0, g1) := g1.leaf (.const ``True.intro [])
  let (dV, g1) := g1.node (pack 2 l0 0)
  g := g1
  for c in cs do
    if c.xs.size == 4 then
      -- a call that is written out
      let (ids, g1) := g.load #[g.expr[c.e]!.headBeta]
      g := g1
      if g.rep[c.e]! == 0 && ids[0]! != c.e then g := g.replace c.e ids[0]!
      continue
    let (b, g1) := under g c.e c.xs depth
    let (s, g1) := wrap g1 types c.e (if c.xs.isEmpty then #[0] else c.xs) b dT dV
    g := g1
    if s != 0 && g.rep[c.e]! == 0 then g := g.replace c.e s
  return g

/-- `skip` with all nodes of the statements and proofs about the completed fields and tensor
products. In these, a function or a local name less can make a lot of work for a kernel. -/
def skipDelicate (g : Graph) (roots : Array Nat) (skip : Std.HashSet Nat) : Std.HashSet Nat :=
    Id.run do
  let mut skip := skip
  let mut todo := roots.filter (g.delicate[·]!)
  while todo.size > 0 do
    let e := todo.back!
    todo := todo.pop
    if e != 0 && !skip.contains e then
      skip := skip.insert e
      todo := Graph.pushKids todo g.key[e]!
  return skip

/-- Shallow definitions used in a few places can give up their names. All uses then
share the very same value and the graph no longer needs the definition's type.
Do this only at the end, after the recorded transformations. -/
def inlineSmallDefs (p : Program) (g : Graph) (maxSize work : Nat) :
    IO (Program × Graph) := do
  let skip := skipDelicate g p.roots (fixedNodes p g p.roots)
  let mut g := g
  let mut keep := #[]
  let mut roots := #[]
  let mut folded : NameSet := {}
  let mut j := 0
  for n in p.names do
    let i := j
    j := j + (termsOf p.store n).1.size
    if let .defnInfo a := p.store[n]! then
      if !p.fixed.contains n && a.levelParams.isEmpty && a.all == [n] &&
          !Terms.isEngine n && !isStatement n then
        let t := p.roots[i]!
        let v := p.roots[i + 1]!
        let x := g.leafId[mkConst n]?.map (fun l => g.tab.getD (pack 2 l 0) 0) |>.getD 0
        if x != 0 && g.rc[x]! > 0 && !skip.contains x && !g.delicate[t]! && !g.delicate[v]! &&
            g.size[v]! ≤ maxSize && g.size[v]! * g.rc[x]! ≤ work &&
            (g.expr[v]!.find? fun e => e.isConst &&
              (folded.contains e.constName! || Terms.isEngine e.constName!)).isNone then
          g := (g.replace x v).dec #[t, v]
          folded := folded.insert n
          continue
    keep := keep.push n
    for l in [i:j] do roots := roots.push p.roots[l]!
  -- Try a shallow call when the replacement eliminates existing nodes. Stop
  -- at the last lambda, before any extra arguments of a returned function.
  let mark ← IO.mkRef 0
  for e in [1:g.key.size] do
    if kind g.key[e]! != 3 || g.rc[e]! == 0 || g.delicate[e]! || skip.contains e then continue
    let x := headOf g e
    if kind g.key[x]! != 2 || g.rep[x]! == 0 then continue
    let v := g.rep[x]!
    if kind g.key[v]! != 4 then continue
    let mut a := e
    let mut args := #[]
    let mut b := v
    while kind g.key[b]! == 4 && kind g.key[a]! == 3 do
      args := args.push g.expr[snd g.key[a]!]!
      a := fst g.key[a]!
      b := snd g.key[b]!
    if a != x || kind g.key[b]! == 4 then continue
    let u := g.expr[b]!.instantiate args
    mark.set g.key.size
    let (ids, h) := g.load #[u]
    g := h
    let s := ids[0]!
    let before := g.cost
    if s != e then
      g := g.replace e s
      if g.cost < before then continue
      g := g.replace e 0
    g := g.rewind (← mark.get)
  let base := p.base - 18 * (p.names.size - keep.size)
  return ({ p with names := keep, roots, base }, g)

/-- State the finished proof `src` again under the name `dest`, with the names in front of terms
that `names` has. Some functions have fewer calls after that. Those in `calls` give way to their
values. -/
def nameTerms (src dest : Name) (names calls : String) : MetaM Unit := do
  let (p, g) ← readProgram src
  let sizes := #[g.cost + p.base]
  let (roots, g) := (rebind g (typeNodes p p.roots) (readChoices names) ({} : Limits).depth).rebuild
    p.roots
  let sizes := sizes.push (g.cost + p.base)
  let skip := skipDelicate g roots (outlines p g roots)
  let (g, _, _) := contract g roots skip 4 true {} (some (readKeys calls))
  let (roots, g) := g.rebuild roots
  let sizes := sizes.push (g.cost + p.base)
  -- Naming and contracting calls can leave a partial application with just one use.
  -- Look for pairs of such calls after replaying the recorded choices.
  let keep := nodesOf g (fixedRoots p roots)
  let frozen := skipDelicate g roots (fixedNodes p g roots)
  let (s, _) ← round (← IO.mkRef {}) roots 2 9 none { g, frozen } (some keep)
  let (roots, g) := s.g.rebuild roots
  let g := finishBinders g (skipDelicate g roots (fixedNodes p g roots))
  let (roots, g) := g.rebuild roots
  let sizes := sizes.push (g.cost + p.base)
  let (p, g) ← inlineSmallDefs { p with roots } g 40 1800
  writeProgram p g src dest
  logInfo m!"{p.names.size} declarations, bytes {sizes.push (g.cost + p.base)}"

open Lean.Elab.Command in
/-- State a finished proof again with names in front of terms. -/
elab "name_terms " dest:ident " from " src:ident : command => do
  let src ← resolveGlobalConstNoOverload src
  let dest := (← getCurrNamespace) ++ dest.getId
  liftTermElabM <| nameTerms src dest ShortFLT.choices ShortFLT.lastCalls

end ShortFLT.Learn
