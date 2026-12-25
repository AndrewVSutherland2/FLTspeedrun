import OAI.Proofs
import OAI.PartTable
import OAI.Part1
import OAI.Part2
import OAI.Part3
import OAI.Part4
import OAI.Part5

/-!
# The final form of the proof

The score counts every distinct subterm of the proof once. `OAI.Draft` proves the theorem and
simplifies the proof. The final form states the same declarations with shorter terms:

* abbreviations, that is closed functions for arrangements of functions that occur often;
* local names for terms that recur below different numbers of binders, and unused local
  definitions around a term that make it equal to a copy further inside;
* parameters and local names in an order that makes more terms equal;
* another form of a proof, or another proof of the same proposition, where that is cheaper, and
  calls of the calculator in `OAI.Arith` in the place of long proofs by calculation.

A search that takes hours found it. Its result is recorded in `OAI.Part1`, `OAI.Part2`, …
relative to the draft: only terms that the draft does not have are written there. This file
reads them and states the declarations. The build does not run a kernel on the result. The
kernels that check the export do, and a mistake in the record cannot pass there.

A term is written in postfix order. A character stands for an operation on the last terms,
for a variable, for a subterm of the draft, or for an earlier term that occurs once more.
-/

namespace ShortFLT.Replay
open Lean ShortFLT.Proofs

/-! ### The terms of the draft

A node is a number: four bits for the kind of the term, then two numbers for its parts.
Kinds: 0 bound variable, 1 sort, 2 constant, 3 application, 4 lambda, 5 function type,
6 let (type, and a node of kind 9 for value and body), 7 projection, 8 literal. -/

@[inline] def pack (t a b : Nat) : Nat := t ||| (a <<< 4) ||| (b <<< 33)
@[inline] def kind (k : Nat) : Nat := k &&& 15
@[inline] def fst (k : Nat) : Nat := (k >>> 4) &&& 536870911
@[inline] def snd (k : Nat) : Nat := k >>> 33

/-- The distinct subterms of some terms. The number 0 is not used. -/
structure Graph where
  key : Array Nat := #[0]
  number : Std.HashMap Nat Nat := {}
  leaves : Array Expr := #[]
  leafNumber : Std.HashMap Expr Nat := {}

def Graph.node (g : Graph) (k : Nat) : Nat × Graph :=
  match g.number[k]? with
  | some i => (i, g)
  | none =>
    let i := g.key.size
    (i, { g with key := g.key.push k, number := g.number.insert k i })

/-- A sort, a constant, a literal, or the field name of a projection. -/
def Graph.leaf (g : Graph) (e : Expr) : Nat × Graph :=
  match g.leafNumber[e]? with
  | some i => (i, g)
  | none =>
    let i := g.leaves.size
    (i, { g with leaves := g.leaves.push e, leafNumber := g.leafNumber.insert e i })

unsafe def addrImpl (e : Expr) : Nat := (ptrAddrUnsafe e).toNat

/-- The address of an expression. The terms of the draft stay alive while it is read. -/
@[implemented_by addrImpl] opaque addr (e : Expr) : Nat

/-- The node for a term whose parts have the numbers in `done`. -/
def Graph.make (g : Graph) (done : Std.HashMap Nat Nat) (e : Expr) : Nat × Graph :=
  let find (e : Expr) : Nat := done.getD (addr e) 0
  match e with
  | .app a b => g.node (pack 3 (find a) (find b))
  | .lam _ a b _ => g.node (pack 4 (find a) (find b))
  | .forallE _ a b _ => g.node (pack 5 (find a) (find b))
  | .letE _ a v b _ =>
    let (p, g) := g.node (pack 9 (find v) (find b))
    g.node (pack 6 (find a) p)
  | .proj s i x =>
    let (l, g) := g.leaf (.proj s i (.sort .zero))
    g.node (pack 7 l (find x))
  | .mdata _ x => (find x, g)
  | .bvar i => g.node (pack 0 i 0)
  | _ =>
    let t := match e with | .sort _ => 1 | .const .. => 2 | _ => 8
    let (l, g) := g.leaf e
    g.node (pack t l 0)

/-- Read the terms on the stack `st`. The numbers of finished terms are in `done`. -/
partial def Graph.load (st : Array Expr) (done : Std.HashMap Nat Nat) (g : Graph) :
    Std.HashMap Nat Nat × Graph :=
  if st.size == 0 then (done, g) else
  let e := st.back!
  if done.contains (addr e) then load st.pop done g else
  let parts := match e with
    | .app a b | .lam _ a b _ | .forallE _ a b _ => #[a, b]
    | .letE _ a v b _ => #[a, v, b]
    | .proj _ _ x | .mdata _ x => #[x]
    | _ => #[]
  let parts := parts.filter fun e => !done.contains (addr e)
  if parts.size > 0 then load (st ++ parts) done g else
  let (i, g) := g.make done e
  load st.pop (done.insert (addr e) i) g

/-- Put the parts of a node on a stack. -/
@[inline] def pushKids (st : Array Nat) (k : Nat) : Array Nat :=
  match kind k with
  | 3 | 4 | 5 | 6 | 9 => (st.push (fst k)).push (snd k)
  | 7 => st.push (snd k)
  | _ => st

/-- Number the nodes below `st`, the right part of a term before the left one. A checksum of
the kinds makes sure that this is the draft for which the final form was recorded. -/
partial def count (key : Array Nat) (st : Array Nat) (seen : Array Bool) (out : Array Nat)
    (sum : Nat) : Array Nat × Nat :=
  if st.size == 0 then (out, sum) else
  let e := st.back!
  let st := st.pop
  if seen[e]! then count key st seen out sum else
  let k := key[e]!
  let seen := seen.set! e true
  let st := pushKids st k
  if kind k == 9 then count key st seen out sum else
  count key st seen (out.push e) ((sum * 31 + kind k + 1) % 1000000007)

/-- The declarations of the project, with those of the current file. -/
def declarations (env : Environment) : Store := Id.run do
  let mut store : Store := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`OAI, `Factor, `Endgame, `Height, `FLT, `ShortFLT].contains m.getRoot then
      for c in md.constants do store := store.insert c.name c
  for (n, c) in env.constants.map₂ do store := store.insert n c
  return store

/-- The terms of a declaration: the types of an inductive type and its constructors, or the
type and the value. -/
def termsOf (p : Store) (n : Name) : Array Expr :=
  match p[n]! with
  | .inductInfo a => #[a.type] ++ (a.ctors.map fun k => p[k]!.type).toArray
  | .thmInfo a => #[a.type, a.value]
  | .defnInfo a => #[a.type, a.value]
  | .opaqueInfo a => #[a.type, a.value]
  | _ => #[]

/-- The name of a universe parameter, by position. -/
def levelName (i : Nat) : Name := (`u).appendIndexAfter i

/-! ### Reading the record -/

/-- A number for a name, from the bytes of its components. -/
def code : Name → Nat
  | .anonymous => 1
  | .str p s => part (code p) s
  | .num p i => part (code p) (toString i)
where
  part (h : Nat) (s : String) : Nat :=
    let step (a b : Nat) := (131 * a + b) % 281474976710656
    s.toUTF8.foldl (fun a b => step a b.toNat) (step h 46)

/-- The value of a character: the printable ones without the quotation mark and the backslash. -/
@[inline] def digit (b : UInt8) : Nat :=
  let c := b.toNat
  if c > 92 then c - 35 else if c > 34 then c - 34 else 0

/-- The term of a node of the draft. -/
partial def term (g : Graph) (e : Nat) (memo : Array (Option Expr)) :
    Expr × Array (Option Expr) :=
  match memo[e]! with
  | some x => (x, memo)
  | none =>
    let k := g.key[e]!
    let done (x : Expr) (memo : Array (Option Expr)) := (x, memo.set! e (some x))
    match kind k with
    | 0 => done (.bvar (fst k)) memo
    | 3 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.app a b) memo
    | 4 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.lam `x a b .default) memo
    | 5 =>
      let (a, memo) := term g (fst k) memo
      let (b, memo) := term g (snd k) memo
      done (.forallE `x a b .default) memo
    | 6 =>
      let p := g.key[snd k]!
      let (a, memo) := term g (fst k) memo
      let (v, memo) := term g (fst p) memo
      let (b, memo) := term g (snd p) memo
      done (.letE `x a v b false) memo
    | 7 =>
      let (x, memo) := term g (snd k) memo
      match g.leaves[fst k]! with
      | .proj s i _ => done (.proj s i x) memo
      | y => done y memo
    | _ => done g.leaves[fst k]! memo

/-- What the decoder looks things up in. -/
structure Tables where
  text : ByteArray
  g : Graph
  nodes : Array Nat
  extra : Array Expr
  fields : Array (Name × Nat)
  /-- How many characters stand for variables, for references of growing length to earlier
  terms, and for references to the draft. -/
  sizes : Array Nat

/-- Read all terms. `st` holds the terms in progress, `tab` those that occur again. -/
partial def read (t : Tables) (pos : Nat) (last : Nat) (st tab out : Array Expr)
    (memo : Array (Option Expr)) : Array Expr :=
  if pos ≥ t.text.size then out else
  let at_ (i : Nat) := digit (t.text.get! (pos + i))
  let two (i : Nat) := at_ i * 92 + at_ (i + 1)
  let four (i : Nat) := two i * 8464 + two (i + 2)
  let c := at_ 0
  let push (pos : Nat) (st : Array Expr) (x : Expr) (keep : Bool) :=
    read t pos last (st.push x) (if keep then tab.push x else tab) out memo
  if c < 8 then
    let b := st.back!
    let st := st.pop
    let a := st.back!
    let st := st.pop
    match c >>> 1 with
    | 0 => push (pos + 1) st (.app a b) (c % 2 == 1)
    | 1 => push (pos + 1) st (.lam `x a b .default) (c % 2 == 1)
    | 2 => push (pos + 1) st (.forallE `x a b .default) (c % 2 == 1)
    | _ =>
      let ty := st.back!
      push (pos + 1) st.pop (.letE `x ty a b false) (c % 2 == 1)
  else if c == 8 then read t (pos + 1) last st.pop tab (out.push st.back!) memo
  else if c == 9 then
    let v := two 1
    let (s, i) := t.fields[v / 2]!
    push (pos + 3) st.pop (.proj s i st.back!) (v % 2 == 1)
  else if c == 10 then
    let v := at_ 1 * 8464 + two 2
    push (pos + 4) st t.extra[v / 2]! (v % 2 == 1)
  else
  let n := t.sizes
  let again (len v : Nat) :=
    read t (pos + len) last (st.push tab[tab.size - 1 - v]!) tab out memo
  let draft (len v : Nat) :=
    let d := v / 2
    let i := if d % 2 == 1 then last - (d + 1) / 2 else last + d / 2
    let (x, memo) := term t.g t.nodes[i]! memo
    read t (pos + len) i (st.push x) (if v % 2 == 1 then tab.push x else tab) out memo
  let c := c - 11
  if c < n[0]! then read t (pos + 1) last (st.push (.bvar c)) tab out memo else
  let c := c - n[0]!
  if c == 0 then
    -- one more character for variables that are very far away
    if at_ 1 == 91 then read t (pos + 3) last (st.push (.bvar (n[0]! + 91 + at_ 2))) tab out memo
    else read t (pos + 2) last (st.push (.bvar (n[0]! + at_ 1))) tab out memo
  else
  let c := c - 1
  if c < n[1]! then again 1 c else
  let c := c - n[1]!
  if c < n[2]! then again 2 (n[1]! + c * 92 + at_ 1) else
  let c := c - n[2]!
  if c < n[3]! then again 3 (n[1]! + n[2]! * 92 + c * 8464 + two 1) else
  let c := c - n[3]!
  if c == 0 then again 5 (n[1]! + n[2]! * 92 + n[3]! * 8464 + four 1) else
  let c := c - 1
  if c < n[4]! then draft 2 (c * 92 + at_ 1) else
  let c := c - n[4]!
  if c < n[5]! then draft 3 (n[4]! * 92 + c * 8464 + two 1) else
  draft 5 (n[4]! * 92 + n[5]! * 8464 + four 1)

/-! ### The table of names -/

/-- A name such as `/Nat/rec` or `/_private/A#0/b`, where numbers follow a number sign. -/
def parseName (s : String) : Name :=
  (s.splitOn "/").tail!.foldl (init := .anonymous) fun n p => match p.splitOn "#" with
    | [] => n
    | a :: is => is.foldl (fun n i => .num n i.toNat!) (.str n a)

/-- A universe level in prefix notation. -/
partial def parseLevel (s : List Char) : Level × List Char :=
  match s with
  | 'S' :: s => let (l, s) := parseLevel s; (.succ l, s)
  | 'M' :: s => let (a, s) := parseLevel s; let (b, s) := parseLevel s; (.max a b, s)
  | 'I' :: s => let (a, s) := parseLevel s; let (b, s) := parseLevel s; (.imax a b, s)
  | 'P' :: s =>
    let d := s.takeWhile Char.isDigit
    (.param (levelName (String.ofList d).toNat!), s.drop (d.length + 1))
  | _ :: s => (.zero, s)
  | [] => (.zero, [])

/-- A declaration that the draft does not have. An inductive type is a copy of one from a source
file, and `levels` is the number of its constructors. -/
structure New where
  name : Name
  kind : String
  levels : Nat
  height : Nat
  deriving Inhabited

def New.declaration (d : New) (type value : Expr) : Declaration :=
  let name := d.name
  let levelParams := (List.range d.levels).map levelName
  match d.kind with
  | "thm" => .thmDecl { name, levelParams, type, value }
  | "opaque" => .opaqueDecl { name, levelParams, type, value, isUnsafe := false }
  | _ =>
    let hints := if d.height == 1000000 then .abbrev else .regular d.height.toUInt32
    .defnDecl { name, levelParams, type, value, hints, safety := .safe }

/-- Universe parameters by position. Unlike the functions of Lean this leaves all levels in the
form in which they are written. -/
partial def byPosition (ps : List Name) (e : Expr) : Expr :=
  if ps.isEmpty then e else e.replace fun
    | .const n us => some (.const n (us.map level))
    | .sort l => some (.sort (level l))
    | _ => none
where
  level : Level → Level
    | .succ l => .succ (level l)
    | .max a b => .max (level a) (level b)
    | .imax a b => .imax (level a) (level b)
    | .param n => .param (levelName (ps.idxOf n))
    | l => l

/-- State the declarations of the proof `src` again under the name `dest`, with their terms in
the recorded form. -/
def replay (src dest : Name) (text : ByteArray) (table : String) (header : List Nat) :
    CoreM Unit := do
  let store := declarations (← getEnv)
  let names := (arrange store src).sorted
  -- The declarations of the draft in the order of their codes, and their terms.
  let mut decls : Array (Nat × Name) := #[]
  for n in names do
    unless (termsOf store n).isEmpty do
      decls := decls.push (if n == src then 1 else code (n.replacePrefix src .anonymous), n)
  decls := decls.qsort fun a b => a.1 < b.1
  let es := decls.flatMap fun (_, n) =>
    (termsOf store n).map (byPosition store[n]!.levelParams)
  let (done, g) := Graph.load es.reverse {} {}
  let roots := es.map fun e => done.getD (addr e) 0
  let (nodes, sum) := count g.key roots.reverse (Array.replicate g.key.size false) #[0] 7
  unless [nodes.size - 1, sum] == header.take 2 do
    throwError "another draft: {nodes.size - 1} nodes, checksum {sum}"
  -- The new names.
  let mut rename : Std.HashMap Name Name := {}
  for n in names do
    rename := rename.insert n (if n == src then dest else dest ++ n.replacePrefix src .anonymous)
  let g := { g with leaves := g.leaves.map fun (e : Expr) => match e with
    | .const n us => .const (rename.getD n n) us
    | .proj s i x => .proj (rename.getD s s) i x
    | e => e }
  let mut extra := #[]
  let mut fields := #[]
  let mut dropped : Std.HashSet Nat := {}
  let mut order := #[]
  let mut new : Std.HashMap Nat New := {}
  -- The additional declarations and references in the table use the original root.
  -- Give them the same prefix as the other declarations when replaying under a new name.
  let parseName := fun s => (parseName s).replacePrefix `fermatLastTheorem dest
  for l in (table.replace "\n" "").splitOn ";" do
    let ws := l.splitOn ","
    match ws with
    | "D" :: ws => dropped := .ofList (ws.map (·.toNat!))
    | ["A", i, kind, levels, height, n] =>
      new := new.insert i.toNat!
        { name := parseName n, kind, levels := levels.toNat!, height := height.toNat! }
    | "O" :: ws => order := (ws.map (·.toNat!)).toArray
    | "C" :: n :: ls =>
      extra := extra.push (.const (parseName n) (ls.map fun s => (parseLevel s.toList).1))
    | ["T", s] => extra := extra.push (.sort (parseLevel s.toList).1)
    | ["N", s] => extra := extra.push (.lit (.natVal s.toNat!))
    | ["F", n, i] => fields := fields.push (parseName n, i.toNat!)
    | _ => pure ()
  let nodes := nodes.set! 0 0
  let t : Tables := { text, g, nodes, extra, fields, sizes := (header.drop 2).toArray }
  let terms := read t 0 0 #[] #[] #[] (Array.replicate g.key.size none)
  -- The declarations of the final form, with the places of their terms.
  let mut left : Array ((Name ⊕ New) × Nat) := #[]
  let mut size := 0
  for i in [0:decls.size + 1] do
    while new.contains left.size do
      let d := new[left.size]!
      left := left.push (Sum.inr d, size)
      size := size + (if d.kind == "ind" then 1 + d.levels else 2)
    if i < decls.size && !dropped.contains i then
      let (_, n) := decls[i]!
      left := left.push (Sum.inl n, size)
      size := size + (termsOf store n).size
  unless size == terms.size && order.size == left.size do
    throwError "{terms.size} terms for {left.size} declarations"
  for i in order do
    let some (d, at_) := left[i]? | throwError "unexpected number"
    if let Sum.inr d := d then
      if d.kind == "ind" then
        let some (.inductInfo a) := store[d.name.replacePrefix (dest ++ `base) .anonymous]? |
          throwError "no source for {d.name}"
        unless a.all.length == 1 && a.numNested == 0 && a.ctors.length == d.levels do
          throwError "unsupported inductive block {d.name}"
        let ctors := a.ctors.zipIdx.map fun (k, i) =>
          { name := dest ++ `base ++ k, type := terms[at_ + 1 + i]! }
        let levelParams := (List.range a.levelParams.length).map levelName
        addDecl <| .inductDecl levelParams a.numParams
          [{ name := d.name, type := terms[at_]!, ctors }] false
      else addDecl <| d.declaration terms[at_]! terms[at_ + 1]!
      continue
    let Sum.inl n := d | continue
    let name := rename[n]!
    let c := store[n]!
    let levelParams := (List.range c.levelParams.length).map levelName
    let type := terms[at_]!
    let value := terms[at_ + 1]!
    match c with
    | .thmInfo a =>
      addDecl <| .thmDecl { a with name, levelParams, type, value, all := [name] }
    | .defnInfo a =>
      addDecl <| .defnDecl { a with name, levelParams, type, value, all := [name] }
    | .opaqueInfo a =>
      addDecl <| .opaqueDecl { a with name, levelParams, type, value, all := [name] }
    | .inductInfo a =>
      unless a.all == [n] && a.numNested == 0 do throwError "unsupported inductive block {n}"
      let ctors := a.ctors.zipIdx.map fun (k, i) =>
        { name := rename.getD k (dest ++ k), type := terms[at_ + 1 + i]! }
      addDecl <| .inductDecl levelParams a.numParams [{ name, type, ctors }] false
    | _ => pure ()
  logInfo m!"{left.size} declarations"

open Lean.Elab.Command in
/-- State a proof again in its final form. -/
elab "replay_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  let text := (String.join [part1, part2, part3, part4, part5]).toUTF8
  let text := ByteArray.mk (text.data.filter (· != 10))
  liftCoreM <| replay f n text table header

end ShortFLT.Replay
