module

public import Lean.Fmt
public import Lean.Elab.Frontend
public import Lean.Elab.Import
public import Lean.Elab.BuiltinCommand
public import Lean.Data.Json

/-!
Counts one Lean file for the lines board, with the formatter of Lean v4.38.0-rc2.

  fltlines --result FILE --rules FILE --kinds FILE [--olean DIR] [--text DIR] [--census] MODULE FILE
  fltlines --imports RESULT FILE [FILE ...]

The first form writes to the new file RESULT one JSON object, either
  {"module", "score": {"lines", "wide", "separators", "bys"}, "tokens", "header"}   exit status 0
or {"module", "violations", "numViolations"}                                        exit status 1.
In every other case there is no result, and the count has failed. Nothing is read from standard
output. The second form writes the imports of the files, as a JSON array.
  --olean DIR   write a small .olean file with the namespaces, for the modules that import this one
  --text DIR    write the measured text
  --census      for statistics: go on after a violation, count all kinds of syntax, give no score

No code of the file is run. Four layers see to that:
  0. comments and strings are found without Lean's parser, by a scanner that uses no table of tokens;
     the two must agree, so no notation decides what is a comment;
  1. a command is checked as a whole, before anything is done with it: each kind of syntax at any
     depth, each attribute and each option must be on a list, or the count of the file ends;
  2. no command goes to Lean's command elaborator. The effects of namespace, section, end and
     set_option come from the built-in functions for exactly these commands, those of open from the
     function openNames below. All other commands, also C in D, only have their names registered;
  3. meta.restrict is switched on for the process once the imports are loaded, as Lean's own
     frontend does, so that no definition of the file could be compiled.
-/

open Lean Elab

namespace FltLines

/-! ## Comments and strings, found without Lean's parser -/

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t'

/-- A string may begin after white space or one of these. No token of Mathlib has one of them
followed by a quotation mark, an r or a b. -/
def brackets : List Char := ['(', '[', '{', '⟨', ',']

structure Span where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  code : Bool     -- a string or a doc comment, which are tokens; false: any other comment
  deriving Inhabited

/-- The end of a block comment, as Lean finds it (finishCommentBlock). -/
partial def blockEnd (s : String) (p : String.Pos.Raw) (depth : Nat) : Option String.Pos.Raw :=
  if p.atEnd s then none
  else
    let c := p.get s
    let q := p.next s
    if c == '-' && !q.atEnd s && q.get s == '/' then
      if depth ≤ 1 then some (q.next s) else blockEnd s (q.next s) (depth - 1)
    else if c == '/' && !q.atEnd s && q.get s == '-' then blockEnd s (q.next s) (depth + 1)
    else blockEnd s q depth

/-- The end of a string with escapes; p is behind the first quotation mark. -/
partial def stringEnd (s : String) (p : String.Pos.Raw) : Option String.Pos.Raw :=
  if p.atEnd s then none
  else if p.get s == '\\' then stringEnd s ((p.next s).next s)
  else if p.get s == '"' then some (p.next s)
  else stringEnd s (p.next s)

partial def skipHashes (s : String) (p : String.Pos.Raw) (n : Nat) : String.Pos.Raw × Nat :=
  if !p.atEnd s && p.get s == '#' then skipHashes s (p.next s) (n + 1) else (p, n)

/-- The end of a raw string with n signs #; p is behind the first quotation mark. -/
partial def rawEnd (s : String) (p : String.Pos.Raw) (n : Nat) : Option String.Pos.Raw :=
  if p.atEnd s then none
  else if p.get s == '"' && (skipHashes s (p.next s) 0).2 ≥ n then some ⟨p.byteIdx + 1 + n⟩
  else rawEnd s (p.next s) n

/-- The comments and strings of a file. What this scanner takes for a comment, a string or code is
the same for every table of tokens in which no token contains white space, a quotation mark, or one
of the brackets before a quotation mark, r or b: after white space Lean looks for a comment before it
looks for a token, and there and after a bracket a token begins. The other places are refused. -/
def scan (s : String) : Array Span × Array (String.Pos.Raw × String) := Id.run do
  let mut spans : Array Span := #[]
  let mut bad : Array (String.Pos.Raw × String) := #[]
  let mut p : String.Pos.Raw := 0
  let mut prev := '\n'
  while !p.atEnd s do
    let c := p.get s
    let q := p.next s
    let d := if q.atEnd s then 'a' else q.get s
    let first := isWs prev || brackets.contains prev
    if (c == '-' || c == '/') && d == '-' then
      if !isWs prev then bad := bad.push (p, "comment sign that does not follow white space")
      if c == '-' then
        let mut r := q
        while !r.atEnd s && r.get s != '\n' do r := r.next s
        spans := spans.push ⟨p, r, false⟩
        p := r
      else
        let mut b := q.next s
        let doc := !b.atEnd s && (b.get s == '-' || b.get s == '!')
        if doc then
          b := b.next s
          while !b.atEnd s && isWs (b.get s) do b := b.next s
          if !b.atEnd s && (b.get s == '-' || b.get s == '/') && !(b.next s).atEnd s && (b.next s).get s == '-' then
            bad := bad.push (b, "doc comment that begins with a comment sign")
        let some r := blockEnd s b 1 | return (spans, bad.push (p, "comment without an end"))
        spans := spans.push ⟨p, r, doc⟩
        p := r
      prev := '/'
    else if c == '"' || (first && c == 'b' && d == '"') then
      if !first then bad := bad.push (p, "string that does not follow white space or one of ( [ { ⟨ ,")
      let some r := stringEnd s (if c == '"' then q else q.next s) | return (spans, bad.push (p, "string without an end"))
      spans := spans.push ⟨p, r, true⟩
      p := r
      prev := '"'
    else if first && c == 'r' && (skipHashes s q 0).1.get s == '"' then
      let (r, n) := skipHashes s q 0
      let some r := rawEnd s (r.next s) n | return (spans, bad.push (p, "string without an end"))
      spans := spans.push ⟨p, r, true⟩
      p := r
      prev := '"'
    else if first && c == '\'' then
      if d == '\'' then p := q.next s
      else
        bad := bad.push (p, "character literal")
        p := q
      prev := c
    else if c == '«' then
      let mut r := q
      while !r.atEnd s && r.get s != '»' do
        let x := r.get s
        if isWs x || x == '"' || x == '-' || x == '/' || x == '\'' || x == '«' then
          bad := bad.push (r, "name in « » with white space or one of \" ' - / «")
        r := r.next s
      p := r.next s
      prev := '»'
    else
      p := q
      prev := c
  return (spans, bad)

/-! ## The canonical syntax tree -/

def seqKinds : List Name := [``Parser.Tactic.tacticSeq1Indented, ``Parser.Tactic.tacticSeqBracketed,
  ``Parser.Tactic.Conv.convSeq1Indented, ``Parser.Tactic.Conv.convSeqBracketed,
  `Lean.Parser.Tactic.Grind.grindSeq1Indented, `Lean.Parser.Tactic.Grind.grindSeqBracketed]

def ws (s : String) : SourceInfo := .original "".toRawSubstring 0 s.toRawSubstring 0

/-- A whole dotted name counts as one name of four letters. -/
def fixedName : Name := `aaaa

/-- Replaces the trailing whitespace of the last token. -/
def newlineAfter (stx : Syntax) : Syntax := stx.setTailInfo (ws "\n")

mutual
/-- Drop doc comments and layout, take the first reading of ambiguous syntax, fix the length of
names, and break tactic sequences. The infos hold only the new trailing whitespace. -/
partial def canon (stx : Syntax) : Syntax :=
  match stx with
  | .missing => .missing
  | .atom _ v => .atom (ws " ") v
  | .ident _ raw val _ =>
    if raw.bsize == 0 then .ident (ws " ") raw val []
    else .ident (ws " ") fixedName.toString.toRawSubstring fixedName []
  | .node _ k args =>
    if k == choiceKind then (args[0]?.map canon).getD .missing
    else if k == `lemma then
      -- Mathlib's lemma has no formatter of its own. It is a theorem.
      let g := args.getD 1 .missing
      let thm := Syntax.node .none ``Parser.Command.theorem (g.getArgs.set! 0 (.atom (ws " ") "theorem"))
      .node .none ``Parser.Command.declaration #[canon (args.getD 0 .missing), canon thm]
    else if k == ``Parser.Command.docComment || k == ``Parser.Command.moduleDoc then .node .none nullKind #[]
    else if seqKinds.contains k then
      .node .none k <| args.map fun a =>
        if a.isOfKind nullKind then canonSeq a else canon a
    else if k == ``Parser.Term.doSeqIndent || k == ``Parser.Term.doSeqBracketed then
      .node .none k <| args.map fun a =>
        if a.isOfKind nullKind then .node .none nullKind (a.getArgs.map fun x => newlineAfter (canon x)) else canon a
    else
      let isDoc (a : Syntax) := a.isOfKind ``Parser.Command.docComment || a.isOfKind ``Parser.Command.plainDocComment
      .node .none k ((if k == nullKind then args.filter (!isDoc ·) else args).map canon)

partial def canonSeq (stx : Syntax) : Syntax := Id.run do
  let args := stx.getArgs
  let mut out := #[]
  for h : i in [0:args.size] do
    if i % 2 == 0 then
      let t := canon args[i]
      out := out.push (if i + 1 < args.size then newlineAfter t else t)
    else out := out.push (.node .none nullKind #[])
  return .node .none nullKind out
end

partial def tokensOf (stx : Syntax) (acc : Array (String × String)) : Array (String × String) :=
  match stx with
  | .atom i v => acc.push (v, (i.getTrailing?.map (·.toString)).getD "")
  | .ident i raw .. => acc.push (raw.toString, (i.getTrailing?.map (·.toString)).getD "")
  | .node _ _ args => args.foldl (init := acc) fun acc a => tokensOf a acc
  | .missing => acc

/-- The state is the position in the new text. -/
partial def rebuild (text : String) (stx : Syntax) : StateM String.Pos.Raw Syntax := do
  let info (n t : Nat) : StateM String.Pos.Raw SourceInfo := do
    let p ← get
    let e : String.Pos.Raw := ⟨p.byteIdx + n⟩
    let q : String.Pos.Raw := ⟨e.byteIdx + t⟩
    set q
    return .original ⟨text, p, p⟩ p ⟨text, e, q⟩ e
  let tr (i : SourceInfo) := (i.getTrailing?.map (·.bsize)).getD 0
  match stx with
  | .atom i v => return .atom (← info v.utf8ByteSize (tr i)) v
  | .ident i raw val pre =>
    let j ← info raw.bsize (tr i)
    let some p := j.getPos? | return stx
    let some e := j.getTailPos? | return stx
    return .ident j ⟨text, p, e⟩ val pre
  | .node _ k args => return .node .none k (← args.mapM (rebuild text))
  | .missing => return .missing

/-- The canonical tree of a command with its text. -/
def canonical (stx : Syntax) : Syntax × String := Id.run do
  let s := canon stx
  let mut out := ""
  for (v, t) in tokensOf s #[] do out := out ++ v ++ t
  return ((rebuild out s).run 0 |>.1, out)

/-! ## The score of a rendering -/

/-- The tokens of a tree. -/
partial def leaves (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .node _ k args => if k == choiceKind then (args[0]?.map (leaves · acc)).getD acc else args.foldl (init := acc) fun acc a => leaves a acc
  | .missing => acc
  | _ => acc.push stx

def leafText : Syntax → String
  | .atom _ v => v
  | .ident _ raw .. => raw.toString
  | _ => ""

/-- A literal whose length counts: a string (or a piece of one), a numeral, a character. -/
def isLiteral (s : String) : Bool :=
  s.startsWith "\"" || s.endsWith "\"" || s.front.isDigit || (s.startsWith "'" && s.length > 1) || (s.startsWith "}" && s.length > 1)

structure Score where
  lines : Nat := 0   -- lines of the rendering that are not blank
  wide : Nat := 0    -- further lines for lines longer than 100
  seps : Nat := 0    -- separators ; and <;> inside a line
  bys : Nat := 0     -- second and later by in a line
  mismatch : Nat := 0

def Score.add (a b : Score) : Score :=
  ⟨a.lines + b.lines, a.wide + b.wide, a.seps + b.seps, a.bys + b.bys, a.mismatch + b.mismatch⟩

/-- Score of the rendering r of the tree s. The tokens of s are found in r one after the other. -/
def scoreOf (s : Syntax) (r : String) : Score × String := Id.run do
  let ls := (r.splitOn "\n").toArray
  let mut width := ls.map (·.trimAsciiEnd.toString.length)
  let mut toks : Array (Array String) := ls.map fun _ => #[]
  let mut p : String.Pos.Raw := 0
  let mut line := 0
  let mut mismatch := 0
  let mut what := ""
  for t in leaves s do
    let v := leafText t
    if v.isEmpty then continue
    while !p.atEnd r && (p.get r).isWhitespace do
      if p.get r == '\n' then line := line + 1
      p := p.next r
    let e : String.Pos.Raw := ⟨p.byteIdx + v.utf8ByteSize⟩
    -- the formatter may drop or add optional commas and semicolons
    if v == "," || v == ";" then
      if String.Pos.Raw.extract r p e != v then continue
    else if p.get r == ',' || p.get r == ';' then
      p := p.next r
      while !p.atEnd r && (p.get r).isWhitespace do
        if p.get r == '\n' then line := line + 1
        p := p.next r
    let e : String.Pos.Raw := ⟨p.byteIdx + v.utf8ByteSize⟩
    if String.Pos.Raw.extract r p e != v then
      mismatch := mismatch + 1
      what := s!"expected {v} found {(String.Pos.Raw.extract r p ⟨p.byteIdx + 40⟩)}"
      break
    toks := toks.modify line (·.push v)
    if isLiteral v then width := width.modify line (· + (v.utf8ByteSize - v.length))
    line := line + (v.toList.filter (· == '\n')).length
    p := e
  let mut sc : Score := { mismatch }
  for i in [0:ls.size] do
    let w := width.getD i 0
    if w == 0 then continue
    let ts := toks.getD i #[]
    let inner := ts.extract 1 (ts.size - 1)
    sc := { sc with
      lines := sc.lines + 1
      wide := sc.wide + ((w + 99) / 100 - 1)
      seps := sc.seps + (inner.filter fun v => v == ";" || v == "<;>").size
      bys := sc.bys + ((ts.filter (· == "by")).size - 1) }
  return (sc, what)

/-- Source tokens of a command, from Lean's own reading: a dotted name is one token, also with field
indices (h.1.2) and after a term ((f x).le), a literal counts one per four characters. -/
def tokenCount (stx : Syntax) : Nat := Id.run do
  let ts := leaves stx
  let mut n := 0
  let mut inName := false      -- the token before is a name and ends where this one starts
  let mut i := 0
  let tight (s : Syntax) := match s.getTrailing? with | some t => t.bsize == 0 | none => true
  while i < ts.size do
    let t := ts[i]!
    let v := leafText t
    if v.isEmpty then i := i + 1; continue
    let next := ts.getD (i + 1) .missing
    if v == "." && tight t && (next.isIdent || (leafText next).front.isDigit) then
      if !inName then n := n + 1
      inName := tight next
      i := i + 2
      continue
    n := n + if isLiteral v then (v.length + 3) / 4 else 1
    inName := t.isIdent && tight t
    i := i + 1
  return n

/-! ## Rules on the syntax -/

/-- The first word of a piece of syntax. -/
def firstWord (s : Syntax) : String :=
  match (leaves s).find? fun t => leafText t != "" with
  | some t => leafText t
  | none => ""

/-- The tree without doc comments. -/
partial def dropDocs (stx : Syntax) : Syntax :=
  match stx with
  | .node i k args => .node i k ((args.filter fun a => !(a.isOfKind ``Parser.Command.docComment || a.isOfKind ``Parser.Command.plainDocComment)).map dropDocs)
  | _ => stx

def docKinds : List Name :=
  [``Parser.Command.docComment, ``Parser.Command.plainDocComment, ``Parser.Command.moduleDoc]

structure Rules where
  kinds : Std.HashSet String := {}      -- all kinds of syntax that are allowed
  commands : Std.HashSet String := {}   -- those of them that are commands
  attrs : Std.HashSet String := {}      -- first words of attributes that are allowed
  options : List (String × Nat) := []   -- options with the largest value (0: only false, 1: true or false)
  closed : List String := []            -- options that are refused although a line with a star has them
  classes : List String := []           -- classes that may not be derived
  census : Bool := false

/-- The rule file has lines "command KIND", "attribute WORD", "option NAME MAX", "noderive NAME"; the
file of kinds has one kind per line. A line that starts with # is a comment. -/
def readRules (rules kinds : System.FilePath) (census : Bool) : IO Rules := do
  let mut r : Rules := { census }
  for l in (← IO.FS.lines rules) do
    if l.startsWith "#" then continue
    match l.splitOn " " with
    | ["command", k] => r := { r with commands := r.commands.insert k }
    | ["attribute", w] => r := { r with attrs := r.attrs.insert w }
    | ["option", n, "no"] => r := { r with closed := n :: r.closed }
    | ["option", n, m] =>
      let some m := m.toNat? | throw <| IO.userError s!"rule {l}"
      r := { r with options := (n, m) :: r.options }
    | ["noderive", c] => r := { r with classes := c :: r.classes }
    | _ => throw <| IO.userError s!"rule {l}"
  for l in (← IO.FS.lines kinds) do
    if !l.startsWith "#" then r := { r with kinds := r.kinds.insert l }
  if r.kinds.isEmpty || r.commands.isEmpty then throw <| IO.userError "no rules"
  return r

structure Found where
  bad : Array (String.Pos.Raw × String) := #[]
  census : Std.HashMap String Nat := {}
  trees : Array String := #[]           -- only with --census

def optionAllowed (rules : Rules) (o v : String) : Bool :=
  !rules.closed.contains o && match rules.options.find? fun (n, _) => n == o || (n.endsWith ".*" && o.startsWith (n.dropEnd 1).toString) with
  | none => false
  | some (_, hi) => (v == "false" && hi ≤ 1) || (v == "true" && hi == 1) || (v.isNat && 0 < v.toNat! && v.toNat! ≤ hi)

/-- Walk through the whole tree of a command (all readings of ambiguous syntax). -/
partial def inspect (rules : Rules) (isCommand : Name → Bool) (stx : Syntax) : StateM Found Unit := do
  let pos := stx.getPos?.getD 0
  let bad (what : String) : StateM Found Unit := modify fun f => { f with bad := f.bad.push (pos, what) }
  let note (what : String) : StateM Found Unit := do
    if rules.census then modify fun f => { f with census := f.census.insert what (f.census.getD what 0 + 1) }
  if stx.isMissing then bad "syntax error"
  else if stx.isAtom then
    let v := leafText stx
    if v.startsWith "`" then bad s!"name literal or quotation {v}"
    else if !v.contains '"' && v.any (·.isWhitespace) then bad s!"raw text {v.take 20}"
  else if stx.isIdent then
    if (leafText stx).length > 100 then bad "name of more than 100 characters"
  else
    let k := stx.getKind
    let args := stx.getArgs
    let kind := k.toString (escape := false)
    note s!"kind {kind}"
    if isCommand k then
      note s!"cmd {kind}"
      if !rules.commands.contains kind then bad s!"command {firstWord stx} ({kind})"
    else if !rules.kinds.contains kind then bad s!"syntax \"{firstWord stx}\" ({kind})"
    if docKinds.contains k then return
    if k == ``Parser.Term.attrInstance then
      let w := firstWord (args.getD 1 .missing)
      note s!"attr {w}"
      if !rules.attrs.contains w then bad s!"attribute {w}"
    if leafText (args.getD 0 .missing) == "set_option" then
      let ts := (leaves stx).map leafText
      let o := ts.getD 1 ""
      let v := ts.getD 2 ""
      note s!"option {o}"
      if !optionAllowed rules o v then bad s!"set_option {o} {v}"
    if leafText (args.getD 0 .missing) == "deriving " || leafText (args.getD 0 .missing) == "deriving" then
      for t in leaves stx do
        if leafText t == "for" then break
        if t.isIdent then
          let c := t.getId.eraseMacroScopes.toString
          note s!"deriving {c}"
          if rules.classes.any fun d => c == d || c.endsWith ("." ++ d) then bad s!"deriving {c}"
    for a in args do inspect rules isCommand a

/-! ## Comments and strings of the tree against those of the scanner -/

/-- The tokens of all readings of a command: start, end, and whether it is a string or a doc comment. -/
partial def tokenSpans (stx : Syntax) (acc : Array (String.Pos.Raw × String.Pos.Raw × Bool)) :
    Array (String.Pos.Raw × String.Pos.Raw × Bool) :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b =>
    match stx with
    | .node _ k args => if docKinds.contains k then acc.push (a, b, true) else args.foldl (init := acc) fun acc x => tokenSpans x acc
    | .atom _ v => if a == b then acc else acc.push (a, b, ["\"", "r\"", "r#", "b\""].any fun (s : String) => v.startsWith s)
    | _ => if a == b then acc else acc.push (a, b, false)
  | _, _ => acc

/-- Whether a token lies outside of all comments, and is a string or doc comment for both. -/
def agrees (spans : Array Span) (a b : String.Pos.Raw) (code : Bool) : Bool := Id.run do
  let mut lo := 0
  let mut hi := spans.size
  while lo < hi do      -- the first span that ends behind a
    let m := (lo + hi) / 2
    if spans[m]!.stop ≤ a then lo := m + 1 else hi := m
  match spans[lo]? with
  | none => return !code
  | some s => return if code then s.code && s.start == a && s.stop == b else b ≤ s.start

/-! ## (judge) The names that the source declares

They do not touch the count. With --text DIR they are written next to the measured text, and judge/lines/names.py
compares them with the names in the export of the build. -/

/-- The names that a declaration (also inside mutual) declares, as written. -/
partial def declaredNames (stx : Syntax) : Array Name :=
  if stx.isOfKind ``Parser.Command.declId then #[stx[0].getId]
  else match stx with
  | .node _ k args =>
    if k == ``Parser.Term.byTactic || k == ``Parser.Command.declValSimple
        || k == ``Parser.Command.optDeclSig || k == ``Parser.Command.declSig then #[]
    else args.flatMap declaredNames
  | _ => #[]

/-- The names of the parts of structures: fields, and projections to parents. -/
partial def partNames (stx : Syntax) : Array Name :=
  match stx with
  | .node _ k args =>
    if k == ``Parser.Command.structure then
      let ds := declaredNames (args.getD 1 .missing)
      (args.flatMap parts).flatMap fun p => ds.map (· ++ p)
    else if k == ``Parser.Term.byTactic || k == ``Parser.Command.declValSimple then #[]
    else args.flatMap partNames
  | _ => #[]
where
  parts (stx : Syntax) : Array Name :=
    match stx with
    | .node _ k args =>
      if k == ``Parser.Command.structSimpleBinder then #[(args.getD 1 .missing).getId]
      else if [``Parser.Command.structExplicitBinder, ``Parser.Command.structImplicitBinder,
          ``Parser.Command.structInstBinder].contains k then (args.getD 2 .missing).getArgs.map (·.getId)
      else if k == ``Parser.Command.structParent then parents stx
      else if k == ``Parser.Command.optDeclSig then #[]
      else args.flatMap parts
    | _ => #[]
  parents (stx : Syntax) : Array Name :=
    match stx with
    | .ident _ _ n _ => #[n, match n.eraseMacroScopes with | .str _ s => .mkSimple ("to" ++ s) | n => n]
    | .node _ _ args => args.flatMap parents
    | _ => #[]

/-- The names that an alias command declares, and the beginning NAME_ of the names that simps makes. -/
partial def otherNames (stx : Syntax) : Array Name :=
  match stx with
  | .node _ k args =>
    if [`Batteries.Tactic.Alias.alias, `Batteries.Tactic.Alias.aliasLR].contains k then
      ((leaves stx).toList.takeWhile (leafText · != ":=")).toArray.filter (·.isIdent) |>.map (·.getId)
    else if k == ``Parser.Command.declaration then
      if (attributes (args.getD 0 .missing)).any (["simps", "simps!"].contains ·) then
        (declaredNames stx).map fun n => match n with | .str p s => .str p (s ++ "_*") | n => n
      else #[]
    else args.flatMap otherNames
  | _ => #[]
where
  attributes (stx : Syntax) : Array String :=
    match stx with
    | .node _ k args => if k == ``Parser.Term.attrInstance then #[firstWord (args.getD 1 .missing)] else args.flatMap attributes
    | _ => #[]

/-- The number of instances to which Lean gives a name: those without one, and derived ones. -/
partial def unnamed (stx : Syntax) : Nat :=
  match stx with
  | .node _ k args =>
    if k == ``Parser.Command.instance then if (args.getD 3 .missing).getNumArgs == 0 then 1 else 0
    else if k == ``Parser.Command.derivingClass then 1
    else if k == ``Parser.Command.deriving then
      unnamed (args.getD 3 .missing) * (((args.getD 5 .missing).getNumArgs + 1) / 2)
    else if k == ``Parser.Term.byTactic then 0
    else args.foldl (init := 0) fun n a => n + unnamed a
  | _ => 0

/-- The names of the commands, each with the namespace around it, and the number of instances without a name. -/
def namesOf (cmds : Array (Name × Syntax)) : Json :=
  let names := cmds.flatMap fun (ns, cmd) => (declaredNames cmd ++ partNames cmd ++ otherNames cmd).map fun n =>
    if (`_root_).isPrefixOf n then n.replacePrefix `_root_ .anonymous else ns ++ n
  let instances := cmds.foldl (init := 0) fun k (_, cmd) => k + unnamed cmd * max 1 (declaredNames cmd).size
  Json.mkObj [("declared", toJson (names.map (·.toString (escape := false)))), ("unnamed", toJson instances)]

/-! ## Namespaces -/

/-- Attributes that create a declaration with the name that they are given. -/
def namingAttributes : List String := ["to_additive", "to_dual", "mk_iff", "reassoc", "elementwise", "higher_order", "to_app", "to_fun"]

/-- The names that a command creates, as far as its syntax shows them, and whether the name may be
relative to an outer namespace. Lean also registers namespaces for generated names; if one of
them matters for an open command, the build prints the warning linter.ambiguousOpen. -/
partial def createdNames (stx : Syntax) : Array (Name × Bool) :=
  match stx with
  | .node _ k args =>
    let idents (s : Syntax) := (leaves s).filterMap fun t => if t.isIdent then some t.getId.eraseMacroScopes else none
    if k == ``Parser.Command.declId then #[(stx[0].getId, false)]
    else if k == `Batteries.Tactic.Alias.alias then (idents stx[2]).map (·, false) ++ createdNames stx[0]
    else if k == `Batteries.Tactic.Alias.aliasLR then (idents stx[3] ++ idents stx[5]).map (·, false) ++ createdNames stx[0]
    else if k == ``Parser.Command.export then (idents stx[3]).map (·, false)
    else if k == ``Parser.Term.attrInstance then
      if namingAttributes.contains (firstWord stx[1]) then (idents stx[1]).map (·, true) else #[]
    else if k == ``Parser.Term.byTactic || k == ``Parser.Command.declValSimple
        || k == ``Parser.Command.optDeclSig || k == ``Parser.Command.declSig then #[]
    else args.flatMap createdNames
  | _ => #[]

def withPrefixes : Name → List Name
  | .str p s => .str p s :: withPrefixes p
  | .num p s => .num p s :: withPrefixes p
  | .anonymous => [.anonymous]

/-- Register the names of a command and all their prefixes as namespaces. That is more than Lean does:
it takes the prefixes only, and the name itself if there are auxiliary declarations. -/
def registerNames (env : Environment) (ns : Name) (cmd : Syntax) : Environment := Id.run do
  let mut env := env
  for (n, outer) in createdNames cmd do
    let full := if (`_root_).isPrefixOf n then [n.replacePrefix `_root_ .anonymous]
      else if outer then (withPrefixes ns).map (· ++ n) else [ns ++ n]
    for f in full do
      for p in withPrefixes f do
        if !p.isAnonymous && !env.isNamespace p then env := env.registerNamespace p
  return env

/-- The namespaces p ++ id for the prefixes p of ns, innermost first (Lean opens only the first). -/
def scopeReadings (env : Environment) (id : Name) : Name → List Name
  | ns@(.str p _) => if env.isNamespace (ns ++ id) then (ns ++ id) :: scopeReadings env id p else scopeReadings env id p
  | _ =>
    let id := id.replacePrefix rootNamespace .anonymous
    if env.isNamespace id then [id] else []

/-- The names of namespaces in an openDecl, and whether later names are relative to them. -/
def openedIn (stx : Syntax) : Array (Syntax × Bool) :=
  if stx.isOfKind ``Parser.Command.openSimple then stx[0].getArgs.map (·, true)
  else if stx.isOfKind ``Parser.Command.openScoped then stx[1].getArgs.map (·, false)
  else if stx.isOfKind ``Parser.Command.openHiding then #[(stx[0], true)]
  else if stx.isOfKind ``Parser.Command.openOnly || stx.isOfKind ``Parser.Command.openRenaming then #[(stx[0], false)]
  else #[]

partial def allOpened (stx : Syntax) : Array (Syntax × Bool) :=
  match stx with
  | .node _ _ args => openedIn stx ++ args.flatMap allOpened
  | _ => #[]

/-- An open at any depth of a command must not shadow a namespace: Lean opens the innermost p ++ id
for the prefixes p of the current namespace, and all those that are relative to an open namespace.
If another p ++ id exists that is not open and does not enclose the command, the build prints the
warning linter.ambiguousOpen, and here it is a violation. So a namespace that only the counter or
only the build knows cannot decide which notations are active. -/
def checkOpens (env : Environment) (ns : Name) (decls : List OpenDecl) (cmd : Syntax) : StateM Found Unit := do
  let mut decls := decls
  for (x, simple) in allOpened cmd do
    let id := x.getId
    let inner := scopeReadings env id ns
    let opened := inner.take 1 ++ ResolveName.resolveNamespaceUsingOpenDecls env id decls
    let isOpen (n : Name) := opened.contains n || n.isPrefixOf ns || decls.any fun | .simple m [] => m == n | _ => false
    let bad (what : String) : StateM Found Unit := modify fun f => { f with bad := f.bad.push (x.getPos?.getD 0, what) }
    if opened.isEmpty then bad s!"open {id}: unknown namespace"
    if inner.length > 1 then
      modify fun f => { f with census := f.census.insert "open many" (f.census.getD "open many" 0 + 1) }
      if (inner.filter (!isOpen ·)).length > 0 then
        bad s!"open {id} has more than one reading: {", ".intercalate (inner.map (·.toString))}"
    if simple then decls := opened.map (OpenDecl.simple · []) ++ decls

open Command in
/-- The effect of an open command on the syntax and on later open commands. -/
def openNames (stx : Syntax) : CommandElabM Unit := do
  for (x, simple) in openedIn stx[1] do
    let scope ← getScope
    let nss := ResolveName.resolveNamespace (← getEnv) scope.currNamespace scope.openDecls x.getId
    if nss.isEmpty then throwError "unknown namespace {x.getId}"
    if stx[1].isOfKind ``Parser.Command.openOnly || stx[1].isOfKind ``Parser.Command.openRenaming then continue
    let hidden := if stx[1].isOfKind ``Parser.Command.openHiding then stx[1][2].getArgs.toList.map (·.getId) else []
    for n in nss do
      if simple then modifyScope fun s => { s with openDecls := .simple n hidden :: s.openDecls }
      activateScoped n

/-- LAYER 2. The only commands that are executed, each by the function for exactly this command. -/
def scopeEffect? (cmd : Syntax) : Option (Command.CommandElabM Unit) :=
  if cmd.isOfKind ``Parser.Command.namespace then some (Command.elabNamespace cmd)
  else if cmd.isOfKind ``Parser.Command.section then some (Command.elabSection cmd)
  else if cmd.isOfKind ``Parser.Command.end then some (Command.elabEnd cmd)
  else if cmd.isOfKind ``Parser.Command.set_option then some (Command.elabSetOption cmd)
  else if cmd.isOfKind ``Parser.Command.open then some (openNames cmd)
  else none

/-! ## A formatter for all syntax that has none -/

open Lean.Fmt in
/-- The pieces of syntax without a formatter: its tokens and the largest parts with a formatter,
each with the text of the atom if it is one. -/
partial def pieces (stx : Syntax) (root : Bool) : FmtM (Array (TaggedDoc × String)) := do
  match stx with
  | .node _ k args =>
    if !root && k != nullKind && k != `group then
      let ctx ← read
      let known := (getFmtProviders ctx.env).any fun p => p.priority > 0 && p.priority < 2000 && (p.provider ctx.env ctx.opts k).isSome
      if known then
        if (stx.getPos?).isNone then return #[]
        return #[(← fmt stx, "")]
    let mut r := #[]
    for a in args do r := r ++ (← pieces a false)
    return r
  | .missing => return #[]
  | _ =>
    if stx.getPos? == stx.getTailPos? then return #[]
    return #[(← fmt stx, if let .atom _ v := stx then v else "")]

def openers : List String := ["(", "[", "{", "⟨", "‖", "⌊", "⌈", "|", "!", "@", "#", "%[", "∑'", "f!", "↑"]
def closers : List String := [")", "]", "}", "⟩", "‖", "⌋", "⌉", "|", ",", ";", ".", "⁻¹", "ˣ", "⌋₊", "⌉₊"]

open Lean.Fmt in
/-- Fill lines with the pieces, with a space or a line break between two pieces, except after an
opening bracket and before a closing bracket or a comma. -/
def fmtGeneric : Fmt := fun stx => do
  let ps ← pieces stx true
  let mut groups : Array TaggedDoc := #[]
  let mut cur : TaggedDoc := empty
  for h : i in [0:ps.size] do
    let (d, a) := ps[i]
    cur := cur ++ d
    let glue := openers.contains a || (ps[i+1]?.elim false fun n => closers.contains n.2)
    if !glue then
      groups := groups.push cur
      cur := empty
  if !cur.isAlwaysEmpty then groups := groups.push cur
  if groups.isEmpty then return ← text "" stx
  return nested (fillUsingSpace groups)

open Lean.Fmt in
/-- Priority 2000: the usual formatter, or fmtGeneric if it gives up. Priority 0: fmtGeneric. -/
def genericProviderImpl (last : Bool) : FmtProvider := fun env opts kind =>
  if kind == choiceKind then none
  else if last then some (`FltLines.fmtGeneric, fmtGeneric)
  else
    let r := (getFmtProviders env).findSome? fun p =>
      if p.priority < 2000 then p.provider env opts kind else none
    match r with
    | none => none
    | some (n, f) => some (n, fun stx => do
        try f stx
        catch e => if let .internal .partialFormatter := e then fmtGeneric stx else throw e)

/-- For --census: a number for a tree with its positions, to compare it with the tree of the build. -/
partial def treeHash : Syntax → UInt64
  | .missing => 1
  | .node _ k args => args.foldl (fun h a => mixHash h (treeHash a)) (hash k)
  | .atom i v => mixHash (hash v) (hash (i.getPos?.getD 0).byteIdx)
  | .ident i raw v _ => mixHash (mixHash (hash raw.toString) (hash v)) (hash (i.getPos?.getD 0).byteIdx)

/-! ## Files -/

def trimLines (s : String) : String := Id.run do
  let ls := (s.splitOn "\n").map fun l => l.trimAsciiEnd.toString
  return "\n".intercalate ls

/-- The formatter without comments. If no rendering has all lines within 200 columns, Lean's
formatter gives up; here it takes the rendering that it finds then. -/
def renderOnly (ctx : Fmt.Context) (stx : Syntax) : Except String (String × Bool) := do
  match FmtM.run ctx (Fmt.fmt stx) with
  | .error e => throw (toString e)
  | .ok r =>
    match Fmt.format? 100 200 r.value.doc (taintedResolution := false) with
    | .ok o => return (o.rendering, false)
    | .error _ => match Fmt.format? 100 200 r.value.doc (taintedResolution := true) with
      | .ok o => return (o.rendering, true)
      | .error _ => throw "no rendering"

structure Args where
  result : System.FilePath := ""
  rules : System.FilePath := ""
  kinds : System.FilePath := ""
  olean? : Option System.FilePath := none
  text? : Option System.FilePath := none
  census : Bool := false

/-- The result of a file: a score, or violations. -/
def countFile (a : Args) (mod : Name) (path : System.FilePath) : IO (Except (Array String) Json × Found) := do
  let rules ← readRules a.rules a.kinds a.census
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path.toString
  let at' (p : String.Pos.Raw) (what : String) := s!"{(ictx.fileMap.toPosition p).line}: {what}"
  let mut found : Found := {}
  let stop (f : Found) := !a.census && !f.bad.isEmpty
  let list (f : Found) := f.bad.map fun (p, s) => at' p s
  -- LAYER 0: comments and strings
  let (spans, bad) := scan ictx.inputString
  found := { found with bad }
  if stop found then return (.error (list found), found)
  let mut seen : Std.HashSet Nat := {}
  -- the header
  let (header, headerPS, headerMsgs) ← Parser.parseHeader ictx
  if headerMsgs.hasErrors then return (.error #["1: syntax error in the header"], found)
  found := ((inspect rules (fun _ => false) header).run found).2
  if stop found then return (.error (list found), found)
  for (x, y, c) in tokenSpans header #[] do
    if !agrees spans x y c then throw <| IO.userError s!"scanner and parser disagree at {at' x ""}"
    if c then seen := seen.insert x.byteIdx
  let opts : Options := ({} : Options).setBool `linter.all false
  let (env, msgs) ← processHeader header opts headerMsgs ictx (mainModule := mod)
  if msgs.hasErrors then
    let ms ← msgs.toList.mapM (·.toString)
    return (.error #["1: the imports cannot be loaded: " ++ (String.join ms).take 300], found)
  -- LAYER 3: from here on no code can be compiled in this process
  restrictMetaIfRequested (meta.restrict.set {} true)
  unless ← isMetaRestricted do throw <| IO.userError "meta.restrict is not on"
  let mut st := Command.mkState env {} opts
  let mut ps := headerPS
  let mut cmds : Array Syntax := #[header]
  let mut named : Array (Name × Syntax) := #[]     -- (judge)
  let mut tokens := tokenCount header
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, ps', pmsgs) := Parser.parseCommand ictx pmctx ps {}
    ps := ps'
    if pmsgs.hasErrors then
      for m in pmsgs.toList do
        found := { found with bad := found.bad.push (ictx.fileMap.ofPosition m.pos, s!"syntax error: {(← m.data.toString).take 200}") }
      if stop found then return (.error (list found), found)
    if a.census then found := { found with trees := found.trees.push (toString (treeHash cmd)) }
    if cmd.isOfKind ``Parser.Command.eoi then break
    -- LAYER 1: the whole command is checked before anything is done with it
    let cat := (Parser.parserExtension.getState st.env).categories.find? `command
    found := ((inspect rules (fun k => cat.elim false (·.kinds.contains k)) cmd).run found).2
    found := ((checkOpens st.env scope.currNamespace scope.openDecls cmd).run found).2
    if stop found then return (.error (list found), found)
    if Parser.isTerminalCommand cmd then break
    for (x, y, c) in tokenSpans cmd #[] do
      if !agrees spans x y c then
        if a.census then found := { found with census := found.census.insert "disagree" 1 }
        else throw <| IO.userError s!"scanner and parser disagree at {at' x ""}"
      if c then seen := seen.insert x.byteIdx
    -- LAYER 2: no general elaborator
    if let some act := scopeEffect? cmd then
      let ctx : Command.Context := { fileName := path.toString, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
      match ← (act |>.run ctx |>.run { st with messages := {} }).toBaseIO with
      | .ok (_, st') =>
        st := st'
        for m in st.messages.toList do
          if m.severity == .error then found := { found with bad := found.bad.push (cmd.getPos?.getD 0, (← m.data.toString)) }
      | .error e => found := { found with bad := found.bad.push (cmd.getPos?.getD 0, (← e.toMessageData.toString)) }
      if stop found then return (.error (list found), found)
    else
      st := { st with env := registerNames st.env scope.currNamespace cmd }
      named := named.push (scope.currNamespace, cmd)     -- (judge)
    if !cmd.isOfKind ``Parser.Command.moduleDoc then
      tokens := tokens + tokenCount (dropDocs cmd)
      cmds := cmds.push cmd
  if let some s := spans.find? fun s => s.code && !seen.contains s.start.byteIdx then
    if !a.census then throw <| IO.userError s!"scanner and parser disagree at {at' s.start ""}"
  let out (dir : System.FilePath) (ext : String) : IO System.FilePath := do
    let f := modToFilePath dir mod ext
    IO.FS.createDirAll f.parent.get!
    return f
  if let some dir := a.olean? then writeModule st.env (← out dir "olean") (writeIR := false)
  let mut txt := ""
  let mut score : Score := {}
  let mut head := 0
  if found.bad.any (·.2.startsWith "syntax error") then return (.error (list found), found)   -- only with --census
  for h : i in [0:cmds.size] do
    let cmd := cmds[i]
    let (stx, src) := canonical cmd
    if src.isEmpty then continue
    let ctx : Fmt.Context := {
      lineInfos := Fmt.collectSyntaxLineInfos stx, env := st.env, text := FileMap.ofString src
      resolveChoiceNode := fun _ => none, opts := st.scopes[0]!.opts }
    let fail (what : String) := (cmd.getPos?.getD 0, "cannot be counted: " ++ what)
    match renderOnly ctx stx with
    | .ok (r, _) =>
      txt := txt ++ r ++ "\n\n"
      let (s, what) := scoreOf stx r
      if s.mismatch > 0 then found := { found with bad := found.bad.push (fail what) }
      if i == 0 || [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open].contains cmd.getKind then
        head := head + s.lines
      else score := score.add s
    | .error e => found := { found with bad := found.bad.push (fail (e.take 100).toString) }
  if let some dir := a.text? then
    IO.FS.writeFile (← out dir "lean") (trimLines txt)
    IO.FS.writeFile (← out dir "names") (namesOf named).compress     -- (judge)
  if a.census || !found.bad.isEmpty then return (.error (list found), found)
  let sc := Json.mkObj [("lines", toJson score.lines), ("wide", toJson score.wide), ("separators", toJson score.seps), ("bys", toJson score.bys)]
  return (.ok (Json.mkObj [("module", toJson mod.toString), ("score", sc), ("tokens", toJson tokens), ("header", toJson head)]), found)

/-- The result goes to a new file; an existing one is an error. -/
def writeResult (f : System.FilePath) (j : Json) : IO Unit := do
  let h ← IO.FS.Handle.mk f .writeNew
  h.putStrLn j.compress
  h.flush

def runMain (a : Args) : List String → IO UInt32
  | "--result" :: f :: rest => runMain { a with result := f } rest
  | "--rules" :: f :: rest => runMain { a with rules := f } rest
  | "--kinds" :: f :: rest => runMain { a with kinds := f } rest
  | "--olean" :: d :: rest => runMain { a with olean? := some d } rest
  | "--text" :: d :: rest => runMain { a with text? := some d } rest
  | "--census" :: rest => runMain { a with census := true } rest
  | "--imports" :: r :: fs => do
    let mut out := #[]
    for f in fs do
      let (stx, _, msgs) ← Parser.parseHeader (Parser.mkInputContext (← IO.FS.readFile f) f)
      let imps := if msgs.hasErrors then #[] else headerToImports stx
      out := out.push (Json.mkObj [("file", toJson f), ("bad", toJson msgs.hasErrors), ("imports", toJson (imps.map (·.module.toString)))])
    writeResult r (toJson out)
    return 0
  | [m, f] => do
    let (r, found) ← countFile a m.toName f
    match r with
    | .ok j => writeResult a.result j; return 0
    | .error vs =>
      let mut o := [("module", toJson m), ("violations", toJson (vs.extract 0 50)), ("numViolations", toJson vs.size)]
      if a.census then o := o ++ [("census", .mkObj (found.census.toList.map fun (k, n) => (k, toJson n))), ("all", toJson vs), ("trees", toJson found.trees)]
      writeResult a.result (.mkObj o)
      return 1
  | args => throw <| IO.userError s!"arguments {args}"

end FltLines

open FltLines in
public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Fmt.addBuiltinFmtProvider 2000 (genericProviderImpl false)
  Fmt.addBuiltinFmtProvider 0 (genericProviderImpl true)
  runMain {} args
