import Lean
open Lean Elab

/-!
Lean's own reading of a source file, for comparing it with judge/flttokens.py
(judge/tokens/compare_reading.py).  Not used by the judge and not run in CI.

usage:  lean --run LeanReading.lean MODULE FILE OUT

Elaborates FILE (module name MODULE) with the search path of LEAN_PATH, as a build would
(each command is parsed with the notation that the commands before it declared or opened),
and writes one JSON array per line, with byte offsets of the original text:
  ["A", start, stop]        an atom (keyword or symbol)
  ["I", start, stop]        an identifier
  ["L", kind, start, stop]  a literal: num, scientific, fieldIdx (code), str, char,
                            interpolated (a piece of an interpolated string), name
  ["D", start, stop]        a doc comment or a module comment, delimiters included
  ["G", start, stop]        text that Lean skipped between two tokens: white space and
                            comments, nothing else
  ["E", count]              the number of error messages
Only syntax with original source positions is written.
-/

def litKind? (k : SyntaxNodeKind) : Option String :=
  if k == numLitKind then some "num"
  else if k == scientificLitKind then some "scientific"
  else if k == fieldIdxKind then some "fieldIdx"
  else if k == strLitKind then some "str"
  else if k == charLitKind then some "char"
  else if k == nameLitKind then some "name"
  else if k == interpolatedStrLitKind then some "interpolated"
  else none

def out (h : IO.FS.Handle) (xs : Array Json) : IO Unit :=
  h.putStrLn (Json.compress (Json.arr xs))

def gaps (h : IO.FS.Handle) : SourceInfo → IO Unit
  | .original lead _ trail _ => do
    if lead.startPos < lead.stopPos then
      out h #[Json.str "G", Json.num lead.startPos.byteIdx, Json.num lead.stopPos.byteIdx]
    if trail.startPos < trail.stopPos then
      out h #[Json.str "G", Json.num trail.startPos.byteIdx, Json.num trail.stopPos.byteIdx]
  | _ => pure ()

def span? : SourceInfo → Option (Nat × Nat)
  | .original _ pos _ endPos => some (pos.byteIdx, endPos.byteIdx)
  | _ => none

partial def visit (h : IO.FS.Handle) : Syntax → IO Unit
  | .atom info _ => do
    gaps h info
    if let some (a, b) := span? info then out h #[Json.str "A", Json.num a, Json.num b]
  | .ident info _ _ _ => do
    gaps h info
    if let some (a, b) := span? info then out h #[Json.str "I", Json.num a, Json.num b]
  | stx@(.node _ kind args) => do
    let isDoc := kind == `Lean.Parser.Command.docComment || kind == `Lean.Parser.Command.moduleDoc
    let lit := litKind? kind
    if isDoc || lit.isSome then
      for a in args do
        match a with
        | .atom info _ => gaps h info
        | _ => pure ()
      if let some (a, b) := (stx.getPos? (canonicalOnly := true)).bind fun p =>
          (stx.getTailPos? (canonicalOnly := true)).map fun q => (p.byteIdx, q.byteIdx) then
        if isDoc then out h #[Json.str "D", Json.num a, Json.num b]
        else out h #[Json.str "L", Json.str lit.get!, Json.num a, Json.num b]
      -- a doc comment node may hold more than its two atoms (none in Lean 4.34); visit the rest
      if isDoc then
        for a in args do
          match a with
          | .atom .. => pure ()
          | _ => visit h a
      return
    for a in args do visit h a
  | .missing => pure ()

unsafe def mainUnsafe (args : List String) : IO UInt32 := do
  let [modName, file, outFile] := args | do
    IO.eprintln "usage: lean --run LeanReading.lean MODULE FILE OUT"
    return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts : Options := ({} : Options).setBool `Elab.async false
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := modName.toName)
  let cmdState := Command.mkState env messages opts
  let (_, s) ← (Frontend.processCommands { inputCtx }).run
    { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let h ← IO.FS.Handle.mk outFile .write
  visit h header.raw
  for c in s.commands do visit h c
  let errs := s.commandState.messages.toList.filter (·.severity == .error)
  for m in errs.take 5 do
    IO.eprintln s!"{file}: {← m.toString}"
  out h #[Json.str "E", Json.num errs.length]
  return 0

@[implemented_by mainUnsafe] opaque mainImpl (args : List String) : IO UInt32

def main (args : List String) : IO UInt32 := mainImpl args
