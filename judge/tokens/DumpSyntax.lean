import Lean
open Lean Parser

/-!
Dumps the syntax tables of the frozen base for the token leaderboard (judge/tokens/).

usage:  lean --run DumpSyntax.lean MODULES.txt OUT.json
MODULES.txt lists the modules to import, one per line (judge/base/modules.txt).
The search path is taken from LEAN_PATH (see make_lists.sh).

The environment is the one obtained by importing all of them at once, as for the base
table, with every scoped syntax extension activated (as if every namespace that declares
scoped syntax were opened).  A module list need not be closed under imports: every module
it names must be loaded (make_lists.sh dumps the importable modules outside modules.txt
one by one).  For every syntax category it writes the leading and the trailing tokens of
its parsing tables, and for the categories tactic, conv, command, term, attr and doElem,
every syntax kind with its first tokens and the module that declares it.  It also writes
the whole token table, the part of it that is active without any `open` (tokens_global),
the tokens that each namespace with scoped syntax adds when it alone is opened
(tokens_scoped), the registered attributes, and the symbols of every registered syntax
that was declared with syntax, macro, notation and the like, in every position
(syntax_symbols: words such as only or config that never come first, so that no table
has them).  Nothing here depends on anything but the toolchain and the base packages.
-/

def firstTokensJson : FirstTokens → Json
  | .epsilon => Json.str "epsilon"
  | .unknown => Json.str "unknown"
  | .tokens tks => Json.arr (tks.toArray.qsort (· < ·) |>.map Json.str)
  | .optTokens tks => Json.mkObj [("opt", Json.arr (tks.toArray.qsort (· < ·) |>.map Json.str))]

def sortStrs (xs : Array String) : Array String := xs.qsort (· < ·)

def tableKeys (m : TokenMap (Parser × Nat)) : Array String := Id.run do
  let mut out := #[]
  for (k, _) in m do
    out := out.push k.toString
  return sortStrs out

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => if env.contains n then "(this file)" else "(builtin, no constant)"

/-- The strings of the symbols in a value built from the constructors of `ParserDescr`: every
`symbol`, `nonReservedSymbol` and `unicodeSymbol`, wherever it stands in the syntax (not only
first), with `true` for a non-reserved one. -/
partial def descrSymbols (e : Expr) (acc : Array (String × Bool)) : Array (String × Bool) :=
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let acc := match f with
      | .const n _ =>
        if n == ``ParserDescr.symbol || n == ``ParserDescr.unicodeSymbol || n == ``ParserDescr.nonReservedSymbol then
          args.foldl (fun acc a => match a with
            | .lit (.strVal s) => acc.push (s, n == ``ParserDescr.nonReservedSymbol)
            | _ => acc) acc
        else acc
      | _ => acc
    args.foldl (fun acc a => descrSymbols a acc) (descrSymbols f acc)
  | .lam _ t b _ => descrSymbols b (descrSymbols t acc)
  | .letE _ t v b _ => descrSymbols b (descrSymbols v (descrSymbols t acc))
  | .mdata _ b => descrSymbols b acc
  | _ => acc

unsafe def mainUnsafe (args : List String) : IO UInt32 := do
  let [modsFile, outFile] := args | do
    IO.eprintln "usage: lean --run DumpSyntax.lean MODULES.txt OUT.json"
    return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let lines ← IO.FS.lines modsFile
  let mods := lines.filter (· ≠ "") |>.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let loaded : Std.HashSet Name := env.header.moduleNames.foldl (·.insert ·) {}
  let missing := mods.filter (fun m => !loaded.contains m)
  unless missing.isEmpty do
    IO.eprintln s!"DumpSyntax: {missing.size} of the {mods.size} requested modules were not loaded"
    return 1
  -- global state, then every scope activated
  let globalState := parserExtension.getState env
  let stack := parserExtension.ext.getState env
  let mut scopedNs : Array Name := #[]
  for (ns, _) in stack.scopedEntries.map.toList do
    scopedNs := scopedNs.push ns
  scopedNs := scopedNs.qsort (·.toString < ·.toString)
  let mut envAll := env
  for ns in scopedNs do
    envAll := parserExtension.activateScoped envAll ns
  let allState := parserExtension.getState envAll
  -- which scoped namespace declares which parser
  let mut scopedOf : Std.HashMap Name (Array String) := {}
  for (ns, entries) in stack.scopedEntries.map.toList do
    for e in entries.toArray do
      match e with
      | .parser _ declName _ _ _ =>
        scopedOf := scopedOf.insert declName ((scopedOf.getD declName #[]).push ns.toString)
      | _ => pure ()
  -- categories
  let mut cats : Array (String × Json) := #[]
  let catList := (allState.categories.toList.map (·.1)).toArray.qsort (·.toString < ·.toString)
  for catName in catList do
    let some cat := allState.categories.find? catName | continue
    let gcat := globalState.categories.find? catName
    let behavior := match cat.behavior with
      | .default => "default" | .symbol => "symbol" | .both => "both"
    let mut kinds : Array Json := #[]
    if [`tactic, `conv, `command, `term, `attr, `doElem].contains catName then
      let kindList := (cat.kinds.toList.map (·.1)).toArray.qsort (·.toString < ·.toString)
      for k in kindList do
        let ft ← try
            let (leading, p) ← (mkParserOfConstant allState.categories k).run { env := envAll, opts := {} }
            pure (Json.mkObj [("leading", Json.bool leading), ("first", firstTokensJson p.info.firstTokens)])
          catch e => pure (Json.mkObj [("error", Json.str (toString e))])
        kinds := kinds.push (Json.mkObj [("kind", Json.str k.toString), ("module", Json.str (moduleOf env k)),
          ("scoped", Json.arr ((sortStrs (scopedOf.getD k #[])).map Json.str)), ("parser", ft)])
    cats := cats.push (catName.toString, Json.mkObj [
      ("behavior", Json.str behavior),
      ("kinds", Json.num cat.kinds.toList.length),
      ("leading", Json.arr ((tableKeys cat.tables.leadingTable).map Json.str)),
      ("leading_global", Json.arr ((match gcat with
          | some g => tableKeys g.tables.leadingTable | none => #[]).map Json.str)),
      ("leading_unindexed", Json.num cat.tables.leadingParsers.length),
      ("trailing", Json.arr ((tableKeys cat.tables.trailingTable).map Json.str)),
      ("trailing_unindexed", Json.num cat.tables.trailingParsers.length),
      ("kind_list", Json.arr kinds)])
  let tokensAll := sortStrs allState.tokens.values
  let tokensGlobal := sortStrs globalState.tokens.values
  -- the tokens that each scoped namespace adds on its own (active only after `open` of it)
  let globalSet : Std.HashSet String := tokensGlobal.foldl (·.insert ·) {}
  let mut scopedTokens : Array (String × Json) := #[]
  for ns in scopedNs do
    let st := parserExtension.getState (parserExtension.activateScoped env ns)
    let added := (sortStrs st.tokens.values).filter (fun t => !globalSet.contains t)
    unless added.isEmpty do
      scopedTokens := scopedTokens.push (ns.toString, Json.arr (added.map Json.str))
  -- the symbols of every registered syntax that was declared with syntax, macro, notation, elab and
  -- the like (a kind of a category whose parser is a constant of type ParserDescr or
  -- TrailingParserDescr), in every position of the syntax, following the parsers it refers to by
  -- name.  Local syntax of the base is not registered in an importing file, so it is not included.
  let isDescr (ci : ConstantInfo) : Option Expr := match ci with
    | .defnInfo v => match v.type with
      | .const t _ => if t == ``ParserDescr || t == ``TrailingParserDescr then some v.value else none
      | _ => none
    | _ => none
  let mut todo : Array Name := #[]
  for (_, cat) in allState.categories.toList do
    for (k, _) in cat.kinds.toList do
      todo := todo.push k
  let mut seen : Std.HashSet Name := {}
  let mut descr : Array (String × Bool) := #[]
  let mut roots : Nat := 0
  while !todo.isEmpty do
    let k := todo.back!
    todo := todo.pop
    if seen.contains k then continue
    seen := seen.insert k
    let some ci := env.find? k | continue
    let some v := isDescr ci | continue
    roots := roots + 1
    descr := descrSymbols v descr
    -- parsers referred to by name (ParserDescr.parser declName)
    for c in v.getUsedConstants do
      if !seen.contains c then
        if let some ci' := env.find? c then
          if (isDescr ci').isSome then todo := todo.push c
  let mut descrMap : Std.HashMap String Bool := {}
  for (s, nr) in descr do
    descrMap := descrMap.insert s (nr || descrMap.getD s false)
  let descrKeys := sortStrs (descrMap.toList.map (·.1)).toArray
  let attrs ← attributeMapRef.get
  let attrNames := sortStrs (attrs.toList.map (·.1.toString)).toArray
  let out := Json.mkObj [
    ("lean_version", Json.str Lean.versionString),
    ("lean_githash", Json.str Lean.githash),
    ("modules", Json.num mods.size),
    ("modules_loaded", Json.num env.header.moduleNames.size),
    ("module_names", Json.arr (mods.map (Json.str ·.toString))),
    ("scoped_namespaces", Json.arr (scopedNs.map (Json.str ·.toString))),
    ("tokens", Json.arr (tokensAll.map Json.str)),
    ("tokens_global", Json.arr (tokensGlobal.map Json.str)),
    ("tokens_scoped", Json.mkObj scopedTokens.toList),
    ("attributes", Json.arr (attrNames.map Json.str)),
    ("syntax_parsers", Json.num roots),
    ("syntax_symbols", Json.arr (descrKeys.map fun s => Json.arr #[Json.str s, Json.bool (descrMap.getD s false)])),
    ("categories", Json.mkObj (cats.toList))]
  IO.FS.writeFile outFile (out.pretty 100000 ++ "\n")
  IO.eprintln s!"DumpSyntax: {mods.size} modules, {catList.size} categories, {tokensAll.size} tokens"
  return 0

@[implemented_by mainUnsafe] opaque mainImpl (args : List String) : IO UInt32

def main (args : List String) : IO UInt32 := mainImpl args
