import OAI.Proofs
import OAI.Short

/-!
# Compacting the library part of a closed proof

The command `compact_proof` rewrites the declarations of the project. On the board
"from the axioms" every declaration the theorem depends on is charged, including those
of the library. The command `compact_base` applies the same passes to the theorems of
the dependency closure. A theorem with a new proof needs a new name, and so does a
definition that refers to it: such a definition is checked again under a fresh name.
Inductive types, opaque constants, mutual definitions, the statement and the operations
on natural numbers that the kernel evaluates by name keep their names, and so does
everything they refer to. The other theorems are simplified, inlined into their only
caller, or checked again under a fresh name.
-/

namespace ShortFLT.Base
open Lean ShortFLT.Proofs

/-- Library theorems and the shorter proofs of the same statements in `OAI.Short`. -/
def shorter : List (Name × Name) :=
  [(`fermatLastTheoremThree, `ShortFLT.Library.flt3),
    (`fermatLastTheoremFour, `ShortFLT.Library.flt4),
    (`ContinuousMap.abs_mem_subalgebra_closure, `ShortFLT.Library.absC),
    (`Complex.exists_root, `ShortFLT.Library.root),
    (`dense_differentiableAt_norm, `ShortFLT.Library.dnorm),
    (`DifferentiableAt.norm, `ShortFLT.Library.dnormf),
    (`Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing, `ShortFLT.Library.idem),
    (`Cardinal.exists_infinite_fiber, `ShortFLT.Library.fiber),
    (`Function.Exact.split_tfae', `ShortFLT.Library.split),
    (`Matrix.det_vandermonde, `ShortFLT.Library.vander),
    (`Submodule.FG.exists_rTensor_fg_inclusion_eq, `ShortFLT.Library.fgten),
    (`Real.hasDerivAt_sqrt, `ShortFLT.Library.hsqrt),
    (`NumberField.prod_abs_eq_one, `ShortFLT.Library.prodf),
    (`Complex.hasStrictDerivAt_exp, `ShortFLT.Library.sexp),
    (`Bool.instFinite, `ShortFLT.Library.boolF),
    (`integral_gaussian_sq_complex, `ShortFLT.Library.gsq),
    (`integrableOn_rpow_mul_exp_neg_rpow, `ShortFLT.Library.gint),
    (`InnerProductSpace.volume_ball_of_dim_even, `ShortFLT.Library.ballv),
    (`IsFractionRing.isAlgebraic_iff, `ShortFLT.Library.algfrac),
    (`instCountable_of_discrete_submodule, `ShortFLT.Library.ctbl),
    (`IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq,
      `ShortFLT.Library.primeCompl),
    (`Algebra.norm_eq_prod_embeddings, `ShortFLT.Library.normEmb),
    (`trace_eq_sum_embeddings, `ShortFLT.Library.traceEmb),
    (`IsAlgClosed.of_denseRange, `ShortFLT.Library.algDense),
    (`Real.tendsto_one_add_div_pow_exp, `ShortFLT.Library.powexp),
    (`HasFPowerSeriesAt.hasFDerivAt, `ShortFLT.Library.hasF),
    (`OrthonormalBasis.volume_parallelepiped, `ShortFLT.Library.volpar),
    (`circleIntegral.integral_sub_inv_of_mem_ball, `ShortFLT.Library.cinv),
    (`DiffContOnCl.circleIntegral_sub_inv_smul, `ShortFLT.Library.cauchyF),
    (`DifferentiableOn.analyticAt, `ShortFLT.Library.analyticD),
    (`Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt,
      `ShortFLT.Library.punct),
    (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le, `ShortFLT.Library.derivle),
    (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn, `ShortFLT.Library.rectZ),
    (`tendsto_card_div_pow_atTop_volume', `ShortFLT.Library.latvol)]

/-- An expression of `b` with its universe parameters named as in `a`. -/
def rename (a b : ConstantVal) (e : Expr) : Expr :=
  e.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)

/-- Whether `b` states the same as `a`, up to the names of universe parameters. -/
def sameStatement (a b : ConstantVal) : Bool :=
  a.levelParams.length == b.levelParams.length && a.type == rename a b b.type

/-- Every constant reachable from the root, with inductive blocks complete. -/
def reach (env : Environment) (rt : Name) : Store := Id.run do
  -- Read the declarations from the module data, which carries the proofs of theorems.
  let mut all : Store := {}
  for md in env.header.moduleData do
    for c in md.constants do all := all.insert c.name c
  for (n, c) in env.constants.map₂ do all := all.insert n c
  for (n, m) in shorter do
    if let (some (.thmInfo a), some (.thmInfo b)) := (all[n]?, all[m]?) then
      if sameStatement a.toConstantVal b.toConstantVal then
        let value := rename a.toConstantVal b.toConstantVal b.value
        all := all.insert n (.thmInfo { a with value })
  let mut store : Store := {}
  let mut todo := [rt]
  while let n :: rest := todo do
    todo := rest
    if store.contains n then continue
    let some c := all[n]? | continue
    store := store.insert n c
    for k in c.getUsedConstantsAsSet do
      unless store.contains k do todo := k :: todo
    match c with
    | .recInfo v => todo := v.all ++ todo
    | .inductInfo v => todo := v.all ++ v.ctors ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | _ => pure ()
  return store

/-- Definitions that keep their names: the statement, the operations on natural numbers
that the kernel evaluates by name, and the p-adic constructions that `compact_proof`
keeps for the speed of kernel reduction. -/
def keepDef (n : Name) : Bool :=
  keepPadic n || (`OAI.NumberTheory.Beal.Jets).isPrefixOf (privateToUserName n) ||
  [`FermatLastTheorem, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.gcd,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft,
    `Nat.shiftRight, `Nat.pow, `Nat.log2, `Nat.pred, `Nat.decEq, `Nat.decLt,
    `Nat.decLe, `String.decEq, `Char.ofNat].contains n

/-- A postorder of the closure with one count per distinct caller. Only theorems that no
kept declaration refers to may change. -/
def arrangeAll (p : Store) (rt : Name) : Order := Id.run do
  let mut seen : NameSet := {}
  let mut done : Array Name := #[]
  let mut uses : Std.HashMap Name Nat := {}
  -- As in `compact_proof`, keep the long continuation of the clearing argument intact:
  -- the kernel checks it only with the original lemmas.
  let mut fixed : NameSet := {`OAI.NumberTheory.Beal.Jets.Clearing.exists_clearing}
  let mut todo := [(rt, false)]
  while let (n, post) :: rest := todo do
    todo := rest
    if post then
      done := done.push n
      continue
    if seen.contains n then continue
    let some c := p[n]? | continue
    seen := seen.insert n
    todo := (n, true) :: todo
    for i in c.getUsedConstantsAsSet do
      if p.contains i then
        todo := (i, false) :: todo
        uses := uses.insert i (uses.getD i 0 + 1)
    match c with
    | .thmInfo .. => pure ()
    | .defnInfo d => if d.all != [n] || keepDef n then fixed := fixed.insert n
    | _ => fixed := fixed.insert n
    match c with
    | .recInfo v => for k in v.all do todo := (k, false) :: todo
    | .inductInfo v => for k in v.all ++ v.ctors do todo := (k, false) :: todo
    | .ctorInfo v => todo := (v.induct, false) :: todo
    | _ => pure ()
  for n in done.reverse do
    if fixed.contains n then
      for k in p[n]!.getUsedConstantsAsSet do
        if p.contains k then fixed := fixed.insert k
  return ⟨done, fixed, uses⟩

/-- The theorem passes of `compact_proof`, for every theorem that may change. -/
def buildAll (src dest : Name) : CoreM Unit := do
  for (n, m) in shorter do
    let a ← getConstInfo n
    let b ← getConstInfo m
    unless sameStatement a.toConstantVal b.toConstantVal do
      throwError "{m} does not have the statement of {n}"
  let p := reach (← getEnv) src
  let some (.thmInfo _) := p[src]? | throwError "expected a theorem"
  let order := arrangeAll p src
  let fields := fieldsOf p order (← getEnv)
  -- Lemmas that the output of `compact_proof` uses stay separate, so that the kernel
  -- does not check their proofs again inside the large terms of the project.
  let mut byProject : NameSet := {}
  for (n, c) in p.toList do
    if src.isPrefixOf n then
      for k in c.getUsedConstantsAsSet do byProject := byProject.insert k
  let mut tab : Repl := {}
  let mut shared : Repl := {}
  let mut lemmas : Nat := 0
  let mut defs : Nat := 0
  let mut inlined : Nat := 0
  let mut candidates : Nat := 0
  for n in order.sorted do
    if order.fixed.contains n then continue
    let ty := sub (sub p[n]!.type tab) shared
    if let .defnInfo d := p[n]! then
      let v := sub (sub d.value tab) shared
      -- Inline small definitions after reductions, so an application of a
      -- shared function cannot specialize its body at each occurrence.
      if !byProject.contains n && order.uses.getD n 0 == 1 && (← weight v) ≤ 300 then
        shared := shared.insert n (d.levelParams, v)
        inlined := inlined + 1
      else if v != d.value || ty != d.type then
        let name := dest ++ `base ++ n
        addDecl <| .defnDecl { d with name, all := [name], type := ty, value := v }
        tab := tab.insert n (d.levelParams, mkConst name (d.levelParams.map Level.param))
        defs := defs + 1
      continue
    let .thmInfo a := p[n]! | throwError "unexpected declaration {n}"
    candidates := candidates + 1
    let uses := order.uses.getD n 0
    let single := uses == 1
    -- The output of `compact_proof` has had these passes already.
    let mut v := a.value
    unless src.isPrefixOf n do
      v ← clean v
      v ← smaller v (← reduce v true)
      if v.approxDepth ≤ 700 then
        v ← smaller v (← openBlocks v)
      v ← packProof v
      -- Compare complete lambda terms, so that shifting de Bruijn
      -- indices under a new let is reflected in the cost comparison.
      if v.isLambda && v.approxDepth ≥ 20 && v.approxDepth ≤ 350 then
        let candidate ← (shareTop v).run'
        v ← smaller v candidate
      -- Remove the explicit parameters of fully applied field accessors.
      -- Project before inlining so each library lemma is traversed only once.
      v ← project fields v
    v := sub v tab
    unless src.isPrefixOf n do
      v ← smaller v (← reduce v false)
      if v.approxDepth ≤ 240 then v ← pruneLets v
    let inl := n != src && !byProject.contains n
    if inl && single && (← weight v) ≤ 12000 then
      tab := tab.insert n (a.levelParams, v)
      inlined := inlined + 1
    else
      v := sub v shared
      if inl && a.levelParams.isEmpty && uses ≤ 96 then
        shared := shared.insert n ([], v)
        inlined := inlined + 1
      else if v != a.value || ty != a.type || n == src then
        let name := if n == src then dest else dest ++ `base ++ n
        addDecl <| .thmDecl { a with name, all := [name], type := ty, value := v }
        tab := tab.insert n (a.levelParams, mkConst name (a.levelParams.map Level.param))
        lemmas := lemmas + 1
  unless (← getEnv).contains dest do throwError "result not generated"
  logInfo m!"Closure {p.size}, candidates {candidates}: checked {lemmas} theorems and \
    {defs} definitions, inlined {inlined}."

open Lean.Elab.Command

elab "compact_base " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftCoreM <| buildAll f n

end ShortFLT.Base
