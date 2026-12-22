import OAI.Determined
import OAI.Short
import OAI.NumberTheory.Beal.Cone.AtSite
import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
import OAI.NumberTheory.Beal.JetBounds.Frame
import OAI.NumberTheory.Beal.Mean.Basic
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReplace
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-!
# Structures that are determined by one field

Many structures consist of a function or a set together with its laws. Two of them agree if
their functions do. The library proves this again for each structure, by a case analysis which
writes out all laws several times. Here one lemma for each number of laws gives all these
proofs. The laws are read off from the type of the constructor.
-/

open Lean Meta

namespace ShortFLT.Library

universe u v

/-! A structure `S` with one field of data and `n` laws is determined by that field. The laws are
those in the type of the constructor `F`. -/

theorem inj1 {S : Sort u} {A : Sort v} (c : S → A) {P : A → Prop} (F : ∀ a, P a → S)
    (p : ∀ s, P (c s)) (e : ∀ s, F (c s) (p s) = s) (f g : S) (h : c f = c g) : f = g :=
  (e f).symm.trans <| (h.rec (motive := fun b _ => ∀ q, F (c f) (p f) = F b q)
    (fun _ => rfl) (p g)).trans (e g)

theorem inj2 {S : Sort u} {A : Sort v} (c : S → A) {P : A → Prop} {Q : ∀ a, P a → Prop}
    (F : ∀ a p, Q a p → S) (p : ∀ s, P (c s)) (q : ∀ s, Q (c s) (p s))
    (e : ∀ s, F (c s) (p s) (q s) = s) (f g : S) (h : c f = c g) : f = g :=
  inj1 c (P := fun a => ∃ p, Q a p) (fun a r => F a r.1 r.2) (fun s => ⟨p s, q s⟩) e f g h

theorem inj3 {S : Sort u} {A : Sort v} (c : S → A) {P : A → Prop} {Q : ∀ a, P a → Prop}
    {R : ∀ a p, Q a p → Prop} (F : ∀ a p q, R a p q → S) (p : ∀ s, P (c s))
    (q : ∀ s, Q (c s) (p s)) (r : ∀ s, R (c s) (p s) (q s))
    (e : ∀ s, F (c s) (p s) (q s) (r s) = s) (f g : S) (h : c f = c g) : f = g :=
  inj2 c (Q := fun a p => ∃ q, R a p q) (fun a p r => F a p r.1 r.2) p (fun s => ⟨q s, r s⟩) e f g h

theorem inj4 {S : Sort u} {A : Sort v} (c : S → A) {P : A → Prop} {Q : ∀ a, P a → Prop}
    {R : ∀ a p, Q a p → Prop} {T : ∀ a p q, R a p q → Prop} (F : ∀ a p q r, T a p q r → S)
    (p : ∀ s, P (c s)) (q : ∀ s, Q (c s) (p s)) (r : ∀ s, R (c s) (p s) (q s))
    (t : ∀ s, T (c s) (p s) (q s) (r s))
    (e : ∀ s, F (c s) (p s) (q s) (r s) (t s) = s) (f g : S) (h : c f = c g) : f = g :=
  inj3 c (R := fun a p q => ∃ r, T a p q r) (fun a p q r => F a p q r.1 r.2) p q
    (fun s => ⟨r s, t s⟩) e f g h

/-- A proof that the structures `f` and `g` agree, from the equation `h` of their functions
or sets. -/
partial def structureEq (f g h : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType f)
  let .const s us := type.getAppFn | throwError "no structure {type}"
  let some info := getStructureInfo? (← getEnv) s | throwError "no structure {s}"
  let ctor := mkAppN (.const (getStructureCtor (← getEnv) s).name us) type.getAppArgs
  let n := info.fieldNames.size - 1
  let mut laws := #[]
  let mut doms := #[]
  let .forallE a d t bi ← inferType ctor | throwError "no field"
  let mut t := t
  doms := #[(a, d, bi)]
  for _ in [0:n] do
    let .forallE a d t' bi := t | throwError "field"
    laws := laws.push <| doms.foldr (init := d) fun (a, d, bi) e => .lam a d e bi
    doms := doms.push (a, d, bi)
    t := t'
  let field (i : Nat) := Expr.lam `s type (.proj s i (.bvar 0)) .default
  let rule ← match n with
    | 1 => pure ``inj1 | 2 => pure ``inj2 | 3 => pure ``inj3 | 4 => pure ``inj4
    | _ => throwError "{n} laws"
  let e := Expr.lam `s type (← withLocalDeclD `s type fun s => return (← mkEqRefl s).abstract #[s])
    .default
  let args := #[type, d, field 0] ++ laws ++ #[ctor] ++
    (Array.range n).map (fun i => field (i + 1)) ++ #[e, f, g]
  let fn := mkAppN (.const rule [← getLevel type, ← getLevel d]) args
  let .forallE _ want _ _ ← whnf (← inferType fn) | throwError "lemma"
  let want := want.headBeta
  if ← isDefEq want (← inferType h) then return .app fn h
  let sides := #[Expr.proj s 0 f, .proj s 0 g]
  for (l, k) in [(``DFunLike.coe_injective, 3), (``SetLike.coe_injective, 2)] do
    try
      let inj ← mkAppOptM l (#[some d] ++ Array.replicate k none)
      let inj := mkAppN inj (sides.push h)
      check inj
      if ← isDefEq (← inferType inj) want then return .app fn (← instantiateMVars inj)
    catch _ => pure ()
  return .app fn (← structureEq sides[0]! sides[1]! h)

run_cmd Elab.Command.liftTermElabM do
  for n in determined do
    let c ← getConstInfo n
    let value ← forallTelescopeReducing c.type fun xs t => do
      let some (_, f, g) := t.eq? | throwError "{n}: unexpected statement"
      let some h ← xs.findM? fun x => do return (← whnfR (← inferType x)).isAppOf ``Eq
        | throwError "{n}: no equation"
      mkLambdaFVars xs (← structureEq f g h)
    addDecl <| .thmDecl {
      name := `ShortFLT.Library ++ n, levelParams := c.levelParams, type := c.type
      value := (← instantiateMVars value).eta }

end ShortFLT.Library
