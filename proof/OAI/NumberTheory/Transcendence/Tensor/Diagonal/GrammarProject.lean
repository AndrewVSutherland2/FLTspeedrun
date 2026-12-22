module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

namespace Knit

/-- Area potential, additively summed over records (temperature is its log). -/
def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ := (m.map fun r => base ^ L.heat r).sum

/-- A projection. -/
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj

variable {U L : Knit b D} {V : Type} (p : U.Proj L)

theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) := fun d => p.compatible (h d)

variable {x : Fin b → Bool}

theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) : Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩

@[simp] theorem cost_map (m : Multiset U.R) : L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]

@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by simp [mass, p.heat]

theorem valid_iff {m : Multiset U.R} : U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  have hr : L.roots (m.map p.forget) = U.roots m := by simp [roots, p.terminal]
  have he : L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
    constructor
    · intro h r hm i hi
      rw [← p.bit]
      exact h _ (Multiset.mem_map.mpr ⟨r,hm,rfl⟩) i (by rwa [p.terminal])
    · intro h s hs
      obtain ⟨r,hm,rfl⟩ := Multiset.mem_map.mp hs
      rw [p.bit, p.terminal]
      exact h r hm
  exact ⟨fun h => ⟨h.bal, p.bal_of h.bal, hr.trans h.roots, he.mpr h.exposes⟩,
    fun h => ⟨h.1, hr.symm.trans h.2.roots, he.mp h.2.exposes⟩⟩

def cfg (c : U.Cfg x) : L.Cfg x := ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩

@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl

/-- Lift assignments over one graph realization correspond bijectively
to the configurations over the projected one. -/
theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf, and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f := (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (Cfg.ext hg)⟩

theorem bijective_cfg (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  intro c
  obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
  obtain ⟨G,hm⟩ := c.valid.exists_match hf
  obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
  obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
  refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
  obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
  exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))

end Proj
end Knit

namespace Kit

/-- A value-preserving refinement of a kit. -/
structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))

namespace Refines

variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}

theorem value (p : ∀ i, (U i).Refines (L i)) (C : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  classical
  unfold bundleValue
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p i).bijective (x i))) _ _ (fun c => ?_)
  simp [weight, Refines.wt]

end Refines

end Kit

/-! ## Economical coding of sockets -/

/-- Enumerate priority occurrences first. A key is named by its earliest occurrence. -/
private theorem code_two {X Y K : Type} [Finite X] [Finite Y] (f : X → K) (g : Y → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧
      (∀ x, enc (f x) < Nat.card Y + Nat.card X) ∧
      (∀ y, enc (g y) < Nat.card Y) := by
  classical
  let e := (Equiv.sumCongr (Finite.equivFin Y) (Finite.equivFin X)).trans finSumFinEquiv
  let P (k : K) (n : ℕ) := ∃ i, Sum.elim g f i = k ∧ (e i).val = n
  let enc (k : K) := if h : ∃ n, P k n then Nat.find h else 0
  have first (i) : P (Sum.elim g f i) (enc (Sum.elim g f i)) ∧
      enc (Sum.elim g f i) ≤ (e i).val := by
    have h : P (Sum.elim g f i) (e i).val := ⟨i,rfl,rfl⟩
    simp only [enc, dite_eq_left (show ∃ n, P _ n from ⟨_, h⟩)]
    exact ⟨Nat.find_spec _,Nat.find_min' _ h⟩
  refine ⟨enc, ?_, fun x => (first (.inr x)).2.trans_lt (e _).isLt,
    fun y => (first (.inl y)).2.trans_lt (Finite.equivFin Y y).isLt⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  obtain ⟨i,hi,ei⟩ := (first (.inr x)).1
  obtain ⟨j,hj,ej⟩ := (first (.inr y)).1
  obtain rfl := e.injective (Fin.ext (ei.trans (he.trans ej.symm)))
  exact hi.symm.trans hj

/-- Equivalence of socket markings. -/
def SameMatches {X K K' : Type} (s : X → Port → Socket K) (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

/-- Recode sockets as number pairs. Sockets appearing on records
satisfying predicate `P` are allocated codes first. -/
theorem Socket.recode {X K : Type} [Finite X] (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  let f (z : X × Port × Bool) :=
    if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2
  obtain ⟨enc, hi, ha, he⟩ := code_two f (fun z : Subtype P × Port × Bool => f (z.1,z.2))
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨fun x i => (enc (s x i).1, enc (s x i).2), ?_, ?_, ?_⟩
  · intro x i y j
    constructor
    · intro h
      exact congrArg (Prod.map enc enc) h
    · intro h
      apply Prod.ext
      · exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ (congrArg Prod.fst h)
      · exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ (congrArg Prod.snd h)
  · intro x i
    have h : Nat.card (Subtype P) ≤ Nat.card X :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    refine (max_lt (ha (x,i,true)) (ha (x,i,false))).trans_le ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right 8 h) _).trans_eq
      (Nat.mul_add (Nat.card X) 8 8).symm
  · exact fun x hx i => max_lt (he (⟨x,hx⟩,i,true)) (he (⟨x,hx⟩,i,false))

theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t) {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩

/-! ## Numerical layers -/

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))

theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1

namespace Deck

variable (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    exact ⟨(fun d e h => hi (congrArg (fun p => (p.1.1,p.2.1)) h)), hp⟩
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _

def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

variable {V : Type}

theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap

variable {x : Fin b → Bool}

/-- Aggregate weight at a structural configuration. -/
def weight (c : L.Cfg x) : ℤ := ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows

theorem lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) : ∃ u, L.proj.cfg u = c := by
  by_contra! hnone
  have : IsEmpty {u // L.proj.cfg u = c} := ⟨fun u => hnone u.1 u.2⟩
  exact h (finsum_of_isEmpty _)

theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩

open Classical in
theorem weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let S := {s : (v : V) → (L.rule (f v)).state //
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)}
  let A := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧ G.Match (onPorts L.full.sock g)}
  let lift (s : S) : A := ⟨(fun v => ⟨f v,s.1 v⟩), (fun _ => rfl), L.match_full.mpr ⟨hm,s.2⟩⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro s t h
      ext v
      exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val h) v)).2
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,rfl⟩ := sigma_decompose g hg
      exact ⟨⟨s,(L.match_full.mp h).2⟩,rfl⟩
  let := Fintype.ofFinite V
  rw [weight, ← finsum_comp_equiv ((Equiv.ofBijective _ hlift).trans e)]
  simp_rw [← finsum_eq_if, ← finsum_subtype_eq_finsum_cond]
  refine finsum_congr fun s => ?_
  change L.full.weight (e (lift s)).1.rows = ∏ᶠ v, _
  rw [he, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl

end Deck

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let e : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃ (∀ i, Y i) :=
    Equiv.trans (β := ∀ i, (x : X i) × {y // π i y = x})
      { toFun := fun p i => ⟨p.1 i, p.2 i⟩
        invFun := fun q => ⟨fun i => (q i).1, fun i => (q i).2⟩ }
      (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0

/-- Regroup the bundle value by structural configurations. -/
theorem Deck.bundle_eq {b : I → ℕ} (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  rw [bundleValue, Grammar.sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
    simpa using (congrArg (fun c => (L i).cost c.rows) (u i).2.symm)
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
