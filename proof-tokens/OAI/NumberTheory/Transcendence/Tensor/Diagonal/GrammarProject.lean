-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
open scoped PointwiseFamily

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {b D}
namespace Knit
/-- Area potential, additively summed over records (temperature is its log). -/
def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R)  := m.map (base ^ L.heat ·) |>.sum

/-- A projection. -/
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal r : L.terminal F forget r = U.terminal r
  bit r : L.bit F forget r = U.bit r
  charge r : L.charge F forget r = U.charge r
  heat r : L.heat F forget r = U.heat r
  compatible {r s i j }
    : U.sock r i = X U.sock s j swap → L.sock F forget r i = X L.sock F forget s j swap

namespace Proj
variable {U L : Knit b D} {«V»} (p : U.Proj L)
theorem matches_of {«G» : Map «V»} {f } (h : G.Match <| onPorts U.sock f) :
    G.Match <| onPorts L.sock (p.forget <| f ·) := (p.compatible <| h ·)

variable {x}

@[simp] theorem cost_map m : L.cost F m.map p.forget = U.cost m := by
  simp [cost, p.charge]

@[simp] theorem mass_map base m :
    L.mass base F m.map p.forget = U.mass base m := by simp [mass, p.heat]
theorem valid_iff {m } : U.Valid x m ↔ Bal U.sock m ∧ L.Valid x F m.map p.forget := by
  constructor
  rintro ⟨h, hr, he⟩
  use h
  constructor
  obtain ⟨«W», _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact mk _ p.matches_of hG
  simpa [roots, p.terminal]
  simpa [Exposes, p.terminal, p.bit]
  rintro ⟨h, -, hr, he⟩
  constructor
  assumption
  simpa [roots, p.terminal] using hr
  simpa [Exposes, p.terminal, p.bit] using he

section
variable (c : U.Cfg x)
def cfg : L.Cfg x := mk _ p.valid_iff.mp c.valid |>.2
@[simp] theorem rows_cfg : V p.cfg c rows = c.rows.map p.forget := rfl
end

/-- Lift assignments over one graph realization correspond bijectively
to the configurations over the projected one. -/
theorem equiv_fiber [Finite «V»] c {f } (hf : Multiset.tab f = c.rows)
    {«G» : Map «V»} (hm : G.Match <| onPorts L.sock f) :
    ∃ e : {g  // (Q v p.forget F g v = f v) ∧ G.Match G onPorts U.sock g} ≃
           {«u» : U.Cfg x // p.cfg «u» = c},
       Q g (e g).1.rows = Multiset.tab g.1 := by
  have hv g (hg : Q v p.forget F g v = f v) :
      U.Valid x F Multiset.tab g ↔ G.Match G onPorts U.sock g
  rw [p.valid_iff, Multiset.map_tab, funext hg, hf, and_iff_left c.valid, bal_tab]
  refine ⟨J, (.intro «G» ·)⟩
  rintro ⟨H,h⟩
  have hp := p.matches_of h
  rw [funext hg] at hp
  rwa [hm.unique hp <| c.valid.sock_inj hf]
  use Equiv.ofBijective (ν g ⟨mk _ hv _ g.2.1 |>.mpr g.2.2, J⟩) J, k rfl
  apply Cfg.ext
  change (Multiset.tab _).map _ = _
  rw [Multiset.map_tab, funext g.2.1, hf]
  constructor
  intro g g' h
  apply Subtype.ext
  apply Multiset.tab_ext F c.valid.inj hf g.2.1 g'.2.1
  exact congrArg (Subtype.val · |>.rows) h
  rintro ⟨«u»,hu⟩
  obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq <| congrArg Cfg.rows hu |>.trans hf.symm
  use receipt g hf' hv _ hf' |>.mp <| hg.symm ▸ u.valid, Subtype.ext <| Cfg.ext hg

theorem bijective_cfg (h : ∀ «W» [Finite «W»] («G» : Map «W») f,
      L.Valid x F Multiset.tab f → G.Match G onPorts L.sock f →
      ∃! g, (Q v p.forget F g v = f v) ∧ G.Match G onPorts U.sock g) :
    Function.Bijective <| p.cfg (x := x) := by
  rw [Function.bijective_iff_existsUnique]
  intro c
  obtain ⟨«W», _, f, hf⟩ := Multiset.exists_tab c.rows
  obtain ⟨«G»,hm⟩ := c.valid.exists_match hf
  obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
  obtain ⟨g,hg,huniq⟩ := h «W» «G» f (hf.symm ▸ c.valid) hm
  use e ⟨g,hg⟩ |>.1, e _ |>.2
  intro «u» hu
  obtain ⟨g',hg'⟩ := e.surjective mk «u» hu
  exact congrArg Subtype.val <| hg'.symm.trans <| congrArg e <| Subtype.ext <| huniq _ g'.2
end Knit.Proj

namespace Kit
/-- A value-preserving refinement of a kit. -/
structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt r : L.wt F forget r = U.wt r
  bijective x : Function.Bijective <| toProj.cfg (x := x)

namespace Refines
variable {I} [Fintype I] {b : I → ℕ} {U L : Q i Kit F b i D}
theorem value (p : Q i U i |>.Refines <| L i) «C» x j :
    bundleValue U «C» x j = bundleValue L «C» x j := by
  classical
  apply Fintype.sum_equiv <| Equiv.piCongrRight ν i Equiv.ofBijective _ <| p i |>.bijective _
  simp [weight, Refines.wt]
end Kit.Refines

/-! ## Economical coding of sockets -/

/-- Equivalence of socket markings. -/
def SameMatches {«X» K K' : Type} (s : «X» → Port → Socket K) (t : «X» → Port → Socket K')  :=
  ∀ {x i y j}, s x i = X s y j swap ↔ t x i = X t y j swap

/-- Recode sockets as number pairs. Sockets appearing on records
satisfying predicate `P` are allocated codes first. -/
theorem Socket.recode {«X» K } [Finite «X»] (s : «X» → Port → Socket K) («P» : «X» → Prop) :
    E t SameMatches s t ∧
      (R x i max (t x i).1 (t x i).2 < Nat.card «X» * 16) ∧
      Q x «P» x → Q i max (t x i).1 (t x i).2 < Nat.card {x // «P» x} * 8 := by
  have auxLemma {«X» Y K : Type} [Finite «X»] [Finite Y] (f : «X» → K) (g : Y → K) :
    E enc Set.InjOn enc F Set.range f ∧
      (Q x enc F f x < Nat.card Y + Nat.card «X») ∧
      Q y enc F g y < Nat.card Y
  classical
  let e := X Equiv.sumCongr F Finite.equivFin Y F Finite.equivFin «X» trans finSumFinEquiv
  let «P» «k» n := E i Sum.elim g f i = «k» ∧ V e i val = n
  let enc «k» := if h : E n «P» «k» n then Nat.find h else 0
  have first i : «P» W Sum.elim g f i F enc W Sum.elim g f i ∧
      enc W Sum.elim g f i ≤ V e i val
  have h : «P» .. := receipt i rfl rfl
  simp only [enc, dite_eq_left <| show E n «P» _ n from .intro _ h]
  use Nat.find_spec _, Nat.find_min' _ h
  refine ⟨enc, J, ν x (first <| .inr x).2.trans_lt V e _ isLt,
    ν y (first <| .inl y).2.trans_lt X Finite.equivFin Y y isLt⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  obtain ⟨i,hi,ei⟩ := (first <| .inr x).1
  obtain ⟨j,hj,ej⟩ := (first <| .inr y).1
  obtain rfl := w e.injective Fin.ext w ei.trans he.trans ej.symm
  exact hi.symm.trans hj
  let f (z : «X» × Port × Bool) :=
    if z.2.2 then s z.1 z.2.1 |>.1 else s z.1 z.2.1 |>.2
  obtain ⟨enc, hi, ha, he⟩ := auxLemma f fun z : Subtype «P» × Port × Bool => f (z.1,z.2)
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨μ x i (enc (s x i).1, enc (s x i).2), J, J, J⟩
  intro x i y j
  constructor
  grind
  intro h
  apply Prod.ext
  exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ <| congrArg Prod.fst h
  exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ <| congrArg Prod.snd h
  intro x i
  have h : Nat.card F Subtype «P» ≤ Nat.card «X» :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  apply X max_lt F ha (x,i,true) F ha (x,i,false) trans_le
  omega
  exact names x hx i max_lt F he (.«mk» x hx,i,true) <| he (.«mk» x hx,i,false)

theorem SameMatches.match_iff {«X» K K' «V» } {s : «X» → Port → Socket K}
    {t : «X» → Port → Socket K'} (h : SameMatches s t) {«G» : Map «V»} {f } :
    G.Match G onPorts s f ↔ G.Match G onPorts t f :=
  ⟨μ hf d h.mp <| hf d, μ hf d h.mpr <| hf d⟩

/-! ## Numerical layers -/

def Socket.pair {K L : Type} : Socket K → Socket L → Socket (K × L) :=
  μ s t ((s.1, t.1), (s.2, t.2))
theorem Socket.pair_swap {K L } {a c : Socket K} {b d : Socket L} :
    pair a b = X pair c d swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure Deck b D extends Knit b D where
  rule : «R» → LocalRule
  cheap r s : |(rule r).wt s| ≤ 1

namespace Deck
variable (L : Deck b D)
def full : Kit b D where
  «R» := (r : L.R) × V L.rule r state
  terminal «w» := L.terminal «w».1
  bit «w» := L.bit «w».1
  K := L.K × ℕ
  sock «w» i := Socket.pair G L.sock «w».1 i <| L.rule «w».1 |>.msg «w».2 i
  pos := L.pos
  sound := by
    intro «V» _ hne «G» f hm hr
    let g v := f v |>.1
    obtain ⟨hi,hp⟩ := L.sound hne «G» g (ν d (Socket.pair_swap.mp <| hm d).1) <| by simpa  using
      hr
    use names d e h hi <| congrArg (ν p (p.1.1,p.2.1)) h
    assumption
  charge «w» := L.charge «w».1
  heat «w» := L.heat «w».1
  wt «w» := L.rule «w».1 |>.wt «w».2
  cheap «w» := L.cheap ..

def proj : L.full.toKnit.Proj L.toKnit where
  forget «w» := «w».1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := Socket.pair_swap.mp h |>.1

variable {«V» : Type}
theorem match_full {«G» : Map «V»} {f } :
    G.Match G onPorts L.full.sock f ↔
      G.Match (onPorts L.sock (f · |>.1)) ∧
      G.Match (LocalRule.messages _ (f · |>.2)) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' ν d Socket.pair_swap

variable {x}
/-- Aggregate weight at a structural configuration. -/
def weight (c : L.Cfg x)  := ∑ᶠ «u» : {«u» // L.proj.cfg «u» = c}, L.full.weight «u».1.rows
theorem lift_weight {c : L.Cfg x} : L.weight c ≠ 0 → E «u» L.proj.cfg «u» = c := by
  intro h
  by_contra! hnone
  have : IsEmpty {«u» // L.proj.cfg «u» = c} := ⟨ν «u» hnone «u».1 «u».2⟩
  exact h <| finsum_of_isEmpty _

theorem sigma_decompose {«X» : Type} {Y : «X» → Type}
    (g : «V» → Sigma Y) {f : «V» → «X»} (hf : Q v (g v).1 = f v) :
    ∃ s : Q v Y <| f v, g = (⟨_, s ·⟩) := funext hf ▸ .intro _ rfl

open Classical in
theorem weight_eq [Finite «V»] (c : L.Cfg x) {f }
    (hf : Multiset.tab f = c.rows) {«G» : Map «V»} (hm : G.Match <| onPorts L.sock f) :
    L.weight c =
      ∑ᶠ s ,
        if G.Match <| LocalRule.messages _ s then
          ∏ᶠ v, V L.rule F f v wt F s v
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let lift (s : {s  //
    G.Match <| LocalRule.messages _ s}): {g // (Q v L.proj.forget F g v = f v)
        ∧ G.Match G onPorts L.full.sock g}
  use ν v mk F f v s.1 v
  constructor
  exact k rfl
  exact L.match_full.mpr mk hm s.2
  let := Fintype.ofFinite «V»
  rw [weight, ← finsum_comp_equiv <| Equiv.ofBijective _ (by
    constructor
    intro s t h
    ext v
    exact eq_of_heq (Sigma.mk.inj <| congrFun G congrArg Subtype.val h v).2
    rintro ⟨g,hg,h⟩
    obtain ⟨s,rfl⟩ := sigma_decompose g hg
    exact .intro ⟨s,L.match_full.mp h |>.2⟩ rfl : Function.Bijective lift) |>.trans e]
  simp_rw [← finsum_eq_if, ← finsum_subtype_eq_finsum_cond]
  apply finsum_congr
  intro s
  change L.full.weight (e _).1.rows = ∏ᶠ v, _
  rw [he, Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
end Deck

/-! ## Disintegration over projected configurations -/

open Classical
variable {I : Type} [Fintype I]
  {«X» Y : I → Type} [ΣK i Fintype «X»] [ΣK i Fintype Y]
theorem Grammar.sum_pi_fiber {«R» } [AddCommMonoid «R»]
    (π : Q i Y i → «X» i) (g : (Q i Y i) → «R») :
    S y g y = ∑ x : Q i «X» i, ∑ y : Q i {y // π i y = x i}, g (y · |>.1) := by
  rw [← (Equiv.trans
      { toFun := μ p i ⟨_, p.2 i⟩
        invFun := ν q ⟨_, (q · |>.2)⟩ }
      <| Equiv.piCongrRight ν i Equiv.sigmaFiberEquiv _ : (x : Q i «X» i) × (Q i {y // π i y =
        x i}) ≃ Q i Y i).sum_comp, Fintype.sum_sigma]
  rfl

def CostGate.coeff : CostGate D → ℤ → (D → ℤ) → ℝ :=
  names «C» j q if C.Accept j q then 2 ^ C.exponent j q else 0

/-- Regroup the bundle value by structural configurations. -/
theorem Deck.bundle_eq {b : I → ℕ} (L : Q i Deck ..) («C» : CostGate D)
    (x : Q i Fin F b i → Bool) j :
    bundleValue (L · |>.full) «C» x j =
      ∑ c : Q i L i |>.Cfg <| x i,
        C.coeff j (S i V L i cost V c i rows) * ∏ i, V L i weight F c i := by
  rw [bundleValue, Grammar.sum_pi_fiber (π := (L · |>.proj.cfg))]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro «u» _
  have hc i  := by
    simpa using congrArg (ν c L i |>.cost c.rows) («u» i).2.symm
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]
