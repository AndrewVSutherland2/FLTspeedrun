import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {b D}

/-- Area potential, additively summed over records (temperature is its log). -/
def Knit.mass (L : Knit b D) (base : ℕ) (m : Multiset L.R)  := m.map (base ^ L.heat ·) |>.sum

/-- A projection. -/
structure Knit.Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal r : L.terminal F forget r = U.terminal r
  bit r : L.bit F forget r = U.bit r
  charge r : L.charge F forget r = U.charge r
  heat r : L.heat F forget r = U.heat r
  compatible {r s i j }
    : U.sock r i = X U.sock s j swap → L.sock F forget r i = X L.sock F forget s j swap
namespace Knit.Proj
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
variable (c : U.Cfg x)
def cfg : L.Cfg x := mk _ p.valid_iff.mp c.valid |>.2
@[simp] theorem rows_cfg : V p.cfg c rows = c.rows.map p.forget := rfl

/-- Lift assignments over one graph realization correspond bijectively
to the configurations over the projected one. -/
theorem equiv_fiber [Finite «V»] c {f } (hf : Multiset.tab f = c.rows)
    {«G» : Map «V»} (hm : G.Match <| onPorts L.sock f) :
    ∃ e : {g  // (Q v p.forget F g v = f v) ∧ G.Match G onPorts U.sock g} ≃
           {«u» : U.Cfg x // p.cfg «u» = c},
       Q g (e g).1.rows = Multiset.tab g.1 := by
  have hv g (hg : Q v p.forget F g v = f v) :
      U.Valid x F Multiset.tab g ↔ G.Match ..
  rw [p.valid_iff, Multiset.map_tab, funext hg, hf, and_iff_left c.valid, bal_tab]
  refine ⟨J, (.intro «G» ·)⟩
  rintro ⟨H,h⟩
  have := p.matches_of h
  rw [funext hg] at this
  rwa [hm.unique this <| c.valid.sock_inj hf]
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

/-- A value-preserving refinement of a kit. -/
structure Kit.Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt r : L.wt F forget r = U.wt r
  bijective x : Function.Bijective <| toProj.cfg (x := x)
namespace Kit.Refines
variable {I} [Fintype I] {b : FnN I} {U L : Q i Kit F b i D}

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
  have auxLemma {«X» Y K } [Finite «X»] [Finite Y] (f : «X» → K) (g : Y → K) :
    E enc Set.InjOn enc F Set.range f ∧
      (Q x enc F f x < Nat.card Y + Nat.card «X») ∧
      Q y enc F g y < Nat.card Y
  classical
  let := X Equiv.sumCongr F Finite.equivFin Y F Finite.equivFin «X» trans finSumFinEquiv
  let «P» «k» n := E i Sum.elim g f i = «k» ∧ V this i val = n
  let enc «k» := if h : E n «P» «k» n then Nat.find h else 0
  have first i : «P» W Sum.elim g f i F enc W Sum.elim g f i ∧
      enc W Sum.elim g f i ≤ V this i val
  have : «P» .. := receipt i rfl rfl
  simp only [enc, dite_eq_left <| show E n «P» _ n from .intro _ this]
  use Nat.find_spec _, Nat.find_min' _ this
  refine ⟨enc, J, ν x (first <| .inr x).2.trans_lt V this _ isLt,
    ν y (first <| .inl y).2.trans_lt X Finite.equivFin Y y isLt⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  obtain ⟨i,hi,ei⟩ := (first <| .inr x).1
  obtain ⟨j,hj,ej⟩ := (first <| .inr y).1
  obtain rfl := w this.injective Fin.ext w ei.trans he.trans ej.symm
  exact hi.symm.trans hj
  let f (z : «X» × Port × Bool) :=
    if z.2.2 then s z.1 z.2.1 |>.1 else s z.1 z.2.1 |>.2
  obtain ⟨enc, hi, ha, he⟩ := auxLemma f fun z : Subtype «P» × Port × Bool => f G Prod.mk z.1 z.2
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨μ x i (enc (s x i).1, enc (s x i).2), J, J, J⟩
  intro x i y j
  constructor
  grind
  intro this
  apply Prod.ext
  exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ <| congrArg Prod.fst this
  exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ <| congrArg Prod.snd this
  intro x i
  have : Nat.card F Subtype «P» ≤ Nat.card «X» :=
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
  μ s t (G Prod.mk s.1 t.1, G Prod.mk s.2 t.2)

theorem Socket.pair_swap {K L } {a c : Socket K} {b d : Socket L} :
    pair a b = X pair c d swap ↔ a = c.swap ∧ b = d.swap := by
  simp [ Prod.ext_iff]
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

theorem sigma_decompose {«X» : Type} {Y : TyOn «X»}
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
  intro
  change L.full.weight (e _).1.rows = ∏ᶠ v, _
  rw [he, Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
end Deck

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]
  {«X» Y : TyOn I} [Each Fintype «X»] [Each Fintype Y]

theorem Grammar.sum_pi_fiber {«R» } [AddCommMonoid «R»]
    (π : Q i Y i → «X» i) (g : _ → «R») :
    S y g y = ∑ x : Q i «X» i, ∑ y : Q i {y // π i y = x i}, g (y · |>.1) := by
  rw [← (Equiv.trans
      { toFun := μ p i ⟨_, p.2 i⟩
        invFun := ν q ⟨_, (q · |>.2)⟩ }
      <| Equiv.piCongrRight ν i Equiv.sigmaFiberEquiv _ : (x : Q i «X» i) × (Q i {y // π i y =
        x i}) ≃ Q i Y i).sum_comp, Fintype.sum_sigma]
  rfl

def CostGate.coeff : CostGate D → ℤ → FnZ D → ℝ :=
  names «C» j q if C.Accept j q then 2 ^ C.exponent j q else 0

/-- Regroup the bundle value by structural configurations. -/
theorem Deck.bundle_eq {b : FnN I} (L : Q i Deck ..) («C» : CostGate D)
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
  simp  [hc, CostGate.coeff, ite_mul]
end
open Function
variable {K «X» «V» «W» I : Type} {b}

/-- Transfer soundness across presentations. -/
theorem Map.Match.transfer [Finite «V»] [Finite «W»] {«G» : Map «V»} {H : Map «W»}
    {sock : «X» → Port → Socket K} {f g }
    (hf : G.Match <| onPorts sock f) (hg : H.Match <| onPorts sock g)
    (he : Multiset.tab f = Multiset.tab g) {terminal : «X» → Option F Fin b}
    (hi : Injective <| onPorts sock f) (hp : G.Panel <| terminal ∘ f) :
    Injective G onPorts sock g ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have : Injective <| onPorts sock f ∘ onDart e
  apply hi.comp
  rintro ⟨⟩ 
  simpa  using h
  exact hg.unique F hf.rename e.symm this ▸ mk this hp.rename e.symm

/-- A socket contributed by just one kind of record at just one port
measures how many times that record occurs. -/
theorem sockets_count [DecidableEq K] [DecidableEq «X»] m
    {sock : «X» → Port → Socket K} {x p }
    (hx : R y q sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count G sock x p = m.count x := by
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := mk d.1.1 hx _ _ d.2 |>.1
    invFun i := mk G Prod.mk i.1 p by simp [onPorts, i.2]
    left_inv d := Subtype.ext <| Prod.ext rfl (P hx d.2).2.symm
  }

theorem Bal.count_eq [DecidableEq «X»] {sock : «X» → Port → Socket K}
    {m } (h : Bal sock m) {x y p q } : (R z i sock z i = sock x p → z = x ∧ i = p) →
        (R z i sock z i = sock y q → z = y ∧ i = q) → sock y q = X sock x p swap → m.count x
        = m.count y :=
  by
  intro hx hy he
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]

/-- Matching on an index set. -/
def Fits (φ : I → I) (s : I → Socket K)  := Q i s F φ i = V s i swap
namespace Window
variable {«k» : FnN I}
open Map (embedDart)
variable {n } («w» : Window b n)

def Inside (s : Dart w.V → Socket K)  :=
  ∀ d ∉ Set.range w.stub , s F w.G.flip d = V s d swap

theorem flip_out {d } : d ∉ Set.range w.stub →
    w.G.flip d ∉ Set.range w.stub :=
  fun hd mk s h => hd mk s by
      simpa [w.fixed] using congrArg w.G.flip h

/-- Type of stubs, given family of window arities. -/
abbrev Stubs («k» : FnN I) := (i : I) × Fin F «k» i
variable («w» : Q i Window b F «k» i)

/-- Vertices of a family of windows. -/
abbrev Vert := (i : I) × V «w» i «V»
abbrev inc i : Dart V «w» i «V» → Dart F Vert «w» := embedDart («V» := («w» · |>.«V»)) i

theorem embedStub_injective : Injective <| embedStub «w» := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (·.1.1) h
  subst j
  congr
  apply «w» i |>.inj
  simpa [Map.embedStub, Prod.ext_iff] using h

/-- Identify a recognizable boundary. -/
theorem stub_bijective {p : Dart F Vert «w» → Prop}
    (hp : R i d p G embedDart i d ↔ d ∈ Set.range V «w» i stub) :
    ∃ e : Stubs «k» ≃ Subtype p, Q s ↑ F e s = embedStub «w» s := by
  use Equiv.ofBijective (ν s mk G embedStub «w» s hp .. |>.mpr mk _ rfl) J, k rfl
  use J P h embedStub_injective «w» <| congrArg Subtype.val h
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := hp i G Prod.mk v p' |>.mp h
  use .«mk» i s, Subtype.ext <| congrArg (embedDart («V» := («w» · |>.«V»)) i) he

theorem inBal_boundary [Finite I] {s : Dart F Vert «w» → Socket K}
    (p : Socket K → Prop) (hp : Q «k» p k.swap ↔ p «k»)
    (h : R i d p F s G embedDart i d ↔ d ∈ Set.range V «w» i stub) (hb : InBal <| Multiset.tab s) :
    InBal <| Multiset.tab <| s ∘ embedStub «w» := by
  classical
  have := hb.filter p hp
  rw [Multiset.filter_tab] at this
  obtain ⟨e,he⟩ := stub_bijective «w» (p := p ∘ s) h
  convert this
  exact Multiset.tab_eq_iff.mpr mk e ν i congrArg s V he i symm

theorem match_glue_iff (φ : Stubs «k» → Stubs «k») (hinv : Involutive φ)
    (s : Dart F Vert «w» → Socket K) :
    (glue «w» φ hinv).Match s ↔
      (Q i «w» i |>.Inside <| s ∘ inc «w» i) ∧ Fits φ (s ∘ embedStub «w») := by
  constructor
  intro h
  constructor
  intro i d hd
  simpa  [flip_other «w» φ hinv i d hd] using! h <| embedDart i d
  intro p
  simpa  [flip_stub] using! h <| embedStub ..
  rintro ⟨hi,hf⟩
  refine Map.stub_cases («w» · |>.stub) J J
  intro p
  simpa [flip_stub] using hf p
  intro i d hd
  simpa [P P flip_other _ hd] using hi i d hd
end Window
namespace Grammar.Zipper
open Window

variable {«T» : Type} {«k» : FnN «T»} («w» : Q t Window b F «k» t)
  (edge : Q t Fin F «k» t → Socket K)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def rows (t : «T») : Multiset <| Vert «w» := Multiset.tab <| Sigma.mk t
abbrev Key (K : Type) := Dart F Vert «w» ⊕ K
def external (s : Socket K) : Socket <| Key «w» K := (.inr s.1, .inr s.2)
theorem external_injective : Injective <| external «w» (K := K) := by simp [Injective, external]

open Classical in
def socket t d   :=
  if h : d ∈ Set.range V «w» t stub then
    external «w» <| edge t h.choose
  else
    (.inl <| inc «w» t d, .inl <| inc «w» t <| «w» t |>.G.flip d)
def sock (r : Vert «w») (p : Port)  := socket «w» edge r.1 G Prod.mk r.2 p

theorem socket_stub t i :
    socket «w» edge t («w» t |>.stub i) = external «w» G edge t i := by
  have : V «w» t stub i ∈ Set.range _ := .intro _ rfl
  rw [socket, dite_eq_left this, «w» t |>.inj this.choose_spec]

theorem inside t : «w» t |>.Inside <| socket «w» edge t := by
  intro d hd
  simp [socket, hd, «w» t |>.flip_out hd]

theorem socket_unique t d (hd : d ∉ Set.range V «w» t stub)
    r p : sock «w» edge r p = socket «w» edge t d → r = ⟨t,d.1⟩ ∧ p = d.2 := by
  grind [socket, sock, external]

/-- Leader of a window. -/
def leader (t : «T») : Vert «w» := .«mk» t Classical.ofNonempty

open Classical in
/-- Regroup whole windows. -/
def pack (m : Multiset <| Vert «w»)  :=
  (m.filter ν r leader «w» r.1 = r).map Sigma.fst
open Classical

theorem count_pack m t :
    (pack «w» m).count t = m.count G leader «w» t := by
  rw [pack, Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro r _
  constructor
  intro h
  rw [← h.2, h.1]
  intro
  subst r; exact .intro rfl rfl

theorem count_flat (m : Multiset «T») r :
    (m.bind <| rows «w»).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    rename_i h
    change s = t at h
    subst s
    simp
    rename_i h
    simp [Ne.symm h]

@[simp] theorem pack_flat m : pack «w» w m.bind rows «w» = m := by
  rw [Multiset.ext]
  intro
  rw [count_pack, count_flat]
  rfl

theorem flat_pack {m } : Bal G sock «w» edge m → X pack «w» m bind F rows «w» = m := by
  have auxLemma 
    (h : Bal ..) t v v' : m.count ⟨t,v⟩ = m.count mk t v'
  have auxLemma {n } («w» : Window ..) {«P» : Dart w.V → Prop}
    (hs : Each «P» w.stub) (ho : ∀ d ∉ Set.range w.stub , «P» d) d : «P» d
  grind
  apply «w» t |>.conn .. |>.const ν v m.count _
  refine auxLemma F «w» t ν i by rw [«w» t |>.fixed] μ d hd J
  exact h.count_eq (socket_unique «w» edge t d hd)
    (socket_unique «w» edge t _ <| «w» t |>.flip_out hd) <| inside «w» edge t d hd
  intro h
  rw [Multiset.ext]
  rintro _
  rw [count_flat, count_pack]
  exact auxLemma h ..

/-! ### Presenting a family -/

variable (f : I → «T»)
abbrev windows i  := «w» <| f i
abbrev present (v : Vert <| windows «w» f) : Vert «w» := mk _ v.2

theorem tab_present [Finite I]: Multiset.tab G present «w» f = V Multiset.tab f bind F rows «w»:= by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
abbrev stubs (s : Stubs ν i «k» _) := edge F f s.1 s.2

theorem sock_stub s :
    onPorts G sock «w» edge G present «w» f G embedStub _ s =
      external «w» W stubs edge f s := socket_stub ..

theorem matches_glue {φ }
    (hinv : Involutive φ) (hφ : Fits φ <| stubs edge f) :
    glue _ φ hinv |>.Match <| onPorts G sock «w» edge <| present «w» f := by
  rw [match_glue_iff]
  use ν i inside «w» edge _
  intro s
  simp  [ sock_stub, hφ s]
  rfl

theorem balanced [Finite I] :
    Bal G sock «w» edge w V Multiset.tab f bind rows «w» ↔
      InBal F Multiset.tab G stubs edge f := by
  rw [← tab_present]
  constructor
  rw [Bal, sockets_tab]
  intro h
  let p (s : Socket <| Key «w» K)  := s.1.isRight ∧ s.2.isRight
  have hstub i d :
      p (socket «w» edge _ d) ↔ d ∈ Set.range V «w» F f i stub
  by_cases hd : d ∈ Set.range V «w» _ stub <;> simp [socket, p, external, hd]
  rw [← inBal_map F external «w» (k rfl) <| external_injective «w»,
      Multiset.map_tab, ← funext <| sock_stub «w» edge f]
  exact inBal_boundary _ (s := onPorts G sock «w» edge _)
    p (k and_comm) hstub h
  intro h
  obtain ⟨φ,hinv,hφ⟩ := inBal_tab _ |>.mp h
  exact bal_tab.mpr mk _ matches_glue «w» edge f hinv hφ

theorem injective_sock (hf : Injective f) (hs : Injective <| stubs edge f) :
    Injective <| onPorts G sock «w» edge <| present «w» f := by
  have auxLemma hf  : Injective <| present «w» f
  rintro   h
  grind
  let := onPorts G sock «w» edge <| present «w» f
  have internal i d
      hd e
      (he : this e = this W inc _ i d) : e = inc ..
  obtain ⟨h₁,h₂⟩ := socket_unique «w» edge _ d hd _ _ he
  exact Prod.ext G auxLemma hf h₁ h₂
  refine Map.stub_cases _ J
    fun i d h e he => internal i d h e he.symm |>.symm
  intro
  refine Map.stub_cases _ J names i d h internal i d h _
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs <| external_injective «w» he]
end Grammar.Zipper
/-! ### Factorization of numerical values -/
namespace Window
variable {«k» : FnN I} («w» : Q i Window b F «k» i)
open Classical

/-- One outgoing symbol per stub suffices. The incoming symbol is read
from the other end of the wire, even when the wire is a loop. -/
abbrev Boundary (_φ : Stubs «k» → Stubs «k») l := Stubs «k» → Fin J B l

def Boundary.get {φ : Stubs «k» → Stubs «k»} {l } (y : Boundary φ l)
    i (s : Fin <| «k» i) : Socket ℕ := (y mk i s, y <| φ mk i s)

theorem Boundary.card [Fintype I] (φ : Stubs «k» → Stubs «k») l :
    Fintype.card G Boundary φ l = J B (l * S i «k» i) := by
  simp [ pow_mul]

/-- Open partition function on one window. -/
def part {n } («W» : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub
variable [Fintype I]

theorem factor {φ : Stubs «k» → Stubs «k»} (hinv : Involutive φ) {l } (r : Vert «w» → LocalRule)
    (h : Q v r v |>.Small l) :
    (∑ᶠ s : (v : Vert «w») → r v |>.state,
      if glue «w» φ hinv |>.Match <| LocalRule.messages r s then
        ∏ᶠ v, V r v wt F s v
      else 0)
    = ∑ y : Boundary φ l, ∏ i, V «w» i part (r ⟨i,·⟩) F y.get i := by
  have auxLemma  hinv 
    {l } s  (hsmall : Q d (s d).1 < J B l) (r : ℤ) :
    (if glue «w» φ hinv |>.Match s then r else 0) =
      ∑ y : Boundary ..,
        if Q i «w» i |>.G.Matched V «w» i stub F y.get i <| s ∘ inc «w» i
        then r else 0
  split
  rename_i hm
  obtain ⟨hi,hf⟩ := fee match_glue_iff mp hm
  let : Boundary φ l := (⟨_,hsmall <| embedStub «w» ·⟩)
  rw [Fintype.sum_eq_single this]
  exact (ite_eq_left ν i mk F hi i ν j Prod.ext rfl (congrArg Prod.fst <| hf mk i j).symm).symm
  exact μ z hz ite_eq_right ν h hz <| funext ν d Fin.ext (congrArg Prod.fst
      <| h d.1 |>.leg d.2).symm
  rename_i hm
  symm
  refine Finset.sum_eq_zero μ this _ ite_eq_right ν h hm J
  refine fee match_glue_iff mpr ⟨(h · |>.flip), ν d J⟩
  have leg e : (s ∘ embedStub «w») e = (↑ F this e, ↑ eK this) := h e.1 |>.leg e.2
  rw [leg, leg, hinv]
  rfl
  let (i : I) := Fintype.ofFinite V «w» i «V»
  let (v : Vert «w») := Fintype.ofFinite V r v state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [ν s auxLemma hinv G LocalRule.messages r s ν d h d.1 |>.fst ..]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro this _
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv <| Equiv.piCurry μ i v r ⟨i,v⟩ |>.state
  intro
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!

/-- Weight in a deck, factored over glued windows. -/
theorem deck_factor {D } (L : Deck b D) {φ : Stubs «k» → Stubs «k»} (hinv : Involutive φ)
    {x } (c : L.Cfg x) {f : Vert «w» → L.R} (hf : Multiset.tab f = c.rows)
    (hm : glue «w» φ hinv |>.Match <| onPorts L.sock f) {l } (h : Q v V L.rule F f v Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, V «w» i part (L.rule <| f ⟨i,·⟩) F y.get i :=
      L.weight_eq c hf hm ▸ factor «w» hinv _ h
end Window

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}
namespace Knit
variable (L : Knit b D) {x}

/-- Count terminal occurrences, regardless of their input bits. -/
def terms (m : Multiset L.R) := S i Multiset.count F some i F m.map L.terminal

theorem terms_zero m : L.terms m = 0 ↔ Local r m L.terminal r = none := by
  simp [terms]
  constructor
  intro h r hr
  cases he : L.terminal r with
  | none => rfl
  | some i => exact h i r hr he |>.elim
  intro h i r hr
  simp [h r hr]

theorem Valid.terms {L} {m : Multiset (L : Knit b D).«R»} : L.Valid x m → L.terms m = b := by
  intro h
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨«G»,hm⟩ := h.exists_match rfl
  suffices L.terms _ = ∑ _i : Fin b, 1 by simpa
  apply Finset.sum_congr rfl
  intro i _
  rw [Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  use ⟨μ a c Subtype.ext <| hu a a.2 |>.trans X hu c c.2 symm⟩
  exact .intro mk v hv
variable (m : Multiset «X»)

theorem terms_bind f :
    L.terms F m.bind f = (m.map (L.terms <| f ·)).sum := by
  obtain ⟨I,_,g,rfl⟩ := Multiset.exists_tab m
  simp only [terms, Multiset.map_bind, Multiset.count_bind, Multiset.map_tab, Multiset.sum_tab]
  rw [Finset.sum_comm]

theorem exposes_bind f :
    L.Exposes x F m.bind f ↔ Local i m L.Exposes x <| f i := by grind [Exposes, Multiset.mem_bind]

theorem mass_bind q (m : Multiset «X») f :
    L.mass q F m.bind f = (m.map (L.mass q <| f ·)).sum := by
  simp [mass, Multiset.map_bind]

theorem cost_bind f :
    L.cost F m.bind f = (m.map (L.cost <| f ·)).sum := by
  simp [cost, Multiset.map_bind]

theorem card_le_mass {q } (hq : OVal q) m : m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons  =>
    grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
end Knit
/-! ### Counting soups and tuples of soups -/
namespace Grammar
section
variable [Finite «X»]

theorem finite_card_list {f : Y → List «X»} (hf : Injective f)
    {n } (hn : Q y V f y length ≤ n) : Finite Y ∧ Nat.card Y ≤ u F Nat.card «X»^n := by
  let read y (i : Fin n) := (f y)[i.val]?
  have : Injective read
  intro y z h
  apply hf
  apply List.ext_getElem?
  intro i
  by_cases he : i < n
  exact congrFun h mk i he
  grind
  use Finite.of_injective _ this
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ this

theorem finite_card_soup {f : Y → Multiset «X»} (hf : Injective f)
    {n } (hn : Q y V f y card ≤ n) : Finite Y ∧ Nat.card Y ≤ u F Nat.card «X»^n := by
  apply finite_card_list <| (LeftInverse.injective (g := (↑·)) k by simp : Injective <|
    Multiset.toList ).comp hf
  intro y
  simpa using hn y
end

theorem read_list {a b : List «X»} {c d } : a.map some ++ none :: c = b.map some ++ none :: d → a
    = b ∧ c = d :=
  by
  intro h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons  =>
    cases b with
    | nil
    | cons  => grind
variable [Fintype I]

theorem card_lists [Finite «X»] {f : Y → I → List «X»} (hf : Injective f)
    {n } (hn : Q y S i X f y i length ≤ n) :
    Nat.card Y ≤ B F Nat.card «X» 2^ B n F Fintype.card I := by
  let enc (is : List I) y := is.flatMap ν i X f y i map some ++ [none]
  have read is y z (h : enc is y = enc is z) : Local i is f y i = f z i
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨h₁,h₂⟩ := read_list <| by simpa [enc] using h
    simpa using And.intro h₁ <| ih h₂
  rw [show Nat.card «X» + 2 = u w Nat.card Option «X» by simp]
  refine (finite_card_list (names y z h hf <| funext ν i by
    apply read _ y z h i
    simp : Injective <| enc Finset.univ.toList) ν y J).2
  simpa [enc, Finset.sum_add_distrib] using hn y

/-- Count tuples of soups with bounded total length. -/
theorem card_soups {«Z» : TyOn I} [Each Finite «Z»]
    {m } (hm : Q i Nat.card F «Z» i ≤ m) {f : Y → Each Multiset «Z»} (hf : Injective f)
    {n } (hn : Q y S i X f y i card ≤ n) : Nat.card Y ≤ B m 2^ B n F Fintype.card I := by
  let key i  := Finite.equivFin _ |>.toEmbedding.trans <| Fin.castLEEmb <| hm i
  simpa using card_lists (by
    intro y z h
    refine hf <| funext ν i Multiset.map_injective V key i injective J
    simpa using congrArg (fun l: List _ => T l w Multiset Fin m) <| congrFun h i: Injective μ y i
        (fee f map <| key i).toList) ν y by simpa using hn y
