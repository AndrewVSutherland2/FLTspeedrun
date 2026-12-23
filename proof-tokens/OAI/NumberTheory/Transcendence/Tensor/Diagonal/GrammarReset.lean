-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReplace

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function
variable {b D rate K «w» «Z» n}
/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit ..) (K «w» «Z» n : ℕ)  where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ K
  charge r (d : D) : |U.charge r d| ≤ «Z»
  records h : Nat.card {r // U.heat r ≤ h} ≤ eK  M u h «w»

theorem Well.card {U : Kit b D} (h : Well U K «w» «Z» n) : Nat.card U.R ≤ eK  M u K «w» :=
  le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r)
    μ _ _ congrArg Subtype.val) <| h.records K

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) («w» «Z» n : ℕ)  where
  size {x } (c : L.Cfg x) : c.rows.card ≤ n
  heat r : L.heat r ≤ K
  charge r d : |L.charge r d| ≤ «Z»
  vocabulary : B F Nat.card L.R 2^K ≤ eK «w»
  small r : L.rule r |>.Small <| u K*M 2 «w»
  clean r (h : L.heat r = 0) : L.rule r |>.Small <| 2*«w»
  states r : Nat.card V L.rule r state ≤ eK  M u F L.heat r «w»

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n «Z» d : ℕ)  :=
  let label := u n * M 2 (u K * u M 2 «Z»^d) * (B B n n  2^1000 * B n 2^e)
  (label * M label 4^4 + 2)^K

section
variable [NeZero b] {U : Kit b D}
structure Reset (U : Kit b D) rate K «w» «Z» n where
  well : Well U K «w» «Z» n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send r p :
    max (send r p).1 (send r p).2 < eK  M u K M 2 «w»
  max_clean r (h : U.heat r = 0) p :
    max (send r p).1 (send r p).2 < eK  M 2 «w»

namespace Reset
variable (p : Reset U rate K «w» «Z» n)
/-- Structural data retained from the record. -/
abbrev Profile b (D : Type) (K «Z» : ℕ) :=
  Option F Fin b × Bool × Fin u K × (D → Finset.Icc (- T «Z» ℤ) «Z»)
def profile (r : U.R) : Profile b D K «Z» :=
  (U.terminal r, U.bit r, mk _ Nat.lt_succ_of_le <| p.well.heat r, (⟨_, Finset.mem_Icc.mpr
      <| abs_le.mp <| p.well.charge r ·⟩))

abbrev Label := Profile b D K «Z» × p.cert.alphabet × p.sep.alphabet
def test (e : Env p.Label)  :=
  p.cert.test (e.map ν l (l.1.1,l.2.1)) ∧
  p.sep.test (e.map ν l (p.cert.name l.2.1,l.2.2))

abbrev Tile := {e // p.test e}
section
variable (r : p.Tile)
abbrev data := r.1.self.1
def terminal r := p.data r |>.1
def name := p.cert.name r.1.self.2.1
def part := p.sep.key r.1.self.2.2
abbrev sock := r.1.sock
end
def rule (r : p.Tile) : LocalRule where
  state := {s  // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1

variable {«V»}
section
variable {«G» : Map «V»} {f } (hm : G.Match <| onPorts p.sock f)
def realize v :=
  Map.match_env (e := (f · |>.1)).mp hm v
def pass v := p.realize hm v ▸ (f v).2
end
section
variable [Finite «V»]
theorem sound (hne : Nonempty «V») {«G» } {f : «V» → p.Tile}
    (hm : G.Match <| onPorts p.sock f) (hr : (Multiset.tab f |>.map p.terminal).count F some 0
        ≤ 1) :
    (Injective G onPorts p.sock f ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut «G» (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card «V» ≤ n := by
  let t := p.terminal ∘ f
  let c v := (f v).1.self.2.1
  have hc v  := p.pass hm v |>.1
  obtain ⟨v,hv⟩ := p.cert.rooted «G» t c hc <| Classical.choice hne
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound «G» t
    ⟨v,hv,μ «u» hu congrArg Subtype.val <| hr.1 ⟨«u»,hu⟩ mk v hv⟩ c hc
  use mk J hp, hi, p.sep.cut «G» _ hi _ (p.pass hm · |>.2)
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi <| congrArg (p.cert.name ·.1.2.1) he) <| congrArg (·.2) he

theorem unique_lift {«G» : Map «V»} (a : «V» → Profile ..) : G.Panel (a · |>.1) →
    Nat.card «V» ≤ n → ∃! f , (Q v a v = p.data F f v) ∧ G.Match G onPorts p.sock f :=
  by
  intro hp hs
  let t v := a v |>.1
  obtain ⟨c,hc,uc⟩ := p.cert.valid «G» t hs hp
  obtain ⟨s,hcert,us⟩ := p.sep.valid «G» _ (p.cert.sound «G» t F hp.each 0 c hc).2.1
  let l v  := (a v,c v,s v)
  use ν v receipt G G.env l v F hc v hcert v, ⟨k rfl, G.match_env_of l⟩
  rintro f ⟨ha,hm⟩
  have he  := uc _ ν v by
    unfold t
    rw [funext ha]
    exact p.pass hm v |>.1
  exact funext ν v Subtype.ext <| p.realize hm v |>.trans <| by rw [(funext ν v Prod.ext
    V ha v symm <| Prod.ext G congrFun he v <| congrFun (us _ ν v by
    rw [← he]
    exact p.pass hm v |>.2) v : (ν v (f v).1.self) = l)]
end

variable [Finite D]
def deck : CutDeck b D rate K where
  «R» := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => p.sound hne hm hr |>.1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer «k» := p.sep.key «k».1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound F hv.nonempty rfl hm hv.roots.le
    constructor
    assumption
    assumption

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (·.2.1) r.2.2
  charge r := congrArg (μ a d a.2.2.2 d |>.1) r.2.2
  heat r := congrArg (·.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro «V» _ «G» f hv hm
    have hs := p.well.size mk _ hv
    simp at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    use (⟨_, _, ha ·⟩), ⟨k rfl,
      p.deck.toDeck.match_full.mpr mk ht SameMatches.match_iff p.same |>.mp hm⟩
    rintro g ⟨hf,hg⟩
    have  := hu _ ⟨
      by
        intro v
        rw [comp_apply, ← hf]; exact (g v).2.2,
      p.deck.toDeck.match_full.mp hg |>.1⟩
    subst t
    funext v
    exact congrArg F Sigma.mk _ <| Subtype.ext <| hf v

theorem deck_heat r : p.deck.heat r ≤ K := Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states r : Nat.card V p.deck.rule r state ≤ eK  M u F p.deck.heat r «w» := by
  apply le_trans _ <| p.well.records _
  apply Nat.card_le_card_of_injective ν s mk s.1 p.proj.heat ⟨r,s⟩ |>.le
  intro _ _ h
  have e := congrArg Subtype.val h
  exact Subtype.ext e

theorem ready {e } (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ B n 2^e)
    (hc : overhead K e n «Z» F Nat.card D ≤ eK «w») : Ready p.deck «w» «Z» n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨«G»,hm⟩ := hv.exists_match rfl
    simpa  using (p.sound F hv.nonempty rfl hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr <| Finset.mem_Icc.mp ((p.data r).2.2.2 d).2
  vocabulary := (by
    let localVal := u M 2 «Z»
    let maxLabel :=
      u n * M 2 (u K * localVal^Nat.card D) *
        (B B n n  2^1000 * B n 2^e)
    have lab : Nat.card p.Label ≤ maxLabel
    unfold Label  maxLabel
    simp only [Nat.card_prod, show Nat.card w Option Fin b = u b by simp,
      Nat.card_fin, Nat.card_fun, (by
    grind [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]: Nat.card G Finset.Icc
        (- T «Z» ℤ) «Z» = localVal),
      show Nat.card Bool = 2 by simp]
    gcongr
    apply p.cert.card.trans
    gcongr
    change _ ≤ (maxLabel * M maxLabel 4^4 + 2)^K
    have r : Nat.card p.deck.R ≤ Nat.card _ :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Env.card] at r
    gcongr
    apply r.trans
    gcongr : B F Nat.card p.deck.R 2^K ≤ overhead K e n «Z» F Nat.card D).trans hc
  states := p.states
  small r := ⟨p.states r |>.trans <| by
        have := p.deck_heat r
        apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul (by omega) <| by omega
        decide,
    μ s i le_max_left .. |>.trans_lt <| p.max_send ..,
    μ s i le_max_right .. |>.trans_lt <| p.max_send ..,
    p.deck.cheap r⟩
  clean r h := ⟨p.states r |>.trans <| h ▸ Nat.pow_le_pow_right (by decide) (by omega),
    μ s i le_max_left .. |>.trans_lt <| p.max_clean s.1 (p.proj.heat ⟨r,s⟩ |>.trans h) i,
    μ s i le_max_right .. |>.trans_lt <| p.max_clean s.1 (p.proj.heat ⟨r,s⟩ |>.trans h) i,
    p.deck.cheap r⟩
end Reset
end

/-- Reset a well-bounded kit into a cut-ready deck. -/
theorem reset [Finite D] [HasPanelCert] {U } (h : Well U K «w» «Z» n)
    (hw : 4 ≤ «w») (hb : b ≤ n) {e } (sep : SepScheme n rate K) : Nat.card sep.alphabet ≤ B n 2^e →
        overhead K e n «Z» F Nat.card D ≤ eK «w» → ∃ L : CutDeck b D rate K, Nonempty
        F L.full.Refines U ∧ Ready L «w» «Z» n :=
  by
  intro hsep hc
  have : NeZero b := .«mk» U.pos.ne'
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock _
  let p : Reset .. := .«mk» h cert sep send hs (by
        intro r i
        refine h₁ .. |>.trans_le <| Nat.mul_le_mul_right _ h.card |>.trans J
        rw [show 16 = eK 4 by decide, ← pow_add]
        apply Nat.pow_le_pow_right <| by decide
        grind) <| by
        intro r hr i
        refine h₂ r hr.le i |>.trans_le <| X Nat.mul_le_mul_right _ F h.records 0 trans J
        rw [show 8 = eK 3 by decide, ← pow_add]
        apply Nat.pow_le_pow_right
        decide
        omega
  use p.deck
  constructor
  exact .intro p.refines
  exact p.ready hb hsep hc

/-! ## Initialization -/

/-- A sigma counting helper (e.g., full record count). -/
theorem card_semidirect {«X» : Type} [Finite «X»] {Y : «X» → Type} [Q i Finite <| Y i]
    {m n } : Nat.card «X» ≤ m → (Q i Nat.card F Y i ≤ n) → Nat.card F Sigma Y ≤ m * n := by
  intro hm hn
  let := Fintype.ofFinite «X»
  rw [Nat.card_sigma]
  calc
    _ ≤ S _i n := Finset.sum_le_sum μ i _ hn i
    _ ≤ _ := by simpa  using Nat.mul_le_mul_right n hm

namespace Init
variable («S» : Slab b)
def socket : S.V → Port → Socket F Dart S.V := μ v i ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match <| onPorts F socket «S» id := by
  intro
  simp [socket, onPorts]

theorem socket_inj : Injective <| onPorts F socket «S» id := μ _ _ congrArg Prod.fst
theorem canonical r {m } : m ≠ 0 → Bal F socket «S» m → (m.map S.terminal).count F some r ≤ 1 → m
    = Multiset.tab id :=
  by
  intro hne hm hr
  classical
  have uniform «u» v  := by
    have inj {x i } y j (e : socket .. = socket «S» ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact S.panel.preconn «u» v |>.const (m.count ·) ν d hm.count_eq inj inj <| socket_match ..
  obtain ⟨«w»,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  rw [Multiset.ext]
  simp [le_antisymm
    (le_trans (uniform ..).le <| by
    rw [Multiset.count_map] at hr
    simpa [hv] using le_trans G Multiset.count_le_card v _ hr)
    <| le_trans F Multiset.count_pos.mpr hw (uniform ..).le, Multiset.count_tab]

abbrev «R» := (v : S.V) × V S.rule v state
def sock (r : «R» «S») i := Socket.pair W socket «S» r.1 i <| S.rule r.1 |>.msg r.2 i

variable {«V»}
theorem canonical_of [Finite «V»] (hne : Nonempty «V») r {«G» : Map «V»} {f }
    (hm : G.Match <| onPorts F sock «S» f)
    (hr : (Multiset.tab f |>.map ν r S.terminal r.1).count F some r ≤ 1) :
    V Multiset.tab f map Sigma.fst = Multiset.tab id := by
  simp
  apply canonical «S» r
  simpa [← Multiset.card_eq_zero] using Nat.card_pos.ne'
  exact bal_tab.mpr mk «G» ν d (Socket.pair_swap.mp <| hm d).1
  simpa using hr

variable (hb : OVal b) {n «u» : ℕ} (hs : S.Small n «u»)
def kit : Kit b Unit where
  «R» := «R» «S»
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock «S»
  pos := hb
  sound := by
    intro «V» _ hne «G» f hm hr
    have h := canonical_of «S» hne _ hm hr
    simp at h
    obtain ⟨hi,hp⟩ := socket_match «S» |>.transfer (ν d (Socket.pair_swap.mp <| hm d).1) h.symm
      F socket_inj «S» S.panel
    constructor
    exact names _ _ e hi <| congrArg (ν p (p.1.1,p.2.1)) e
    assumption
  charge _ := 0
  heat _ := 0
  wt r := S.rule r.1 |>.wt r.2
  cheap r := hs.small r.1 |>.wt r.2

section
variable {x } (c : (kit «S» hb hs).Cfg x)
theorem rows_map :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  exact canonical_of «S» F hv.nonempty rfl _ hm hv.roots.le

abbrev Assignment := (v : S.V) → S.rule v |>.state
abbrev tile : Assignment «S» → S.V → «R» «S» := μ a v mk v a v
def Good (x : Fin b → Bool) (a : Assignment «S»)  :=
  S.G.Match G LocalRule.messages S.rule a ∧
    R v i S.terminal v = some i → S.bit v F a v = x i

theorem value x :
    S.value x = ∑ c : (kit ..).Cfg x, (kit «S» hb hs).weight c.rows := by
  have auxLemma x a :
    Good «S» x a ↔ (kit «S» hb hs).Valid x F Multiset.tab G tile «S» a
  constructor
  rintro ⟨hm,hx⟩
  refine ⟨bal_tab.mpr ⟨S.G,(Socket.pair_swap.mpr ⟨socket_match ..,hm ·⟩)⟩,
    J, Knit.exposes_tab.mpr hx⟩
  exact Knit.roots_eq_of_panel  S.panel
  intro hv
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  have pm : G.Match <| onPorts _ id := ν d (Socket.pair_swap.mp <| hm d).1
  obtain rfl := pm.unique F socket_match «S» <| socket_inj «S»
  use ν d (Socket.pair_swap.mp <| hm d).2, Knit.exposes_tab.mp hv.exposes
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite <| Assignment «S»
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans S a if Good «S» x a then ∏ᶠ v, V S.rule v wt F a v else 0
  congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good «S» x) _ <| by simp]
  let f (a : {a // Good «S» x a}) : kit .. |>.Cfg x := mk _ auxLemma .. |>.mp a.2
  apply Fintype.sum_equiv <| Equiv.ofBijective f <| by
    constructor
    intro a c h
    exact Subtype.ext <| funext ν v eq_of_heq (Sigma.mk.inj <| congrFun (Multiset.tab_ext
      injective_id (p := Sigma.fst)
        (k rfl) (k rfl) <| congrArg Knit.Cfg.rows h) v).2
    intro c
    obtain ⟨g,hg,h⟩ := Multiset.exists_tab_of_map_eq <| rows_map ..
    obtain ⟨a,rfl⟩ := Deck.sigma_decompose g h
    have ha  := hg
    use mk a auxLemma .. |>.mpr <| ha.symm ▸ c.valid, Knit.Cfg.ext ha
  intro
  erw [Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl

theorem size : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map .., Multiset.card_tab]
  exact hs.size
end

theorem well (h : n * eK «u» ≤ eK «w») : Well W kit «S» hb hs K «w» «Z» n where
  size := size «S» hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |0| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card _ := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * eK «u» := card_semidirect hs.size (hs.small · |>.card)
      _ ≤ eK «w» := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) <| Nat.le_mul_of_pos_left _ <| by omega

def gate : CostGate Unit := receipt G Function.const _ 1 G Function.const _ 0 ()
end Init

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : Q i Fin F b i → Bool}
section
variable {L : Q i Knit _ D}
def volume (q : ℕ) (c : Q i L i |>.Cfg <| x i)  :=
  S i V L i mass q V c i rows
def bill (c : Q i L i |>.Cfg <| x i)  := S i V L i cost V c i rows
theorem size_le_volume {q } (hq : OVal q) (c : Q i L i |>.Cfg <| x i) :
    S i (c i).rows.card ≤ volume q c := Finset.sum_le_sum μ _ _ Knit.card_le_mass _ hq _
end

section
variable {U L : Q i Knit F b i D} (p : Q i V U i Proj F L i)
theorem volume_proj q («u» : Q i U i |>.Cfg <| x i) :
    volume q (ν i p i |>.cfg <| «u» i) = volume q «u» := by simp [volume]
theorem bill_proj («u» : Q i U i |>.Cfg <| x i) :
    bill (ν i p i |>.cfg <| «u» i) = bill «u» := by simp [bill]
end

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def Budgeted (U : Q i Kit F b i D) («G» : CostGate D) (x : Q i Fin F b i → Bool) (j : ℤ)
    (q N : ℕ) («P» : ℤ → Prop)  :=
  ∀ c : Q i U i |>.Cfg <| x i, G.Accept j F bill c →
    volume q c ≤ N ∧ «P» G G.exponent j F bill c

variable {«G» : CostGate D} {j q N «P»}
theorem Budgeted.of_proj {U L}: Budgeted L «G» x j q N «P» → (Q i U i |>.toKnit.Proj V L i toKnit) →
    Budgeted U «G» x j q N «P» :=
  by
  intro h p
  intro
  rw [← volume_proj p, ← bill_proj p]
  exact h _

/-- The volume upper bound at a structural configuration of nonzero weight. -/
theorem Budgeted.on_deck {L : Q i Deck ..}
    (h: Budgeted (L · |>.full) «G» x j q N «P») (c: Q i L i |>.Cfg <| x i): G G.Accept j F bill c →
        ∏ i,V L i weight F c i ≠ 0 → volume q c ≤ N :=
  by
  intro hc hw
  rw [Finset.prod_ne_zero_iff] at hw
  choose «u» hu using ν i L i |>.lift_weight <| hw i <| Finset.mem_univ _
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact h «u» hc |>.1

namespace Init
variable {«u»} («S» : Q i Slab F b i) (hb : Q i OVal b i)
    (hs : Q i V «S» i Small n «u»)

theorem bundle : j ≤ 0 → bundleValue (ν i kit _ F hb i <| hs i) gate x j =
      eK j * ∏ i, V «S» i value F x i := by
  intro hj
  classical
  have ha : gate.Accept j 0
  intro
  simpa [gate]
  have free i m :
      (kit _ F hb i <| hs i).cost m = 0
  change Multiset <| «R» _ at m
  simp [Knit.cost, kit]
  simp only [bundleValue, free, Finset.sum_const_zero, ha, reduceIte]
  simp_rw [ν i value _ F hb i <| hs i]
  simp [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum, CostGate.exponent]

theorem budgeted : (S i b i) * n ≤ N → (Q e «P» e) → Budgeted (ν i kit _ F hb i
    <| hs i) gate x j q N «P» :=
  by
  intro h hP c _
  use le_trans J h, hP _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum μ i _ le_trans J <| Nat.le_mul_of_pos_left _ <| hb i
  apply le_trans _ <| size _ _ _ <| c i
  simp [Knit.mass, kit]
end Init

/-- Count configurations under a volume cap. -/
theorem Ready.count {L : Q i CutDeck _ D rate K} (h : Q i Ready F L i «w» «Z» n)
    (hq : OVal q) (hK : OVal K) (hw : OVal «w») (hN : S i b i ≤ N)
    (A: Finset <| Q i L i |>.Cfg <| x i) (hA: Local c A volume q c ≤ N): A.card
        ≤ eK M M 2 «w» N:= by
  have hc i  := Nat.le_sub_of_add_le <| Nat.le_self_pow hK.ne' _ |>.trans V h i vocabulary
  have count := card_soups hc

    (names _ _ e Subtype.ext <| funext (Knit.Cfg.ext <| congrFun e ·))
    ν c size_le_volume hq c.1 |>.trans <| hA _ c.2
  have hI  :=
    (show Fintype.card I ≤ S i b i by
      simpa using Finset.sum_le_sum (s := Finset.univ) μ i _ show 1 ≤ b i from V L i pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel <| Nat.le_self_pow hw.ne' _, ← pow_mul] at count
  refine count.trans <| Nat.pow_le_pow_right (by decide) J
  rw [mul_comm 2 «w», mul_assoc, two_mul]
  gcongr

theorem Well.tiny {b } {U : Kit b D} (h : Well U K «w» «Z» n)
    {width height } (hr : u K*«w» ≤ width) (hz : «Z» ≤ eK height) :
    Tiny U width height where
  records := h.card.trans <| Nat.pow_le_pow_right (by decide) hr
  charge r d := h.charge .. |>.trans <| by exact_mod_cast hz
