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
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit ..) (K w Z n : ℕ)  where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ K
  charge r (d : D) : |U.charge r d| ≤ Z
  records h : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

theorem Well.card {U : Kit b D} (h : Well U K w Z n) : Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    fun _ _ => congrArg Subtype.val) <| h.records K

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) (w Z n : ℕ)  where
  size {x } (c : L.Cfg x) : c.rows.card ≤ n
  heat r : L.heat r ≤ K
  charge r d : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small r : (L.rule r).Small <| (K+1)*(2*w)
  clean r (h : L.heat r = 0) : (L.rule r).Small <| 2*w
  states r : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n Z d : ℕ)  :=
  let label := (n+1) * (2 * ((K+1) * (2*Z+1)^d)) * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K

section
variable [NeZero b] {U : Kit b D}
structure Reset (U : Kit b D) rate K w Z n where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send r p :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean r (h : U.heat r = 0) p :
    max (send r p).1 (send r p).2 < 2^(2*w)

namespace Reset
variable (p : Reset U rate K w Z n)
/-- Structural data retained from the record. -/
abbrev Profile b (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → Finset.Icc (-(Z:ℤ)) Z)
def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le <| p.well.heat r⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr <| abs_le.mp <| p.well.charge r d⟩)

abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
def test (e : Env p.Label)  :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))

abbrev Tile := {e // p.test e}
abbrev data (r : p.Tile)  := r.1.self.1
def terminal r := (p.data r).1
def name (r : p.Tile) := p.cert.name r.1.self.2.1
def part (r : p.Tile) := p.sep.key r.1.self.2.2
abbrev sock (r : p.Tile) := r.1.sock
def rule (r : p.Tile) : LocalRule where
  state := {s  // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1

variable {V : Type}
theorem realize {G : Map V} {f } (hm : G.Match <| onPorts p.sock f) v :
    (f v).1 = G.env (fun u => (f u).1.self) v := Map.match_env (e := fun u => (f u).1).mp hm v
theorem pass {G : Map V} {f } (hm : G.Match <| onPorts p.sock f) v :
    p.test <| G.env (fun u => (f u).1.self) v := p.realize hm v ▸ (f v).2
theorem sound [Finite V] (hne : Nonempty V) {G } {f : V → p.Tile}
    (hm : G.Match <| onPorts p.sock f) (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c v := (f v).1.self.2.1
  have hc v  := (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc <| Classical.choice hne
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val <| hr.1 ⟨u,hu⟩ ⟨v,hv⟩⟩ c hc
  use ⟨?_,hp⟩, hi, p.sep.cut G _ hi _ fun u => (p.pass hm u).2
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi <| congrArg (fun a => p.cert.name a.1.2.1) he) <| congrArg (fun a  => a.2) he

theorem unique_lift [Finite V] {G : Map V} (a : V → Profile ..)
    (hp : G.Panel fun v => (a v).1) (hs : Nat.card V ≤ n) :
    ∃! f , (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t v := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ (p.cert.sound G t (hp.each 0) c hc).2.1
  let l v  := (a v,c v,s v)
  use fun v => ⟨G.env l v,hc v,hcert v⟩, ⟨fun _ => rfl, G.match_env_of l⟩
  rintro f ⟨ha,hm⟩
  have he  := uc _ fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1
  exact funext fun v => Subtype.ext <| (p.realize hm v).trans <| by rw [(funext fun v => Prod.ext
    (ha v).symm <| Prod.ext (congrFun he v) <| congrFun (us _ fun v => by
    rw [← he]
    exact (p.pass hm v).2) v : (fun v => (f v).1.self) = l)]

variable [Finite D]
def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    constructor
    assumption
    assumption

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    simp at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    use fun v => ⟨_, _, ha v⟩, ⟨fun _ => rfl,
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩
    rintro g ⟨hf,hg⟩
    have  := hu _ ⟨
      fun v => by rw [comp_apply, ← hf]; exact (g v).2.2,
      (p.deck.toDeck.match_full.mp hg).1⟩
    subst t
    funext v
    exact congrArg (Sigma.mk _) <| Subtype.ext <| hf v

theorem deck_heat r : p.deck.heat r ≤ K := Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states r : Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  apply le_trans _ <| p.well.records _
  apply Nat.card_le_card_of_injective fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩
  intro _ _ h
  have e := congrArg Subtype.val h
  exact Subtype.ext e

theorem footprint {e } (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have lab : Nat.card p.Label ≤ maxLabel
  unfold Label  maxLabel
  simp only [Nat.card_prod, show Nat.card (Option <| Fin b) = b+1 by simp,
    Nat.card_fin, Nat.card_fun, (by
  grind [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc] : Nat.card (Finset.Icc (-(Z:ℤ))
    Z) = 2*Z+1),
    show Nat.card Bool = 2 by simp]
  gcongr
  apply p.cert.card.trans
  gcongr
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card _ :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  apply r.trans
  gcongr

theorem ready {e } (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    simpa  using (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr <| Finset.mem_Icc.mp ((p.data r).2.2.2 d).2
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := ⟨(p.states r).trans <| by
        have := p.deck_heat r
        apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul (by omega) <| by omega
        decide,
    fun s i => (le_max_left ..).trans_lt <| p.max_send ..,
    fun s i => (le_max_right ..).trans_lt <| p.max_send ..,
    p.deck.cheap r⟩
  clean r h := ⟨(p.states r).trans <| h ▸ Nat.pow_le_pow_right (by decide) (by omega),
    fun s i => (le_max_left ..).trans_lt <| p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i,
    fun s i => (le_max_right ..).trans_lt <| p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i,
    p.deck.cheap r⟩
end Reset
end

/-- Reset a well-bounded kit into a cut-ready deck. -/
theorem reset [Finite D] [HasPanelCert] {U } (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e } (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e) (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := .mk U.pos.ne'
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock _
  let p : Reset .. := .mk h cert sep send hs (by
        intro r i
        refine (h₁ ..).trans_le <| (Nat.mul_le_mul_right _ h.card).trans ?_
        rw [show 16 = 2^4 by decide, ← pow_add]
        apply Nat.pow_le_pow_right <| by decide
        grind) <| by
        intro r hr i
        refine (h₂ r hr.le i).trans_le <| (Nat.mul_le_mul_right _ <| h.records 0).trans ?_
        rw [show 8 = 2^3 by decide, ← pow_add]
        apply Nat.pow_le_pow_right
        decide
        omega
  use p.deck
  constructor
  exact .intro p.refines
  exact p.ready hb hsep hc

/-! ## Initialization -/

/-- A sigma counting helper (e.g., full record count). -/
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite <| Y i]
    {m n } (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i , n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa  using Nat.mul_le_mul_right n hm

namespace Init
variable (S : Slab b)
def socket (v : S.V) (i : Port) : Socket <| Dart S.V := ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match <| onPorts (socket S) id := by
  intro 
  simp [socket, onPorts]

theorem socket_inj : Injective <| onPorts (socket S) id := fun _ _ => congrArg Prod.fst
theorem canonical r {m } (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) : m = Multiset.tab id := by
  classical
  have uniform u v  := by
    have inj {x } {i } y j (e : socket .. = socket S ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact (S.panel.preconn u v).const (m.count ·) fun d => hm.count_eq inj inj <| socket_match ..
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  rw [Multiset.ext]
  simp [le_antisymm
    (le_trans (uniform ..).le <| by
    rw [Multiset.count_map] at hr
    simpa [hv] using le_trans (Multiset.count_le_card v _) hr)
    <| le_trans (Multiset.count_pos.mpr hw) (uniform ..).le, Multiset.count_tab]

abbrev R := (v : S.V) × (S.rule v).state
def sock (r : R S) i := Socket.pair (socket S r.1 i) <| (S.rule r.1).msg r.2 i

variable {V : Type}
theorem canonical_of [Finite V] (hne : Nonempty V) r {G : Map V} {f }
    (hm : G.Match <| onPorts (sock S) f)
    (hr : ((Multiset.tab f).map fun r => S.terminal r.1).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  simp
  apply canonical S r
  simpa [← Multiset.card_eq_zero] using Nat.card_pos.ne'
  exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp <| hm d).1⟩
  simpa using hr

variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)
def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne _ hm hr
    simp at h
    obtain ⟨hi,hp⟩ := (socket_match S).transfer (fun d => (Socket.pair_swap.mp <| hm d).1) h.symm 
      (socket_inj S) S.panel
    constructor
    exact fun _ _ e => hi <| congrArg (fun p  => (p.1.1,p.2.1)) e
    assumption
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2

theorem rows_map {x } (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) _ hm hv.roots.le

abbrev Assignment := (v : S.V) → (S.rule v).state
abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
def Good (x : Fin b → Bool) (a : Assignment S)  :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i

theorem good_iff x a :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab <| tile S a) := by
  constructor
  rintro ⟨hm,hx⟩
  refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match ..,hm d⟩⟩,
    ?_, Knit.exposes_tab.mpr hx⟩
  exact Knit.roots_eq_of_panel  S.panel
  intro hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have pm : G.Match <| onPorts _ id := fun d => (Socket.pair_swap.mp <| hm d).1
  obtain rfl := pm.unique (socket_match S) <| socket_inj S
  use fun d => (Socket.pair_swap.mp <| hm d).2, Knit.exposes_tab.mp hv.exposes

theorem value x :
    S.value x = ∑ c : (kit ..).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite <| Assignment S
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a ,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ <| by simp]
  let f (a : {a // Good S x a}) : (kit ..).Cfg x := ⟨_, (good_iff S hb hs ..).mp a.2⟩
  apply Fintype.sum_equiv <| Equiv.ofBijective f <| by
    constructor
    intro a c h
    exact Subtype.ext <| funext fun v => eq_of_heq (Sigma.mk.inj <| congrFun (Multiset.tab_ext
      injective_id (p := Sigma.fst)
        (fun _ => rfl) (fun _ => rfl) <| congrArg Knit.Cfg.rows h) v).2
    intro c
    obtain ⟨g,hg,h⟩ := Multiset.exists_tab_of_map_eq <| rows_map ..
    obtain ⟨a,rfl⟩ := Deck.sigma_decompose g h
    have ha  := hg
    use ⟨a,(good_iff S hb hs ..).mpr <| ha.symm ▸ c.valid⟩, Knit.Cfg.ext ha
  intro 
  erw [Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl

theorem size {x } (c : (kit S hb hs).Cfg x) : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map .., Multiset.card_tab]
  exact hs.size

theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |0| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card _ := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size fun v => (hs.small v).card
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) <| Nat.le_mul_of_pos_left _ <| by omega

def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩
end Init

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
def volume {L : ∀ i, Knit _ D} (q : ℕ) (c : ∀ i, (L i).Cfg <| x i)  :=
  ∑ i, (L i).mass q (c i).rows
def bill {L : ∀ i, Knit _ D} (c : ∀ i, (L i).Cfg <| x i)  := ∑ i, (L i).cost (c i).rows
theorem size_le_volume {L : ∀ i, Knit _ D} {q } (hq : 0 < q) (c : ∀ i, (L i).Cfg <| x i) :
    ∑ i, (c i).rows.card ≤ volume q c := Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _

section
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
theorem volume_proj q (u : ∀ i, (U i).Cfg <| x i) :
    volume q (fun i => (p i).cfg <| u i) = volume q u := by simp [volume]
theorem bill_proj (u : ∀ i, (U i).Cfg <| x i) :
    bill (fun i => (p i).cfg <| u i) = bill u := by simp [bill]
end

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop)  :=
  ∀ c : ∀ i, (U i).Cfg <| x i, G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j <| bill c)

variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}
theorem Budgeted.of_proj {U L } (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) : Budgeted U G x j q N P := by
  intro 
  rw [← volume_proj p, ← bill_proj p]
  exact h _

/-- The volume upper bound at a structural configuration of nonzero weight. -/
theorem Budgeted.on_deck {L : ∀ i, Deck ..}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg <| x i)
    (hc : G.Accept j <| bill c) (hw : ∏ i, (L i).weight (c i) ≠ 0) : volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight <| hw i <| Finset.mem_univ _
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1

namespace Init
variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)

theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit _ (hb i) <| hs i) gate x j =
      2^j * ∏ i, (S i).value (x i) := by
  classical
  have ha : gate.Accept j 0
  intro 
  simpa [gate] 
  have free i m :
      (kit _ (hb i) <| hs i).cost m = 0
  change Multiset <| R _ at m
  simp [Knit.cost, kit]
  simp only [bundleValue, free, Finset.sum_const_zero, ha, reduceIte]
  simp_rw [fun i => value _ (hb i) <| hs i]
  simp [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum, CostGate.exponent]

theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit _ (hb i) <| hs i) gate x j q N P := by
  intro c _
  use le_trans ?_ h, hP _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ <| Nat.le_mul_of_pos_left _ <| hb i
  apply le_trans _ <| size _ _ _ <| c i
  simp [Knit.mass, kit]
end Init

/-- Count configurations under a volume cap. -/
theorem Ready.count {L : ∀ i, CutDeck _ D rate K} (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : ∑ i, b i ≤ N)
    (A : Finset <| ∀ i, (L i).Cfg <| x i) (hA : ∀ c ∈ A, volume q c ≤ N) : A.card ≤ 2^(2*w*N) := by
  have hc i  := Nat.le_sub_of_add_le <| (Nat.le_self_pow hK.ne' _).trans (h i).vocabulary
  have count := card_soups hc
    
    (fun _ _ e => Subtype.ext <| funext fun i => Knit.Cfg.ext <| congrFun e i)
    fun c => (size_le_volume hq c.1).trans <| hA _ c.2
  have hI  :=
    (show Fintype.card I ≤ ∑ i, b i by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        show 1 ≤ b i from (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel <| Nat.le_self_pow hw.ne' _, ← pow_mul] at count
  refine count.trans <| Nat.pow_le_pow_right (by decide) ?_
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr

theorem Well.tiny {b } {U : Kit b D} (h : Well U K w Z n)
    {width height } (hr : (K+1)*w ≤ width) (hz : Z ≤ 2^height) :
    Tiny U width height where
  records := h.card.trans <| Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge ..).trans <| by exact_mod_cast hz
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
