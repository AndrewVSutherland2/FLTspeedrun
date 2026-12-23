-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarProject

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

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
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
  have hi' : Injective <| onPorts sock f ∘ onDart e
  apply hi.comp
  rintro ⟨⟩ ⟨⟩ h
  simpa  using h
  exact hg.unique F hf.rename e.symm hi' ▸ mk hi' hp.rename e.symm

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
    invFun i := mk (i.1,p) by simp [onPorts, i.2]
    left_inv d := Subtype.ext <| Prod.ext rfl (hx _ _ d.2).2.symm
    right_inv _ := rfl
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
variable {«k» : I → ℕ}
open Map (embedDart)
section
variable {n } («w» : Window b n)
def Inside (s : Dart w.V → Socket K)  :=
  ∀ d ∉ Set.range w.stub , s F w.G.flip d = V s d swap

theorem flip_out {d } : d ∉ Set.range w.stub →
    w.G.flip d ∉ Set.range w.stub :=
  fun hd mk s h => hd mk s by
      simpa [w.fixed] using congrArg w.G.flip h
end

/-- Type of stubs, given family of window arities. -/
abbrev Stubs («k» : I → ℕ) := (i : I) × Fin F «k» i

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
  use names _ _ h embedStub_injective «w» <| congrArg Subtype.val h
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := hp i (v,p') |>.mp h
  use .«mk» i s, Subtype.ext <| congrArg (embedDart («V» := («w» · |>.«V»)) i) he

theorem inBal_boundary [Finite I] {s : Dart F Vert «w» → Socket K}
    (p : Socket K → Prop) (hp : Q «k» p k.swap ↔ p «k»)
    (h : R i d p F s G embedDart i d ↔ d ∈ Set.range V «w» i stub) (hb : InBal <| Multiset.tab s) :
    InBal <| Multiset.tab <| s ∘ embedStub «w» := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective «w» (p := p ∘ s) h
  convert bdy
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
  simpa [flip_other _ _ _ _ _ hd] using hi i d hd
end Window

namespace Grammar.Zipper
open Window
variable {«T» : Type} {«k» : «T» → ℕ} («w» : Q t Window b F «k» t)
  (edge : Q t Fin F «k» t → Socket K)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def rows (t : «T») : Multiset <| Vert «w» := Multiset.tab <| Sigma.mk t
abbrev Key (K : Type) := Dart F Vert «w» ⊕ K
def external (s : Socket K) : Socket <| Key «w» K := (.inr s.1, .inr s.2)
theorem external_injective : Injective <| external «w» (K := K) := by simp [Injective, external]

open Classical in
def socket t (d : Dart V «w» t «V»)  :=
  if h : d ∈ Set.range V «w» t stub then
    external «w» <| edge t h.choose
  else
    (.inl <| inc «w» t d, .inl <| inc «w» t <| «w» t |>.G.flip d)

def sock (r : Vert «w») (p : Port)  := socket «w» edge r.1 (r.2,p)
theorem socket_stub t i :
    socket «w» edge t («w» t |>.stub i) = external «w» G edge t i := by
  have h : V «w» t stub i ∈ Set.range _ := .intro _ rfl
  rw [socket, dite_eq_left h, «w» t |>.inj h.choose_spec]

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

section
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
  have auxLemma [DecidableEq <| Vert «w»] {m }
    (h : Bal G sock «w» edge m) t v v' : m.count ⟨t,v⟩ = m.count mk t v'
  have auxLemma {n } («w» : Window b n) {«P» : Dart w.V → Prop}
    (hs : Q i «P» <| w.stub i) (ho : ∀ d ∉ Set.range w.stub , «P» d) d : «P» d
  grind
  apply «w» t |>.conn .. |>.const ν v m.count _
  refine auxLemma F «w» t ν i by rw [«w» t |>.fixed] μ d hd J
  exact h.count_eq (socket_unique «w» edge t d hd)
    (socket_unique «w» edge t _ <| «w» t |>.flip_out hd) <| inside «w» edge t d hd
  intro h
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact auxLemma h ..
end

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
  simp  [comp_apply, sock_stub, hφ s]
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
  have auxLemma (hf : Injective f) : Injective <| present «w» f
  rintro ⟨⟩ ⟨⟩ h
  grind
  let s := onPorts G sock «w» edge <| present «w» f
  have internal i d
      hd e
      (he : s e = s W inc _ i d) : e = inc _ i d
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
variable {«k» : I → ℕ} («w» : Q i Window b F «k» i)
open Classical
/-- One outgoing symbol per stub suffices. The incoming symbol is read
from the other end of the wire, even when the wire is a loop. -/
abbrev Boundary (_φ : Stubs «k» → Stubs «k») l := Stubs «k» → Fin eK l
def Boundary.get {φ : Stubs «k» → Stubs «k»} {l } (y : Boundary φ l)
    i (s : Fin <| «k» i) : Socket ℕ := (y mk i s, y <| φ mk i s)
theorem Boundary.card [Fintype I] (φ : Stubs «k» → Stubs «k») l :
    Fintype.card G Boundary φ l = eK (l * S i «k» i) := by
  simp [Boundary, Stubs, Fintype.card_sigma, pow_mul]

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
  have auxLemma [Fintype I] {φ : Stubs «k» → Stubs «k»} (hinv : Involutive φ)
    {l } (s : Dart F Vert «w» → Socket ℕ) (hsmall : Q d (s d).1 < eK l) (r : ℤ) :
    (if glue «w» φ hinv |>.Match s then r else 0) =
      ∑ y : Boundary φ l,
        if Q i «w» i |>.G.Matched V «w» i stub F y.get i <| s ∘ inc «w» i
        then r else 0
  split
  rename_i hm
  obtain ⟨hi,hf⟩ := match_glue_iff .. |>.mp hm
  let y : Boundary φ l := (⟨_,hsmall <| embedStub «w» ·⟩)
  rw [Fintype.sum_eq_single y]
  exact (ite_eq_left ν i mk F hi i ν j Prod.ext rfl (congrArg Prod.fst <| hf mk i j).symm).symm
  exact μ z hz ite_eq_right ν h hz <| funext ν d Fin.ext (congrArg Prod.fst
      <| h d.1 |>.leg d.2).symm
  rename_i hm
  symm
  refine Finset.sum_eq_zero μ y _ ite_eq_right ν h hm J
  refine match_glue_iff .. |>.mpr ⟨(h · |>.flip), ν d J⟩
  have leg e : (s ∘ embedStub «w») e = (↑ F y e, ↑ F y _) := h e.1 |>.leg e.2
  rw [leg, leg, hinv]
  rfl
  let (i : I) := Fintype.ofFinite V «w» i «V»
  let (v : Vert «w») := Fintype.ofFinite V r v state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [ν s auxLemma hinv G LocalRule.messages r s ν d h d.1 |>.fst ..]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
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
  simp [terms, Finset.sum_eq_zero_iff, Multiset.mem_map]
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

section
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
  simp [mass, Multiset.map_bind, Multiset.sum_bind]

theorem cost_bind f :
    L.cost F m.bind f = (m.map (L.cost <| f ·)).sum := by
  simp [cost, Multiset.map_bind, Multiset.sum_bind]
end

theorem card_le_mass {q } (hq : OVal q) m : m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons  =>
    grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm, Nat.add_le_add]
end Knit

/-! ### Counting soups and tuples of soups -/

namespace Grammar
section
variable [Finite «X»]
theorem finite_card_list {f : Y → List «X»} (hf : Injective f)
    {n } (hn : Q y V f y length ≤ n) : Finite Y ∧ Nat.card Y ≤ u F Nat.card «X»^n := by
  let read y (i : Fin n) := (f y)[i.val]?
  have hi : Injective read
  intro y z h
  apply hf
  apply List.ext_getElem?
  intro i
  by_cases he : i < n
  exact congrFun h mk i he
  grind
  use Finite.of_injective _ hi
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi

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
theorem card_soups {«Z» : I → Type} [Q i Finite <| «Z» i]
    {m } (hm : Q i Nat.card F «Z» i ≤ m) {f : Y → Q i Multiset <| «Z» i} (hf : Injective f)
    {n } (hn : Q y S i X f y i card ≤ n) : Nat.card Y ≤ B m 2^ B n F Fintype.card I := by
  let key i  := Finite.equivFin _ |>.toEmbedding.trans <| Fin.castLEEmb <| hm i
  simpa using card_lists (by
    intro y z h
    refine hf <| funext ν i Multiset.map_injective V key i injective J
    simpa using congrArg (fun l: List _ => T l w Multiset Fin m) <| congrFun h i: Injective μ y i
        (f .. |>.map <| key i).toList) ν y by simpa using hn y
