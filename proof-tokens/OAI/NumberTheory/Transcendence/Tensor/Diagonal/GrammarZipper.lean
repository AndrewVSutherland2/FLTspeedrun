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
variable {K X V W I : Type} {b : ℕ}
/-- Transfer soundness across presentations. -/
theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f } {g }
    (hf : G.Match <| onPorts sock f) (hg : H.Match <| onPorts sock g)
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective <| onPorts sock f) (hp : G.Panel <| terminal ∘ f) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective <| onPorts sock f ∘ onDart e
  apply hi.comp
  rintro ⟨⟩ ⟨⟩ h
  simpa  using h
  exact hg.unique (hf.rename e.symm) hi' ▸ ⟨hi', hp.rename e.symm⟩

/-- A socket contributed by just one kind of record at just one port
measures how many times that record occurs. -/
theorem sockets_count [DecidableEq K] [DecidableEq X] m
    {sock : X → Port → Socket K} {x } {p }
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext <| Prod.ext rfl (hx _ _ d.2).2.symm
    right_inv _ := rfl
  }

theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m } (h : Bal sock m) {x y } {p q }
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q) (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]

/-- Matching on an index set. -/
def Fits (φ : I → I) (s : I → Socket K)  := ∀ i, s (φ i) = (s i).swap

namespace Window
variable {k : I → ℕ}
open Map (embedDart)
def Inside {n } (w : Window b n) (s : Dart w.V → Socket K)  :=
  ∀ d ∉ Set.range w.stub , s (w.G.flip d) = (s d).swap

/-- Case analysis on a dart. -/
theorem dart_cases {n } (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P <| w.stub i) (ho : ∀ d ∉ Set.range w.stub , P d) d : P d := by grind
theorem flip_out {n } (w : Window b n) {d }
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := fun ⟨s,h⟩ => hd ⟨s, by
      simpa [w.fixed] using congrArg w.G.flip h⟩

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

variable (w : ∀ i, Window b (k i))
/-- Vertices of a family of windows. -/
abbrev Vert := (i : I) × (w i).V
abbrev inc i : Dart (w i).V → Dart (Vert w) := embedDart (V := fun i => (w i).V) i
theorem embedStub_injective : Injective <| embedStub w := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 
  apply (w i).inj
  simpa [Map.embedStub, Prod.ext_iff] using h

/-- Identify a recognizable boundary. -/
theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  use Equiv.ofBijective (fun s => ⟨embedStub w s, (hp ..).mpr ⟨_,rfl⟩⟩) ?_, fun _ => rfl
  use fun _ _ h => embedStub_injective w <| congrArg Subtype.val h
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  use .mk i s, Subtype.ext <| congrArg (embedDart (V := fun i => (w i).V) i) he

theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s <| embedDart i d) ↔ d ∈ Set.range (w i).stub) (hb : InBal <| Multiset.tab s) :
    InBal <| Multiset.tab <| s ∘ embedStub w := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy 
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩

theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside <| s ∘ inc w i) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  intro h
  constructor
  intro i d hd
  simpa  [flip_other w φ hinv i d hd] using! h <| embedDart i d
  intro p
  simpa  [flip_stub] using! h <| embedStub ..
  rintro ⟨hi,hf⟩
  refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
  intro p
  simpa [flip_stub] using hf p
  intro i d hd
  simpa [flip_other _ _ _ _ _ hd] using hi i d hd
end Window

namespace Grammar.Zipper
open Window
variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def rows (t : T) : Multiset <| Vert w := Multiset.tab <| Sigma.mk t
abbrev Key (K : Type) := Dart (Vert w) ⊕ K
def external (s : Socket K) : Socket <| Key w K := (.inr s.1, .inr s.2)
theorem external_injective : Injective <| external w (K := K) := by simp [Injective, external]

open Classical in
def socket t (d : Dart (w t).V)  :=
  if h : d ∈ Set.range (w t).stub then
    external w <| edge t h.choose
  else
    (.inl <| inc w t d, .inl <| inc w t <| (w t).G.flip d)

def sock (r : Vert w) (p : Port)  := socket w edge r.1 (r.2,p)
theorem socket_stub t i :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have h : (w t).stub i ∈ Set.range _ := .intro _ rfl
  rw [socket, dite_eq_left h, (w t).inj h.choose_spec]

theorem inside t : (w t).Inside <| socket w edge t := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]

theorem socket_unique t d (hd : d ∉ Set.range (w t).stub)
    r p (h : sock w edge r p = socket w edge t d) : r = ⟨t,d.1⟩ ∧ p = d.2 := by
  grind [socket, sock, external]

theorem count_eq [DecidableEq <| Vert w] {m }
    (h : Bal (sock w edge) m) t v v' : m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  apply ((w t).conn ..).const fun v => m.count _
  refine (w t).dart_cases fun i => by rw [(w t).fixed] fun d hd => ?_
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ <| (w t).flip_out hd) <| inside w edge t d hd

/-- Leader of a window. -/
def leader (t : T) : Vert w := .mk t Classical.ofNonempty

open Classical in
/-- Regroup whole windows. -/
def pack (m : Multiset <| Vert w)  :=
  (m.filter fun r => leader w r.1 = r).map Sigma.fst

section
open Classical
theorem count_pack m t :
    (pack w m).count t = m.count (leader w t) := by
  rw [pack, Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro r _
  constructor
  intro h
  rw [← h.2, h.1]
  intro 
  subst r; exact .intro rfl rfl

theorem count_flat (m : Multiset T) r :
    (m.bind <| rows w).count r = m.count r.1 := by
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

@[simp] theorem pack_flat m : pack w (m.bind <| rows w) = m := by
  rw [Multiset.ext]
  intro 
  rw [count_pack, count_flat]
  rfl

theorem flat_pack {m } (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h ..
end

/-! ### Presenting a family -/

variable (f : I → T)
abbrev windows i  := w <| f i
abbrev present (v : Vert <| windows w f) : Vert w := ⟨_,v.2⟩
theorem tab_present [Finite I] : Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl

abbrev stubs (s : Stubs fun i => k _) := edge (f s.1) s.2
theorem sock_stub s :
    onPorts (sock w edge) (present w f) (embedStub _ s) =
      external w (stubs edge f s) := socket_stub ..

theorem matches_glue {φ }
    (hinv : Involutive φ) (hφ : Fits φ <| stubs edge f) :
    (glue _ φ hinv).Match <| onPorts (sock w edge) <| present w f := by
  rw [match_glue_iff]
  use fun i => inside w edge _
  intro s
  simp  [comp_apply, sock_stub, hφ s]
  rfl

theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind <| rows w) ↔
      InBal (Multiset.tab <| stubs edge f) := by
  rw [← tab_present]
  constructor
  rw [Bal, sockets_tab]
  intro h
  let p (s : Socket <| Key w K)  := s.1.isRight ∧ s.2.isRight
  have hstub i d :
      p (socket w edge _ d) ↔ d ∈ Set.range (w <| f i).stub
  by_cases hd : d ∈ Set.range (w _).stub <;> simp [socket, p, external, hd]
  rw [← inBal_map (external w) (fun _ => rfl) <| external_injective w,
      Multiset.map_tab, ← funext <| sock_stub w edge f]
  exact inBal_boundary _ (s := onPorts (sock w edge) _)
    p (fun _ => and_comm) hstub h
  intro h
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
  exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩

theorem injective_present (hf : Injective f) : Injective <| present w f := by
  rintro ⟨⟩ ⟨⟩ h
  grind

theorem injective_sock (hf : Injective f) (hs : Injective <| stubs edge f) :
    Injective <| onPorts (sock w edge) <| present w f := by
  let s := onPorts (sock w edge) <| present w f
  have internal i d
      hd e
      (he : s e = s (inc _ i d)) : e = inc _ i d
  obtain ⟨h₁,h₂⟩ := socket_unique w edge _ d hd _ _ he
  exact Prod.ext (injective_present w f hf h₁) h₂
  refine Map.stub_cases _ ?_
    fun i d h e he => (internal i d h e he.symm).symm
  intro 
  refine Map.stub_cases _ ?_ fun i d h => internal i d h _
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs <| external_injective w he]
end Grammar.Zipper

/-! ### Factorization of numerical values -/

namespace Window
variable {k : I → ℕ} (w : ∀ i, Window b (k i))
open Classical
/-- One outgoing symbol per stub suffices. The incoming symbol is read
from the other end of the wire, even when the wire is a loop. -/
abbrev Boundary (_φ : Stubs k → Stubs k) l := Stubs k → Fin (2^l)
def Boundary.get {φ : Stubs k → Stubs k} {l } (y : Boundary φ l)
    i (s : Fin <| k i) : Socket ℕ := (y ⟨i,s⟩, y <| φ ⟨i,s⟩)
theorem Boundary.card [Fintype I] (φ : Stubs k → Stubs k) l :
    Fintype.card (Boundary φ l) = 2^(l * ∑ i, k i) := by
  simp [Boundary, Stubs, Fintype.card_sigma, pow_mul]

theorem match_filter [Fintype I] {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l } (s : Dart (Vert w) → Socket ℕ) (hsmall : ∀ d, (s d).1 < 2^l) (r : ℤ) :
    (if (glue w φ hinv).Match s then r else 0) =
      ∑ y : Boundary φ l,
        if ∀ i, (w i).G.Matched (w i).stub (y.get i) <| s ∘ inc w i
        then r else 0 := by
  split
  rename_i hm
  obtain ⟨hi,hf⟩ := (match_glue_iff ..).mp hm
  let y : Boundary φ l := fun d => ⟨_,hsmall <| embedStub w d⟩
  rw [Fintype.sum_eq_single y]
  exact (ite_eq_left fun i => ⟨hi i, fun j =>
    Prod.ext rfl (congrArg Prod.fst <| hf ⟨i,j⟩).symm⟩).symm
  exact fun z hz => ite_eq_right fun h =>
    hz <| funext fun d => Fin.ext (congrArg Prod.fst <| (h d.1).leg d.2).symm
  rename_i hm
  symm
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hm ?_
  refine (match_glue_iff ..).mpr ⟨fun i => (h i).flip, fun d => ?_⟩
  have leg e : (s ∘ embedStub w) e = (↑(y e), ↑(y _)) := (h e.1).leg e.2
  rw [leg, leg, hinv]
  rfl

/-- Open partition function on one window. -/
def part {n } (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub

variable [Fintype I]
theorem factor {φ : Stubs k → Stubs k} (hinv : Involutive φ) {l } (r : Vert w → LocalRule)
    (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ hinv).Match <| LocalRule.messages r s then
        ∏ᶠ v, (r v).wt (s v)
      else 0)
    = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let (i : I) := Fintype.ofFinite (w i).V
  let (v : Vert w) := Fintype.ofFinite (r v).state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w hinv  (LocalRule.messages r s)
    fun d => (h d.1).fst ..]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv <| Equiv.piCurry fun i v => (r ⟨i,v⟩).state
  intro 
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!

/-- Weight in a deck, factored over glued windows. -/
theorem deck_factor {D } (L : Deck b D) {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {x } (c : L.Cfg x) {f : Vert w → L.R} (hf : Multiset.tab f = c.rows)
    (hm : (glue w φ hinv).Match <| onPorts L.sock f) {l } (h : ∀ v, (L.rule <| f v).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule <| f ⟨i,v⟩) (y.get i) :=
      L.weight_eq c hf hm ▸ factor w hinv _ h
end Window

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}
namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
/-- Count terminal occurrences, regardless of their input bits. -/
def terms (m : Multiset L.R) := ∑ i , (m.map L.terminal).count (some i)
theorem terms_zero m : L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  simp [terms, Finset.sum_eq_zero_iff, Multiset.mem_map]
  constructor
  intro h r hr
  cases he : L.terminal r with
  | none => rfl
  | some i => exact (h i r hr he).elim
  intro h i r hr
  simp [h r hr]

theorem Valid.terms {L} {m : Multiset (L : Knit b D).R} (h : L.Valid x m) : L.terms m = b := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  suffices L.terms _ = ∑ _i : Fin b, 1 by simpa 
  apply Finset.sum_congr rfl
  intro i _
  rw [Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  use ⟨fun a c => Subtype.ext <| (hu a a.2).trans (hu c c.2).symm⟩
  exact .intro ⟨v,hv⟩

theorem terms_bind (m : Multiset X) f :
    L.terms (m.bind f) = (m.map fun x => L.terms <| f x).sum := by
  obtain ⟨I,_,g,rfl⟩ := Multiset.exists_tab m
  simp only [terms, Multiset.map_bind, Multiset.count_bind, Multiset.map_tab, Multiset.sum_tab]
  rw [Finset.sum_comm]

theorem exposes_bind (m : Multiset X) f :
    L.Exposes x (m.bind f) ↔ ∀ i ∈ m, L.Exposes x <| f i := by grind [Exposes, Multiset.mem_bind]
theorem mass_bind q (m : Multiset X) f :
    L.mass q (m.bind f) = (m.map fun x => L.mass q <| f x).sum := by
  simp [mass, Multiset.map_bind, Multiset.sum_bind]

theorem cost_bind (m : Multiset X) f :
    L.cost (m.bind f) = (m.map fun x => L.cost <| f x).sum := by
  simp [cost, Multiset.map_bind, Multiset.sum_bind]

theorem card_le_mass {q } (hq : 0 < q) m : m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons  =>
    grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm, Nat.add_le_add]
end Knit

/-! ### Counting soups and tuples of soups -/

namespace Grammar
theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n } (hn : ∀ y, (f y).length ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read y (i : Fin n) := (f y)[i.val]?
  have hi : Injective read
  intro y z h
  apply hf
  apply List.ext_getElem?
  intro i
  by_cases he : i < n
  exact congrFun h ⟨i,he⟩
  grind
  use Finite.of_injective _ hi
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n } (hn : ∀ y, (f y).card ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  apply finite_card_list <| (LeftInverse.injective (g := (↑·)) fun _ => by simp : Injective <|
    Multiset.toList ).comp hf
  intro y
  simpa using hn y

theorem read_list {a b : List X} {c d }
    (h : a.map some ++ none :: c = b.map some ++ none :: d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons  =>
    cases b with
    | nil 
    | cons  => grind

theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n } (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) y := is.flatMap fun i => (f y i).map some ++ [none]
  have read is y z (h : enc is y = enc is z) : ∀ i ∈ is, f y i = f z i
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨h₁,h₂⟩ := read_list <| by simpa [enc] using h
    simpa using And.intro h₁ <| ih h₂
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list (fun y z h => hf <| funext fun i => by
    apply read _ y z h i
    simp : Injective <| enc Finset.univ.toList) fun y => ?_).2
  simpa [enc, Finset.sum_add_distrib] using hn y

/-- Count tuples of soups with bounded total length. -/
theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite <| Z i]
    {m } (hm : ∀ i, Nat.card (Z i) ≤ m) {f : Y → ∀ i, Multiset <| Z i} (hf : Injective f)
    {n } (hn : ∀ y, ∑ i, (f y i).card ≤ n) : Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key i  := (Finite.equivFin _).toEmbedding.trans <| Fin.castLEEmb <| hm i
  simpa using card_lists (by
    intro y z h
    refine hf <| funext fun i => Multiset.map_injective (key i).injective ?_
    simpa using congrArg (fun l : List _ => (l : Multiset <| Fin m)) <| congrFun h i : Injective fun
      y i => ((f ..).map <| key i).toList)  fun y => by simpa using hn y
end Grammar
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
