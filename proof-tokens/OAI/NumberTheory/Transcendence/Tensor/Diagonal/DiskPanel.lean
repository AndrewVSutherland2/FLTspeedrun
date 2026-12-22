-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Map Map.Euler Function
namespace PanelChecker
open scoped Classical
variable {M b : ℕ} {V : Type}
def mark (t : Option <| Fin b) (p : Port) := if p = 0 then t else none
def key (n : Fin M) (t : Option <| Fin b) (p : Port) : Fin <| 8*M :=
  by
  use 4*n.val + p.val + if mark t p = none then 4*M else 0
  split <;> omega

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨⟩ ⟨⟩ e
    grind [key]
  priority := by
    intro d e hd he
    simp [key,hd,he]
    omega


section Criterion
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi
def CountEq (r : Runs _ (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G R ∧ (R).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0)) (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered
  have inj : Injective f
  intro i j e
  apply Option.some.inj
  rw [← hf i, ← hf j, e]
  apply ({
    g := G, conn 
    t i := (f i,0)
    inj := fun _ _ e => inj <| congrArg Prod.fst e
    fixed i := stub _ <| by simp [hf]
  } : Net ..).criterion_runs R rfl
  rintro ⟨v,p⟩ i
  change mark .. = some i ↔ (v,p) = (f i,0)
  simp [mark]
  use fun ⟨h,k⟩ => ⟨(each i).unique k <| hf i,h⟩
  rintro ⟨rfl,rfl⟩; use rfl, hf i
  constructor
  exact fun h => ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  rintro ⟨stub,num,ord⟩
  have each  := by
    simpa [ExistsUnique, runs, mark] using ord.each <| by simpa [ExistsUnique, runs, mark] 
  use conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩
end Criterion

def count (P : Port → Prop) := Nat.card <| Subtype P
theorem count_le P : count P ≤ 4 := by
  simpa [count] using Nat.card_le_card_of_injective _ <| Subtype.val_injective (p := P)

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]

abbrev Tags M b := Port → Runs.Label (8*M) b
abbrev Data M b := Option (Fin b) × Fin M × Tags M b
def code (d : Dart <| Data M b) := key d.1.2.1 d.1.1 d.2
def nextLabel (e : Env <| Data M b) p := (e.nbr p).1.2.2 <| (e.nbr p).2+1
def Generate (e : Env <| Data M b) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) <| nextLabel e p
def left (e : Env <| Data M b) := count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1
def right (e : Env <| Data M b) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)
def Verify [NeZero b] (e : Env <| Data M b) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  ∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1)

section Data
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)
def view (c : V → Tags M b) (v : V) : Env <| Data M b := G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name
include hi
theorem generate_iff c :
    (∀ v, Generate <| E c v) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  intro h
  exact funext fun v => funext fun p =>
    congrFun ((R).unique _ fun d => h ..) (v,p)
  rintro rfl v p; exact (R).valid (v,p)

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    c (hc : ∀ v, Generate <| E c v) :
    G.Panel t ↔
      (∀ v, Verify <| E c v) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  rw [criterion G t name hi hr conn, (by
    constructor
    exact fun h => ⟨fun v hv => (R).inj <| (h v).1 hv, fun d => (h d.1).2 d.2⟩
    exact fun ⟨hs,ho⟩ v => ⟨fun hv => congrArg (R).key <| hs v hv, fun p => ho (v,p)⟩ :
      (∀ v, Verify _) ↔
        (∀ v, t v ≠ none → G.flip _ = (v,0)) ∧ (R).Ordered), (by
    rw [CountEq, ← sum_count, ← sum_count]
    simp_rw [← (R).at_root]
    simp only [left, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl : ∑ v, left _ = ∑ v, right _ + 1 ↔ CountEq G R)]
  tauto
end Data

variable (N : NameScheme M) (S : SumScheme M 5)
abbrev alphabet b := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1100 in
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option <| Fin b) = b+1 by simp , Port]
  let u := M+b+2
  have h8 : 8*u ≤ u^4
  grind
  have hM : 8*M ≤ u^4
  omega
  have hS := S.card.trans <| Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _
  apply (Nat.mul_le_mul (N.card.trans <| Nat.pow_le_pow_left (show M+2 ≤ u by omega) _) <|
    Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM <| Nat.mul_le_mul hM (by simp; omega : b+1 ≤ u^1)) 4)
    <| Nat.mul_le_mul hS hS).trans
  simpa only [← pow_add, ← pow_mul] using Nat.pow_le_pow_right (by omega) <| by decide

variable [NeZero b]
def root (t : Option <| Fin b) := decide <| t = some 0

local notation "Local" => Env (Option (Fin b) × alphabet N S b)
def project (e : Local) : Env <| Data M b := e.map fun x => (x.1,N.name x.2.1,x.2.2.1)
structure Fill (e : Local)  where
  names : N.test (e.map fun x => x.2.1) <| root e.self.1
  tags : Generate <| project N S e
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) <| left <| project N S e
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) <| right <| project N S e

def Accept (e : Local) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof
variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)
def loc (c : V → alphabet N S b) (v : V)  := G.env (fun x => (t x,c x)) v

include hr
local notation "L" => loc N S G t
theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) : ∃! c, ∀ v, Fill N S <| L c v := by
  have hu : ∃! v, (root ∘ t) v = true
  simpa [root] 
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  obtain ⟨p, hp, up⟩ : ∃! c, ∀ v, Generate <| view G t name c v
  simp [generate_iff G t name (N.sound G _ hu n hn).2.1]
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e) fun _ => Nat.succ_le_succ <| count_le _
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    fun _ => by
    apply (count_le _).trans
    decide
  use fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  rw [← (ua _ fun v => (hc v).lhs : (fun v => (c v).2.2.1) = a), ← (ub _ fun v => (hc v).rhs : (fun
    v => (c v).2.2.2) = b')]

theorem fill_sound c (hc : ∀ v, Fill N S <| L c v) :
    (G.Panel t ↔ ∀ v, Accept N S <| L c v) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu : ∃! v, (root ∘ t) v = true
  simpa [root] 
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu _ fun v => (hc v).names
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  rw [verify G t name hi hr conn p fun v => (hc v).tags]
  change _ ↔ ∀ v, Verify _ ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := .intro hr.exists.choose
  simp  [S.sound G _ hu _ (fun v => (c v).2.2.1) fun v => (hc v).lhs,S.sound G _ hu _ (fun v => (c
    v).2.2.2) fun v => (hc v).rhs,comp_apply,forall_and,forall_const]
  rfl
end Proof

def cert : PanelCert M b where
  alphabet := alphabet ..
  finite := inferInstance
  card := card ..
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    use c, fun v => ⟨hc v,(fill_sound N S G t (h.each 0) c hc).1.mp h v⟩, fun q hq => u q fun v =>
      (hq v).1
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c fun v => (hc v).1
    constructor
    exact h.mpr fun v => (hc v).2
    assumption
  rooted := by
    intro V _ G t c hc v
    simpa [root] using N.rooted G (root ∘ t) _ (fun w => (hc w).1.names) v
end PanelChecker

theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums ..).some⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
