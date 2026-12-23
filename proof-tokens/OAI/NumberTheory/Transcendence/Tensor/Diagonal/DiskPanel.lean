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
variable {«M» b : ℕ} {«V» : Type}
def mark (t : Option <| Fin b) («p» : Port) := if «p» = 0 then t else none
def key : Fin «M» → w Option Fin b → Port → Fin M 8 «M» := by
  intro n t «p»
  use 4*n.val + p.val + if mark t «p» = none then 4*«M» else 0
  split <;> omega

def runs («G» : Map «V») (t : «V» → Option F Fin b) (name : «V» → Fin «M») (hi : Injective name) :
    Runs F Dart «V» M 8 «M» b where
  perm := face «G»
  mark d := mark F t d.1 d.2
  key d := key F name d.1 F t d.1 d.2
  inj := by
    rintro ⟨⟩ ⟨⟩ e
    grind [key]
  priority := by
    intro d e hd he
    simp [key,hd,he]
    omega

section Criterion
variable («G» : Map «V») (t : «V» → Option F Fin b) (name : «V» → Fin «M») (hi : Injective name)
local notation "K" => runs «G» t name hi
def CountEq (r : Runs _ M 8 «M» b) :=
  Nat.card {d // r.root d = d} + Nat.card «V» =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key F G.flip d} + 1

end Criterion

def count («P» : Port → Prop) := Nat.card <| Subtype «P»

abbrev Tags «M» b := Port → Runs.Label M 8 «M» b
abbrev Data «M» b := Option F Fin b × Fin «M» × Tags «M» b
def code (d : Dart <| Data «M» b) := key d.1.2.1 d.1.1 d.2
section
variable (e : Env <| Data «M» b)
def nextLabel «p» := (e.nbr «p»).1.2.2 <| u (e.nbr «p»).2
def Generate :=
  Q «p» Runs.Check F code (e.self,«p») G mark e.self.1 «p» F e.self.2.2 «p» <| nextLabel e «p»
def left := count (ν «p» (e.self.2.2 «p»).1 = code (e.self,«p»)) + 1
def right :=
  count ν «p» mark e.self.1 «p» ≠ none ∨ code (e.self,«p») < code F e.nbr «p»
end
def Verify [NeZero b] (e : Env <| Data «M» b) :=
  (e.self.1 ≠ none → code F e.nbr 0 = code (e.self,0)) ∧
  R «p» i mark e.self.1 «p» = some i → (nextLabel e «p»).2.2 = some u i

section Data
variable («G» : Map «V») (t : «V» → Option F Fin b) (name : «V» → Fin «M»)
def view : («V» → Tags «M» b) → «V» → Env G Data «M» b := ν c G.env ν x (t x,name x,c x)

variable (hi : Injective name)
local notation "K" => runs «G» t name hi
local notation "p" => view «G» t name
include hi
theorem generate_iff c :
    (Q v Generate <| p c v) ↔ c = μ v «p» K |>.label (v,«p») := by
  constructor
  intro h
  exact funext ν v funext ν «p» congrFun (K |>.unique _ ν d h ..) (v,«p»)
  rintro rfl v «p»; exact K |>.valid (v,«p»)

theorem verify [Fintype «V»] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    c (hc : Q v Generate <| p c v) :
    G.Panel t ↔
      (Q v Verify <| p c v) ∧
      S v left G p c v = S v right G p c v + 1 := by
  have auxLemma [Fintype «V»] («P» : Dart «V» → Prop) :
    S v count (ν «p» «P» (v,«p»)) = Nat.card F Subtype «P»
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
  Fintype.sum_prod_type]
  obtain rfl := generate_iff «G» t name hi _ |>.mp hc
  let localVal := CountEq «G» K ∧ (K).Ordered
  rw [(by
    have aux (each : Q i ∃! v, t v = some i)
        (stub : Q v t v ≠ none → G.flip (v,0) = (v,0)) (f : Fin b → «V») (hf : Q i t F f i
            = some i) :
        G.Disk (List.ofFn ν i (f i,0)) ↔ localVal
    have inj : Injective f
    intro i j e
    apply Option.some.inj
    rw [← hf i, ← hf j, e]
    apply ({
      g := «G», conn
      t i := (f i,0)
      inj := names _ _ e inj <| congrArg Prod.fst e
      fixed i := stub _ <| by simp [hf]
    } : Net ..).criterion_runs K rfl
    rintro ⟨v,«p»⟩ i
    change mark .. = some i ↔ (v,«p») = (f i,0)
    simp [mark]
    use fun mk h «k» => ⟨each i |>.unique «k» <| hf i,h⟩
    rintro ⟨rfl,rfl⟩; use rfl, hf i
    constructor
    exact ν h mk h.stub aux h.each h.stub _ h.terminal_root |>.mp h.disk
    rintro ⟨stub,num,ord⟩
    have each  := by
      simpa [ExistsUnique, runs, mark] using ord.each <| by simpa [ExistsUnique, runs, mark]
    use conn, each, stub, μ f hf aux each stub f hf |>.mpr ⟨num,ord⟩ : G.Panel t ↔
      (Q v t v ≠ none → G.flip (v,0) = (v,0)) ∧
      localVal), (by
    constructor
    exact ν h ⟨μ v hv K |>.inj <| h v |>.1 hv, ν d h d.1 |>.2 d.2⟩
    exact fun ⟨hs,ho⟩ v => ⟨(congrArg (K).key <| hs v ·), ν «p» ho (v,«p»)⟩ :
      (Q v Verify _) ↔
        (Q v t v ≠ none → G.flip _ = (v,0)) ∧ (K).Ordered), (by
    rw [CountEq, ← auxLemma, ← auxLemma]
    simp_rw [← K |>.at_root]
    simp only [left, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl : S v left _ = S v right _ + 1 ↔ CountEq «G» K)]
  tauto
end Data

variable (N : NameScheme «M») («S» : SumScheme «M» 5)
abbrev alphabet b := N.alphabet × Tags «M» b × S.alphabet × S.alphabet

variable [NeZero b]
def root (t : Option <| Fin b) := decide <| t = some 0

local notation "ΣK" "Local" => Env (Option (Fin b) × alphabet N «S» b)
def project (e : ΣK Local) : Env <| Data «M» b := e.map ν x (x.1,N.name x.2.1,x.2.2.1)
structure Fill (e : ΣK Local)  where
  «names» : N.test (e.map ν x x.2.1) <| root e.self.1
  tags : Generate <| project N «S» e
  lhs : S.test (e.map ν x x.2.2.2.1) F root e.self.1 <| left <| project N «S» e
  rhs : S.test (e.map ν x x.2.2.2.2) F root e.self.1 <| right <| project N «S» e

def Accept (e : ΣK Local) :=
  Verify W project N «S» e ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof
variable [Fintype «V»] («G» : Map «V») (t : «V» → Option F Fin b) (hr : ∃! v, t v = some 0)
def loc (c : «V» → alphabet N «S» b) (v : «V»)  := G.env (ν x (t x,c x)) v

include hr
local notation "L" => loc N «S» «G» t
theorem fill_unique : Nat.card «V» ≤ «M» → G.Preconn → ∃! c, Q v Fill N «S» <| L c v := by
  have auxLemma «P» : count «P» ≤ 4
  simpa [count] using Nat.card_le_card_of_injective _ <| Subtype.val_injective («p» := «P»)
  intro hm conn
  have hu : ∃! v, (root ∘ t) v = true
  simpa [root]
  obtain ⟨n, hn, un⟩ := N.valid «G» _ hm hu conn
  let name := N.name ∘ n
  obtain ⟨«p», hp, up⟩ : ∃! c, Q v Generate <| view «G» t name c v
  simp [generate_iff «G» t name (N.sound «G» _ hu n hn).2.1]
  let e := view «G» t name «p»
  obtain ⟨a, ha, ua⟩ := S.valid «G» _ hm hu conn (left ∘ e) k Nat.succ_le_succ <| auxLemma _
  obtain ⟨b', hb, ub⟩ := S.valid «G» _ hm hu conn (right ∘ e)
    k by
    apply auxLemma _ |>.trans
    decide
  use ν v (n v,«p» v,a v,b' v), ν v ⟨hn v,hp v,ha v,hb v⟩
  intro c hc
  have hn' : (c · |>.1) = n := un _ (hc · |>.«names»)
  subst n
  have hp' : (ν v (c v).2.1) = «p» := up _ (hc · |>.tags)
  subst «p»
  rw [← (ua _ (hc · |>.lhs): (ν v (c v).2.2.1) = a),← (ub _ (hc · |>.rhs) : (ν v (c v).2.2.2) = b')]

theorem fill_sound c (hc : Q v Fill N «S» <| L c v) :
    (G.Panel t ↔ Q v Accept N «S» <| L c v) ∧
    Injective (ν v N.name (c v).1) ∧ Nat.card «V» ≤ «M» := by
  have hu : ∃! v, (root ∘ t) v = true
  simpa [root]
  obtain ⟨conn,hi,hm⟩ := N.sound «G» _ hu _ (hc · |>.«names»)
  refine receipt J hi hm
  let name v := N.name (c v).1
  let «p» v := (c v).2.1
  rw [verify «G» t name hi hr conn «p» (hc · |>.tags)]
  change _ ↔ Q v Verify _ ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty «V» := .intro hr.exists.choose
  simp  [S.sound «G» _ hu _ (ν v (c v).2.2.1) (hc · |>.lhs),S.sound «G» _ hu _ (ν v (c
    v).2.2.2) (hc · |>.rhs),comp_apply,forall_and,forall_const]
  rfl
end Proof

def cert : PanelCert «M» b where
  alphabet := alphabet ..
  finite := inferInstance
  card := by
    simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      show Nat.card w Option Fin b = u b by simp , Port]
    let «u» := «M»+b+2
    have h8 : 8*«u» ≤ «u»^4
    grind
    have hM : 8*«M» ≤ «u»^4
    omega
    have hS := S.card.trans <| Nat.pow_le_pow_left (show «M»+5+2 ≤ «u»^4 by omega) _
    apply X Nat.mul_le_mul F N.card.trans G Nat.pow_le_pow_left (show «M»+2
        ≤ «u» by omega) _ G Nat.mul_le_mul G Nat.pow_le_pow_left G Nat.mul_le_mul hM G
        Nat.mul_le_mul hM (by simp; omega: u b ≤ «u»^1) 4 G Nat.mul_le_mul hS hS trans
    simpa only [← pow_add, ← pow_mul] using Nat.pow_le_pow_right (by omega) <| by decide
  name x := N.name x.1
  test e := Fill N «S» e ∧ Accept N «S» e
  valid := by
    intro «V» _ «G» t hm h
    let := Fintype.ofFinite «V»
    obtain ⟨c,hc,«u»⟩ := fill_unique N «S» «G» t F h.each 0 hm h.preconn
    use c, ν v mk F hc v (fill_sound N «S» «G» t F h.each 0 c hc).1.mp h v, μ q hq «u» q
        (hq · |>.1)
  sound := by
    intro «V» _ «G» t hr c hc
    let := Fintype.ofFinite «V»
    obtain ⟨h,«k»⟩ := fill_sound N «S» «G» t hr c (hc · |>.1)
    constructor
    exact h.mpr (hc · |>.2)
    assumption
  rooted := by
    intro «V» _ «G» t c hc v
    simpa [root] using N.rooted «G» (root ∘ t) _ (ν «w» (hc «w»).1.«names») v
end PanelChecker

theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨names «M» _ _ ⟨PanelChecker.cert V HasNames.names «M» some (HasNames.sums ..).some⟩⟩
