-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {«V» I : Type}
structure Led («G» : Map «V») (n p : «V» → I)  where
  part : G.Part p
  leader : Q v E «w» p «w» = p v ∧ n «w» = p v

theorem Led.base «G» (n : «V» → I) : Function.Injective n → Led «G» n n := by
  intro hn
  refine ⟨names i x y J, k receipt _ rfl rfl⟩
  have  := Subtype.ext <| hn <| x.property.trans y.property.symm
  subst y
  exact .refl _

theorem flood {«G» : Map «V»} {s t } (hs : G.induce s |>.Preconn) (h : Q v s v → t v)
    {x y : Subtype t} : s x → s y → V G.induce t Reach x y := by
  intro hx hy
  let f : Subtype s → Subtype t := ν v mk v h _ v.property
  apply hs ⟨x, hx⟩ ⟨y, hy⟩ |>.map f
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  rw [G.induce_flip_of_pos s d ha]
  simpa  [G.induce_flip_of_pos t (f d.1, d.2) <| h _ ha] using G.induce t |>.reach_flip (f d.1, d.2)
  rw [G.induce_flip_of_neg s d ha]

variable [DecidableEq I] [Fintype «V»]
def vol (p : «V» → I) (i : I)  := S v if p v = i then 1 else 0
def wt («G» : Map «V») (p : «V» → I) (i j : I)  :=
  S d if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {«G» : Map «V»} {n p : «V» → I}
theorem vol_card (p : «V» → I) i : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem wt_symm «G» (p : «V» → I) i j : wt «G» p i j = wt «G» p j i :=
  by
  apply Fintype.sum_equiv G.involutive.toPerm
  intro d
  change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip <| G.flip d).1 = i then _ else _
  grind [G.flip_flip]

theorem dart_of_pos {i j} : OVal wt «G» p i j → E d p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  intro h
  simpa [wt, Finset.Nonempty] using h

variable [Fintype I]
def degree «G» (p : «V» → I) i := S j wt «G» p i j
def load «G» (p : «V» → I) «Q» i := «Q» * degree «G» p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step «G» (p : «V» → I) «Q» (f : I → I)  where
  idem : Q i f F f i = f i
  heavy : Q i f i ≠ i → load «G» p «Q» i < 1024 * «Q» * wt «G» p i F f i
  light : R i j f i = i → f j = j → 1024 * «Q» * wt «G» p i j ≤ load «G» p «Q» i

variable {f : I → I} {«Q»}
theorem Step.led : Step «G» p «Q» f → Led «G» n p → Led «G» n (f <| p ·) := by
  intro h hp
  have toCenter i x : E y (G.induce ν v f F p v = i).Reach x y ∧ p y = i
  by_cases hx : f F p x = p x
  use x, .refl _, hx.symm.trans x.property
  obtain ⟨d, hd, _, hd'⟩ := dart_of_pos
    <| Nat.pos_of_mul_pos_left <| Nat.zero_le _ |>.trans_lt <| h.heavy _ hx
  have rz := G.induce _ |>.reach_flip ((⟨d.1, congrArg f hd |>.trans x.property⟩ : {v // f _ = i}),
    d.2)
  rw [G.induce_flip_of_pos _ _
    <| V X congrArg f hd' trans F h.idem _ trans x.property] at rz
  exact receipt _ (flood F hp.part _ (μ _ e congrArg f e |>.trans x.property)
      rfl hd |>.trans rz) hd'.trans x.property
  constructor
  intro i x y
  obtain ⟨x', r, he⟩ := toCenter ..
  obtain ⟨y', r', he'⟩ := toCenter ..

  exact r.trans <| flood F hp.part i
      (μ _ e X congrArg f F e.trans he.symm trans x'.property) he he' |>.trans r'.symm
  intro v
  obtain ⟨x, _, hx⟩ := toCenter _ mk v rfl
  obtain ⟨«w», hw, hw'⟩ := hp.leader x
  use «w», X congrArg f F hw.trans hx trans <| h.idem _, hw'.trans hx

theorem hist «G» (p : «V» → I) i «P» [DecidablePred «P»] :
    S j (if «P» j then wt «G» p i j else 0) =
      S v if p v = i then
        S t if i ≠ p (G.flip (v, t)).1 ∧ «P» F p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  by_cases hv : p v = i
  simp only [hv, true_and, reduceIte, @and_comm (i ≠ _) _, ite_and, sum_ite_eq, mem_filter,
    mem_univ, true_and]
  simp [hv]

theorem degree_eq «G» (p : «V» → I) i :
    degree «G» p i = S v if p v = i then
        S t if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by simpa +contextual [degree] using hist «G» p i k True

theorem degree_le «G» (p : «V» → I) i : degree «G» p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  apply sum_le_sum
  intro v _
  split
  rw [← sum_filter]
  simpa  using card_filter_le univ ν t p v ≠ p (G.flip (v,t)).1
  simp

theorem sum_degree «G» (p : «V» → I) : S i degree «G» p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]

theorem degree_coarsen «G» (p : «V» → I) (f : I → I) i :
    degree «G» (f <| p ·) i =
      S j if f j = i then S l if f l ≠ i then wt «G» p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq, eq_comm, ←sum_filter, sum_comm]
  apply sum_congr rfl
  intro
  rw [sum_ite_eq]
  grind

omit [DecidableEq I] in
theorem layer m (a : I → ℕ) (ha : Q i a i ≤ m) :
    S i a i = ∑ t ∈ range m, (univ.filter (t < a ·)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter, show (range m).filter _ = range _ by
    ext; simp; exact and_iff_right_of_imp ν e e.trans_le <| ha i,
    card_range]

theorem Step.progress (h : Step «G» p «Q» f) (hp : G.Part p) {m}
    (hm : Q i load «G» p «Q» i ≤ m) {«k»} : G.Sparse «k» → let N := Nat.card «V»
    let x := «Q» * G.cross p
    let y := «Q» * G.cross (f <| p ·)
    x + 4096 * y ≤ 4096 * x + N + m * «k» := by
  have auxLemma (h : Step «G» p «Q» f) (hp : G.Part p) {m}
    (hm: Q i load «G» p «Q» i ≤ m) {«k»}: G.Sparse «k» → (S i S j if f i = i ∧ f j = j then 1024
        * «Q»
        * wt «G» p i j else 0) ≤
      200 * («Q» * G.cross p + Nat.card «V» + m * «k»)
  have auxLemma «G» (p : «V» → I) «Q» :
    S i load «G» p «Q» i = «Q» * G.cross p + Nat.card «V»
  simp only [load, sum_add_distrib, ←mul_sum, sum_degree, vol]
  rw [sum_comm]
  simp
  intro hs
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then 1024 * «Q» * wt «G» p ij.1 ij.2 else 0
  let b := load «G» p «Q»
  have ha ij : a ij ≤ m
  unfold a
  split
  next e => exact h.light ij.1 ij.2 e.1 e.2 |>.trans <| hm ij.1
  exact Nat.zero_le _
  rw [← Fintype.sum_prod_type a, layer m _ ha]
  have hb t : (univ.filter (t < a ·)).card ≤
      200 * ((univ.filter (t < b ·)).card + «k»)
  refine card_le_card J |>.trans <| hs p hp _
  rintro ⟨i, j⟩ hij
  have hij := mem_filter.mp hij |>.2
  dsimp [a] at hij
  split at hij
  next e =>
    obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero ν hx by
      simp [hx] at hij : OVal wt «G» p i j)
    simp only [Map.mem_arcs, mem_filter, mem_univ, true_and]
    refine ⟨hij.trans_le <| h.light i j e.1 e.2, J, ne, d, hi, hj⟩
    rw [wt_symm] at hij
    exact hij.trans_le <| h.light j i e.2 e.1
  omega
  rw [←auxLemma, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) μ t _ hb t
  intro hs
  let c i j := if f i = i ∧ f j = j then «Q» * wt «G» p i j else 0
  let s i j := if f i = i then 0 else «Q» * wt «G» p i j
  have full : «Q» * G.cross p ≤ S i S j c i j + S i S j s i j + S i S j s i j
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_degree]
  simp only [degree, mul_sum, ←sum_add_distrib]
  refine sum_le_sum μ i _ sum_le_sum μ j _ J
  dsimp [c,s]
  rw [wt_symm ..]
  grind
  have leaf : S i S j s i j ≤ 1024 * («Q» * S i wt «G» p i F f i)
  rw [←mul_assoc, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : f i = i
  simp [s, hi]
  simp only [s, ite_eq_right hi, ←mul_sum]
  exact le_trans Res Nat.le_add_right X h.heavy i hi le

  have center : 1024 * S i S j c i j ≤ 200 * («Q» * G.cross p + Nat.card «V» + m * «k»)
  simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using auxLemma h hp hm hs
  have rem := Nat.mul_le_mul_left «Q» (by
    simp_rw [←sum_degree, degree_coarsen]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, reduceIte, ←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [show wt .. = S j if j = f i then wt «G» p i j else 0 by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases e : j = f i
    simp [e, h.idem]
    grind : G.cross (f <| p ·) + S i wt «G» p i F f i ≤ G.cross p)
  grind

/-! ## Iterating -/

theorem iterates «G» n (hn : Function.Injective n)
    (p : ℕ → «V» → I) (p0 : p 0 = n) {b «Q»}
    (hs : ∀ t < 4096*b, E f Step «G» F p t «Q» f ∧ p u t = (f <| p t ·))
    {a K}: 2*a ≤ «Q» → 4 * «Q» ≤ eK b → 1025^ M 4096 b * u M «Q» 4 ≤ K →
        Cut «G» n F p M 4096 b a K:= by
  have auxLemma (x : ℕ → ℕ) «F» b
    (h : ∀ i < 4096 * b, x i + 4096 * x u i ≤ 4096 * x i + «F») :
    eK b * C F x M 4096 b «F» ≤ x 0
  let y := (x · - «F»)
  have hy i (hi : i < 4096 * b) : y i + 4096 * y u i ≤ 4096 * y i
  grind
  have iter j i (hij : j + i ≤ 4096 * b) : i * y B j i + 4096 * y B j i ≤ 4096 * y j
  induction i with
  | zero => simp
  | succ i ih =>
    have step := hy B j i <| by omega
    have mono := Nat.mul_le_mul_left i <| by omega
    grind
  suffices ∀ b' ≤ b, eK b' * y _ ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans G Nat.mul_le_mul_left _ J <| ih <| by omega
    have := iter M 4096 b' 4096 <| by omega
    omega
  intro ha hb hK
  have good t (ht : t ≤ 4096*b) : Led «G» n F p t ∧ Q i load «G» F p t «Q» i ≤ 1025^t * u M «Q» 4
  induction t with
  | zero =>
    rw [p0, pow_zero, one_mul]
    use .base _ _ hn
    intro i
    have h : vol n i ≤ 1
    simp  [vol,  sum_filter, sum_const, smul_eq_mul, mul_one, card_le_one_iff]
    grind
    exact Nat.add_le_add (Nat.mul_le_mul_left «Q» <| degree_le .. |>.trans <| by omega) h
  | succ t ih =>
    obtain ⟨ihg, ih⟩ := ih <| by omega
    obtain ⟨f, hf, e⟩ := hs t <| by omega
    rw [e, pow_succ', mul_assoc]
    let localVal := p t
    use hf.led ihg, ν i le_trans (calc
      _ ≤ _ := (by
        simp  [load]
        rw [← sum_filter, sum_add_distrib, ← mul_sum]
        apply Nat.add_le_add

        rw [degree_coarsen, ← sum_filter]
        exact Nat.mul_le_mul_left «Q» <| sum_le_sum μ _ _ sum_le_sum μ _ _ by split <;> omega
        simp only [vol]
        rw [sum_comm]
        simp: load «G» (f <| localVal ·) «Q» i ≤ S j if f j = i then load «G» localVal «Q» j else 0)
      _ ≤ S j ((if j = i then load «G» localVal «Q» j else 0) + 1024 * «Q»
          * wt «G» localVal i j):= by
        apply sum_le_sum
        intro j _
        have := hf.heavy j
        rw [wt_symm]
        grind
      _ ≤ _ := by
        rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ, ←degree]
        grind [load]) <| Nat.mul_le_mul_left _ <| ih i
  have reach t ht i  :=
    good t ht |>.2 i |>.trans <| X Nat.mul_le_mul_right _ G Nat.pow_le_pow_right
        (by decide) ht trans hK
  have led := good _ le_rfl |>.1
  constructor
  exact led.part
  exact led.leader
  intro i
  rw [←vol_card]
  exact le_trans Res Nat.le_add_left <| reach _ le_rfl i

  intro «k» hk
  let localVal' := Nat.card «V» + K * «k»
  have raw t (ht : t < 4096*b) :
      «Q» * G.cross F p t + 4096 * M «Q» w G.cross p u t ≤
        4096 * M «Q» w G.cross p t + localVal'
  obtain ⟨f, hf, e⟩ := hs t ht
  rw [e, ←add_assoc _]
  exact hf.progress (good t ht.le).1.part G reach t ht.le hk
  have bound : «Q» * G.cross F p M 4096 b - localVal' ≤ Nat.card «V»
  apply Nat.le_of_mul_le_mul_left _ <| Nat.two_pow_pos b
  exact auxLemma _ _ b raw |>.trans <| calc
    «Q» * G.cross _ ≤ «Q» * Nat.card _ :=
      Nat.mul_le_mul_left _ <| Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = 4*«Q» * Nat.card «V» := by
      rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm «Q» 4]
    _ ≤ eK b * Nat.card «V» := Nat.mul_le_mul_right _ hb
  have := Nat.mul_le_mul_right w G.cross p M 4096 b ha
  grind
