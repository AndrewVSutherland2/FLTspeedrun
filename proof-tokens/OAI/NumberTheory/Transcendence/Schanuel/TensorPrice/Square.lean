-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-!
# A bounded integer test obstruction for arithmetic tensor prices

Assume every price is a tree metric. Then short probes cannot separate
the crossing from a small set of words made of the two side pairings.
The mask normal form makes each word a square contraction with entries
in {0,1}, contradicting NoCrossing. The separating probes and contraction
tables are integral, so the argument works in any characteristic-zero field.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Tensor.WireGeometry Tensor.Diagonal Tensor.Diagonal.Crossing
open scoped Classical Pointwise
open Filter Topology
namespace Square
abbrev «S» := Fin 4

variable (K) [Field K]
abbrev bridge (a b : «S») := (Raw.edge K a b <| Fin 2).obj
abbrev Side₁ := bridge K 0 1 * bridge K 2 3
abbrev Side₂ := bridge K 0 3 * bridge K 2 1
abbrev diagonal := (Raw.edge K 0 2 <| Fin 2).prod <| Raw.edge K T 1 «S» 3 <| Fin 2
abbrev cross := diagonal K |>.obj
def stock : Set <| Obj K «S» := {Side₁ K, Side₂ K}
lemma live : Live <| stock K :=
  receipt _ F .inl rfl mul_ne_zero (Raw.edge_ne K _ _ _) <| Raw.edge_ne K _ _ _
lemma mask_iso {a b r s : Raw K «S»} : Mask a b → s.obj = b.obj → r.obj = a.obj → r.obj ≠ 0 →
    Mask r s :=
  by
  intro h hs hr hn
  by_cases hz : s.obj = 0
  use Function.const _ 0, Layout.pure_const .., k .inl rfl
  simp [Raw.obj_zero.mp hz]
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite r.X
  obtain ⟨e, he, ve⟩ := Raw.iso_of hr hn
  obtain ⟨f, hf, vf⟩ := Raw.iso_of hs hz
  obtain ⟨«k», hk, h01, val⟩ := h
  use ν x «k» (e x.1, f x.2), hk.pull fun i _ _ h => mk G he i h.1 hf i h.2, ν x h01 _
  intro x
  rw [vf,val, finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  simpa only [ve] using e.sum_comp _ |>.symm

abbrev pair (a b c d : «S») n := (Raw.edge K a b <| Label n).prod <| Raw.edge K c d <| Label n
abbrev target n := pair K 0 2 1 3 n
abbrev bdry «u» v := pair K 0 1 2 3 «u» |>.prod <| pair K 0 3 2 1 v
lemma pair_power {a b c d } n :
    (bridge K a b * bridge K c d) ^ n = (pair K a b c d n).obj := by
  simp  [pair, bridge, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv K _ _
    (Fintype.equivOfCardEq _ : (Fin n → Fin 2) ≃ Label n)]

lemma stock_split {x } {n : ℕ} : x ∈ stock K ^ n → ∃ «u» v, «u» + v = n ∧ x = Side₁ K ^ «u»
    * Side₂ K ^ v :=
  by
  intro h
  induction n generalizing x with
  | zero => simpa
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨«u»,v,rfl,rfl⟩ := ih ha
    rcases hb with rfl | hb
    use u «u», v
    constructor
    omega
    rw [pow_succ, mul_right_comm]
    obtain rfl  := hb
    use «u», u v
    constructor
    omega
    simp [pow_succ,mul_assoc]

abbrev «X» n := (Label n × Label n) × Label n × Label n

variable {«u» v n}
abbrev diag (i j : Label «u») (a b : Label v) : bdry K «u» v |>.«X» := (((i,i),(j,j)),((b,b),(a,a)))
abbrev same (t : Label n) : «X» n := ((t,t),(t,t))
lemma diag_sum (f : (bdry ..).«X» → K) :
    S y (bdry K «u» v).val y * f y =
      S i S j S a S b f (diag K i j b a) := by
  simp only [Fintype.sum_prod_type, mul_assoc,  Finset.mul_sum]
  simp [wire, diag]

/-- A pure zero-one mask factors into local zero-one masks by taking supports. -/
lemma factor_mask {«J»} {L: Layout ..} {«k»}: L.Pure «k» → (Q x «k» x = 0 ∨ «k» x = 1) → ∃ g: «S» →
    «J» →
    ℤ, (Q i L.At i <| g i) ∧ (R i x |g i x| ≤ 1) ∧
      Q x «k» x = ∏ i, g i x := by
  intro h h01
  obtain ⟨f,hf,eq⟩ := h.factor_all
  refine ⟨μ i x if f i x = 0 then 0 else 1,
    by
      intro i x y h
      simp [hf i x y h], by
      intro i x
      simp; split <;> simp, J⟩
  intro x
  rcases h01 x with z|z
  obtain ⟨i,hi,hu⟩ := Finset.prod_eq_zero_iff.mp <| eq x |>.symm.trans z
  exact z ▸ (Finset.prod_eq_zero (f := (if f · x = 0 then T 0 ℤ else 1)) hi
    <| ite_eq_left hu).symm
  refine z.trans (Finset.prod_eq_one μ i hi ite_eq_right ν hn J).symm
  exact one_ne_zero
    <| z.symm.trans <| eq x |>.trans <| Finset.prod_eq_zero  hi hn

def rel (t : Term n) (x : «X» n) := t.contract x.1.1 x.2.1 x.1.2 x.2.2

/-- Contracting the mask with a stock word leaves four tables and two
pairs of summed labels. Each vertex can see only its incident labels. -/
lemma represent {f : «X» n → K} : (n, Raw.of X target K n lay f |>.obj) ∈ MaskedPackets F stock K →
    E t Q x f x = rel t x :=
  by
  intro h
  obtain ⟨«u»,v,e,«k»,hk,h01,hval⟩: ∃ «u» v,«u»+v = n
      ∧ Mask W bdry K «u» v G Raw.of X target K n lay f
  obtain ⟨a,b,ha,hb,m⟩ := h
  obtain ⟨«u»,v,e,r⟩ := stock_split K ha
  refine ⟨«u»,v,e,mask_iso K m hb.symm J J⟩
  simp [r, pair_power]
  simp
  obtain ⟨g, hg, small, hprod⟩ := factor_mask hk h01
  let «G» s  := names x i a g s (diag K i i a a,same x)
  use ⟨«u»,v,e.le,«G» 0,«G» 1,«G» 2,«G» 3,names _ _ _ small ..,names _ _ _ small ..,
    names _ _ _ small ..,names _ _ _ small ..⟩
  intro x
  have r : f x = ∑ᶠ y, (bdry ..).val y * «k» (y,x) := hval x
  rw [r, finsum_eq_sum_of_fintype, diag_sum ..]
  simp only [rel,Term.contract,Int.cast_sum]
  refine Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ J
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl μ a _ Finset.sum_congr rfl μ b _ J
  rw [hprod, Fin.prod_univ_four]
  congr 1
  apply congrArg₂ _ <| congrArg₂ _ Res congrArg₂ ..
  all_goals apply hg; simp

def Y {n } (x : «X» n) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0

lemma small_card {n D N: ℕ}: OVal D → 2*D ≤ n → T N ℝ ≤ eK M cap 1 M 2 T D ℝ n → N ≤ eK cap n D:= by
  intro hD hn h
  suffices he : 1 / M 2  T D ℝ * n ≤ ↑ cap n D by
    exact_mod_cast h.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  rw [one_div, inv_mul_eq_div, div_le_iff₀ <| by positivity]
  have x := Nat.mod_lt n hD
  have y := Nat.mod_add_div n D
  rw [← mul_assoc, mul_comm _ 2, mul_assoc, mul_comm _ T D ℝ]
  exact_mod_cast by omega

variable [CharZero K]
lemma to_rule (h : AsymptoticSpan F cross K <| stock K) : CrossingRule := by
  intro A D hD
  obtain ⟨«B»,_,sub,bought⟩ := h.mask F live K u A (by positivity) cap 1 M 2 D <| by positivity
  filter_upwards [bought, eventually_ge_atTop _] with n tk hn
  rw [one_mul, zero_add] at tk
  obtain ⟨«W»,card,mem,test⟩ := tk _ _ _ (pair_power ..).symm
  choose t eq using fun i : «W» => represent K
    <| masked_word <| words_mono sub <| mem _ i.property
  let e := Fintype.equivFin ↥«W» |>.symm
  refine ⟨_, (t <| e ·), J, J⟩
  simpa  using small_card hD hn card
  intro U inst a b c d f hf hz
  let φ «u»  := ((a «u»,c «u»),(b «u»,d «u»))
  let g x := S «u» if φ «u» = x then f «u» else 0
  have pairSum (v : «X» n → ℤ) : S x g x * v x = S «u» f «u» * v F φ «u»
  simp [g, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_comm]
  have hsize x : ShortEntry M u A n T F g x K
  refine ShortEntry.int _ <| le_trans (show |(g x:ℝ)| ≤ eK  M A n by
    exact_mod_cast Finset.abs_sum_le_sum_abs .. |>.trans <| (Finset.sum_le_sum μ i _ by
      split <;> simp).trans hf) J
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le <| by norm_num
  push_cast
  nlinarith
  have annih i : S x g x * rel F t i x = 0
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [pairSum]
  exact hz j
  change S «u» f «u» * Y F φ «u» = 0
  rw [← pairSum]
  apply Int.cast_injective (α := K)
  push_cast
  refine Eq.trans (Finset.sum_congr rfl μ x _ J) <| test _ hsize μ «w» hw by
    rw [show «w» = ν x T Res rel K from funext <| eq mk «w» hw]
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast : ℤ → K) <| annih _
  have hLocal : (target ..).val x = T F Y x K
  by_cases h : x.1.1 = x.1.2 <;> by_cases g : x.2.1 = x.2.2 <;> simp [Y,wire,h,g]
  exact congrArg _ hLocal.symm

lemma nonTree [NoCrossing] : ∃ p : Price K «S», NonTree p.d := by
  by_contra! h
  exact NoCrossing.impossible <| to_rule K <| by
    have auxLemma {a b } : bridge K a b ≠ 0 := Raw.edge_ne _ _ _ _
    refine AsymptoticOrder.buy
      (AsymptoticOrder.of_prices _ _ F Set.finite_singleton _ J
      (Set.finite_singleton _ |>.insert _) F live K J) rfl
    use cross K, rfl, mul_ne_zero auxLemma <| auxLemma
    rintro p _ (rfl )
    have pair a b c d : p _ = p.d a b + p.d c d :=
      p.mul auxLemma <| auxLemma
    have g : p F cross K ≤ max w p Side₁ K w p Side₂ K
    simpa only [Raw.prod_obj, pair] using le_of_not_gt (h p ⟨0,2,1,3,·⟩)
    rcases le_max_iff.mp g with g|g
    use Side₁ K, .inl rfl
    use Side₂ K, .inr rfl
end Square

/-- Planar prices exist despite dual tests only asking about small functionals. -/
lemma plane [NoCrossing] K [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree K
  exact Cube.Geodesic.plane p h
