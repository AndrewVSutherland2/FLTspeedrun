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
abbrev S := Fin 4

variable (K : Type) [Field K]
abbrev bridge (a b : S) := (Raw.edge K a b <| Fin 2).obj
abbrev Side₁ := bridge K 0 1 * bridge K 2 3
abbrev Side₂ := bridge K 0 3 * bridge K 2 1
abbrev diagonal := (Raw.edge K 0 2 <| Fin 2).prod <| Raw.edge K (1 : S) 3 <| Fin 2
abbrev cross := (diagonal K).obj
def stock : Set <| Obj K S := {Side₁ K, Side₂ K}
lemma live : Live <| stock K :=
  ⟨_, .inl rfl, mul_ne_zero (Raw.edge_ne K _ _ _) <| Raw.edge_ne K _ _ _⟩
lemma mask_iso {a b r s : Raw K S} (h : Mask a b)
    (hs : s.obj = b.obj) (hr : r.obj = a.obj) (hn : r.obj ≠ 0) : Mask r s := by
  by_cases hz : s.obj = 0
  use fun _ => 0, Layout.pure_const .., fun _ => .inl rfl
  simp [Raw.obj_zero.mp hz]
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite r.X
  obtain ⟨e, he, ve⟩ := Raw.iso_of hr hn
  obtain ⟨f, hf, vf⟩ := Raw.iso_of hs hz
  obtain ⟨k, hk, h01, val⟩ := h
  use fun x => k (e x.1, f x.2), hk.pull fun i _ _ h => ⟨he i h.1, hf i h.2⟩, fun x => h01 _
  intro x
  rw [vf,val, finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  simpa only [ve] using (e.sum_comp _).symm

abbrev pair (a b c d : S) n := (Raw.edge K a b <| Label n).prod <| Raw.edge K c d <| Label n
abbrev target n := pair K 0 2 1 3 n
abbrev bdry u v := (pair K 0 1 2 3 u).prod <| pair K 0 3 2 1 v
lemma pair_power {a b c d } n :
    (bridge K a b * bridge K c d) ^ n = (pair K a b c d n).obj := by
  simp  [pair, bridge, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv K _ _
    (Fintype.equivOfCardEq _ : (Fin n → Fin 2) ≃ Label n)]

lemma stock_split {x } {n : ℕ} (h : x ∈ stock K ^ n) :
    ∃ u v, u + v = n ∧ x = Side₁ K ^ u * Side₂ K ^ v := by
  induction n generalizing x with
  | zero => simpa 
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨u,v,rfl,rfl⟩ := ih ha
    rcases hb with rfl | hb
    use u+1, v
    constructor
    omega
    rw [pow_succ, mul_right_comm]
    obtain rfl  := hb
    use u, v+1
    constructor
    omega
    simp [pow_succ,mul_assoc]

abbrev X n := (Label n × Label n) × Label n × Label n
lemma direct {n } {f : X n → K}
    (h : (n, (Raw.of (target K n).lay f).obj) ∈ MaskedPackets (stock K)) :
    ∃ u v, u+v = n ∧ Mask (bdry K u v) (Raw.of (target K n).lay f) := by
  obtain ⟨a,b,ha,hb,m⟩ := h
  obtain ⟨u,v,e,r⟩ := stock_split K ha
  refine ⟨u,v,e,mask_iso K m hb.symm ?_ ?_⟩
  simp [r, pair_power]
  simp 

variable {u v n : ℕ}
abbrev diag (i j : Label u) (a b : Label v) : (bdry K u v).X := (((i,i),(j,j)),((b,b),(a,a)))
abbrev same (t : Label n) : X n := ((t,t),(t,t))
lemma diag_sum (f : (bdry ..).X → K) :
    ∑ y , (bdry K u v).val y * f y =
      ∑ i, ∑ j, ∑ a, ∑ b, f (diag K i j b a) := by
  simp only [Fintype.sum_prod_type, mul_assoc,  Finset.mul_sum]
  simp [wire, diag]

/-- A pure zero-one mask factors into local zero-one masks by taking supports. -/
lemma factor_mask {J } {L : Layout ..} {k }
    (h : L.Pure k) (h01 : ∀ x, k x = 0 ∨ k x = 1) :
    ∃ g : S → J → ℤ, (∀ i, L.At i <| g i) ∧ (∀ i x, |g i x| ≤ 1) ∧
      ∀ x, k x = ∏ i, g i x := by
  obtain ⟨f,hf,eq⟩ := h.factor_all
  refine ⟨fun i x => if f i x = 0 then 0 else 1,
    fun i x y h => by simp [hf i x y h], fun i x => by simp; split <;> simp, ?_⟩
  intro x
  rcases h01 x with z|z
  obtain ⟨i,hi,hu⟩ := Finset.prod_eq_zero_iff.mp <| (eq x).symm.trans z
  exact z ▸ (Finset.prod_eq_zero (f := fun j => if f j x = 0 then (0:ℤ) else 1) hi
    <| ite_eq_left hu).symm
  refine z.trans (Finset.prod_eq_one fun i hi => ite_eq_right fun hn => ?_).symm
  exact one_ne_zero
    <| z.symm.trans <| (eq x).trans <| Finset.prod_eq_zero  hi hn

def rel (t : Term n) (x : X n) := t.contract x.1.1 x.2.1 x.1.2 x.2.2

/-- Contracting the mask with a stock word leaves four tables and two
pairs of summed labels. Each vertex can see only its incident labels. -/
lemma represent {f : X n → K} (h : (n, (Raw.of (target K n).lay f).obj) ∈ MaskedPackets (stock K)) :
    ∃ t , ∀ x, f x = rel t x := by
  obtain ⟨u,v,e,k,hk,h01,hval⟩ := direct K h
  obtain ⟨g, hg, small, hprod⟩ := factor_mask hk h01
  let G s  := fun x i a => g s (diag K i i a a,same x)
  use ⟨u,v,e.le,G 0,G 1,G 2,G 3,fun _ _ _ => small ..,fun _ _ _ => small ..,
    fun _ _ _ => small ..,fun _ _ _ => small ..⟩
  intro x
  have r : f x = ∑ᶠ y, (bdry ..).val y * k (y,x) := hval x
  rw [r, finsum_eq_sum_of_fintype, diag_sum ..]
  simp only [rel,Term.contract,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hprod, Fin.prod_univ_four]
  congr 1
  apply congrArg₂ _ <| congrArg₂ _ (congrArg₂ ..) ..
  all_goals apply hg; simp  

lemma bridge_ne {a b } : bridge K a b ≠ 0 := Raw.edge_ne _ _ _ _
lemma buy (h : ∀ p : Price K S, ¬ NonTree p.d) : AsymptoticSpan (cross K) <| stock K := by
  refine AsymptoticOrder.buy
    (AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) (live K) ?_) rfl
  use cross K, rfl, mul_ne_zero (bridge_ne K) <| bridge_ne K
  rintro p _ (rfl )
  have pair a b c d : p _ = p.d a b + p.d c d :=
    p.mul (bridge_ne K) <| bridge_ne K
  have g : p (cross K) ≤ max (p <| Side₁ K) (p <| Side₂ K)
  simpa only [Raw.prod_obj, pair] using le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  use Side₁ K, .inl rfl
  use Side₂ K, .inr rfl

def Y {n } (x : X n) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0
lemma target_val {n } (x : X n) : (target ..).val x = (Y x:K) := by
  by_cases h : x.1.1 = x.1.2 <;> by_cases g : x.2.1 = x.2.2 <;> simp [Y,wire,h,g]

lemma small_card {n D N : ℕ} (hD : 0 < D) (hn : 2*D ≤ n)
    (h : (N:ℝ) ≤ 2^(1/(2*(D:ℝ))*n)) : N ≤ 2^(n/D) := by
  suffices he : 1 / (2*(D:ℝ)) * n ≤ ↑(n/D) by
    exact_mod_cast h.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  rw [one_div, inv_mul_eq_div, div_le_iff₀ <| by positivity]
  have x := Nat.mod_lt n hD
  have y := Nat.mod_add_div n D
  rw [← mul_assoc, mul_comm _ 2, mul_assoc, mul_comm _ (D:ℝ)]
  exact_mod_cast by omega

variable [CharZero K]
lemma to_rule (h : AsymptoticSpan (cross K) <| stock K) : CrossingRule := by
  intro A D hD
  obtain ⟨B,_,sub,bought⟩ := h.mask (live K) (A+1) (by positivity) (1/(2*D)) <| by positivity
  filter_upwards [bought, eventually_ge_atTop _] with n tk hn
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk _ _ _ (pair_power ..).symm
  choose t eq using fun i : W => represent K  
    <| masked_word <| words_mono sub <| mem _ i.property
  let e := (Fintype.equivFin ↥W).symm
  refine ⟨_, fun j => t <| e j, ?_, ?_⟩
  simpa  using small_card hD hn card
  intro U inst a b c d f hf hz
  let φ u  := ((a u,c u),(b u,d u))
  let g x := ∑ u, if φ u = x then f u else 0
  have pairSum (v : X n → ℤ) : ∑ x, g x * v x = ∑ u, f u * v (φ u)
  simp [g, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_comm]
  have hsize x : ShortEntry ((A+1)*n) (g x:K)
  refine ShortEntry.int _ <| le_trans (show |(g x:ℝ)| ≤ 2^(A*n) by
    exact_mod_cast (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => by
      split <;> simp).trans hf)) ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le <| by norm_num
  push_cast
  nlinarith
  have annih i : ∑ x, g x * rel (t i) x = 0
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [pairSum]
  exact hz j
  change ∑ u, f u * Y (φ u) = 0
  rw [← pairSum]
  apply Int.cast_injective (α := K)
  push_cast
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) <| test _ hsize fun w hw => by
    rw [show w = fun x => (rel ..:K) from funext <| eq ⟨w,hw⟩]
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast : ℤ → K) <| annih _
  exact congrArg _ (target_val ..).symm

lemma nonTree [NoCrossing] : ∃ p : Price K S, NonTree p.d := by
  by_contra! h
  exact NoCrossing.impossible <| to_rule K <| buy K h
end Square

/-- Planar prices exist despite dual tests only asking about small functionals. -/
lemma plane [NoCrossing] K [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree K
  exact Cube.Geodesic.plane p h
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
