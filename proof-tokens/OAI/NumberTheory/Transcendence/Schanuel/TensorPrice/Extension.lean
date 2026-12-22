-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# TensorPrice: stretching sites, price extension.

We can insert sites and bound the extended price by the
average cost for two ways of moving the sites back.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
lemma AsymptoticSpan.unmap {x } {i } {f }
    {Y : Set <| Obj K S'} {Z : Set <| Obj K S}
    (h : AsymptoticSpan (Obj.map i x) Y) (hi : Function.LeftInverse f i)
    (g : (Packets Y).pre i ⊆ Packets Z) : AsymptoticSpan x Z := by
  intro c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  use A.pre i, Alpha.finite_pre hf hi, fun p hp => g <| ha hp
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi

/-- Pull a transaction back to the original sites.
The retraction on the supply may depend on the supply word. -/
lemma AsymptoticOrder.retract {i } {A Z } {Y : Set <| Obj K S'}
    (h : AsymptoticOrder (Obj.map i '' A) Y) [Finite I] [Nonempty I] (f : I → S' → S)
    (hf : ∀ j, Function.LeftInverse (f j) i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → ∃ j, Obj.map (f j) y ∈ Z^m) : AsymptoticOrder A Z := by
  intro T _ _ r m x hx s z hr
  let d : T → I → T := fun a _ => a
  let e : I → (I → T) → T := fun j u => u j
  have hed j : Function.LeftInverse (e j) d
  grind
  let b  := fun s j => r <| f j s
  have hr' := hr.map d
  simp at hr'
  apply (h _ b m _ (by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_, ⟨x,hx,rfl⟩,?_⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from by grind]) _ _ hr').unmap <| hed Classical.ofNonempty
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have k' := k.map <| e j
  rw [map_mul,map_pow,(by
    rw [Obj.map_map,Obj.map_map]
    rfl : Obj.map _ (Obj.map b y) = Obj.map r _),Obj.leftInverse_map <| hed j,Obj.leftInverse_map <|
      hed j] at k'
  refine ⟨_,?_,k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  grind [Set.mul_mem_mul]

/-- Round-robin balancing. -/
lemma balance {k m } (hk : 0 < k) (w : Fin (k*m) → ℝ) b M (hw : ∀ i, w i ∈ Set.Icc 0 M)
    (h : ∑ i, w i ≤ m*b) : ∃ e : Fin m × Fin k ≃ Fin _, ∀ i, ∑ j, w (e (i,j)) ≤ b + M := by
  obtain _|k := k
  omega
  let e := (Equiv.prodComm ..).trans <| finProdFinEquiv.trans <| Tuple.sort w
  use e
  intro i
  have dif i' : ∑ j, w (e (i,j)) ≤ ∑ j, w (e (i',j)) + M
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ _]
  apply add_le_add <| (Finset.sum_le_sum fun j _ => ?_).trans
    <| le_add_of_nonneg_left (hw _).1
  grind
  apply Tuple.monotone_sort ..
  change i.val + m*j.val ≤ i'.val + m*(j.val + 1)
  rw [Nat.mul_add];omega
  rw [← mul_le_mul_iff_right₀ <| Nat.cast_pos.mpr <| Nat.zero_lt_of_lt i.isLt]
  have d := Finset.sum_le_sum (s := Finset.univ) fun i' _ => dif i'
  simp only [Finset.sum_add_distrib, (Fintype.sum_prod_type _).symm.trans <| e.sum_comp _,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  grind

section
variable [Fintype I] [Nonempty I] (p : Price K S)
  (i : S → S') (f : I → S' → S) (hf : ∀ j, Function.LeftInverse (f j) i)
  (t : I → ℝ) (ht : ∀ j, 0 ≤ t j) (hone : ∑ j, t j = 1)

include ht hone in
lemma some_le_average (c : I → ℝ) : ∃ j, c j ≤ ∑ l, t l * c l := by
  obtain ⟨j,hj⟩ := Finite.exists_min c
  use j, calc
    c j = ∑ l, t l * c j := by rw [← Finset.sum_mul,hone,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hj _) <| ht _

include hf ht hone
/-- Core consistency proof. -/
lemma stretch_bound A Y b
    (hb : ∀ y ∈ Y, ∑ j, t j * p (Obj.map (f j) y) ≤ b) (h : Menu.R (Menu.map i A) Y) :
    p.pay A ≤ b := by
  -- Pool W of retracted options
  let W := Finset.univ.sup' Finset.univ_nonempty fun j => Menu.map (f j) Y
  have mem j y (hy : y ∈ Y) : Obj.map (f j) y ∈ W :=
    (Menu.mem_sup' _).mpr ⟨j,Finset.mem_univ _,Menu.mem_map.mpr <| by grind⟩
  let M := p.pay W
  apply Tropical.le_of_amortized M
  intro k hk
  -- Z = cheap k-bundles
  rw [← p.pay_pow]
  suffices H : Menu.R _ ⟨{x | x ∈ W^k ∧ p x ≤ k*b+M}, (W^k).finite.subset
    fun _ hx => hx.1, by
      obtain ⟨y,hy,z⟩ := Y.live
      obtain ⟨j,hj⟩ := some_le_average t ht hone _
      refine ⟨_, ⟨Menu.pow_mem (mem j y hy) k,?_⟩, pow_ne_zero k <| by simp_all⟩
      simp
      exact (mul_le_mul_of_nonneg_left (hj.trans <| by simp_all) <| by positivity).trans
        <| le_add_of_nonneg_right <| p.pay_nonneg _⟩ from
    (p.pay_tx H).trans <| p.pay_le.mpr fun _ hx => hx.2
  apply AsymptoticOrder.retract (by
    simp
    exact AsymptoticOrder.pow h _ : Menu.R (Menu.map i _) <| Y^k) f hf
  intro m y hy
  rw [Menu.coe_pow, ← pow_mul] at hy
  obtain ⟨w,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  obtain ⟨j,hj⟩ := some_le_average t ht hone fun j => ∑ l, p (Obj.map _ <| w l)
  simp_rw [Finset.mul_sum] at hj
  -- transpose averages, infer one cheap retraction for this word
  rw [Finset.sum_comm] at hj
  let x := fun l => Obj.map (f j) <| w l
  have hx l : x l ∈ W := mem _ _ <| hw l
  obtain ⟨e,he⟩ := balance hk _ _ M (fun l => ⟨p.nonneg _,p.le_pay <| hx l⟩) (by
    calc
      _ ≤ ∑ _l , b := hj.trans <| Finset.sum_le_sum <| by simp_all
      _ = _ := by simp; ring : ∑ l, p _ ≤ m*(k*b))
  -- split into cheap k-bundles
  use j, Set.mem_pow_iff_prod.mpr ⟨_, fun u =>
    ⟨Set.mem_pow_iff_prod.mpr ⟨_,fun _ => hx _,rfl⟩,
      (p.prod_le ..).trans <| he u⟩,?_⟩
  rw [map_prod]
  exact (Fintype.prod_prod_type _).symm.trans <| e.prod_comp _

lemma stretch_finite [Finite S'] :
    ∃ q : Price .., q.pull i = p ∧
      ∀ x, q x ≤ ∑ j, t j * p (Obj.map (f j) x) := by
  let r x := ∑ j, t j * p (Obj.map (f j) x)
  let L m b := ∃ A, Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu ..) b := ∀ x ∈ m, r x ≤ b
  have up {x} h : U (Menu.single x h) <| r x
  intro 
  simp_all
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) (⟨⟨1,map_one _,p.pay_one⟩,
      by
        rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
        have e j := Obj.leftInverse_map (hf j) x
        simpa  [r,e,← Finset.sum_mul,hone] using p.le_pay hx,
      by
        rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
        exact ⟨_,by simp,p.pay_mul ..⟩,
      by
        rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
        apply le_trans _ <| add_le_add (ha x hx) <| hb y hy
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        simpa only [map_mul, mul_add] using mul_le_mul_of_nonneg_left (p.mul_le ..) <| ht j,
      by
        rintro _ _ _ _ ha hb x (h|h)
        exact le_max_of_le_left <| ha x h
        exact le_max_of_le_right <| hb x h⟩ : Tropical.Constraints L U) <| by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  use q, Price.ext_pay fun A => (q.pay_pull ..).trans <| he _ _ <| by grind
  intro x
  by_cases z : x = 0
  simp_all
  rw [← q.pay_single z]
  grind
end

lemma stretch [Finite S'] p i (f g : S' → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    t (ht : t ∈ Set.Icc 0 1) :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  simpa  using stretch_finite p i (fun b  => cond b f g)
    (by grind) (fun b => cond b ..)
    (by grind) <| by simp
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
