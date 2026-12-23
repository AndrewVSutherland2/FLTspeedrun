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
variable {K «S» S' I : Type} [Field K]
lemma AsymptoticSpan.unmap {x i f }
    {Y : Set <| Obj K S'} {«Z» : Set <| Obj K «S»} : AsymptoticSpan G Obj.map i x Y →
        Function.LeftInverse f i → V Packets Y pre i ⊆ Packets «Z» → AsymptoticSpan x «Z» :=
  by
  intro h hi g c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  use A.pre i, Alpha.finite_pre hf hi, μ p hp g <| ha hp
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi

/-- Pull a transaction back to the original sites.
The retraction on the supply may depend on the supply word. -/
lemma AsymptoticOrder.retract {i A «Z» } {Y : Set <| Obj K S'}
    (h : AsymptoticOrder (Obj.map i '' A) Y) [Finite I] [Nonempty I] (f : I → S' → «S»)
    (hf : Q j Function.LeftInverse F f j i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → E j Obj.map F f j y ∈ «Z»^m) : AsymptoticOrder A «Z» := by
  intro «T» _ _ r m x hx s z hr
  let d : «T» → I → «T» := μ a _ a
  let e : I → (I → «T») → «T» := μ j «u» «u» j
  have hed j : Function.LeftInverse F e j d
  grind
  let b  := μ s j r <| f j s
  have hr' := hr.map d
  simp at hr'
  apply h _ b m _ (by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_, receipt x hx rfl,J⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from by grind]) _ _ hr' |>.unmap <| hed Classical.ofNonempty
  rintro ⟨n,«u»⟩ ⟨«w»,hw,«k»⟩
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have k' := k.map <| e j
  rw [map_mul,map_pow,(by
    rw [Obj.map_map,Obj.map_map]
    rfl : Obj.map _ G Obj.map b y = Obj.map r _),Obj.leftInverse_map <| hed j,Obj.leftInverse_map <|
      hed j] at k'
  refine receipt _ J k'
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  grind [Set.mul_mem_mul]

/-- Round-robin balancing. -/
lemma balance {«k» m} (hk: OVal «k») («w»: Fin M «k» m → ℝ) b «M»: (Q i «w» i ∈ Set.Icc 0 «M») →
    S i «w» i
    ≤ m*b → ∃ e : Fin m × Fin «k» ≃ Fin _, Q i S j «w» F e (i,j) ≤ b + «M» :=
  by
  intro hw h
  obtain _|«k» := «k»
  omega
  let e := Equiv.prodComm .. |>.trans <| finProdFinEquiv.trans <| Tuple.sort «w»
  use e
  intro i
  have dif i' : S j «w» F e (i,j) ≤ S j «w» F e (i',j) + «M»
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ _]
  apply add_le_add <| (Finset.sum_le_sum μ j _ J).trans
    <| le_add_of_nonneg_left (hw _).1
  grind
  apply Tuple.monotone_sort ..
  change i.val + m*j.val ≤ i'.val + m*u j.val
  rw [Nat.mul_add];omega
  rw [← mul_le_mul_iff_right₀ <| Nat.cast_pos.mpr <| Nat.zero_lt_of_lt i.isLt]
  have d := Finset.sum_le_sum (s := Finset.univ) μ i' _ dif i'
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type _ |>.symm.trans <| e.sum_comp _,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  grind

section
variable [Fintype I] [Nonempty I] (p : Price K «S»)
  (i) (f : I → S' → «S») (hf : Q j Function.LeftInverse F f j i)
  (t : I → ℝ) (ht : Q j Z t j) (hone : S j t j = 1)

include hf ht hone

lemma stretch_finite [Finite S'] :
    ∃ q : Price .., q.pull i = p ∧
      Q x q x ≤ S j t j * p G Obj.map F f j x := by
  let r x := S j t j * p G Obj.map F f j x
  let L m b := E A Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu ..) b := Local x m r x ≤ b
  have up {x} h : U G Menu.single x h <| r x
  intro
  simp_all
  obtain ⟨v,hv,he,hb⟩:= Menu.compatible.extend coin_unit F up coin_ne T ⟨receipt 1 F map_one _
      p.pay_one,
      by
        rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
        have e j := Obj.leftInverse_map F hf j x
        simpa  [r,e,← Finset.sum_mul,hone] using p.le_pay hx,
      by
        rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨«B»,rfl,rfl⟩
        exact receipt _ (by simp) p.pay_mul ..,
      by
        rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
        apply le_trans _ <| add_le_add G ha x hx <| hb y hy
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        simpa only [map_mul, mul_add] using mul_le_mul_of_nonneg_left Res p.mul_le <| ht j,
      by
        rintro _ _ _ _ ha hb x (h|h)
        exact le_max_of_le_left <| ha x h
        exact le_max_of_le_right <| hb x h⟩ G Tropical.Constraints L U <| by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact (by
      have auxLemma (c : I → ℝ) : E j c j ≤ S l t l * c l
      obtain ⟨j,hj⟩ := Finite.exists_min c
      use j, calc
        c j = S l t l * c j := by rw [← Finset.sum_mul,hone,one_mul]
        _ ≤ _ := Finset.sum_le_sum μ _ _ mul_le_mul_of_nonneg_left F hj _ <| ht _
      intro hb h
      let «W» := Finset.univ.sup' Finset.univ_nonempty ν j Menu.map F f j Y
      have mem j y (hy : y ∈ Y) : Obj.map F f j y ∈ «W» :=
        Menu.mem_sup' _ |>.mpr receipt j F Finset.mem_univ _ Menu.mem_map.mpr <| by grind
      let «M» := p.pay «W»
      apply Tropical.le_of_amortized «M»
      intro «k» hk
      -- Z = cheap k-bundles
      rw [← p.pay_pow]
      suffices H : Menu.R _ ⟨{x | x ∈ «W»^«k» ∧ p x ≤ «k»*b+«M»}, «W»^«k» |>.finite.subset
        μ _ hx hx.1, by
          obtain ⟨y,hy,z⟩ := Y.live
          obtain ⟨j,hj⟩ := auxLemma _
          refine receipt _ ⟨Menu.pow_mem W mem j y hy «k»,J⟩ pow_ne_zero «k» <| by simp_all
          simp
          exact (mul_le_mul_of_nonneg_left (hj.trans <| by simp_all) <| by positivity).trans
            <| le_add_of_nonneg_right <| p.pay_nonneg _⟩ from
        V p.pay_tx H trans <| p.pay_le.mpr μ _ hx hx.2
      apply AsymptoticOrder.retract (by
        simp
        exact AsymptoticOrder.pow h _ : Menu.R G Menu.map i _ <| Y^«k») f hf
      intro m y hy
      rw [Menu.coe_pow, ← pow_mul] at hy
      obtain ⟨«w»,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
      obtain ⟨j,hj⟩ := auxLemma ν j S l p G Obj.map _ F «w» l
      simp_rw [Finset.mul_sum] at hj
      -- transpose averages, infer one cheap retraction for this word
      rw [Finset.sum_comm] at hj
      let x := (Obj.map F f j <| «w» ·)
      have hx l : x l ∈ «W» := mem _ _ <| hw l
      obtain ⟨e,he⟩ := balance hk _ _ «M» (⟨p.nonneg _,p.le_pay <| hx ·⟩) (by
        calc
          _ ≤ S _l b := hj.trans <| Finset.sum_le_sum <| by simp_all
          _ = _ := by simp; ring : S l p _ ≤ m*M «k» b)
      -- split into cheap k-bundles
      use j,Set.mem_pow_iff_prod.mpr ⟨_,ν «u» mk F Set.mem_pow_iff_prod.mpr ⟨_,k hx _,rfl⟩
          p.prod_le .. |>.trans <| he «u»,J⟩
      rw [map_prod]
      exact Fintype.prod_prod_type _ |>.symm.trans <| e.prod_comp _ : (Local y Y S j t j * p
          G Obj.map F f j y ≤ b) → Menu.R
        G Menu.map i A Y → p.pay A ≤ b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  use q, Price.ext_pay ν A q.pay_pull .. |>.trans <| he _ _ <| by grind
  intro x
  by_cases z : x = 0
  simp_all
  rw [← q.pay_single z]
  grind
end

lemma stretch [Finite S'] p i (f g : S' → «S»)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    t : t ∈ Set.Icc 0 1 → ∃ q : Price K S', q.pull i = p ∧
      Q x q x ≤ C 1 t * p G Obj.map f x + t * p G Obj.map g x := by
  intro ht
  simpa  using stretch_finite p i (cond · f g)
    (by grind) (cond · ..)
    (by grind) <| by simp
