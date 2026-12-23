-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Dual bounds for words of tensors
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K «S» S' I «X» : Type} [Field K]
section ShortEntry
variable {x y : K} {a b}
lemma ShortEntry.mono : ShortEntry a x → a ≤ b → ShortEntry b x :=
  names h g «k» ⟨h «k» |>.1, ν σ h «k» |>.2 σ |>.trans
    <| Real.rpow_le_rpow_of_exponent_le (by norm_num) g⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry B a b <| x*y :=
  by
  intro «k»
  use (h «k»).1.mul (g «k»).1
  intro σ
  rw [map_mul,norm_mul,Real.rpow_add <| by norm_num]
  apply mul_le_mul (h «k» |>.2 σ) (g «k» |>.2 σ) <| norm_nonneg _
  positivity

lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ eK a) : ShortEntry a T n K :=
  by
  intro
  constructor
  exact isIntegral_intCast _
  simpa
lemma ShortEntry.sum [Fintype I] (f : I → K) (h : Q i ShortEntry a <| f i) :
    ShortEntry B F bits I a <| S i f i := by
  intro «k»
  use IsIntegral.sum _ μ i _ h i «k» |>.1
  intro σ
  rw [map_sum,Real.rpow_add <| by norm_num]
  calc
    _ ≤ S _ eK a := norm_sum_le .. |>.trans <| Finset.sum_le_sum μ i _ h i «k» |>.2 σ
    _ = _ * _ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right F card_le_rpow_bits I <| by positivity
end ShortEntry

section DualBound
variable {A «B» : Set G Obj K «S»} {c b c' b'}
variable {x}

lemma Tests.zero A c b [Fintype «X»] (L : Layout «S» «X») :
    Tests A c b L (0 : «X» → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num) b,by simp,by simp⟩

lemma DualBound.zero (A : Set <| Obj K «S») c b : DualBound A c b 0 := by
  intro «X» _ L t e
  have  := Raw.obj_zero.mp e
  simp_all [Tests.zero]

lemma Tests.of_family {«J» } [Fintype «X»] {L t }
    («u»: Finset «J») («w»: «J» → «X» → K): T u.card ℝ ≤ eK b →
        (Local i «u» X Raw.of L F «w» i obj ∈ A) →
        (∀ f : «X» → K, (Q x ShortEntry c <| f x) →
      (Local i «u» S x f x * «w» i x = 0) → S x f x * t x = 0) → Tests A c b L t := by
  intro hb hw h
  refine ⟨_,Nat.cast_le.mpr Finset.card_image_le |>.trans hb,
    J,names f ht g h f ht μ _ hi g _ <| Finset.mem_image_of_mem _ hi⟩
  grind

section
variable [Fintype «X»] {L } {t : «X» → K} (h : Tests A c b L t)
include h in
lemma Tests.ticket : DualBound A c b X Raw.of L t obj := by
  intro Y fy «M» s he
  by_cases z : X Raw.of «M» s obj = 0
  exact DualBound.zero A c b _ «M» s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Q y s y = t _ at hv
  obtain ⟨«W»,hb,hw,h⟩ := h
  apply Tests.of_family «W» (μ «w» y «w» <| e y) hb
  intro «w» hwi
  have eq : (Raw.of «M» («w» <| e ·)).obj = X Raw.of L «w» obj :=
    Raw.obj_eq.mpr <| .inl receipt e hl k rfl
  grind
  intro f ht g
  simp_rw [hv]
  rw [← e.symm.sum_comp]
  simp
  apply h _ k ht _
  intro «w» hwi
  rw [← e.sum_comp]
  simpa using g _ hwi

lemma DualBound.refl (h : x ∈ A) c : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],names _ _ g by
  apply g
  simp⟩
lemma DualBound.mono : DualBound A c b x → A ⊆ «B» → c' ≤ c → b ≤ b' → DualBound «B» c' b' x := by
  intro h hab hc hb «X» _ L t e
  obtain ⟨«W»,hw,hA,g⟩ := h _ _ _ e
  use «W», hw.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) hb, μ _ hw hab <| hA _ hw,
    μ f ht g f ν x ht x |>.mono hc

include h in
lemma Tests.mono (hab : A ⊆ «B») (hc : c' ≤ c) (hb : b ≤ b') : Tests «B» c' b' L t :=
  h.ticket.mono hab hc hb _ _ _ rfl

include h in
lemma Tests.trans (g: Q «w» X Raw.of L «w» obj ∈ A →
    Tests «B» c b' L «w»): Tests «B» c B b b' L t:= by
  obtain ⟨«W»,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun «w» : «W» => g «w» <| hA «w» w.prop
  refine ⟨Finset.univ.biUnion W',J, J,names f ht r h f ht J⟩
  rw [Real.rpow_add <| by norm_num]
  apply Nat.cast_le.mpr Finset.card_biUnion_le |>.trans
  simp
  apply (Finset.sum_le_card_nsmul _ _ _ μ «w» _ hw' «w»).trans
  simpa  using mul_le_mul_of_nonneg_right hw
    <| Real.rpow_nonneg (by norm_num) b'
  grind
  intro «w» hm
  exact hg ⟨«w»,hm⟩ f ht μ z hz r z <| Finset.mem_biUnion.mpr receipt _ F Finset.mem_univ _ hz
end

lemma DualBound.trans (h : DualBound A c b x)
    (g : Local y A DualBound «B» c b' y) :
    DualBound «B» c B b b' x := fun «X» _ L t e => h _ _ _ e |>.trans μ _ hw g _ hw _ _ _ rfl

end DualBound

/-! ### Alphabet combinatorics -/

section
variable {A «B» : Alpha K «S»} {x y : Obj K «S»} {m n}
lemma word_single (h : (m,x) ∈ A) (hm : OVal m) : x ∈ Words A m :=
  Submonoid.subset_closure receipt _ G .intro h hm rfl
lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) : x*y ∈ Words A B m n :=
  Submonoid.closure A.generators |>.mul_mem h g
lemma word_one : 1 ∈ Words A 0 := Submonoid.one_mem <| Submonoid.closure A.generators

lemma words_mono : A ⊆ «B» → Words A n ⊆ Words «B» n := names h _ hx Submonoid.closure_mono
    F Set.image_mono G Set.inter_subset_inter_left _ h hx

@[elab_as_elim]
lemma word_induction {p : ℕ → Obj .. → Prop} (h : x ∈ Words A n) (one : p 0 1)
    (atom : R m x OVal m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p B m n M x y) : p n x := by
  apply Submonoid.closure_induction (motive := μ i _ p i.1.toAdd i.2) _ one (fun _ _ _ _ => mul
    _ _ _ _) h
  rintro _ ⟨⟨m,y⟩,⟨hy,hm⟩,rfl⟩
  exact atom m y hm hy

lemma word_union : x ∈ Words (A ∪ «B») m → ∃ i j, i+j=m ∧ x ∈ Words A i * Words «B» j := by
  intro h
  refine word_induction h ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩ J J
  rintro n x hn (g|g)
  exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
  exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨«k»,l,rfl,c,hc,d,hd,rfl⟩
  exact ⟨_,_,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩

lemma word_singleton : x ∈ Words {(n,y)} m → ∃ «k» ≤ m, m = n*«k» ∧ x = y^«k» := by
  intro h
  refine word_induction h ⟨0,le_rfl,mul_zero _ |>.symm,pow_zero _ |>.symm⟩ J J
  intro m x hm hx
  have e := Prod.mk.inj <| Set.mem_singleton_iff.mp hx
  rw [e.1,e.2]
  use 1, e.1 ▸ hm, mul_one _ |>.symm, pow_one _ |>.symm
  rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
  use i+j, Nat.add_le_add hi hj, mul_add .. |>.symm, pow_add .. |>.symm

lemma Packets.mono {U «V» : Set <| Obj K «S»} : U ⊆ «V» → Packets U ⊆ Packets «V» :=
  fun h _ receipt x hx g => receipt x G Set.pow_subset_pow_left h hx g
end

/-! ### Product of tickets -/

section
/-- Our weight bound. For the zero object any weight works. -/
def Raw.Light (r : Raw K «S») (c : ℝ)  :=
  E d d ≠ 0 ∧ Q i ShortEntry C c F bits r.X <| d * r.val i
def Obj.Light (x : Obj K «S») (c : ℝ)  := ∃ r : Raw .., r.obj = x ∧ r.Light c

variable {x y : Obj K «S»} {a b c}
lemma Obj.light_obj {r : Raw K «S»} : r.obj.Light c ↔ r.Light c := by
  refine ⟨fun ⟨s,e,d,hd,h⟩ => J,(⟨r,rfl,·⟩)⟩
  use d, hd
  intro
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  simpa [bits_congr f,hv] using h _
  simpa [z] using by
    intro
    use isIntegral_zero
    simp; positivity

lemma Obj.Light.mono : x.Light a → a ≤ b → x.Light b := μ h hab let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,ν i by
  apply g i |>.mono
  gcongr⟩

lemma Obj.Light.one : (1 : Obj K «S»).Light 0 :=
  by
  use Raw.one .., rfl, 1, one_ne_zero
  intro
  rw [bits_subsingleton,sub_zero,one_mul]
  intro
  constructor
  exact isIntegral_one
  simp

section
variable (h : x.Light a)
include h
lemma Obj.Light.mul (g : y.Light b) : x*y |>.Light <| a+b := by
  obtain ⟨r,rfl,d,hd,«u»⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  use r.prod s, rfl, d*e, mul_ne_zero hd he
  rintro ⟨i,j⟩
  have : Nonempty r.X := .intro i
  have : Nonempty s.X := .intro j
  change ShortEntry _ <| d*e*(r.val i * s.val j)
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact «u» i |>.mul <| v j

lemma Obj.Light.pow (n : ℕ) : x^n |>.Light <| a*n := by
  induction n with
  | zero => simpa using Obj.Light.one ..
  | succ n ih => simpa  [pow_succ,mul_add] using ih.mul h
end

open NumberField in
lemma Obj.exists_light (x : Obj K «S») : E a Z a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases «k» : NumberField K
  swap
  use 0, le_rfl, r, rfl, 1, one_ne_zero, μ _ h «k» h |>.elim
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 K r.val
  let D := algebraMap _ K d.val
  obtain ⟨«C»,hC⟩ := (Set.finite_range fun j : r.X × (K →+* ℂ) => ‖j.2 <| D * r.val j.1‖).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt «C» (by norm_num : T 1 ℝ <2)
  use n + bits r.X, add_nonneg (by positivity) <| bits_nonneg _, r, rfl, D, (map_eq_zero_iff _ <|
    IsFractionRing.injective ..).not.mpr <| nonZeroDivisors.ne_zero d.prop
  intro i
  refine Function.const _ mk J ν σ J
  obtain ⟨z,hz⟩ := h i
  rw [Algebra.smul_def] at hz
  exact hz ▸ z.prop
  simpa  using V hC F Set.mem_range_self (i,σ) trans hn.le

lemma pierce [Fintype «X»] (t : «X» → K) («W» : Finset <| «X» → K)
    (h : ∀ f : «X» → K, (Q x ShortEntry B c a <| f x) →
      (Local «w» «W» S x f x * «w» x = 0) → S x f x * t x = 0)
    (r : Raw K «S») [Fintype r.X] (hr : r.obj.Light a)
    (f : «X» → r.X → K) (hf : R i j ShortEntry c <| f i j)
    (hw : Local «w» «W» S i S j f i j * («w» i * r.val j) = 0) :
    S i S j f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let «F» i := S j f i j * M d F r.val j
  have eq («w» : «X» → K) : S i «F» i * «w» i = d * S i S j f i j * («w» i * r.val j)
  simp only [«F»,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ by ring
  apply mul_eq_zero.mp _ |>.resolve_left hd
  rw [← eq]
  refine h «F» (ν i J) μ «w» hm by rw [eq,hw _ hm,mul_zero]
  apply (ShortEntry.sum _ ν j hf i j |>.mul <| g j).mono
  linarith

lemma DualBound.mul {A «B» } {p q }
    (h : DualBound A B c a p x) (g : DualBound «B» B c b q y)
    (ha : y.Light a) (hb : Local z A z.Light b) : DualBound M A «B» c B p q <| x*y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := (h _ _ _ rfl)
  obtain ⟨«V»,hv,hn,«G»⟩ := (g _ _ _ rfl)
  refine Tests.ticket <| Tests.of_family (U ×ˢ «V») (ν «w» tmul «w».1 «w».2) J J J
  rw [Finset.card_product,Nat.cast_mul,Real.rpow_add <| by norm_num]
  apply mul_le_mul hu hv
  positivity
  positivity
  rintro ⟨⟩ e
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
  exact Set.mul_mem_mul G hm _ hu <| hn _ hv
  intro f hf hw
  rw [Fintype.sum_prod_type]
  apply pierce _ _ H s ha _ μ _ _ hf _
  intro «u» hu
  rw [Finset.sum_comm]
  simp_rw [mul_comm _ <| s.val _]
  apply pierce _ _ «G» _ G hb _ G hm _ hu _ μ _ _ hf _
  intro v hv
  have eq := hw («u»,v) <| Finset.mem_product.mpr mk hu hv
  rw [Fintype.sum_prod_type] at eq
  rw [Finset.sum_comm]
  simpa [mul_comm ..] using eq

lemma words_light {A: Alpha K «S»}: A.Finite → E «R» Z «R» ∧ Q n Local x G Words A n x.Light
    <| «R»*n :=
  by
  intro h
  choose a _ ha using Obj.exists_light (K:=K)
  obtain ⟨«C»,hC⟩ := (h.image ν p a p.2).bddAbove
  let «R» := max 0 «C»
  have hR : Z «R» := le_max_left ..
  use «R», hR
  intro n x g
  refine word_induction g J J J
  simpa using Obj.Light.one ..
  intro m x hm hx
  exact ha x |>.mono <| V V hC ⟨_,hx,rfl⟩ trans Res le_max_right trans
    <| le_mul_of_one_le_right hR <| by exact_mod_cast hm
  intro _ _ _ _ a b
  simpa  [mul_add] using a.mul b
end

/-! ### Exact-cost tickets -/

section
variable (A : Alpha K «S»)
/-- DualBound at length m from a fixed finite subalphabet, passing at
every precision (for instance via an exact linear span). -/
def Single (m : ℕ) (x : Obj K «S») (p : ℝ)  :=
  E D D.Finite ∧ D ⊆ A ∧ Q c DualBound G Words D m c p x

/-- Exact fallback. -/
def Complete := Q m OVal m → Q x E p Z p ∧ Single A m x p
end

namespace Single
variable {A «B» : Alpha K «S»} {m n} {x : Obj K «S»} {p q}
lemma mono : Single A m x p → A ⊆ «B» → p ≤ q → Single «B» m x q := names h g l let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,ν c t c |>.mono (by rfl) le_rfl l⟩

lemma zero (A : Alpha K «S») m p : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, k DualBound.zero _ _ _⟩
lemma atom : (m,x) ∈ A → OVal m → Single A m x 0 :=
  μ h hm ⟨_,Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl <| word_single rfl hm⟩

lemma powers : Single A m x p → E D D.Finite ∧ D ⊆ A ∧
      R n c DualBound G Words D M m n c M p n <| x^n := by
  rintro ⟨D,f,s,t⟩
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  use D, f, s
  intro n
  induction n with
  | zero => simpa  using DualBound.refl word_one
  | succ n ih =>
    intro
    rw [Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact (ih _ |>.mul F t _ ha <| hb _).mono (by
      rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g) le_rfl le_rfl

lemma of_finite {U } (hf : U.Finite) (h : Q c DualBound U c p x)
    (g : Local z U Single A m z q) : Single A m x <| p+q := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  use ⋃ i,D i,Set.finite_iUnion f,Set.iUnion_subset s,ν c h c |>.trans μ z hz t ⟨z,hz⟩ c |>.mono F
      words_mono Res Set.subset_iUnion le_rfl le_rfl

lemma of_sum [Finite «X»] L t [Fintype I] («w» : I → «X» → K) (d : I → K)
    (e : Q i t i = S j d j * «w» j i) (h : Q j Single A m X Raw.of L F «w» j obj q) :
    Single A m X Raw.of L t obj <| bits I + q := by
  let := Fintype.ofFinite «X»
  apply of_finite F Set.finite_range _ ν c Tests.ticket <| by
      apply Tests.of_family Finset.univ «w» F card_le_rpow_bits I
          μ j _ Set.mem_range_self j
      intro f _ g
      simp only [e, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j hj
      simp_rw [mul_left_comm ..]
      rw [← Finset.mul_sum,g _ hj,mul_zero]
  rintro _ ⟨j,rfl⟩; exact h j
end Single

lemma complete_of_basis {A } (h : Q m OVal m → ∀ {«X»} [Finite «X»] (L : Layout «S» «X») i,
      ∃ d : K, d ≠ 0 ∧ (m, Raw.of L (if · = i then d else 0) |>.obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine receipt _ G add_nonneg F bits_nonneg _ le_rfl Single.of_sum r.lay r.val _
      (ν i r.val i / d i) J
      ν i Single.atom F hmem i hm
  simp [hd]

lemma Live.complete {«V» : Set <| Obj K «S»} : Live «V» → Complete F Packets «V» := by
  rintro ⟨x,hx,z⟩
  apply complete_of_basis
  intro m _ «X» _ L i
  use 1, one_ne_zero, x^m, Set.pow_mem_pow hx, Obj.Res.pure G pow_ne_zero _ z
      <| Layout.pure_eq  L.local_id fun _ _ _ _ => L.refl ..

/-! ### Descending support on positive words -/

lemma Obj.leftInverse_map {f } {g : S' → «S»} (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) <| Obj.map f :=
  by
  intro
  rw [Obj.map_map, h.id, Obj.map_id]

def Alpha.pre (A : Alpha K S') (f : «S» → S') : Alpha K «S» := {p | (p.1,Obj.map f p.2) ∈ A}
lemma Alpha.finite_pre {A : Alpha K S'} {f } {g : S' → «S»} : A.Finite → Function.LeftInverse g f →
    V A.pre f Finite :=
  by
  intro ha h
  apply (ha.image ν p (p.1,Obj.map g p.2)).subset
  rintro ⟨n,x⟩ hx
  use (n,Obj.map f x), hx, Prod.ext rfl <| Obj.leftInverse_map h _

variable {f g } (h : Function.LeftInverse g f) {x : Obj K «S»}
include h
lemma word_unmap (hx : x ≠ 0) {A : Alpha K S'} {m } : Obj.map f x ∈ Words A m → x ∈ Words
        F A.pre f m :=
  by
  intro «w»
  suffices Obj.map g _ ∈ Words F A.pre f m by
    rwa [Obj.leftInverse_map h] at this
  have go n y (hy : y ∈ Words A n) : y ∣ Obj.map f x → Obj.map g y ∈ Words F A.pre f n
  refine word_induction hy J J J
  simpa   using word_one
  intro n z hn hz dvd
  apply word_single _ hn
  change (n,Obj.map f _) ∈ A
  rwa [Obj.map_map,Obj.map_congr (by
    intro a ha
    obtain ⟨_,rfl⟩ := Obj.supp_of_dvd_map hx dvd ha
    exact congrArg f <| h _ : Set.EqOn _ id z.supp),Obj.map_id]
  intro m a n b ha hb dvd
  simp
  exact word_mul (ha <| dvd_mul_right .. |>.trans dvd) <| hb <| dvd_mul_left .. |>.trans dvd
  exact go m _ «w» dvd_rfl

/-- A ticket descends along a site embedding. Discard zero witnesses,
then each remaining word and all its factors use only the embedded sites. -/
lemma DualBound.word_unmap
    {A : Alpha K S'} {m c b } (t : DualBound G Words A m c b <| Obj.map f x) :
    DualBound G Words F A.pre f m c b x := by
  intro «X» _ L «u» e
  obtain ⟨«W»,hw,hA,H⟩ := t _ _ «u» <| congrArg F Obj.map f e
  refine ⟨W.filter (· ≠ 0), V Nat.cast_le.mpr Res Finset.card_filter_le trans hw,
    J, names v hv r H v hv J⟩
  intro «w» hwi
  obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
  exact TensorPrice.word_unmap h F Raw.obj_ne.mpr hz <| hA _ hm
  intro «w» hm
  by_cases hz : «w» = 0
  simp [hz]
  exact r «w» <| Finset.mem_filter.mpr mk hm hz
