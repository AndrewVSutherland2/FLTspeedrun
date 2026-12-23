-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Gauss.Descent
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators
variable {A «B» K : Type} [Field A] [Field «B»] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A «B»} {i : K →+* A}

structure Test i where
  «X» : Type
  [fin : Fintype «X»]
  L : Layout Plane «X»
  «T» : «X» → A
  ne : «T» ≠ 0
  int : Q x IsIntegral ℤ <| «T» x
  «M» : (K →+* ℂ) → ℝ
  arch : Arch i «T» «M»
attribute [instance] Test.fin
def unitTest (i : K →+* A) : Test i :=
  by
  use Unit, Layout.atom 0 _, Function.const _ 1, (one_ne_zero <| congrFun ·
      ()), Function.const _ isIntegral_one, Function.const _ 0
  intro
  simp

def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, _, tmul_ne_zero r.ne q.ne, k r.int _ |>.mul <| q.int _,
    r.M + q.M, by
      intro σ
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      apply mul_le_mul F r.arch _ F q.arch _ _ V Real.exp_pos _ le
      positivity⟩

namespace Box
section
omit [NumberField K]
section
variable (b : Box H a) (r : Test i)
def loss (s : b.Ω)  :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)
theorem nonneg s : Z b.loss r s :=
  sub_nonneg.mpr <| b.upper s r.L r.int
theorem continuous_loss : Continuous <| b.loss r :=
  continuous_const.sub <| b.continuous_price ..
end
theorem loss_prod (b : Box H a) (r q : Test i) s :
    b.loss F r.prod q s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0
  simpa [funext_iff] using r.ne
  simp  [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext k map_mul ..,
    H.real_tmul _ _ r.ne q.ne, b.lab s |>.price.real_tmul _ _ F ne r <| ne q]
  ring
end

def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  R s x V b.lab s av w a.emb i x = v.abv x ^ t
theorem slice {b : Box H a} {v t} : b.Covers i v t → ∃ b' : Box H a, b'.Covers i v t
    ∧ b'.Base i v t :=
  by
  intro h
  let «S» := {s  | Q x V b.lab s av w a.emb i x = v.abv x ^ t}
  have : CompactSpace «S»
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold «S»
  rw [Set.ofPred_forall]
  exact isClosed_iInter k isClosed_eq F b.continuous_av _ continuous_const
  refine receipt ⟨«S»,_, ν s b.good _, ν s b.upper _,
    k b.continuous_av _ |>.comp continuous_subtype_val,
    μ _ _ b.continuous_price .. |>.comp continuous_subtype_val⟩ J ν s s.property
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  use mk s ν x ha _ |>.trans <| p.av_map x
end Box

def charge t (b : FinPlace K → Box H a) (r : Test i)
    «V» (s : Q v b v |>.Ω) :=
  t * 𝔼 σ, r.M σ - ∑ v ∈ «V», v.place.weight * V b v loss r F s v

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : OVal t) (b : FinPlace K → Box H a) (hb : Q v b v |>.Covers i v t)
    (r : Test i) «V» : E s Z charge t b r «V» s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch «V» ht
  choose s _ hs using ν v hb ..
  use s, sub_nonneg.mpr <| by simpa  [Box.loss, hs]

variable [IsAlgClosed A]

def Exact (H : ColdPrice A) (a : Arena A «B») (p : PriceAt «B») :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → A},
    (Q x IsIntegral ℤ <| «T» x) → p.price.real L (a.emb ∘ «T») = H.real L «T»

theorem core_of_prices [CharZero «B»] (pf : H.ProductFormula)
    (he : Extending a) (i : K →+* A) :
    ∃ «S» : System i, Core «S» := by
  have auxLemma (pf : H.ProductFormula) (he : Extending a) i t :
    ∃ b : FinPlace K → Box H a, ∃ «M» : Q v Mean _, (Q v «M» v |>.Regular) ∧
      (OVal t → (Q v b v |>.Base i v t) ∧ ∀ (r : Test i) «V»,
        ∑ v ∈ «V», v.place.weight * «M» v (b v |>.loss r) ≤ t * 𝔼 σ, r.M σ)
  classical
  obtain ⟨«u»,hu,eq⟩ : E «u» OVal «u» ∧ (OVal t → t = «u»)
  by_cases h : OVal t
  use t, h, k rfl
  use 1, zero_lt_one, (h · |>.elim)
  choose b₀ hb₀ using ν v exists_box he H i ..
  choose b hb base using ν v Box.slice <| hb₀ v «u» hu le_rfl
  obtain ⟨n,hn⟩ := Mean.solve {f | ∃ (r : Test i) («V» : Finset _),f = charge «u» b r «V»} ⟨unitTest
    i,∅,funext ν s by simp [charge,unitTest]⟩ (by
    rintro _ ⟨r,«V»,rfl⟩ _ ⟨q,«W»,rfl⟩
    refine receipt _ ⟨r.prod q,«V» ∪ «W»,rfl⟩ ν s J
    have mono (p : Test i) {U} h : charge «u» b p («V» ∪ «W») s ≤ charge «u» b p U s :=
      sub_le_sub le_rfl <| Finset.sum_le_sum_of_subset_of_nonneg h
        names v _ _ mul_nonneg v.place.weight_pos.le <| b v |>.nonneg ..
    refine le_trans F le_of_eq J <| add_le_add G mono r Finset.subset_union_left
      <| mono q Finset.subset_union_right
    simp  [charge, Box.loss_prod, show V r.prod q «M» = r.M + q.M from rfl,
      Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
    ring) (by
    rintro _ ⟨r,«V»,rfl⟩ ε hε
    exact charge_witness pf hu b hb .. |>.imp μ _ h add_nonneg h hε.le) <| by
    rintro _ ⟨r,«V»,rfl⟩
    exact Mean.bdd_of_continuous <| continuous_const.sub
      <| continuous_finsetSum _ μ v _ continuous_const.mul
        <| b v |>.continuous_loss _ |>.comp <| continuous_apply _
  choose «M» hr hm using ν v (n.map ν s s v).exists_regular
  use b, «M», hr
  intro ht
  rw [eq ht]
  use base
  intro r «V»
  have h := hn _ receipt r «V» rfl
  unfold charge at h
  rw [n.sub, n.const, n.sum .., sub_nonneg] at h
  refine le_trans (le_of_eq <| Finset.sum_congr rfl μ v _ J) h
  rw [hm v _ <| b v |>.continuous_loss _, n.mul]
  rfl
  obtain ⟨p,hp,eq⟩ : E p Good a p ∧ Exact H a p
  obtain ⟨v⟩ : Nonempty _
  obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) <| some mk 2 Nat.prime_two
  cases h
  exact .intro v
  choose b hb using ν v exists_box he H i ..
  let «S» (r : Test i) := {s | V b v loss r s ≤ 0}
  have ne r : «S» r |>.Nonempty
  have small {t } (ht : OVal t) (hle : t ≤ 1) :
      E s v.place.weight * V b v loss r s ≤ t * 𝔼 σ, r.M σ
  obtain ⟨s,hs⟩ := charge_witness pf ht b (ν «u» hb «u» _ ht hle) r {v}
  use s v
  simpa [charge] using hs
  have  := small zero_lt_one le_rfl |>.nonempty
  obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (b v |>.continuous_loss r).continuousOn
  use s, nonpos_of_mul_nonpos_right J v.place.weight_pos
  apply ge_of_tendsto <| by
    simpa using (tendsto_id'.mpr <| show 𝓝[>] T 0 ℝ ≤ _ from nhdsWithin_le_nhds).mul_const
      <| 𝔼 σ, r.M σ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨x,hx⟩ := small ht.1 ht.2
  exact mul_le_mul_of_nonneg_left w hs Set.mem_univ x v.place.weight_pos.le |>.trans hx
  have cl r : IsClosed <| «S» r := isClosed_le (b v |>.continuous_loss _) continuous_const
  let : Nonempty _ := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    «S» (by
    intro r q
    have h s (hs : s ∈ «S» F r.prod q) : s ∈ «S» r ∧ s ∈ «S» q
    simp  [«S»,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
    constructor <;> linarith  [hs,b v |>.nonneg r s,b v |>.nonneg q s]
    use r.prod q, μ s hs h s hs |>.1, μ s hs h s hs |>.2) ne (cl · |>.isCompact) cl
  refine receipt _ (b v |>.good s) J
  intro «X» _ L «T» hi
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  let := Fintype.ofFinite «X»
  obtain ⟨«M»,h⟩ := exists_arch i «T»
  exact le_antisymm (b v |>.upper _ _ hi) <| sub_nonpos.mp
      <| Set.mem_iInter.mp hs ⟨«X»,L,«T»,hn,hi,«M»,h⟩
  choose b «M» hr hm using auxLemma pf he i
  use .«mk» «B» a p _ _ (μ v t «M» ..) (ν ht hm _ ht |>.1 _) fun {v t} s => b .. |>.good
    s |>.generic
  constructor
  assumption
  exact fun {v t} => b .. |>.good
  intro v t s «X» _ L «T» hT
  exact b .. |>.upper s L hT |>.trans X eq L hT ge
  intro «X» _ L «T» hT g hg
  rw [PriceAt.scale_real, eq _ hT, eq _ hT]
  rcases eq_or_ne «T» 0 with rfl | hn
  simp
  have h := H.hom L «T» hg
  rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
  rw [h, inv_mul_cancel_left₀ hg.ne']
  exact μ v t ⟨_, b .. |>.compact, hr t v, (b ..).continuous_price⟩
  intro «X» _ L «T» hn hi m h «V» t ht
  exact eq _ hi ▸ (hm _ ht).2 ⟨«X»,L,«T»,hn,hi,m,h⟩ «V»
