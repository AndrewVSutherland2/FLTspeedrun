-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Gauss.Descent
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators
variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}

structure Test i where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ <| T x
  M : (K →+* ℂ) → ℝ
  arch : Arch i T M
attribute [instance] Test.fin
def unitTest (i : K →+* A) : Test i :=
  by
  use Unit, Layout.atom 0 _, fun _ => 1, fun h => one_ne_zero <| congrFun h (), fun _ =>
    isIntegral_one, fun _ => 0
  intro 
  simp

def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, _, tmul_ne_zero r.ne q.ne, fun _ => (r.int _).mul <| q.int _,
    r.M + q.M, fun σ => by
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      apply mul_le_mul (r.arch _) (q.arch _) _ (Real.exp_pos _).le
      positivity⟩

namespace Box
section
omit [NumberField K]
def loss (b : Box H a) (r : Test i) (s : b.Ω)  :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)
theorem nonneg (b : Box H a) (r : Test i) s : 0 ≤ b.loss r s :=
  sub_nonneg.mpr <| b.upper s r.L r.int
theorem continuous_loss (b : Box H a) (r : Test i) : Continuous <| b.loss r :=
  continuous_const.sub <| b.continuous_price ..
theorem loss_prod (b : Box H a) (r q : Test i) s :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0
  simpa [funext_iff] using r.ne
  simp  [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul ..,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) <| ne q]
  ring
end

def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ s x, (b.lab s).av (a.emb <| i x) = v.abv x ^ t
theorem slice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.Base i v t := by
  let S := {s  | ∀ x, (b.lab s).av (a.emb <| i x) = v.abv x ^ t}
  have : CompactSpace S
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold S
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,_, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price ..).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  use ⟨s,fun x => (ha _).trans <| p.av_map x⟩
end Box

def charge t (b : FinPlace K → Box H a) (r : Test i)
    V (s : ∀ v, (b v).Ω) :=
  t * 𝔼 σ, r.M σ - ∑ v ∈ V, v.place.weight * (b v).loss r (s v)

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : Test i) V : ∃ s, 0 ≤ charge t b r V s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch V ht
  choose s _ hs using fun v => hb ..
  use s, sub_nonneg.mpr <| by simpa  [Box.loss, hs]

variable [IsAlgClosed A]
theorem thermal (pf : H.ProductFormula) (he : Extending a) i t :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean _, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).Base i v t) ∧ ∀ (r : Test i) V,
        ∑ v ∈ V, v.place.weight * M v ((b v).loss r) ≤ t * 𝔼 σ, r.M σ) := by
  classical
  obtain ⟨u,hu,eq⟩ : ∃ u , 0 < u ∧ (0 < t → t = u)
  by_cases h : 0 < t
  use t, h, fun _ => rfl
  use 1, zero_lt_one, fun ht => (h ht).elim
  choose b₀ hb₀ using fun v => exists_box he H i ..
  choose b hb base using fun v => Box.slice <| hb₀ v u hu le_rfl
  obtain ⟨n,hn⟩ := Mean.solve {f | ∃ (r : Test i) (V : Finset _), f = charge u b r V} ⟨unitTest
    i,∅,funext fun s => by simp [charge,unitTest]⟩ (by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    refine ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => ?_⟩
    have mono (p : Test i) {U} h : charge u b p (V ∪ W) s ≤ charge u b p U s :=
      sub_le_sub le_rfl <| Finset.sum_le_sum_of_subset_of_nonneg h
        fun v _ _ => mul_nonneg v.place.weight_pos.le <| (b v).nonneg ..
    refine le_trans (le_of_eq ?_) <| add_le_add (mono r Finset.subset_union_left)
      <| mono q Finset.subset_union_right
    simp  [charge, Box.loss_prod, show (r.prod q).M = r.M + q.M from rfl,
      Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
    ring) (by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact (charge_witness pf hu b hb ..).imp fun _ h => add_nonneg h hε.le) <| by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous <| continuous_const.sub
      <| continuous_finsetSum _ fun v _ => continuous_const.mul
        <| ((b v).continuous_loss _).comp <| continuous_apply _
  choose M hr hm using fun v => (n.map fun s => s v).exists_regular
  use b, M, hr
  intro ht
  rw [eq ht]
  use base
  intro r V
  have h := hn _ ⟨r,V,rfl⟩
  unfold charge at h
  rw [n.sub, n.const, n.sum .., sub_nonneg] at h
  refine le_trans (le_of_eq <| Finset.sum_congr rfl fun v _ => ?_) h
  rw [hm v _ <| (b v).continuous_loss _, n.mul]
  rfl

def Exact (H : ColdPrice A) (a : Arena A B) (p : PriceAt B) :=
  ∀ {X } [Finite X] L {T : X → A},
    (∀ x, IsIntegral ℤ <| T x) → p.price.real L (a.emb ∘ T) = H.real L T

theorem cold (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ p , Good a p ∧ Exact H a p := by
  obtain ⟨v⟩ : Nonempty _
  obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) <| some ⟨2,Nat.prime_two⟩
  cases h
  exact .intro v
  choose b hb using fun v => exists_box he H i ..
  let S (r : Test i) := {s | (b v).loss r s ≤ 0}
  have ne r : (S r).Nonempty
  have small {t } (ht : 0 < t) (hle : t ≤ 1) :
      ∃ s, v.place.weight * (b v).loss r s ≤ t * 𝔼 σ, r.M σ
  obtain ⟨s,hs⟩ := charge_witness pf ht b (fun u => hb u _ ht hle) r {v}
  use s v
  simpa [charge] using hs
  have  := (small zero_lt_one le_rfl).nonempty
  obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((b v).continuous_loss r).continuousOn
  use s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos
  apply ge_of_tendsto <| by
    simpa using (tendsto_id'.mpr <| show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds).mul_const
      <| 𝔼 σ, r.M σ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨x,hx⟩ := small ht.1 ht.2
  exact (mul_le_mul_of_nonneg_left (hs <| Set.mem_univ x) v.place.weight_pos.le).trans hx
  have cl r : IsClosed <| S r := isClosed_le ((b v).continuous_loss _) continuous_const
  let : Nonempty _ := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S (by
    intro r q
    have h s (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q
    simp  [S,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
    constructor <;> linarith  [hs,(b v).nonneg r s,(b v).nonneg q s]
    use r.prod q, fun s hs => (h s hs).1, fun s hs => (h s hs).2) ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi) <| sub_nonpos.mp <| Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,h⟩

theorem core_of_prices [CharZero B] (pf : H.ProductFormula)
    (he : Extending a) (i : K →+* A) :
    ∃ S : System i, Core S := by
  obtain ⟨p,hp,eq⟩ := cold pf he i
  choose b M hr hm using thermal pf he i
  use .mk B a p _ _ (fun v t => M ..) (fun ht => (hm _ ht).1 _) fun {v t} s => ((b ..).good
    s).generic
  constructor
  assumption
  exact fun {v t} => (b ..).good
  intro v t s X _ L T hT
  exact ((b ..).upper s L hT).trans (eq L hT).ge
  intro X _ L T hT g hg
  rw [PriceAt.scale_real, eq _ hT, eq _ hT]
  rcases eq_or_ne T 0 with rfl | hn
  simp
  have h := H.hom L T hg
  rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
  rw [h, inv_mul_cancel_left₀ hg.ne']
  exact fun v t => ⟨_, (b ..).compact, hr t v, (b ..).continuous_price⟩
  intro X _ L T hn hi m h V t ht
  exact eq _ hi ▸ (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V
end OAI.NumberTheory.Beal.Gauss
