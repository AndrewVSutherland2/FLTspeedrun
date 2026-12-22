-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.MeanFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import OAI.NumberTheory.Beal.Gauss.Dominance
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
section
open Filter Topology Set
theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f) x :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let S := {s : Set X // IsOpen s ∧ Dense s}
  let l (s : S) := comap f <| 𝓝[s.val] x
  let top : S := ⟨univ, isOpen_univ, dense_univ⟩
  have : Nonempty S := .intro top
  have : (⨅ s, l s).NeBot
  refine iInf_neBot_of_directed' (fun a b =>
    ⟨⟨_, a.2.1.inter b.2.1, a.2.2.inter_of_isOpen_left b.2.2 a.2.1⟩,
      comap_mono <| nhdsWithin_mono _ inter_subset_left,
      comap_mono <| nhdsWithin_mono _ inter_subset_right⟩) ?_
  intro s
  apply comap_neBot_iff.mpr
  intro p hp
  obtain ⟨t, ht, hx, hs⟩ := mem_nhdsWithin.mp hp
  obtain ⟨i,hi⟩ := hf.exists_mem_open (ht.inter s.2.1) <| s.2.2.inter_open_nonempty _ ht ⟨x,hx⟩
  use i, hs hi
  have hu s  :=
    tendsto_iff_comap.mpr <| (Ultrafilter.of_le _).trans <| iInf_le l s
  use Ultrafilter.of <| ⨅ s, l s, (hu top).mono_right nhdsWithin_le_nhds, fun s ho hd =>
    (hu ⟨s, ho, hd⟩).eventually eventually_mem_nhdsWithin

variable {ν ι : Type}
theorem dense_neq {d d' } (hne : d ≠ d') c c'
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j
  grind
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy d : wt d (y ∘ e) = d j
  simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
  intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  obtain ⟨t,ht,hts⟩ := (eventually_mem_nhdsWithin.and <| (by
    simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) _ <| 𝓝 0).smul_const
      y).const_add x : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) _).eventually <| hs.mem_nhds
        hx).exists
  use x + t • y, hts
  change wt d (x ∘ e + t • y ∘ e) + c ≠ wt d' (x ∘ e + t • y ∘ e) + c'
  simp  [map_add,map_smul,hy,smul_eq_mul]
  rw [add_right_comm .., add_right_comm _ <| t * d' j, h]
  simp [(show 0 < t from ht).ne', hj]
  use x, hx, h

variable {A : Type} [Field A] {I : Type}
structure Orthogonal (v : AbsoluteValue A ℝ) u
    (x : I → ν → A) (w : ν → ℝ)  where
  variable_lim j : Tendsto (fun i => v <| x i j) u <| 𝓝 <| Real.exp <| w j
  mon_lim d : Tendsto (fun i => v <| mon d <| x i) u <| 𝓝 <| Real.exp <| wt d w
  dom (D : Finset _) (a : D → A) (d : D)
      c (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange fun a : Aˣ => Real.log <| v a) w :
    ∃ u : Ultrafilter <| ι → Aˣ,
      ∀ {ν } (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i <| e j) (w ∘ e) := by
  let f (i : ι → Aˣ) j := Real.log <| v <| i j
  have df : DenseRange f := DenseRange.piMap fun _ => hd
  obtain ⟨u,hu,hgen⟩ := generic df w
  use u
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) j : A := i <| e j
  have val i j : v (x ..) = Real.exp (r (f i) j) := (Real.exp_log <| v.pos (i _).ne_zero).symm
  have hlim d  :=
    (((continuous_wt d).tendsto _).comp <| (cr.tendsto w).comp hu).rexp.congr
      fun i => (mon_radius (val i) d).symm
  use fun j => (tendsto_pi_nhds.mp ((cr.tendsto w).comp hu) j).rexp.congr
    fun i => (val ..).symm
  intro D a d c hc
  let term i t := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  exact Eventually.of_forall fun _ => hneg.trans_le <| v.nonneg _
  have dist t s : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s)
  by_cases h : t = s
  simp [h]
  let g t y := wt t.val (r y) + Real.log (v <| a t)
  have cg t : Continuous <| g t := ((continuous_wt t.val).comp cr).add continuous_const
  have log t i (hp : 0 < v (term i t)) : Real.log (v <| term i t) = g t (f i)
  simp only [term,map_mul,mon_radius <| val i] at hp ⊢
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') <| right_ne_zero_of_mul hp.ne', Real.log_exp]
  filter_upwards [hgen _ (isOpen_ne_fun (cg t) <| cg s)
    <| dense_neq (Subtype.val_injective.ne h) _ _ he] with i hi _ hp eq
  apply hi
  rw [← log _ _ hp, eq, log _ _ <| eq ▸ hp]
  have : Nonempty _ := .intro d
  filter_upwards [(by
    simpa [term] using ((hlim d.val).mul_const _).eventually <| lt_mem_nhds hc : ∀ᶠ i in u, c < v
      (term ..)),eventually_all.mpr fun t => eventually_all.mpr <| dist t]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max fun t => v <| term i t
  exact hv.apply_sum_eq_of_lt _ v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm <| (hnon.trans_lt hi).trans_le <| ht
      d).symm) ▸ hi.trans_le (ht d)
end

section
open Filter Topology Matrix
variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}
section
variable {D : Type} [Fintype D] [DecidableEq D]
theorem det_row {M : Matrix ..} (h : IsUnit M.det) d (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  exact (congrArg (fun y => (M.updateRow d y).det) (Eq.trans (funext fun _ => Finset.sum_apply ..)
    (by simp_all [vecMul_vecMul, vecMul_one, c] : c ᵥ* M = x) : ∑ k, c k • M k = x).symm).trans <|
      M.det_updateRow_sum ..

theorem matrix {S : Set _} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C } (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t } (ht : 1 < t) :
    ∃ M : Matrix .., (∀ j, M j ∈ S) ∧ IsUnit M.det ∧
      ∀ d j, r d * v (M⁻¹ d j) ≤ t := by
  have seed (s : Finset D) : ∃ M : Matrix .., IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S
  induction s using Finset.induction_on with
  | empty => use 1
             simp
  | insert j s _ ih =>
    obtain ⟨M,hd,hrw⟩ := ih
    obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0
    by_contra! hz
    have e := congrArg (fun m  => m j j) <| mul_nonsing_inv M hd
    simp [Matrix.mul_apply,hz] at e
    obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 <| mul_pos (hr d) <| v.pos hn
    use M.updateRow j x
    constructor
    rw [det_row hd]
    exact (isUnit_iff_ne_zero.mpr fun e => hpos.ne' <| v.eq_zero.mpr e).mul hd
    intro k hk
    by_cases e : k = j
    simp [e, updateRow_self, hx]
    simpa  [updateRow_ne e] using hrw _ <| (Finset.mem_insert.mp hk).resolve_left e
  let R := (fun M : Matrix .. => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R := ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le fun i => hb _ <| hM i⟩
  obtain ⟨a,ha,hpos⟩ := (by
    obtain ⟨M,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨M, fun j => hM j <| Finset.mem_univ _,rfl⟩,v.pos hd.ne_zero⟩ : ∃ a ∈ R, 0 < a)
  have hp  := hpos.trans_le <| le_csSup b ha
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ <| div_lt_self hp ht
  have ht0  := zero_lt_one.trans ht
  have hd  := isUnit_iff_ne_zero.mpr fun e =>
    ((div_pos hp ht0).trans hm).ne' <| v.eq_zero.mpr e
  use M, hM, hd
  intro d j
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R
  apply le_csSup b
  refine ⟨_, ?_, rfl⟩
  intro k
  by_cases e : k = j
  simp [e, updateRow_self, hx]
  simpa  [updateRow_ne e] using hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    <| (mul_le_mul_of_nonneg_right hpos.le <| v.nonneg _).trans hle
end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}
theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout ..} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ..} {D } (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b } (hb : Tendsto (fun i => p.real L <| MvPolynomial.eval (x i) ∘ P) u <| 𝓝 b) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp <| wt k.val w
  let row i (k : D) := mon k.val <| x i
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M,hM,hdet,hinv⟩ := matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; assumption) (by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := (((eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      <| ge_mem_nhds <| lt_of_le_of_lt (hC ⟨k,rfl⟩) <| lt_add_one C : ∀ᶠ i in u, ∀ k, v (row i k) ≤
        C + 1).and
      <| hb.eventually <| ge_mem_nhds <| lt_add_of_pos_right b <| half_pos hε).and
      <| h.dom D a d c hc).exists
    exact ⟨_,⟨i,.intro h1 h2,rfl⟩,h3⟩ : ∀ a : D → A, ∀ d c, c < r d * v _ → ∃ y ∈ row '' {i | (∀ k,
      v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}, c < v _) <| Real.one_lt_exp_iff.mpr <|
        half_pos hε
  choose i hi hr using hM
  have bound : p.real L (coeff P d) ≤
      ε/2 - wt d w + (b + ε/2) + Flat.width s * Real.log (Fintype.card D)
  rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, (by
  funext z
  rw [Finset.sum_apply]
  change (P z).coeff d = (M⁻¹ *ᵥ fun j => T ..) d'
  rw [(by
    funext j
    rw [mulVec, ← hr j]
    exact expand (hD z) .. : (fun j => T ..) = M *ᵥ fun k => (P z).coeff
      k.val),mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec] : coeff P d = ∑ j, M⁻¹ d' j • T _),
        WithBot.coe_add]
  apply p.val_sum_le hs hL
  intro j
  rw [p.val_smul, WithBot.coe_add]
  apply add_le_add _ <| (p.val_le_real ..).trans <| WithBot.coe_le_coe.mpr (hi j).2
  rw [← logBot_exp, Real.exp_sub]
  exact logBot_mono (v.nonneg _) <| (le_div_iff₀' <| Real.exp_pos _).mpr <| hinv d' j
  rw [Fintype.card_coe] at bound
  linarith  
end

section
open Filter Topology Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {ν A B : Type} [Field A] [Field B]
/-- Compose a ring model with passage to fractions. -/
theorem model_fraction {I R : Type} [CommRing R] [IsDomain R]
    [Algebra R B] [IsFractionRing R B] (u : Ultrafilter I) (eval : I → R →+* A)
    (h : ∀ r ≠ 0 , ∀ᶠ i in u, eval i r ≠ 0) :
    ∃ φ , Price.Model u φ ∧
      ∀ r, ∀ᶠ i in u, φ i (algebraMap R B r) = eval i r := by
  have ie : Function.Injective <| (Germ.coeRingHom u).comp <| RingHom.pi eval
  rw [injective_iff_map_eq_zero]
  intro r eq
  by_contra ne
  obtain ⟨i,hne,hz⟩ := ((h _ ne).and <| Germ.coe_eq.mp eq).exists
  exact hne hz
  let k : B →+* Germ .. := IsFractionRing.lift ie
  choose rep hr using fun b => Quotient.exists_rep _
  have hr : ∀ b, (rep b : I → A) = k b := hr
  refine ⟨fun i b => rep b i, ⟨?_,?_,?_,?_⟩,?_⟩
  exact Germ.coe_eq.mp <| (hr _).trans <| map_zero k
  exact Germ.coe_eq.mp <| (hr _).trans <| map_one k
  exact fun x y => Germ.coe_eq.mp <| (hr _).trans <| (map_add ..).trans
    <| congrArg₂ _ (hr x).symm (hr y).symm
  exact fun x y => Germ.coe_eq.mp <| (hr _).trans <| (map_mul ..).trans
    <| congrArg₂ _ (hr x).symm (hr y).symm
  exact fun r => Germ.coe_eq.mp <| (hr _).trans <| IsFractionRing.lift_algebraMap ..

open MvPolynomial
section
theorem poly_upper w (f : A → ℝ) P :
    ∃ b , ∀ {v } (_h : ∀ c, v c ≤ f c)
      {I } {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, v (eval (x i) P) ≤ b := by
  let r d := Real.exp (wt d w) + 1
  use ∑ d : P.support, r d.val * f (P.coeff d.val)
  intro v h I u x hx
  have he (d : P.support)  :=
    (hx.mon_lim d.val).eventually <| ge_mem_nhds <| lt_add_one _
  filter_upwards [eventually_all.mpr he] with i hi
  change v (eval₂Hom _ _ P) ≤ _
  rw [expand   fun _ => id]
  refine (v.sum_le ..).trans <| Finset.sum_le_sum fun d _ => ?_
  simp
  exact mul_le_mul (hi d) (h _) (v.nonneg _) <| (v.nonneg _).trans <| hi d

theorem poly_lower w (f : A → ℝ) {P } (hP : P ≠ 0) :
    ∃ b , 0 < b ∧ ∀ {v } (_h : ∀ c, v c ≤ f c)
      {I } {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, b < v (eval (x i) P) := by
  obtain ⟨d,hd⟩ : ∃ d, P.coeff d ≠ 0
  by_contra! h
  exact hP <| MvPolynomial.ext _ _ fun d => by simp [h]
  have rp : 0 < max (f (P.coeff d)⁻¹) 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right ..)
    zero_lt_one
  refine ⟨_, mul_pos (Real.exp_pos <| wt d w) <| inv_pos.mpr rp, ?_⟩
  intro v h I u x hx
  filter_upwards [hx.dom P.support (fun t => P.coeff t.val)
    ⟨d,mem_support_iff.mpr hd⟩ _
    <| mul_lt_mul_of_pos_left ((inv_lt_comm₀ rp <| v.pos hd).mpr <| by
    simpa [← map_inv₀] using ((h _).trans <| le_max_left ..).trans_lt <| lt_add_one _) <|
      Real.exp_pos _]
    with i hi
  change _ < v (eval₂Hom _ _ P)
  rwa [expand   fun _ => id]

variable [Algebra (MvPolynomial ν A) B] [IsFractionRing (MvPolynomial ν A) B]
theorem fraction_upper w (f : A → ℝ) y :
    ∃ b , ∀ {v } (_h : ∀ c, v c ≤ f c)
      {I } {u : Ultrafilter I} {x }, Orthogonal v u x w →
      ∀ φ : I → B → A, Price.Model u φ →
        (∀ P : MvPolynomial ν A, ∀ᶠ i in u, φ i (algebraMap _ B P) = eval (x i) P) →
        ∀ᶠ i in u, v (φ i y) ≤ b := by
  obtain ⟨P,Q,hQ,eq⟩ := IsFractionRing.div_surjective (MvPolynomial ν A) y
  have qne  := nonZeroDivisors.ne_zero hQ
  obtain ⟨b,hb⟩ := poly_upper w f P
  obtain ⟨c,hc0,hc⟩ := poly_lower w f qne
  use b/c
  intro v h I u x hx φ m a
  filter_upwards [hb h hx,hc h hx,m.mul ..,a P,a Q]
    with i hi hj hk hp hq
  rw [(by
    rw [← eq, div_mul_cancel₀ _ <| (map_ne_zero_iff _ <| IsFractionRing.injective ..).mpr qne] : y *
      algebraMap _ B Q = algebraMap _ B P),hp,hq] at hk
  rw [hk,map_mul] at hi
  exact (le_div_iff₀ hc0).mpr <| (mul_le_mul_of_nonneg_left hj.le <| v.nonneg _).trans hi
end

abbrev Vars := ℝ × ℕ
def radius : Vars → ℝ := fun j => -j.1

section
variable [Algebra (MvPolynomial Vars A) B]
def arena : Arena A B :=
  ⟨(algebraMap (MvPolynomial Vars A) B).comp C,
   fun s n => algebraMap (MvPolynomial Vars A) B <| X (s,n)⟩

def label [Finite ν] (w : ν → ℝ) (j : ν) : Vars := (w j, Arena.num ν j)
theorem label_inj [Finite ν] (w : ν → ℝ) : Function.Injective <| label w :=
  fun _ _ h => (Arena.num ν).injective <| congrArg Prod.snd h
theorem arena_eval [Finite ν] w (P : MvPolynomial ν A) :
    arena.eval w P = algebraMap _ B (rename (label w) P) := by
  rw [(by
    ext
    simp [arena]
    simp [arena, Arena.x, label] : arena.eval w = (algebraMap ..).comp (rename  <| label
      w).toRingHom)]; rfl

variable [IsFractionRing (MvPolynomial Vars A) B]
theorem extending : Extending (arena : Arena A B) := by
  let a : Arena A B := arena
  intro f
  choose g hg using fraction_upper (B := B) radius f
  use g
  intro v P vf vd
  obtain ⟨u,hu⟩ := orthogonal_eval v P.ultra vd radius
  let x (i : Vars → Aˣ) j : A := i j
  have hx  := hu id Function.injective_id
  obtain ⟨φ,m,ev⟩ := model_fraction (B := B) u _ (by
    intro R hn
    obtain ⟨c,hc,h⟩ := poly_lower radius f hn
    exact (h vf hx).mono fun _ hi e => (hc.trans hi).ne' <| v.eq_zero.mpr e : ∀ R ≠ 0 , ∀ᶠ i in u,
      eval (x i) R ≠ 0)
  have b y := hg y vf hx φ m ev
  obtain ⟨z,Q,hz,hQ⟩ := price_limit m (fun y => ⟨_,b y⟩) fun _ => P
  have emb y  :=
    (ev <| C y).mono fun i hi => hi.trans <| eval_C ..
  have eq {X } [Finite X] L (T : X → A) :
      Q.real L (a.emb ∘ T) = P.real L T
  apply tendsto_nhds_unique_of_eventuallyEq (hQ.real m ..) tendsto_const_nhds
  filter_upwards [eventually_all.mpr fun t => emb <| T t] with i hi
  rw [show φ i ∘ a.emb ∘ T = T from funext hi]
  have gen s n : z (a.var s n) = Real.exp (-s)
  apply tendsto_nhds_unique_of_eventuallyEq (hz _) <| hx.variable_lim (s,n)
  filter_upwards [ev _] with i hi
  exact congrArg v <| hi.trans <| eval_X ..
  have onto b hb : ∃ y, z y = b :=
    ⟨a.var _ 0, by rw [gen,neg_neg,Real.exp_log hb]⟩
  use .mk z Q onto, ⟨?_,gen,?_⟩, fun y => le_of_tendsto (hz y) <| b y, fun y =>
    tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
      <| (emb y).mono fun i => congrArg v
  intro ν _ w x y h
  rw [arena_eval, arena_eval] at h
  exact rename_injective _ (label_inj w) <| IsFractionRing.injective _ B h
  intro ν X _ _ w L s hs hL T D hD d hd
  have hxe : Orthogonal v u (fun i => x i ∘ label w) <| -w := hu _ <| label_inj w
  rw [eq]
  simpa only [map_neg,sub_eq_add_neg] using hxe.interpolate P hs hL hD hd <| by
    apply (hQ.real m ..).congr'
    filter_upwards [eventually_all.mpr fun t => ev <| rename (label w) <| T t] with i hi
    congr 1
    ext 
    simp  [Function.comp_apply, a, arena_eval, hi, eval_rename]
end

theorem exists_extending A [Field A] [CharZero A] :
    ∃ (B : Type) (_ : Field B) (_ : CharZero B) (a : Arena A B), Extending a :=
  ⟨FractionRing <| MvPolynomial Vars A, inferInstance, inferInstance, arena, extending⟩
end

open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators
variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : System i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
variable [Costs] (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J] {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs
theorem empirical_pf (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) <| S.coldPrice T d.w := by
  apply pf_eps _
  intro σ
  simpa using (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun ε : ℝ => ε) _ <| 𝓝
    0).const_add 1).mul_const _).add_const T.dim
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine pf_limit atTop _ _
    _
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm ..)
    ((T.tendsto_stage _ hR.symm ..).sub_const ε)
    ?_
  filter_upwards [Costs.concentration R (T.body_sep S.arena ..) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  apply PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn) (hs.pf_sign (T.batchTape ..).lay
    (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) <| h.batch R r hε htyp) (hs.bounded_poly _) <| hs.bounded_stage T R r
  intro p _ w
  simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
  exact (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans <| le_of_eq <| by ring
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]
theorem torus_bound P :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) fun d : P.support => P.coeff d
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  use c
  intro σ z hz
  rw [expand le_rfl]
  apply (norm_sum_le ..).trans
  apply le_trans _ <| (hM σ).trans <| Real.exp_le_exp.mpr <| hc ⟨_,rfl⟩
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
theorem uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) fun _ : Unit => fun _ => false := by
  choose B hB using fun t : X × T.gears.idx => torus_bound <| T.gears.coeff t.1 t.2
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  use c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z <| by simpa using hz).trans <| Real.exp_le_exp.mpr <| hc ⟨_,rfl⟩

variable [Costs]
theorem bound [Finite ν] (hs : Core S) (T : Trial A ν X) v :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := uniform i T
  use (c + T.dim) / v.place.weight
  intro w t ht
  let d : Params .. := .mk {v} t ht w (fun _ => w) (fun _ => w) 0 le_rfl
  rw [← (by funext ; simp [Params.radius, d] : d.radius = fun _ _ => 0)] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold System.loss
  simpa [PolynomialFormula, d, System.coldPrice] using empirical_pf hs hc

theorem valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr <| hs.price_le ..
  bdd T w v _ _ := (Mean.Bdd.const _).sub <| hs.bounded_price ..
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact bound hs ..
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact empirical_pf (d := .mk V _ ht w w₁ w₂ q hq) hs h
end

theorem existence (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing)
    [Costs] : Existence := by
  intro K A _ _ _ _ _ _ i
  obtain ⟨H,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf hc A
  obtain ⟨B,_,_,a,e⟩ := exists_extending A
  obtain ⟨S,hs⟩ := core_of_prices h e i
  use S
  exact valid hs
end OAI.NumberTheory.Beal.Gauss
