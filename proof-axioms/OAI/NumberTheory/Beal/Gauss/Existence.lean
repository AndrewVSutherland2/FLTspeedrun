module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.Beal.Gauss.Limit
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.Beal.Gauss.MeanFormula
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
public import OAI.NumberTheory.Beal.Gauss.Mirror
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Gauss.Descent
import OAI.Arithmetic

noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

section

open Filter Topology Set

private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f) (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let S := {s : Set X // IsOpen s ∧ Dense s}
  let l (s : S) := comap f (𝓝[s.val] x)
  let top : S := ⟨univ, isOpen_univ, dense_univ⟩
  have : Nonempty S := ⟨top⟩
  have : (⨅ s, l s).NeBot := by
    refine iInf_neBot_of_directed' (fun a b =>
      ⟨⟨a.val ∩ b.val, a.2.1.inter b.2.1, a.2.2.inter_of_isOpen_left b.2.2 a.2.1⟩,
        comap_mono (nhdsWithin_mono _ inter_subset_left),
        comap_mono (nhdsWithin_mono _ inter_subset_right)⟩) ?_
    intro s
    refine comap_neBot_iff.mpr fun p hp => ?_
    obtain ⟨t, ht, hx, hs⟩ := mem_nhdsWithin.mp hp
    obtain ⟨i,hi⟩ := hf.exists_mem_open (ht.inter s.2.1) (s.2.2.inter_open_nonempty _ ht ⟨x,hx⟩)
    exact ⟨i, hs hi⟩
  let u := Ultrafilter.of (⨅ s, l s)
  have hu (s : S) : Tendsto f u (𝓝[s.val] x) :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le _).trans (iInf_le l s))
  exact ⟨u, (hu top).mono_right nhdsWithin_le_nhds, fun s ho hd =>
    (hu ⟨s, ho, hd⟩).eventually eventually_mem_nhdsWithin⟩

variable {ν ι : Type}

private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hne
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  refine dense_iff_inter_open.mpr fun s hs ⟨x,hx⟩ => ?_
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩

variable {A : Type} [Field A] {I : Type}

public structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

public theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) := (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simpa [term,map_mul] using (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (term i) v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)

end

section

open Filter Topology Matrix

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}

section
variable {D : Type} [Fintype D] [DecidableEq D]

private theorem det_row {M : Matrix D D A} (h : IsUnit M.det) (d : D) (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  have hc : ∑ k, c k • M k = x := by
    have h1 : c ᵥ* M = x := by
      unfold c
      rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
    exact Eq.trans (funext fun _ => Finset.sum_apply _ _ _) h1
  exact (congrArg (fun y => (M.updateRow d y).det) hc.symm).trans (M.det_updateRow_sum d c)

private theorem matrix {S : Set (D → A)} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C : ℝ} (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t : ℝ} (ht : 1 < t) {P : Prop}
    (use : ∀ M : Matrix D D A, (∀ j, M j ∈ S) → IsUnit M.det →
      (∀ d j, r d * v (M⁻¹ d j) ≤ t) → P) : P := by
  have seed (s : Finset D) : ∃ M : Matrix D D A, IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M,hd,hrw⟩ := ih
      obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0 := by
        by_contra! hz
        have e := congrArg (fun m : Matrix D D A => m j j) (mul_nonsing_inv M hd)
        simp [Matrix.mul_apply,hz] at e
      obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 (mul_pos (hr d) (v.pos hn))
      refine ⟨M.updateRow j x, ?_, ?_⟩
      · rw [det_row hd]
        exact (isUnit_iff_ne_zero.mpr (fun e => hpos.ne' (v.eq_zero.mpr e))).mul hd
      · intro k hk
        by_cases e : k = j
        · simp [e, updateRow_self, hx]
        simpa only [updateRow_ne e] using hrw _ ((Finset.mem_insert.mp hk).resolve_left e)
  let R := (fun M : Matrix D D A => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R := ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le (fun i => hb _ (hM i))⟩
  obtain ⟨M₀,hd₀,hM₀⟩ := seed Finset.univ
  have ha : v M₀.det ∈ R := ⟨M₀, fun j => hM₀ j (Finset.mem_univ _), rfl⟩
  have hp := (v.pos hd₀.ne_zero).trans_le (le_csSup b ha)
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨_,ha⟩ (div_lt_self hp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun e =>
    ((div_pos hp ht0).trans hm).ne' (v.eq_zero.mpr e))
  refine use M hM hd fun d j => ?_
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R := by
    apply le_csSup b
    refine ⟨_, ?_, rfl⟩
    intro k
    by_cases e : k = j
    · simp [e, updateRow_self, hx]
    simpa only [updateRow_ne e] using hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    ((mul_le_mul_of_nonneg_right hpos.le (v.nonneg _)).trans hle)

end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}

public theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)} (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b : ℝ} (hb : Tendsto (fun i => p.real L (MvPolynomial.eval (x i) ∘ P)) u (𝓝 b)) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp (wt k.val w)
  let row i (k : D) := mon k.val (x i)
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  have he : ∀ᶠ i in u, ∀ k, v (row i k) ≤ C + 1 :=
    eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      (ge_mem_nhds (lt_of_le_of_lt (hC ⟨k,rfl⟩) (lt_add_one C)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}
  have hdom : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ y ∈ S, c < v (∑ k, y k * a k) := by
    intro a d c hc
    have hrow := he.and (hb.eventually (ge_mem_nhds (lt_add_of_pos_right b (half_pos hε))))
    exact (hrow.and (h.dom D a d c hc)).exists.elim fun i hi => ⟨_, ⟨i, hi.1, rfl⟩, hi.2⟩
  refine matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; exact h1) hdom (Real.one_lt_exp_iff.mpr (half_pos hε))
    fun M hM hdet hinv => ?_
  choose i hi hr using hM
  have recon : coeff P d = ∑ j, M⁻¹ d' j • T (i j) := by
    funext z
    rw [Finset.sum_apply]
    have hm : (fun j => T (i j) z) = M *ᵥ (fun k => (P z).coeff k.val) := by
      funext j
      rw [mulVec, ← hr j]
      exact expand (hD z) (RingHom.id _) _
    change (P z).coeff d = (M⁻¹ *ᵥ (fun j => T (i j) z)) d'
    rw [hm,mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have bound : p.real L (coeff P d) ≤
      (ε/2 - wt d w + (b + ε/2)) + Flat.width s * Real.log (Fintype.card D) := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, recon, WithBot.coe_add]
    refine p.val_sum_le hs hL (fun j => ?_)
    rw [p.val_smul, WithBot.coe_add]
    refine add_le_add ?_ ((p.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hi j).2))
    rw [← logBot_exp, Real.exp_sub]
    exact logBot_mono (v.nonneg _) ((le_div_iff₀' (Real.exp_pos _)).mpr (hinv d' j))
  rw [Fintype.card_coe, sub_add_eq_add_sub, sub_add_eq_add_sub, add_left_comm (ε/2),
    add_halves, add_right_comm b] at bound
  exact le_sub_iff_add_le.mp bound

end

section

open Filter Topology Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {ν A B : Type} [Field A] [Field B]

/-- Compose a ring model with passage to fractions. -/
private theorem model_fraction {I R : Type} [CommRing R] [IsDomain R]
    [Algebra R B] [IsFractionRing R B] (u : Ultrafilter I) (eval : I → R →+* A)
    (h : ∀ r, r ≠ 0 → ∀ᶠ i in u, eval i r ≠ 0) {C : Prop}
    (use : ∀ φ : I → B → A, Price.Model u φ →
      (∀ r, ∀ᶠ i in u, φ i (algebraMap R B r) = eval i r) → C) : C := by
  let e : R →+* Germ (u : Filter I) A := (Germ.coeRingHom (u : Filter I)).comp (RingHom.pi eval)
  -- A nonzero value has an inverse for almost every index.
  have unit (y : nonZeroDivisors R) : IsUnit (e y) :=
    .of_mul_eq_one ((fun i => (eval i y)⁻¹ : I → A) : Germ (u : Filter I) A)
      (Germ.coe_eq.mpr ((h y (nonZeroDivisors.ne_zero y.2)).mono fun i hi => mul_inv_cancel₀ hi))
  let k : B →+* Germ (u : Filter I) A := IsLocalization.lift unit
  choose rep hr using fun b => Quotient.exists_rep (k b)
  have hr : ∀ b, ((rep b : I → A) : Germ (u : Filter I) A) = k b := hr
  refine use (fun i b => rep b i) ⟨?_,?_,?_,?_⟩ ?_
  · exact Germ.coe_eq.mp ((hr _).trans (map_zero k))
  · exact Germ.coe_eq.mp ((hr _).trans (map_one k))
  · exact fun x y => Germ.coe_eq.mp ((hr _).trans ((map_add k x y).trans
      (congrArg₂ (· + ·) (hr x).symm (hr y).symm)))
  · exact fun x y => Germ.coe_eq.mp ((hr _).trans ((map_mul k x y).trans
      (congrArg₂ (· * ·) (hr x).symm (hr y).symm)))
  · exact fun r => Germ.coe_eq.mp ((hr _).trans (IsLocalization.lift_eq unit r))

open MvPolynomial
section

private theorem poly_upper (w : ν → ℝ) (f : A → ℝ) (P : MvPolynomial ν A)
    {C : Prop} (use : ∀ b : ℝ, (∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, v (eval (x i) P) ≤ b) → C) : C := by
  let r (d : ν →₀ ℕ) := Real.exp (wt d w) + 1
  refine use (∑ d : P.support, r d.val * f (P.coeff d.val)) ?_
  intro v h I u x hx
  have he (d : P.support) : ∀ᶠ i in u, v (mon d.val (x i)) ≤ r d.val :=
    (hx.mon_lim d.val).eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [eventually_all.mpr he] with i hi
  change v (eval₂Hom (RingHom.id _) (x i) P) ≤ _
  rw [expand (P := P) (D := P.support) (fun _ => id)]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, RingHom.id_apply]
  exact mul_le_mul (hi d) (h _) (v.nonneg _) ((v.nonneg _).trans (hi d))

private theorem poly_lower (w : ν → ℝ) (f : A → ℝ) {P : MvPolynomial ν A} (hP : P ≠ 0)
    {C : Prop} (use : ∀ b : ℝ, 0 < b → (∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, b < v (eval (x i) P)) → C) : C := by
  obtain ⟨d,hd⟩ := MvPolynomial.ne_zero_iff.mp hP
  let c := P.coeff d
  let r := max (f c⁻¹) 0 + 1
  have rp : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine use _ (mul_pos (Real.exp_pos (wt d w)) (inv_pos.mpr rp)) ?_
  intro v h I u x hx
  have lt : (v c)⁻¹ < r := by
    simpa [← map_inv₀] using ((h _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  filter_upwards [hx.dom P.support (fun t => P.coeff t.val)
    ⟨d,mem_support_iff.mpr hd⟩ _
    (mul_lt_mul_of_pos_left ((inv_lt_comm₀ rp (v.pos hd)).mpr lt) (Real.exp_pos _))]
    with i hi
  change _ < v (eval₂Hom (RingHom.id _) (x i) P)
  rwa [expand (P := P) (D := P.support) (fun _ => id)]

variable [Algebra (MvPolynomial ν A) B] [IsFractionRing (MvPolynomial ν A) B]

private theorem fraction_upper (w : ν → ℝ) (f : A → ℝ) (y : B) :
    ∃ b : ℝ, ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ φ : I → B → A, Price.Model u φ →
        (∀ P : MvPolynomial ν A, ∀ᶠ i in u, φ i (algebraMap _ B P) = eval (x i) P) →
        ∀ᶠ i in u, v (φ i y) ≤ b := by
  refine (IsFractionRing.div_surjective (MvPolynomial ν A) y).elim fun P denom => ?_
  refine denom.elim fun Q rep => ?_
  have hQ := rep.1
  have eq := rep.2
  have qne : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have rel : y * algebraMap _ B Q = algebraMap _ B P := by
    rw [← eq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ B)).mpr qne)]
  refine poly_upper w f P fun b hb => ?_
  refine poly_lower w f qne fun c hc0 hc => ?_
  refine ⟨b/c, ?_⟩
  intro v h I u x hx φ m a
  filter_upwards [hb h hx,hc h hx,m.mul y (algebraMap _ B Q),a P,a Q]
    with i hi hj hk hp hq
  rw [rel,hp,hq] at hk
  rw [hk,map_mul] at hi
  exact (le_div_iff₀ hc0).mpr ((mul_le_mul_of_nonneg_left hj.le (v.nonneg _)).trans hi)

end

private abbrev Vars := ℝ × ℕ

private def radius : Vars → ℝ := fun j => -j.1

section
variable [Algebra (MvPolynomial Vars A) B]

private def arena : Arena A B :=
  ⟨(algebraMap (MvPolynomial Vars A) B).comp C,
   fun s n => algebraMap (MvPolynomial Vars A) B (X (s,n))⟩

private def label [Finite ν] (w : ν → ℝ) (j : ν) : Vars := (w j, Arena.num ν j)

private theorem label_inj [Finite ν] (w : ν → ℝ) : Function.Injective (label w) :=
  fun _ _ h => (Arena.num ν).injective (congrArg Prod.snd h)

private theorem arena_eval [Finite ν] (w : ν → ℝ) (P : MvPolynomial ν A) :
    arena.eval w P = algebraMap _ B (rename (label w) P) := by
  have : arena.eval w = (algebraMap _ B).comp (rename (R := A) (label w)).toRingHom := by
    ext
    · simp [arena]
    · simp [arena, Arena.x, label]
  rw [this]; rfl

variable [IsFractionRing (MvPolynomial Vars A) B]

private theorem extending : Extending (arena : Arena A B) := by
  let a : Arena A B := arena
  intro f
  choose g hg using fraction_upper (B := B) radius f
  refine ⟨g, fun v P vf vd => ?_⟩
  refine (orthogonal_eval v P.ultra vd radius).elim fun u hu => ?_
  let x (i : Vars → Aˣ) (j : Vars) : A := i j
  have hx : Orthogonal v u x radius := hu id Function.injective_id
  have hne : ∀ R : MvPolynomial Vars A, R ≠ 0 → ∀ᶠ i in u, eval (x i) R ≠ 0 := by
    intro R hn
    refine poly_lower radius f hn fun c hc h => ?_
    exact (h vf hx).mono fun _ hi e => (hc.trans hi).ne' (v.eq_zero.mpr e)
  refine model_fraction (B := B) u _ hne fun φ m ev => ?_
  have b (y) := hg y vf hx φ m ev
  refine (price_limit m (fun y => ⟨_,b y⟩) (fun _ => P)).elim fun z limits => ?_
  refine limits.elim fun Q lim => ?_
  have hz := lim.1
  have hQ := @lim.2
  have emb (y : A) : ∀ᶠ i in u, φ i (a.emb y) = y :=
    (ev (C y)).mono fun i hi => hi.trans (eval_C ..)
  have eq {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
      Q.real L (a.emb ∘ T) = P.real L T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hQ.real m L _) tendsto_const_nhds ?_
    filter_upwards [eventually_all.mpr (fun t => emb (T t))] with i hi
    rw [show φ i ∘ a.emb ∘ T = T from funext hi]
  have gen (s n) : z (a.var s n) = Real.exp (-s) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hz _) (hx.variable_lim (s,n)) ?_
    filter_upwards [ev (X (s,n))] with i hi
    exact congrArg v (hi.trans (eval_X ..))
  have onto (b : ℝ) (hb : 0 < b) : ∃ y, z y = b :=
    ⟨a.var (-Real.log b) 0, by rw [gen,neg_neg,Real.exp_log hb]⟩
  refine ⟨⟨z,Q,onto⟩, ⟨?_,gen,?_⟩, fun y => le_of_tendsto (hz y) (b y),
    fun y => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
      ((emb y).mono fun i hi => congrArg v hi), eq⟩
  · intro ν _ w x y h
    rw [arena_eval, arena_eval] at h
    exact rename_injective _ (label_inj w) ((IsFractionRing.injective _ B) h)
  intro ν X _ _ w L s hs hL T D hD d hd
  have hxe : Orthogonal v u (fun i => x i ∘ label w) (-w) := hu _ (label_inj w)
  have conv : Tendsto (fun i => P.real L (eval (x i ∘ label w) ∘ T)) u
      (𝓝 (Q.real L (a.eval w ∘ T))) := by
    refine (hQ.real m L _).congr' ?_
    filter_upwards [eventually_all.mpr (fun t => ev (rename (label w) (T t)))] with i hi
    refine congrArg (P.real L) (funext fun t => ?_)
    simp only [Function.comp_apply, a, arena_eval, hi, eval_rename]
  change Q.real L (a.emb ∘ _) - _ ≤ _
  rw [eq]
  simpa only [map_neg,sub_eq_add_neg] using hxe.interpolate P hs hL hD hd conv

end

public theorem exists_extending (A : Type) [Field A] [CharZero A] :
    ∃ (B : Type) (_ : Field B) (_ : CharZero B) (a : Arena A B), Extending a :=
  ⟨FractionRing (MvPolynomial Vars A), inferInstance, inferInstance, arena, extending⟩

end

open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : System i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
variable [Costs] (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J] {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs

private theorem empirical_pf (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  refine pf_eps (fun ε σ => (1+ε) * M σ + T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε hε
  refine T.env.rows_exists.elim fun R hR => ?_
  refine pf_limit atTop _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    ?_
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε]
    with r hr
  refine hr.elim fun n sets => sets.elim fun s bounds => ?_
  have hn := bounds.1
  have hne := bounds.2.1
  have hcold := bounds.2.2.1
  have htyp := bounds.2.2.2
  let := Fintype.ofFinite (T.batchTape R r s).idx
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
    (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) (h.batch R r hε htyp))
    (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
  intro p _ w
  simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
  rw [sub_right_comm _ (r * R.base) ε, sub_sub_sub_cancel_right, mul_sub]
  exact sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem torus_bound (P : MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c, fun σ z hz => ?_⟩
  rw [expand le_rfl]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
private theorem uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  choose B hB using fun t : X × T.gears.idx => torus_bound (T.gears.coeff t.1 t.2)
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  refine ⟨c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))

variable [Costs]

private theorem bound [Finite ν] (hs : Core S) (T : Trial A ν X) (v : FinPlace K) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := uniform i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold System.loss
  simpa [PolynomialFormula, d, System.coldPrice] using empirical_pf hs hc

private theorem valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact bound hs T v
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact empirical_pf (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

end

public theorem existence (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing)
    [Costs] : Existence := by
  intro K A _ _ _ _ _ _ i
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf hc A).elim fun H h => ?_
  exact (core_of_prices h (extending (B := FractionRing (MvPolynomial Vars A))) i).imp
    fun _ hs => valid hs

end OAI.NumberTheory.Beal.Gauss
