module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field
import OAI.Arithmetic

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Patch

section
open Crossing

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

theorem Web.link (W : Web N X) {i j : ℕ} (hi : i < N) (hj : j < N)
    {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ send (a z) = send (b z)) ∧
      (∀ p, V.cost (inc p) = W.cost (inc p) + (w+w) * (hit p i + hit p j)) := by
  simp only [send_inj.eq_iff]
  wlog h : i ≤ j generalizing i j a b
  · obtain ⟨V,ok,cost⟩ := this hj hi hb ha (le_of_not_ge h)
    exact ⟨V,fun z => by rw [eq_comm]; simpa [send_inj.eq_iff] using ok z,
      fun p => by rw [add_comm (hit p i)]; exact cost p⟩
  obtain ⟨V,H⟩ := W.add (e := ⟨i,j,h,hj⟩) ⟨_,_,_,ha.post (pack ..),hb.post (pack ..)⟩
  exact ⟨V,by simpa [Strand.Ok] using H.1, fun _ => H.2 _⟩

variable {I : Type}

theorem few_hits {f : I → Dart ℕ} (hf : Function.Injective f) (s : Finset I) (p : ℕ) :
    ∑ i ∈ s, hit p (f i).1 ≤ 4 := by
  let t := s.filter (fun i => p = (f i).1)
  have inj : Function.Injective (fun i : t => (f i).2) := fun i j e =>
    Subtype.ext <| hf <| Prod.ext
      (((Finset.mem_filter.mp i.property).2).symm.trans (Finset.mem_filter.mp j.property).2) e
  unfold hit
  rw [← Finset.sum_filter]
  simpa [Port] using Fintype.card_le_of_injective _ inj

theorem Web.links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i)) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) ≤ W.cost (inc p) + 16*w) := by
  classical
  suffices ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) =
        W.cost (inc p) + (w+w) * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) by
    obtain ⟨V,ok,cost⟩ := this
    refine ⟨V,ok,fun p => ?_⟩
    rw [cost, Finset.sum_add_distrib, show 16*w = (w+w)*(4+4) by
      rw [← two_mul, mul_right_comm]
      rfl]
    exact add_le_add le_rfl (Nat.mul_le_mul_left _ (add_le_add (few_hits hf s p) (few_hits hg s p)))
  induction s using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link (hfN i) (hgN i) (ha i) (hb i)
    refine ⟨V',fun z => ?_,fun p => ?_⟩
    · rw [ok', ok, Finset.forall_mem_insert, and_assoc, @and_comm (∀ j ∈ s, _)]
    · rw [cost', cost, Finset.sum_insert hi, add_assoc, ← mul_add, add_comm (∑ j ∈ s, _)]

variable {V : Type} [Finite V] {s K : ℕ}

theorem leg_bound (hK : Nat.card V ≤ K)
    {leg : Fin s → Dart V} (hinj : Function.Injective leg) : s ≤ 4*K := by
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Nat.card_prod, Nat.card_fin, mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left 4 hK)

theorem initial (hK : Nat.card V ≤ K) (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let pos (v) := ((Fintype.equivFin V) v).val
  have posN (v) : pos v < 4*K :=
    ((Fintype.equivFin V v).isLt).trans_le (by
      rw [Fintype.card_eq_nat_card]
      exact hK.trans (Nat.le_mul_of_pos_left _ (by decide)))
  let place := onDart pos
  have place_inj : Function.Injective place :=
    (Fin.val_injective.comp (Fintype.equivFin V).injective).prodMap Function.injective_id
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (a : (r d.1).state) : Msg w :=
    (⟨_, (hr d.1).fst a d.2⟩, ⟨_, (hr d.1).snd a d.2⟩)
  have hm (d : Dart V) := (local_state d.1).post (msg d)
  have ht (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  obtain ⟨W₀,empty⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,inside⟩ := W₀.links (Finset.univ.filter (fun d => d ∉ Set.range leg))
    (place ∘ G.flip) place (place_inj.comp G.involutive.injective) place_inj
    (fun _ => posN _) (fun _ => posN _)
    (fun d => hm (G.flip d)) (fun d => (hm d).post Prod.swap)
  obtain ⟨W,legs⟩ := W₁.links Finset.univ (place ∘ leg) (fun i => (i.val,0))
    (place_inj.comp hinj) (fun _ _ e => Fin.ext (congrArg Prod.fst e))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (fun i => hm (leg i)) ht
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ↔ _
    rw [legs.1 z, inside.1 z]
    simp only [empty.1 z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let P : Polygon (4*K) w s := ⟨Ω, W, g, sep⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    simpa [mul_comm K] using Nat.mul_le_mul_left _ hK
  · exact fun z => (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
  · intro i
    change W.cost (inc i) ≤ _
    refine (legs.2 i).trans ((Nat.add_le_add_right (inside.2 i) _).trans ?_)
    rw [empty.2, zero_add, ← add_mul]
  · change (∑ y : Ω.el, if W.Ok (x,y) then g (x,y) else 0) = _
    simp only [matched]
    exact (G.partition_eq ..).symm

end

/-!
## From bounded integer tests to an exact patch

Average products of Fejér kernels over a complete period to find
simultaneous modular approximations. Round the coefficients only once,
after all crossings have been resolved. Both the error and the modular
carry have bounded height and can be decoded at the two edges.
-/

section
open Finset
open scoped ComplexConjugate Real Classical
variable {X I G : Type} [Fintype X] [Fintype I] [Fintype G]

private def phase (t : ℝ) := Complex.exp ((t:ℂ) * (2 * ↑π * Complex.I))

private lemma pha_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

private lemma pha_nat (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  simp [phase,mul_assoc,Complex.exp_nat_mul]

private lemma pha_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, ← Complex.exp_conj,map_ofNat]

private lemma pha_norm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]

private lemma pha_near (x : ℝ) : |x - round x| ≤ ‖phase x - 1‖ := by
  have h : |x - round x| ≤ 2 * Real.sin (π * |x - round x|) := by
    have h1 := abs_sub_round x
    have h0 := abs_nonneg (x - round x)
    have hp := Real.pi_le_four
    have hp' := Real.two_le_pi
    generalize |x - round x| = t at *
    rcases h0.eq_or_lt with rfl | h0
    · simp
    have hy : 0 < π * t / 2 := by positivity
    have hy1 : π * t / 2 ≤ 1 := by nlinarith
    have hs := Real.sin_gt_sub_cube hy
    have hc := Real.one_sub_sq_div_two_le_cos (x := π * t / 2)
    rw [show π * t = 2 * (π * t / 2) by ring, Real.sin_two_mul]
    have hs' : 3 / 4 * (π * t / 2) ≤ Real.sin (π * t / 2) := by nlinarith [mul_pos hy hy]
    have hc' : 1 / 2 ≤ Real.cos (π * t / 2) := by nlinarith
    have := mul_le_mul hs' hc' (by norm_num) (by nlinarith)
    nlinarith
  have he : phase x = Complex.exp (Complex.I * ((2 * π * (x - round x) : ℝ) : ℂ)) := by
    rw [show (Complex.I * ((2 * π * (x - round x) : ℝ) : ℂ)) =
        ((x:ℂ) * (2 * ↑π * Complex.I)) - (round x:ℂ) * (2 * ↑π * Complex.I) by
        push_cast
        rw [← sub_mul]
        grobner,
      Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    rfl
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),Real.abs_sin_eq_sin_abs_of_abs_le_pi]
  · rw [show |2 * π * (x - round x) / 2| = π * |x - round x| by
      rw [mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), abs_mul,
        abs_of_pos Real.pi_pos]]
    exact h
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*π),abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right Real.pi_pos.le ((abs_sub_round x).trans (by norm_num))

/-- Unnormalized Fejér kernel for a phase measured in turns. -/
private def ker (T : ℕ) (t : ℝ) : ℝ := ‖∑ i ∈ range T, phase t ^ i‖^2

private lemma ker_le (T : ℕ) (t : ℝ) : ker T t * ‖phase t - 1‖ ^ 2 ≤ 4 := by
  rw [ker, ← mul_pow, ← norm_mul, geom_sum_mul]
  have h := norm_sub_le (phase t ^ T) 1
  rw [norm_pow, pha_norm,one_pow,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

private lemma ker_expand (T : ℕ) (t u : ℝ) :
    ker T t * (phase u).re =
    ∑ i ∈ range T, ∑ j ∈ range T, (phase (u + ((i:ℝ) - j)*t)).re := by
  rw [ker, Complex.sq_norm]
  simp only [← Complex.re_sum, sub_mul]
  simp only [sub_eq_add_neg, pha_add, pha_neg, pha_nat]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Complex.mul_conj]
  simp [Complex.mul_re, mul_comm]

/-- Nonnegative correlations on a finite frequency box force simultaneous
approximation to the origin. Each extra Fejér factor increases the total
mass by at least T. A bad coordinate costs at most 4 Q² times the mass
with that factor omitted, so even the union of all bad sets misses a point. -/
private lemma simultaneous [Nonempty G] (L : G → X → ℝ) {T Q : ℕ}
    (hq : 0 < Q) (ht : 4 * (Fintype.card X : ℝ) * (Q:ℝ)^2 < T)
    (corr : ∀ f : X → ℤ, (∀ x, |f x| ≤ (T:ℤ)) →
      0 ≤ ∑ c, (phase (∑ x, (f x:ℝ) * L c x)).re) :
    ∃ c, ∀ x, ‖phase (L c x) - 1‖ ≤ (Q:ℝ)⁻¹ := by
  let p (s : Finset X) (c : G) := ∏ x ∈ s, ker T (L c x)
  let m (s : Finset X) (f : X → ℤ) := ∑ c, p s c * (phase (∑ x, (f x:ℝ) * L c x)).re
  let ok (s : Finset X) := ∀ f : X → ℤ, (∀ x, |f x| ≤ (T:ℤ)) → (∀ x ∈ s, f x = 0) → 0 ≤ m s f
  have step (s : Finset X) (hs : ok s) (x : X) (hx : x ∉ s)
      (f : X → ℤ) (hf : ∀ x, |f x| ≤ (T:ℤ)) (hz : ∀ y ∈ insert x s, f y = 0) :
      (T:ℝ) * m s f ≤ m (insert x s) f := by
    let g (i j : ℕ) (y : X) := f y + if y=x then ((i:ℤ)-j) else 0
    have expansion : m (insert x s) f = ∑ i ∈ range T, ∑ j ∈ range T, m s (g i j) := by
      unfold m
      conv_rhs =>
        enter [2, i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm (s := range T)]
      refine sum_congr rfl fun c _ => ?_
      unfold p
      rw [prod_insert hx, mul_comm (ker T _) _, mul_assoc,ker_expand]
      simp only [
        mul_sum, g, Int.cast_add, Int.cast_ite, Int.cast_sub, Int.cast_natCast,
        Int.cast_zero, add_mul, sum_add_distrib, ite_mul,zero_mul,sum_ite_eq',mem_univ, ite_true]
    rw [expansion, ← nsmul_eq_mul, ← card_range T, ← sum_const, card_range]
    refine sum_le_sum fun i hi => ?_
    have lower : ∀ j ∈ range T, 0 ≤ m s (g i j) := by
      refine fun j hj => hs _ (fun y => ?_) (fun y hy => ?_)
      · by_cases e : y = x
        · subst y
          simp only [g, hz x (mem_insert_self ..), ite_true, zero_add, abs_le]
          have small {i j : ℕ} (hi : i ∈ range T) : (i:ℤ) - j ≤ T :=
            (sub_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr (mem_range.mp hi).le)
          exact ⟨by rw [← neg_le_neg_iff, neg_sub, neg_neg]; exact small hj, small hi⟩
        · simpa [g, e] using hf y
      · simp [g, hz y (mem_insert_of_mem hy), show y ≠ x from fun h => hx (h ▸ hy)]
    exact le_trans (by simp [show g i i = f by ext; simp [g]] : m s f ≤ m s (g i i))
      (single_le_sum lower hi)
  have good (s : Finset X) : ok s := by
    induction s using Finset.induction_on with
    | empty => intro f hf _; simpa [m,p] using corr f hf
    | @insert x s hx ih =>
      intro f hf hz
      exact le_trans (mul_nonneg (Nat.cast_nonneg _) (ih f hf fun y hy =>
        hz _ (mem_insert_of_mem hy))) (step s ih x hx f hf hz)
  have growth (s : Finset X) (x : X) (hx : x ∉ s) :
      (T:ℝ) * (∑ c, p s c) ≤ ∑ c, p (insert x s) c := by
    simpa [m,phase] using step s (good s) x hx 0 (by simp) (by simp)
  have tp : 0 < (T:ℝ) := lt_of_le_of_lt (by positivity) ht
  have pos (s : Finset X) : 0 < ∑ c, p s c := by
    induction s using Finset.induction_on with
    | empty => simp [p, Fintype.card_pos]
    | @insert x s hx ih => exact (mul_pos tp ih).trans_le (growth s x hx)
  by_contra! bad
  have h (c : G) : p univ c ≤ 4 * (Q:ℝ)^2 * ∑ x, p (univ.erase x) c := by
    obtain ⟨x,hx⟩ := bad c
    have pw (x : X) : 0 ≤ p (univ.erase x) c := prod_nonneg fun _ _ => sq_nonneg _
    have kw : ker T (L c x) ≤ 4 * (Q:ℝ)^2 := by
      have z := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.le 2)
        (show 0 ≤ ker T (L c x) from sq_nonneg _)).trans (ker_le ..)
      rw [inv_pow, mul_inv_le_iff₀ (by positivity)] at z
      exact z
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum (fun y _ => pw y) (mem_univ x)) (by positivity))
    exact (show p univ c = ker T (L c x) * p (univ.erase x) c from
      (mul_prod_erase _ _ (mem_univ _)).symm).trans_le (mul_le_mul_of_nonneg_right kw (pw x))
  have h' := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun c _ => h c)) tp.le
  rw [← mul_sum, sum_comm (s := (univ : Finset G)) (t := (univ : Finset X)),
    mul_left_comm, mul_sum (s := (univ : Finset X)) (a := (T:ℝ))] at h'
  refine (not_le.mpr (mul_lt_mul_of_pos_right ht (pos univ))) (h'.trans ?_)
  have a : ∑ x : X, (T:ℝ) * ∑ c, p (univ.erase x) c ≤
      ∑ _ : X, ∑ c, p univ c := sum_le_sum fun x _ => by
    simpa using growth (univ.erase x) x (by simp)
  exact (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 4 * (Q:ℝ)^2 by positivity)).trans_eq
    (by simp; rw [mul_mul_mul_comm, ← mul_assoc])

private lemma phase_sum {S : Type} [Fintype S] (f : S → ℝ) :
    phase (∑ x, f x) = ∏ x, phase (f x) := by simp [phase,Complex.exp_sum,Finset.sum_mul]

private lemma ortho (N : ℕ) (hp : 0 < N) (a : ℤ) (ha : |(a:ℝ)| < N) (hz : a ≠ 0) :
    ∑ i : Fin N, phase ((-(a:ℝ)) / N) ^ i.val = 0 := by
  let x := -(a:ℝ) / N
  have en : phase x - 1 ≠ 0 := by
    intro h
    have hn := pha_near x
    rw [h,norm_zero,abs_nonpos_iff] at hn
    have ne : x ≠ 0 := by
      unfold x
      exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hz)) (by positivity)
    have hs : |x| < 1 := by
      unfold x
      rwa [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ)<N), div_lt_one (by positivity)]
    rw [sub_eq_zero.mp hn] at hs ne
    have z : |round x| < 1 := by exact_mod_cast hs
    apply ne
    exact_mod_cast (abs_nonpos_iff.mp (Int.le_of_lt_add_one z))
  rw [Fin.sum_univ_eq_sum_range (fun i => phase x ^ i)]
  apply (mul_eq_zero.mp ?_).resolve_right en
  rw [geom_sum_mul, ← pha_nat, show (N:ℝ) * x = -(a:ℝ) by unfold x; field_simp, sub_eq_zero]
  simpa [phase] using Complex.exp_int_mul_two_pi_mul_I (-a)

/-- Choose a grid finer than every pairing in the finite test box.
Orthogonality kills all nonzero frequencies. The test hypothesis
handles the zero frequency. The carry and rounding error are then
bounded by the same row sum estimate, independently of the modulus. -/
private theorem quantize (w : I → X → ℤ) (Y : X → ℤ) {Q T : ℕ} (r : ℕ)
    {M : ℝ} (hr : r ≤ Q) (hq : 0 < Q) (hm : 1 ≤ M)
    (size : ∀ x, ∑ i, |(w i x:ℝ)| ≤ M) (target : ∀ x, |(Y x:ℝ)| ≤ M)
    (weight : 4 * (Fintype.card X : ℝ) * (Q:ℝ)^2 < T)
    (tests : ∀ f : X → ℤ, (∀ x, |f x| ≤ (T:ℤ)) →
      (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * Y x = 0) :
    ∃ b : I → ℤ, (∀ i, |b i| ≤ (Q:ℤ)) ∧
    ∀ x, ∃ z : ℤ, |(z:ℝ)| ≤ 4*M ∧
      |r * (Y x:ℝ) - ∑ i, (b i:ℝ) * w i x - Q * z| ≤ 4*M := by
  let F := X → Set.Icc (-(T:ℤ)) (T:ℤ)
  let freq (p : I × F) := (∑ x, (p.2 x).1 * w p.1 x).natAbs
  let N := univ.sup freq + 1
  have hn : 0 < N := Nat.succ_pos _
  let _ : NeZero N := ⟨hn.ne'⟩
  let L (c : I → Fin N) (x : X) := r * (Y x:ℝ) / Q - ∑ i, ((c i).val:ℝ) / N * w i x
  obtain ⟨c,hc⟩ := simultaneous L hq weight (by
    intro f hf
    let a i := ∑ x, f x * w i x
    let b := ∑ x, f x * Y x
    have expand (c : I → Fin N) : (∑ x, (f x:ℝ) * L c x) =
        r * (b:ℝ)/Q + ∑ i, ((c i).val:ℝ) * (-(a i:ℝ) / N) := by
      simp only [L,a,b,Int.cast_sum,Int.cast_mul,Finset.sum_div,mul_sum,
        neg_div,← Finset.sum_neg_distrib,mul_sub,sum_sub_distrib,← mul_div_assoc]
      rw [Finset.sum_comm (s := (univ : Finset I)) (t := (univ : Finset X))]
      simp only [sub_eq_add_neg, mul_neg, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun x _ => by rw [mul_left_comm]
      · exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
          simp only [div_eq_mul_inv]
          rw [mul_right_comm _ (N:ℝ)⁻¹, mul_assoc _ _ (N:ℝ)⁻¹, mul_left_comm, mul_assoc]
    simp only [← Complex.re_sum,expand, pha_add,phase_sum (S:=I),pha_nat,
      ← mul_sum, ← Fintype.prod_sum (fun (i : I) (j : Fin N) =>
        phase (-(a i:ℝ) / N) ^ j.val)]
    by_cases h : ∀ i, a i = 0
    · have hb : b = 0 := tests f hf h
      simp [hb,h,phase,← Nat.cast_pow]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      let p : F := fun x => ⟨f x,abs_le.mp (hf x)⟩
      have small : (a i).natAbs < N := Nat.lt_succ_of_le (le_sup (f:=freq) (mem_univ (i,p)))
      have bound : |(a i:ℝ)| < N := by simpa using (Nat.cast_lt (α:=ℝ)).mpr small
      rw [prod_eq_zero (mem_univ i) (ortho N hn (a i) bound hi)]
      simp)
  let d (i) : ℝ := ((c i).val:ℝ) / N
  have hd (i) : 0 ≤ d i := by unfold d; positivity
  have hu (i) : d i ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (c i).isLt.le)
  refine ⟨fun i => ⌊Q * d i⌋, fun i => ?_, fun x => ⟨round (L c x), ?_, ?_⟩⟩
  · rw [abs_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
    exact (Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans (by
      simpa using mul_le_of_le_one_right (show (0:ℝ) ≤ Q by positivity) (hu i)))
  · have hs : |∑ i, d i * w i x| ≤ M := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans (size x))
      simpa only [abs_mul,abs_of_nonneg (hd i)] using mul_le_of_le_one_left (abs_nonneg _) (hu i)
    have ht : |r * (Y x:ℝ)/Q| ≤ M := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (Q:ℝ)),div_le_iff₀ (by positivity),
        mul_comm M, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
      exact mul_le_mul (by exact_mod_cast hr) (target x) (abs_nonneg _) (Nat.cast_nonneg _)
    have hL : |L c x| ≤ M + M := (abs_sub ..).trans (add_le_add ht hs)
    have hr := abs_sub_round (L c x)
    -- Rounding adds at most half a unit to the two contributions.
    have e := abs_sub (L c x) (L c x - round (L c x))
    rw [sub_sub_cancel] at e
    refine e.trans ((add_le_add hL (hr.trans ((show (1:ℝ)/2 ≤ 1 by norm_num).trans hm))).trans ?_)
    rw [← two_mul, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have h := (mul_le_mul_of_nonneg_left ((pha_near _).trans (hc x)) (show 0 ≤ (Q:ℝ) by positivity))
    rw [mul_inv_cancel₀ (by positivity : (Q:ℝ) ≠ 0)] at h
    have err : |∑ i, (Q*d i - ⌊Q*d i⌋) * w i x| ≤ M := by
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans (size x))
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
    have hM : 1+M ≤ 4*M := by
      refine (add_le_add hm le_rfl).trans ?_
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine le_trans ?_ ((add_le_add h err).trans hM)
    rw [← abs_of_pos (show 0 < (Q:ℝ) by positivity), ← abs_mul]
    refine le_trans (le_of_eq ?_) (abs_add_le ..)
    congr 1
    simp only [L,d,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,mul_sub,
      mul_div_cancel₀ _ (show (Q:ℝ) ≠ 0 by positivity),abs_of_pos (show 0 < (Q:ℝ) by positivity)]
    rw [sub_add_eq_add_sub, sub_add_sub_cancel]

end

variable {K M L H w s B : ℕ}

/-- Supply the thin pieces and the two residual terms together. The caller
can use the cardinality, coefficient bounds and reconstruction directly. -/
private theorem Polygon.Spans.with_digits {P : Polygon (4*K) w s} {R : Prop}
    (ha : P.Spans (8*K+2*(L+H)+3) (w/2) B) (hp : P.Small K)
    (hs : s ≤ 4*K) (hw : 0 < w) (hm : (B+2*K+1)*w+2 ≤ M*w)
    (use : ∀ (I : Type) [Fintype I] (v : I → Bdy w s → ℤ) (y z : Bdy w s → ℤ),
      Fintype.card I ≤ 2^(w/2) →
      (∀ i, Thin (v i) (100*w) (List.ofFn id)) →
      (∀ i x, |v i x| ≤ 2^((L+H+M)*w)) →
      (∀ x, |y x| ≤ 2^(M*w)) → (∀ x, |z x| ≤ 2^(M*w)) →
      (∀ x, 2^(L*w) * P.eval x = ∑ i, v i x + y x + 2^((L+H)*w) * z x) → R) : R := by
  obtain ⟨I,_,t,hc,ht,hb,test⟩ := ha
  let A := 8*K+2*(L+H)+3
  let q := (L+H)*w
  let m := (B+2*K+1)*w
  let Q := 2^q
  let T := 2^(A*w)
  have weight : 4 * (Fintype.card (Bdy w s):ℝ) * (Q:ℝ)^2 < T := by
    unfold T A Q q
    rw [card_bdy]
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    apply pow_lt_pow_right₀ (by norm_num)
    rw [mul_comm ((L+H)*w) 2,add_mul (8*K+_) 3,add_mul (8*K),mul_assoc 2 (L+H)]
    have h : 2*w*s ≤ 8*K*w := by
      rw [mul_right_comm 2 w s]
      refine Nat.mul_le_mul_right w ?_
      exact (Nat.mul_le_mul_left 2 hs).trans_eq (mul_assoc 2 4 K).symm
    rw [add_assoc, add_comm 2]
    exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_right h _)
      (show 2 < 3*w from Nat.le_mul_of_pos_right _ hw)
  have size (x) : ∑ i, |(t i x:ℝ)| ≤ 2^m := by
    suffices h : ∑ i, |t i x| ≤ (2:ℤ)^m by exact_mod_cast h
    refine (Finset.sum_le_sum (fun i _ => hb i x)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact_mod_cast (Nat.mul_le_mul_right (2^(B*w)) hc).trans (by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold m
      rw [add_mul _ 1, one_mul, add_comm (w/2)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right B _))
        (Nat.div_le_self ..) : 2^(w/2)*2^(B*w) ≤ 2^m)
  have target (x) : |(P.eval x:ℝ)| ≤ 2^m := by
    exact_mod_cast (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide)
      (Nat.mul_le_mul_right w ((Nat.le_add_left _ B).trans (Nat.le_succ _))))
  have hr : 2^(L*w) ≤ Q := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right w (Nat.le_add_right L H))
  obtain ⟨b,hb',close⟩ := quantize t P.eval _ hr (by unfold Q; positivity)
    (one_le_pow₀ (by norm_num)) size target weight
      (fun f hf => test f (fun x => by exact_mod_cast hf x))
  choose z bounds using close
  let y (x) := 2^(L*w) * P.eval x - ∑ i, b i * t i x - 2^q * z x
  have bound : 4 * (2:ℝ)^m ≤ 2^(M*w) := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    rw [add_comm]; exact hm
  have hbi (i) : |b i| ≤ 2^q := by exact_mod_cast hb' i
  refine use I (fun i x => b i * t i x) y z hc ?_ ?_
    (fun x => by unfold y; exact_mod_cast (bounds x).2.trans bound)
    (fun x => by exact_mod_cast (bounds x).1.trans bound) ?_
  · intro i
    obtain ⟨a,D,hD,e⟩ := ht i
    refine ⟨a,D,hD,fun x u => ?_⟩
    dsimp only
    rw [e,Finset.mul_sum]
    simp [mul_assoc]
  · intro i x
    rw [abs_mul,add_mul,pow_add]
    refine mul_le_mul (hbi i) ((hb i x).trans ?_) (abs_nonneg _) (by positivity)
    apply pow_le_pow_right₀ (by decide)
    exact (Nat.mul_le_mul_right w ((Nat.le_add_right B (2*K)).trans
      (Nat.le_succ _))).trans ((Nat.le_add_right _ 2).trans hm)
  · intro x
    unfold y
    rw [add_assoc, sub_add_cancel, add_sub_cancel]

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K) (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w ∧ (t i).supported w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    rw [mul_right_comm 2 w s, ← mul_assoc 3, ← add_mul, mul_add 1000 K 1, mul_one]
    refine Nat.mul_le_mul_right w (Nat.add_le_add ?_ (by decide))
    refine (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 hsK)).trans ?_
    rw [← mul_assoc 2, ← mul_assoc 3]
    exact Nat.mul_le_mul_right K (by decide)
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := Int.natCast_nonneg _
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by positivity
  have hi : 0 ≤ (H:ℤ)*w := by positivity
  simp only [Nat.cast_mul] at he
  refine ⟨⟨?_, ?_, ((tw i).mono widen).1, ?_⟩, (tw i).2⟩
  · rw [te, neg_mul]
    refine le_trans ?_ (le_add_of_nonneg_right ilo)
    exact he.elim (fun h => h.ge) (fun h => (neg_nonpos.mpr lo).trans (hi.trans h.ge))
  · rw [te, add_mul]
    refine add_le_add ?_ ihi
    exact he.elim (fun h => h.le.trans ((neg_nonpos.mpr lo).trans hi)) (fun h => h.le)
  · intro h₁ h₂
    rw [te] at h₁ h₂
    rcases he with rfl | rfl
    · rw [add_mul, neg_mul] at h₁
      exact (h₁.not_ge (add_le_add le_rfl ihi)).elim
    · exact (h₂.not_ge (le_add_of_nonneg_right ilo)).elim

end Patch

open Patch Filter

public theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  obtain ⟨B,span⟩ := Polygon.straighten cross (4*K) K
  let M := B+2*K+1+2
  refine ⟨M, Nat.succ_pos _, fun L H _ _ => ?_⟩
  filter_upwards [span (8*K+2*(L+H)+3), eventually_ge_atTop 1,
    eventually_exp (L+H+M) 1 2 (by decide), eventually_exp (2*M) 2 1 (by decide)]
    with w straighten hw hsize grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : (B+2*K+1)*w+2 ≤ M*w := by
    unfold M
    rw [add_mul _ 2]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw) _
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  refine (straighten s hs hsK P hp).with_digits (L:=L) (H:=H) hp hsK hw hm ?_
  intro I _ v y z hc ht hv hy hz dec
  obtain ⟨a,low⟩ := edge_expansion (L:=L) (H:=H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,high⟩ := edge_expansion (L:=L) (H:=H) hs hsK z hz _ (.inr rfl)
  -- Each interior term is itself a family of pieces, one per signed digit.
  choose t digits using fun i => (ht i).expand (-((L*w : ℕ) : ℤ)) _ (hv i)
  let J := I × Fin ((L+H+M)*w+1) ⊕ Fin (M*w+1) ⊕ Fin (M*w+1)
  let u : J → Piece s := Sum.elim (fun i => t i.1 i.2) (Sum.elim a b)
  have hu (j) : (u j).Bounds K M L H w ∧ (u j).supported w := by
    rcases j with ⟨i,d⟩|i|i
    · have narrow := ((digits i).1 d).mono (show 3*(100*w)+2*w ≤ 1000*w by
        rw [← mul_assoc, ← add_mul]
        exact Nat.mul_le_mul_right _ (by decide))
      have wide := narrow.mono (show 1000*w ≤ 1000*(K+1)*w by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      change (t i d).Bounds K M L H w ∧ (t i d).supported w
      refine ⟨⟨?_,?_,wide.1,fun _ _ => narrow.1⟩, narrow.2⟩
      · rw [(digits i).2.1, Nat.cast_mul, neg_mul]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      · rw [(digits i).2.1, neg_add_le_iff_le_add]
        have bound (n : ℕ) (hn : n ≤ (L+H+M)*w) : n ≤ L*w + (H+M)*w := by
          rw [← add_mul, ← add_assoc]
          exact hn
        exact_mod_cast bound d.val (Nat.le_of_lt_succ d.isLt)
    · exact low.1 i
    · exact high.1 i
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => u (σ i), ?_, fun i => (hu _).1, fun x => ?_⟩
  · simp only [J,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.div_one, mul_assoc] at grow
    have bound := Nat.mul_le_mul hc hsize
    rw [← pow_add] at bound
    -- The interior pieces and the two edge families each use at most 2^w slots.
    have halves : w/2 + w/2 ≤ w := by rw [← two_mul]; exact Nat.mul_div_le ..
    have edges : M*w+1 + (M*w+1) ≤ 2^w := by
      rw [← two_mul, mul_add, mul_one]
      exact grow
    calc
      _ ≤ 2^w + 2^w := add_le_add (bound.trans (Nat.pow_le_pow_right (by decide) halves)) edges
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [two_mul]; exact Nat.add_le_add_left hw _)
  · by_cases hx : ∀ i, Fits w (x i)
    · let p : Bdy w s := fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩)
      change (G.partition r leg (encode p) : ℝ) = _
      rw [← pe]
      refine Eq.trans ?_ (σ.sum_comp (fun i => (u i).term p)).symm
      have et (i) := (digits i).2.2
      simp only [J,u,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
        ← et, ← low.2, ← high.2, ← Finset.mul_sum,← Int.cast_sum,zpow_neg,zpow_natCast]
      have h := congrArg (Int.cast : ℤ → ℝ) (dec p)
      rw [add_mul L,pow_add] at h
      push_cast at h ⊢
      -- Undo the common scaling to recover the integer digit identity.
      have nz : (2:ℝ)^(L*w) ≠ 0 := by positivity
      apply mul_left_cancel₀ nz
      rw [← add_assoc, ← mul_add, mul_add, mul_inv_cancel_left₀ nz, ← mul_assoc]
      exact h
    · have hn : G.partition r leg x = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun a => ite_eq_right fun h => hx fun i => ?_
        rw [← h.leg]
        exact ⟨(hr _).fst _ _,(hr _).snd _ _⟩
      simp [hn, fun i => (hu i).2 x hx]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
