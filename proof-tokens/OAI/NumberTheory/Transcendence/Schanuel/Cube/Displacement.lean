-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval
variable {ι : Type} [Fintype ι]
structure Frame (v : ι → Vec) r b t (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    N r b * dist (g x) (g <| x + step i 1) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame
variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)
include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol
lemma m_pos : 0 < D.m := by grind [D.twice, N_pos]
def reach (v : ι → Vec) (i : ι) (t : ℝ)  := ‖v i‖ + t * extent v + t*t
def err (v : ι → Vec) (i : ι) (t : ℝ)  := t * (reach v i t + reach v i t) + t * extent v^2
def pot (i : ι) (x : ι → ℕ)  := r.h * dist (D.g x) (D.F i) ^ 2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ)  :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫
lemma reach_and_pot (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u <| (r.n:ℝ) • v i
  let d := dist (D.g x) <| D.F i
  have ht := D.tol_pos
  have hr := r.hpos
  have diff  := D.geo _ hx i
  have hu  :=
    norm_pos_self v (N_pos ..) <| mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le
  have ha' : r.h*a ≤ ‖v i‖ + t * extent v
  have e  := mul_le_mul D.tol hu (norm_nonneg _) ht.le
  linear_combination e + r.h*(by
    rw [← Real.norm_of_nonneg <| r.pos_real.le, ← norm_smul]
    exact dist_le_norm_add_norm .. : a ≤ ‖u‖ + r.n * ‖v i‖) + ‖v i‖ * r.n_mul_h
  have hd' : r.h * d ≤ reach v i t
  have e  :=
    (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
      <| mul_le_mul_of_nonneg_right D.tol ht.le
  grind [reach]
  use hd'
  refine (abs_sub_le _ (r.h * a^2) _).trans <| add_le_add ?_ ?_
  change |r.h * d^2 - _| ≤ _
  rw [show r.h * d^2 - r.h * a^2 = (d-a)*(r.h*d+r.h*a) by ring,
    abs_mul, abs_of_nonneg <| show 0 ≤ r.h*d+r.h*a by positivity]
  apply mul_le_mul diff (add_le_add hd' <| ha'.trans <| le_add_of_nonneg_right <| by positivity) _
    ht.le
  positivity
  rw [(by
    unfold a trend
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
    linear_combination -2 * ⟪u, v i⟫ * r.n_mul_h : r.h * a^2 - trend .. = r.h * ‖u‖^2),
      abs_of_nonneg <| by positivity]
  apply mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) _ ht.le
  positivity

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ)  := N r b * (D.pot j x - D.pot j (x + step i 1))
lemma mean_progress : |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2*⟪v i, v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) <| 2*_, ← expect_sub_distrib]
  apply Eq.trans_le _ <| expect_derivative_bound D.m_pos D.twice i
    
    fun _ hx => (D.reach_and_pot _ hx).2
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left]
  linear_combination 2 * ⟪v i, v j⟫ * mul_inv_cancel₀ (by exact_mod_cast (N_pos ..).ne' : (N .. : ℝ)
    ≠ 0)

def time (r b : Batch) : I :=
  by
  use r.h / N r b
  use div_nonneg r.hpos.le <| by positivity, div_le_one_of_le₀ (r.h_le.trans <| by
    exact_mod_cast N_pos ..) <| by positivity

lemma n_mul_time r b : N r b * (time r b:ℝ) = r.h :=
  by
  apply mul_div_cancel₀
  exact_mod_cast (N_pos ..).ne'

variable [Space X]
/-- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι)  := chord (D.g x) (D.F i) <| time r b

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι)  := N r b * dist (D.g <| x + step i 1) (D.y x i)
lemma loss_nonneg x i : 0 ≤ D.loss x i := by unfold loss; positivity

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι)  := N r b * dist (D.y x i) (D.y x j)
lemma pair_nonneg x i j : 0 ≤ D.pair x i j := by unfold pair; positivity
lemma pair_le x i j : D.pair x i j ≤ dist (v i) (v j) + t := by
  apply le_trans _ <| D.span ..
  rw [← n_mul_time .., mul_assoc]
  apply mul_le_mul_of_nonneg_left <| dist_chord_tip ..
  positivity

/-- Deterministic replacement estimate. Compare to the opposite tip
of the distant chord; write the result in terms of progress. -/
lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t)^2 + reach v i t^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i <| grid_box hx).1
  rw [← n_mul_time ..] at hr
  have ht := (time r b).property.1
  unfold loss y progress pot
  rw [← n_mul_time ..]
  linear_combination N ..^2 *
    cn (D.g x) (D.F i) _ (D.g <| x+step i 1) + ha + pow_le_pow_left₀ (by positivity) hr 2 + (by
      positivity : 0 ≤ (time ..:ℝ) *
      (N .. * dist _ (D.g x)) ^ 2)

def lossBound (v : ι → Vec) (i : ι) (t : ℝ)  :=
  Real.sqrt <| (‖v i‖ + t)^2 + reach v i t^2 - 2*‖v i‖^2 + 4*err v i t
lemma loss_avg : 𝔼 x ∈ grid ι D.m, D.loss x i ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m) (fun x => D.loss x i) fun _ => 1
  simp  [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le <| h.trans ?_
  have hl := expect_le ne fun x => D.loss_step i
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp <| D.mean_progress i i).1
  grind [real_inner_self_eq_norm_sq]

def skew (i j : ι) (x : ι → ℕ)  :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

omit [Space X] in
lemma skew_avg :
    2*dist (v i) (v j)^2 - 8*(err v i t + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x := by
  simp  [skew, expect_sub_distrib, expect_add_distrib]
  rw [dist_eq_norm, norm_sub_sq_real]
  have ii := (abs_le.mp <| D.mean_progress i i).1
  have jj := (abs_le.mp <| D.mean_progress j j).1
  have ij := (abs_le.mp <| D.mean_progress i j).2
  have ji := (abs_le.mp <| D.mean_progress j i).2
  grind [real_inner_self_eq_norm_sq, real_inner_comm]

lemma skew_le x :
    D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j + D.loss x j) * (dist (v i) (v j) + t) := by
  have hr := r.hpos
  calc
    _ ≤ N .. * r.h * (dist .. * dist ..) :=
      (by
    unfold skew progress pot cross  
    ring : D.skew .. / 2 = N .. * r.h * cross (D.g <| x + step i 1) (D.g <| x + step j 1) (D.F i)
      (D.F j)).trans_le <| mul_le_mul_of_nonneg_left (cross_le ..) <| by positivity
    _ = N .. * dist .. * (r.h * dist _ (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      simp only [loss, pair, ← mul_add]
      apply mul_le_mul_of_nonneg_left <| (dist_triangle_right ..).trans
          <| add_le_add_left (dist_triangle ..) _
      positivity
      unfold loss pair; positivity

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ)  :=
  let d := dist (v i) <| v j
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

lemma pair_avg : 𝔼 x ∈ grid ι D.m, (D.pair x i j - dist (v i) (v j))^2 ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) <| v j
  have pt x (_ : x ∈ grid ι D.m) :
      (D.pair x i j - d)^2 + D.skew i j x ≤
      (d+t)^2 + d^2 + 2*t*(d+t) + 2*(d+t) * (D.loss x i + D.loss x j)
  have h := D.pair_le x i j
  linear_combination 2 * D.skew_le .. + pow_le_pow_left₀ (D.pair_nonneg ..) h 2 + 2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const <| grid_nonempty D.m_pos,
    ← mul_expect, expect_add_distrib] at h
  dsimp  [pairBound]
  linear_combination h + D.skew_avg .. +
    2*(dist _ (v j) + t) * D.loss_avg i + 2*(dist _ (v j) + t) * D.loss_avg j

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ)  := ∑ i, D.loss x i + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2
lemma loss_le_bill x : ∑ i, D.loss x i ≤ D.bill x := le_add_of_nonneg_right <| sum_nonneg fun _ _ =>
  sum_nonneg fun _ _ => sq_nonneg _

lemma bill_nonneg x : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans <| D.loss_le_bill x
lemma pair_le_bill x i j : (D.pair x i j - dist (v i) (v j))^2 ≤ D.bill x := by
  apply le_add_of_nonneg_of_le <| sum_nonneg fun _ _ => D.loss_nonneg ..
  apply le_trans _ <| single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) <| mem_univ i
  exact single_le_sum (f := fun k => (D.pair x i k - dist ..)^2)
    (fun _ _ => sq_nonneg _) <| mem_univ j

def billBound (v : ι → Vec) (t : ℝ)  := ∑ i, lossBound v i t + ∑ i, ∑ j, pairBound v i j t
lemma bill_avg : 𝔼 x ∈ grid ι D.m, D.bill x ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    <| sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..

@[fun_prop] lemma continuous_billBound (v : ι → Vec) : Continuous <| billBound v := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero (v : ι → Vec) : billBound v 0 = 0 := by
  have herr i : err v i 0 = 0
  simp [err]
  have hl i : lossBound v i 0 = 0
  rw [lossBound]
  grind [reach]
  simp [billBound, pairBound, herr, hl]
end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize
variable {X : Type} [MetricSpace X] [Space X]
abbrev Mesh (ι X : Type) := (ι → ℕ) → X
def mid (f g : Mesh ι X) : Mesh ι X := fun x => chord (f x) (g x) halfTime

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X)  :=
  ∀ i x, (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g <| x + step i (h i)) ≤ h i * p i

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι X)  :=
  ∀ P : Mesh .. → Prop, (∀ y ∈ box ι l, P fun x => f <| x + y) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

omit [Fintype ι] in
lemma halve {m n } {p } {h } k {g : Mesh ι X}
    (hg : Axis m n p (h + step k (h k)) g) :
    Axis m n p h <| mid g fun x => g <| x + step k (h k) := by
  intro i x hx
  let s := step k <| h k
  have bound j : (x + step i (h i) + s) j ≤ m + (h + s) j
  rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
  gcongr; exact hx j
  have hn : (0:ℝ) ≤ n
  positivity
  unfold mid
  by_cases hik : i = k
  subst i
  rw [chord_halfTime_symm]
  apply (mul_le_mul_of_nonneg_left (dist_chord_tip ..) hn).trans
  specialize hg k x
  rw [Pi.add_apply .., step_self, step_add, ← add_assoc] at hg
  simp
  specialize hg bound
  push_cast at hg
  linear_combination hg / 2

  specialize hg i
  simp only [Pi.add_apply h .., step_of_ne hik, add_zero] at hg
  apply (mul_le_mul_of_nonneg_left (dist_chord_le ..) hn).trans
  have h1 := hg <| x+s
  rw [add_right_comm] at h1
  simp
  linear_combination hg x (fun j => (Nat.le_add_right ..).trans <| bound j)/2 + h1 bound /2

lemma descent {l } (hl : ∃ k , l = 2^k) (P : (ι → ℕ) → Prop) (base : P fun _ => l)
    (move : ∀ h i, P (h + step i (h i)) → P h) : P fun _ => 1 := by
  obtain ⟨a,rfl⟩ := hl
  induction a with
  | zero => simpa 
  | succ k ih =>
    apply ih
    -- Halve the axes one by one before the next dyadic scale.
    have go (s : Finset ι) : P fun i => if i ∈ s then 2^k else 2^(k+1)
    induction s using Finset.induction_on with
    | empty => simpa 
    | insert i s hi hs =>
      apply move _ i
      convert hs using 1
      funext j
      by_cases e : j = i
      subst j
      simp [hi, pow_succ, mul_two]
      simp [e, step_of_ne e]
    simpa using go univ

lemma smooth {m n l } {p } {f : Mesh ι X}
    (hl : ∃ k , l = 2^k) (hf : Axis m n p (fun _ => l) f) :
    ∃ g, Axis m n p (fun _ => 1) g ∧ Smooth l f g := by
  let P h := ∃ g, Axis m n p h g ∧ ∀ y ≤ h, Smooth l f fun x => g <| x+y
  suffices hp : P _ by
    obtain ⟨g,hg,H⟩ := hp
    use g, hg
    simpa using H 0 fun _ => Nat.zero_le _
  apply descent hl P
  use f, hf, fun y hy _ root _ => root y <| mem_box.mpr hy
  rintro h i ⟨g,hg,H⟩
  refine ⟨_, halve i hg, fun y hy Q base move => ?_⟩
  have h2 := H _ (add_le_add hy le_rfl) Q base move
  simp  [← add_assoc] at h2
  exact move _ _ (H y (hy.trans fun _ => Nat.le_add_right ..) Q base move) h2

omit [Space X] in
lemma Axis.fine {m n } {p } {g : Mesh ι X} (hg : Axis m n p (fun _ => 1) g)
    x (hx : x ∈ grid ι m) i : n * dist (g x) (g <| x + step i 1) ≤ p i := by
  simpa using hg i x fun j => Nat.le_succ_of_le <| mem_box.mp (grid_unit_step hx i) j
end Regularize

/-! ### Constructing frames given anchor data -/

section Setup
variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}
def tol (v : ι → Vec) (C h : ℝ)  := h * (2*C + 2 + 4*extent v)

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → Vec) (A : Boundary ι r → X)  :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3
def mark (r b : Batch) (x : ι → ℕ)  := anchor r <| cell b.n x
lemma Batch.sq_le (r : Batch) : r.h^2 ≤ r.h := by
  apply pow_le_of_le_one r.hpos.le r.h_le
  decide
lemma Batch.cube_le (r : Batch) : r.h^3 ≤ r.h := by
  apply pow_le_of_le_one r.hpos.le r.h_le
  decide

variable {A : Boundary ι r → X}
lemma Net.bound (h : Net v A) a b :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b) + r.h^3 :=
  sub_le_iff_le_add'.mp (abs_le.mp <| h ..).2

lemma le_tol {C } (hc : 0 ≤ C) (v : ι → Vec) (r : Batch) : r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  apply le_mul_of_one_le_right r.hpos.le
  linarith

lemma Net.frame_aux [Space X] (h : Net v A) {m l } (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hl : ∃ k , l = 2^k) (hd : ∃ d, l = d*b.n) (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ l/ N r b) (vhi : l/ N r b ≤ r.h) {C } (hc : 0 ≤ C) {f }
    (hf : ∀ x ∈ box ι <| m+l,
      dist (f x) (A <| mark r b x) ≤ l/ N r b * (C*r.h)) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn : (0:ℝ) < N r b
  exact_mod_cast N_pos ..
  let q := (l:ℝ) / N r b
  have hr := r.hpos
  have hw := extent_nonneg v
  have er x (hx : x ∈ box ι (m+l)) : refPos r v (mark r b x) = pos v r.side (cell b.n x)
  apply ref_anchor
  apply cell_box b.pos
  rw [Nat.add_mul, Nat.one_mul]
  exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  obtain ⟨g,hg,hs⟩ := smooth hl (by
    obtain ⟨d,he⟩ := hd
    intro i x hx
    let y := x + step i l
    have hy  := mem_box.mpr hx
    have hx0  := mem_box.mpr fun j => (Nat.le_add_right ..).trans <| hx j
    suffices hxy : dist .. ≤ q * (‖v i‖ + tol ..) by
      calc
        _ ≤ N .. * (q * (‖v i‖ + tol ..)) := mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) <| mark r b y
    rw [er _ hx0, er _ hy, (by
      unfold y
      rw [he, cell_step b.pos] : cell b.n y = cell b.n x + step i d), dist_pos_step, ← (by
      rw [show q = l / N .. from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne'] : q = d/r.side)] at hh

    apply (dist_triangle4 _ (A _) (A _) _).trans
    rw [dist_comm _ <| f y]
    unfold tol
    linear_combination hf x hx0 + hh + hf y hy + r.h*vlo + (by positivity : 0 ≤ q*r.h*(1+4*extent
      v)) : Axis m _ (fun i => ‖v i‖ + tol v C r.h) _ f)
  use .mk m hm hm2 g (A ∘ far r) (le_tol hc ..) hg.fine ?_ ?_
  intro x hx i
  have hx' : x ∈ box ι (m+l) := mem_box.mpr fun j => (mem_box.mp hx j).trans <| Nat.le_add_right ..
  have ha z (hz : z ∈ box ι (m+l)) :
      dist _ (pos v (N r b) z) ≤ r.h * extent v
  apply er z hz ▸ (cell_dist b.pos ..).trans
  grind [r.inv_side, mul_le_mul_of_nonneg_right]
  calc
    _ ≤ r.h*(C+1+3*extent v) + (r.h^3 + r.h * extent v) := by
      refine (abs_sub_le ..).trans <| add_le_add
        ((abs_dist_sub_le ..).trans <| by
    apply hs (fun g => dist .. ≤ _) _ fun u v => midpoint_mem
    intro y hy
    have hz := box_add hx hy
    apply (dist_triangle _ (A <| mark r b <| x+y) _).trans
    rw [dist_comm _ <| A <| mark r b x]
    have dz := ha _ hz
    rw [dist_comm] at dz
    linear_combination hf _ hz + C*r.h* vhi.trans r.h_le +
      h.bound .. + r.cube_le +
      dist_triangle4 _ (pos v (N r b) x)
      (pos v (N r b) <| x+y) (refPos r v _) + ha _ hx' + dz + dist_pos_add v x hy (N ..) + extent
        v*vhi) ?_
      exact (abs_sub_le ..).trans
        <| add_le_add (h ..) <| (abs_dist_sub_le ..).trans <| ha _ hx'
    _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  intro i j
  apply (mul_le_mul_of_nonneg_left (h.bound ..) hr.le).trans
  simp  [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
  rw [mul_add, ← mul_assoc, mul_comm r.h _, r.n_mul_h, one_mul]
  exact add_le_add le_rfl
    <| (mul_le_of_le_one_right hr.le <| r.cube_le.trans r.h_le).trans <| le_tol hc ..

/-- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances.
-/
lemma Net.lower [Space X] (h : Net v A) {C } (hc : 0 ≤ C) {f }
    (hf : ∀ x ∈ box ι <| N r b,
      dist (f x) (A <| mark r b x) ≤ r.h^2*C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L, L_div_N]
  intro x hx
  apply (hf x hx).trans_eq
  ring

/-- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.upper [Space X] (h : Net v A) b {C } (hc : 0 ≤ C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity
end Setup
end OAI.NumberTheory.Transcendence.Schanuel.Cube
