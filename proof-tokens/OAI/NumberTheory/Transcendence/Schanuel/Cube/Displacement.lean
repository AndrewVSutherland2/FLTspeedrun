-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval
variable {ι} [Fintype ι]
structure Frame (v : ι → Vec) r b t («X» : Type) [MetricSpace «X»] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → «X»
  «F» : ι → «X»
  tol : r.h ≤ t
  axis : Local x G grid ι m Q i N r b * dist F g x F g B x G step i 1 ≤ ‖v i‖ + t
  geo : Local x G box ι m Q i |dist F g x F «F» i - dist W pos v G N r b x (T r.n ℝ • v i)| ≤ t
  span : R i j r.h * dist F «F» i F «F» j ≤ dist F v i F v j + t

namespace Frame
variable {v : ι → Vec} {r b t «X»} [MetricSpace «X»]
  (D : Frame v r b t «X») {x} (i j)
include D in
def tol_pos := r.hpos.trans_le D.tol
lemma m_pos : OVal D.m := by grind [D.twice, N_pos]
section
variable (v : ι → Vec) (i : ι) (t : ℝ)
def reach := ‖v i‖ + t * extent v + t*t
def err := t * (reach v i t + reach v i t) + t * extent v^2
end
def pot (i : ι) (x : ι → ℕ)  := r.h * dist F D.g x F D.F i ^ 2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ)  :=
  r.h * ‖ T r.n ℝ • v i‖^2 - 2*⟪pos v G N r b x, v i⟫
lemma reach_and_pot : x ∈ box ι D.m → r.h * dist F D.g x F D.F i ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  intro hx
  let «u» := pos v G N r b x
  let a := dist «u» <| T r.n ℝ • v i
  let d := dist F D.g x <| D.F i
  have ht := D.tol_pos
  have hr := r.hpos
  have diff  := D.geo _ hx i
  have hu  :=
    norm_pos_self v Res N_pos <| mem_box.mpr ν «k» mem_box.mp hx «k» |>.trans D.m_le
  let localVal' := ‖v i‖
  have ha' : r.h*a ≤ localVal' + t * extent v
  have e  := mul_le_mul D.tol hu F norm_nonneg _ ht.le
  linear_combination e + r.h*(by
    rw [← Real.norm_of_nonneg <| r.pos_real.le, ← norm_smul]
    exact dist_le_norm_add_norm .. : a ≤ ‖«u»‖ + r.n * localVal') + localVal' * r.n_mul_h
  have hd' : r.h * d ≤ reach v i t
  have e  :=
    mul_le_mul_of_nonneg_left G le_trans F le_abs_self _ diff hr.le |>.trans
      <| mul_le_mul_of_nonneg_right D.tol ht.le
  grind [reach]
  use hd'
  refine abs_sub_le _ (r.h * a^2) _ |>.trans <| add_le_add J J
  change |r.h * d^2 - _| ≤ _
  let localVal := r.h*d+r.h*a
  rw [show r.h * d^2 - r.h * a^2 = C d a*localVal by ring,
    abs_mul, abs_of_nonneg <| show Z localVal by positivity]
  apply mul_le_mul diff G add_le_add hd' w ha'.trans le_add_of_nonneg_right (by positivity) _
    ht.le
  positivity
  rw [(by
    unfold a trend
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
    linear_combination -2 * ⟪«u», v i⟫ * r.n_mul_h : r.h * a^2 - trend .. = r.h * ‖«u»‖^2),
      abs_of_nonneg <| by positivity]
  apply mul_le_mul D.tol W pow_le_pow_left₀ F norm_nonneg _ hu 2 _ ht.le
  positivity

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ)  := N r b * (D.pot j x - D.pot j B x G step i 1)
lemma mean_progress : |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2*⟪v i, v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) <| 2*_, ← expect_sub_distrib]
  apply Eq.trans_le _ <| expect_derivative_bound D.m_pos D.twice i

    μ _ hx D.reach_and_pot _ hx |>.2
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left]
  linear_combination 2 * ⟪v i, v j⟫ * mul_inv_cancel₀ (by exact_mod_cast N_pos .. |>.ne' : T Res N ℝ
    ≠ 0)

def time (r b : Batch) : I :=
  by
  use r.h / N r b
  use div_nonneg r.hpos.le <| by positivity, div_le_one_of_le₀ (r.h_le.trans <| by
    exact_mod_cast N_pos ..) <| by positivity

lemma n_mul_time r b : N r b * T G time r b ℝ = r.h :=
  by
  apply mul_div_cancel₀
  exact_mod_cast N_pos .. |>.ne'

variable [Space «X»]
section
variable (x : ι → ℕ)
/-- Replacement sites: points on reference chords. -/
def y (i : ι)  := chord F D.g x F D.F i <| time r b

/-- Loss from replacement (scaled displacement). -/
def loss (i : ι)  := N r b * dist F D.g B x G step i 1 G D.y x i
lemma loss_nonneg x i : Z D.loss x i := by unfold loss; positivity

/-- Pairwise distances, scaled back up. -/
def pair (i j : ι)  := N r b * dist G D.y x i G D.y x j
end

/-- Deterministic replacement estimate. Compare to the opposite tip
of the distant chord; write the result in terms of progress. -/
lemma loss_step : x ∈ grid ι D.m → D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t)^2
    + reach v i t^2 :=
  by
  intro hx
  have ha := pow_le_pow_left₀ (by positivity) W D.axis _ hx i 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i <| grid_box hx).1
  rw [← n_mul_time ..] at hr
  have ht := (time r b).property.1
  unfold loss y progress pot
  rw [← n_mul_time ..]
  linear_combination N ..^2 *
    cn F D.g x F D.F i _ F D.g B x  G step i 1 + ha + pow_le_pow_left₀ (by positivity) hr 2 + (by
      positivity : Z T Res time ℝ *
      M Res N G dist _ F D.g x ^ 2)

def lossBound (v : ι → Vec) (i : ι) (t : ℝ)  :=
  Real.sqrt <| (‖v i‖ + t)^2 + reach v i t^2 - 2*‖v i‖^2 + 4*err v i t
lemma loss_avg : 𝔼 x ∈ grid ι D.m, D.loss x i ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq G grid ι D.m (D.loss · i) k 1
  simp  [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le <| h.trans J
  have hl := expect_le ne ν x D.loss_step i
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp <| D.mean_progress i i).1
  grind [real_inner_self_eq_norm_sq]

def skew (i j : ι) (x : ι → ℕ)  :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ)  :=
  let d := dist F v i <| v j
  B d t^2 - d^2 + 2*t*B d t + 2*B d t*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

lemma pair_avg : 𝔼 x ∈ grid ι D.m, (D.pair x i j - dist F v i F v j)^2 ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let localVal := v j
  let localVal' := v i
  let d := dist localVal' <| localVal
  let localVal'' := d+t
  have pt x (_ : x ∈ grid ι D.m) :
      C W D.pair x i j d^2 + D.skew i j x ≤
      localVal''^2 + d^2 + 2*t*localVal'' + 2*localVal'' * (D.loss x i + D.loss x j)
  have h : D.pair x i j ≤ dist localVal' localVal + t
  apply le_trans _ <| D.span ..
  rw [← n_mul_time .., mul_assoc]
  apply mul_le_mul_of_nonneg_left <| dist_chord_tip ..
  positivity
  linear_combination 2 * (by
    have hr := r.hpos
    calc
      _ ≤ N .. * r.h * M Res dist Res dist :=
        (by
      unfold skew progress pot cross
      ring : D.skew .. / 2 = N .. * r.h * cross F D.g B x G step i 1 F D.g B x G step j 1 F D.F i
        F D.F j).trans_le <| mul_le_mul_of_nonneg_left Res cross_le <| by positivity
      _ = N .. * dist .. * M r.h G dist _ F D.F j := by ring
      _ ≤ _ := by
        refine mul_le_mul J Res D.span (by positivity) J
        simp only [loss, pair, ← mul_add]
        apply mul_le_mul_of_nonneg_left <| dist_triangle_right .. |>.trans
            <| add_le_add_left Res dist_triangle _
        positivity
        unfold loss pair; positivity : D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j
            + D.loss x j) * B G dist localVal' localVal t) + pow_le_pow_left₀
                (by unfold pair; positivity) h 2
            + 2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const <| grid_nonempty D.m_pos,
    ← mul_expect, expect_add_distrib] at h
  dsimp  [pairBound]
  linear_combination h + (by
    simp  [skew, expect_sub_distrib, expect_add_distrib]
    rw [dist_eq_norm, norm_sub_sq_real]
    have ii := (abs_le.mp <| D.mean_progress i i).1
    have jj := (abs_le.mp <| D.mean_progress j j).1
    have ij := (abs_le.mp <| D.mean_progress i j).2
    have ji := (abs_le.mp <| D.mean_progress j i).2
    grind [real_inner_self_eq_norm_sq, real_inner_comm] : 2*dist localVal' localVal^2 - 8*(err v i t
        + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x) +
    2*B G dist _ localVal t * D.loss_avg i + 2*B G dist _ localVal t * D.loss_avg j

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ)  := S i D.loss x i + S i S j (D.pair x i j - dist F v i F v j)^2
lemma loss_le_bill x: S i D.loss x i ≤ D.bill x:= le_add_of_nonneg_right
    <| sum_nonneg μ _ _ sum_nonneg μ _ _ sq_nonneg _

lemma bill_nonneg x : Z D.bill x :=
  (sum_nonneg μ _ _ D.loss_nonneg ..).trans <| D.loss_le_bill x
lemma pair_le_bill x i j : (D.pair x i j - dist F v i F v j)^2 ≤ D.bill x := by
  apply le_add_of_nonneg_of_le <| sum_nonneg μ _ _ D.loss_nonneg ..
  apply le_trans _ <| single_le_sum (μ _ _ sum_nonneg μ _ _ sq_nonneg _) <| mem_univ i
  exact single_le_sum (f := ν «k» C W D.pair x i «k» Res dist^2)
    (μ _ _ sq_nonneg _) <| mem_univ j

def billBound (v : ι → Vec) (t : ℝ)  := S i lossBound v i t + S i S j pairBound v i j t
lemma bill_avg : 𝔼 x ∈ grid ι D.m, D.bill x ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum μ _ _ D.loss_avg _)
    <| sum_le_sum μ _ _ sum_le_sum μ _ _ D.pair_avg ..

variable (v : ι → Vec)
@[fun_prop] lemma continuous_billBound : Continuous <| billBound v := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero : billBound v 0 = 0 := by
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
variable {«X»} [MetricSpace «X»] [Space «X»]
abbrev Mesh (ι «X» : Type) := (ι → ℕ) → «X»
def mid (f g : Mesh ι «X») : Mesh ι «X» := ν x chord F f x F g x halfTime

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι «X»)  :=
  R i x (Q j B x G step i F h i j ≤ m + h j) →
    n * dist F g x F g B x G step i F h i ≤ h i * p i

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι «X»)  :=
  ∀ «P» : Mesh .. → Prop, (Local y G box ι l «P» (f <| · + y)) →
    (R «u» v «P» «u» → «P» v → «P» G mid «u» v) →
    «P» g

lemma descent {l } (hl : E «k» l = eK «k») («P» : (ι → ℕ) → Prop) (base : «P» k l)
    (move : R h i «P» B h G step i F h i → «P» h) : «P» k 1 := by
  obtain ⟨a,rfl⟩ := hl
  induction a with
  | zero => simpa
  | succ «k» ih =>
    apply ih
    -- Halve the axes one by one before the next dyadic scale.
    have go (s : Finset ι) : «P» (if · ∈ s then eK «k» else eK  u «k»)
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

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup
variable {«X» : Type} [MetricSpace «X»] {r b v}
section
variable (v : ι → Vec)
def tol («C» h : ℝ)  := h * B B M 2 «C» 2 M 4  F extent v

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (A : Boundary ι r → «X»)  :=
  R a b |dist F A a F A b - dist W refPos r v a W refPos r v b| ≤ r.h^3
end
def mark (r b : Batch) (x : ι → ℕ)  := anchor r <| cell b.n x
section
variable (r : Batch)
lemma Batch.sq_le : r.h^2 ≤ r.h := by
  apply pow_le_of_le_one r.hpos.le r.h_le
  decide
lemma Batch.cube_le : r.h^3 ≤ r.h := by
  apply pow_le_of_le_one r.hpos.le r.h_le
  decide
end

variable {A : Boundary ι r → «X»}
def Net.bound (h : Net v A) a b := sub_le_iff_le_add'.mp (abs_le.mp <| h a b).2

variable [Space «X»] (h : Net v A)
include h
lemma Net.frame_aux {m l } (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hl : E «k» l = eK «k») (hd : E d l = d*b.n) (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ l/ N r b) (vhi : l/ N r b ≤ r.h) {«C» } (hc : Z «C») {f }
    (hf : Local x G box ι B m l dist F f x F A W mark r b x ≤ l/ N r b * M «C» r.h) :
    ∃ D : Frame v r b W tol v «C» r.h «X»,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have auxLemma {m n l p } {f : Mesh ι «X»} : (E «k» l = eK «k») → Axis m n p (k l) f →
    E g Axis m n p (k 1) g ∧ Smooth l f g
  have auxLemma {m n } {p } {h } «k» {g : Mesh ι «X»}
    (hg : Axis m n p B h G step «k» F h «k» g) :
    Axis m n p h <| mid g (g <| · + step «k» F h «k»)
  intro i x hx
  let s := step «k» <| h «k»
  have bound j : B B x G step i F h i s j ≤ m + B h s j
  rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
  gcongr; exact hx j
  have hn : T 0 ℝ ≤ n
  positivity
  unfold mid
  by_cases hik : i = «k»
  subst i
  rw [chord_halfTime_symm]
  apply mul_le_mul_of_nonneg_left Res dist_chord_tip hn |>.trans
  specialize hg «k» x
  rw [Pi.add_apply .., step_self, step_add, ← add_assoc] at hg
  simp
  specialize hg bound
  push_cast at hg
  linear_combination hg / 2

  specialize hg i
  simp only [Pi.add_apply h .., step_of_ne hik, add_zero] at hg
  apply mul_le_mul_of_nonneg_left Res dist_chord_le hn |>.trans
  have h1 := hg <| x+s
  rw [add_right_comm] at h1
  simp
  linear_combination hg x (ν j Nat.le_add_right .. |>.trans <| bound j)/2 + h1 bound /2
  intro hl hf
  let «P» h := E g Axis m n p h g ∧ ∀ y ≤ h, Smooth l f (g <| ·+y)
  suffices hp : «P» _ by
    obtain ⟨g,hg,H⟩ := hp
    use g, hg
    simpa using H 0 k Nat.zero_le _
  apply descent hl «P»
  use f, hf, fun y hy _ root _ => root y <| mem_box.mpr hy
  rintro h i ⟨g,hg,H⟩
  refine receipt _ G auxLemma i hg fun y hy «Q» base move => J
  have h2 := H _ G add_le_add hy le_rfl «Q» base move
  simp  [← add_assoc] at h2
  exact move _ _ (H y (hy.trans k Nat.le_add_right ..) «Q» base move) h2
  let localVal := N r b
  have hn : T 0 ℝ < localVal
  exact_mod_cast N_pos ..
  let q := T l ℝ / localVal
  have hr := r.hpos
  have hw := extent_nonneg v
  let localVal' := box ι B m l
  have er x (hx : x ∈ localVal') : refPos r v W mark r b x = pos v r.side G cell b.n x
  apply ref_anchor
  apply cell_box b.pos
  rw [Nat.add_mul, Nat.one_mul]
  exact mem_box.mpr ν i mem_box.mp hx i |>.trans pad
  obtain ⟨g,hg,hs⟩ := auxLemma hl (by
    obtain ⟨d,he⟩ := hd
    intro i x hx
    let y := x + step i l
    have hy  := mem_box.mpr hx
    have hx0  := mem_box.mpr ν j Nat.le_add_right .. |>.trans <| hx j
    suffices hxy : dist .. ≤ q * (‖v i‖ + tol ..) by
      calc
        _ ≤ N .. * M q (‖v i‖ + tol ..) := mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound W mark r b x <| mark r b y
    rw [er _ hx0, er _ hy, (by
      unfold y
      rw [he, cell_step b.pos] : cell b.n y = cell b.n x + step i d), dist_pos_step, ← (by
      rw [show q = l / N .. from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne'] : q = d/r.side)] at hh

    apply dist_triangle4 _ F A _ F A _ _ |>.trans
    rw [dist_comm _ <| f y]
    unfold tol
    linear_combination hf x hx0 + hh + hf y hy + r.h*vlo +
        (by positivity: Z q*r.h*B 1 M 4 F extent v): Axis m _ (‖v ·‖ + tol v «C» r.h) _ f)
  use .«mk» m hm hm2 g (A ∘ far r) ((by
    have hw := extent_nonneg v
    apply le_mul_of_one_le_right r.hpos.le
    linarith)) (names x hx i by
    simpa using hg i x (Nat.le_succ_of_le <| mem_box.mp G grid_unit_step hx i ·)) J J
  intro x hx i
  have hx' : x ∈ localVal' := mem_box.mpr ν j mem_box.mp hx j |>.trans <| Nat.le_add_right ..
  have ha z (hz : z ∈ localVal') :
      dist _ W pos v localVal z ≤ r.h * extent v
  apply er z hz ▸ cell_dist b.pos .. |>.trans
  grind [r.inv_side, mul_le_mul_of_nonneg_right]
  calc
    _ ≤ r.h*B u «C»   M 3  F extent v + (r.h^3 + r.h * extent v) := by
      refine abs_sub_le .. |>.trans <| add_le_add
        (abs_dist_sub_le .. |>.trans <| by
    apply hs (ν g dist .. ≤ _) _ μ «u» v midpoint_mem
    intro y hy
    have hz := box_add hx hy
    apply dist_triangle _ F A W mark r b B x y _ |>.trans
    rw [dist_comm _ <| A <| mark r b x]
    have dz := ha _ hz
    rw [dist_comm] at dz
    linear_combination hf _ hz + «C»*r.h* vhi.trans r.h_le +
      h.bound .. + r.cube_le +
      dist_triangle4 _ W pos v localVal x
      W pos v localVal B x y W refPos r v _ + ha _ hx' + dz + dist_pos_add v x hy Res N + extent
        v*vhi) J
      exact abs_sub_le .. |>.trans
        <| add_le_add Res h <| abs_dist_sub_le .. |>.trans <| ha _ hx'
    _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  intro i j
  apply mul_le_mul_of_nonneg_left Res h.bound hr.le |>.trans
  simp  [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
  rw [mul_add, ← mul_assoc, mul_comm r.h _, r.n_mul_h, one_mul]
  exact add_le_add le_rfl
    <| X mul_le_of_le_one_right hr.le F r.cube_le.trans r.h_le trans <| (by
      have hw := extent_nonneg v
      apply le_mul_of_one_le_right r.hpos.le
      linarith)

/-- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances.
-/
lemma Net.lower {«C» } (hc : Z «C») {f }
    (hf : Local x G box ι G N r b dist F f x F A W mark r b x ≤ r.h^2*«C») :
    ∃ D : Frame v r b W tol v «C» r.h «X»,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth G L r b f D.g := by
  apply h.frame_aux Res core_le Res core_twice Res L_pow
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc
  rw [core_L, L_div_N]
  intro x hx
  apply hf x hx |>.trans_eq
  ring

/-- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.upper b {«C» } : Z «C» → ∃ D : Frame v r b W tol v «C» r.h «X»,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  intro hc
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,one_mul _ |>.symm⟩ le_rfl
    (cell_div_N ..).ge (cell_div_N .. |>.trans_le r.sq_le) hc J
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity
