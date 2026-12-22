-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Segre.Mesh
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology
namespace Mesh
structure Small (g : Angle) (D : Band) (d : ℝ)  where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}
lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  linarith [g.mean_lo]

lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  linarith [g.mean_hi]

lemma eventually_small g D : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) ha : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds <| tendsto_id.const_mul m).eventually
      <| gt_mem_nhds <| by simpa 
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ <| sub_pos.mpr D.lt,
    H 12 _ <| mul_pos D.pos <| margin_lo g,
    H 12 _ <| mul_pos D.pos <| margin_hi g] with d h1 h2 h3 h4 h5
  constructor <;> grind

lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r }
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r) (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) : z ∈ Ioo g.wide.lo g.wide.hi := by
  have hxy : |x-y| ≤ 2
  obtain ⟨⟩ := g.left_le hx
  obtain ⟨⟩ := g.right_le hy
  grind [abs_le, g.all_lo, g.all_hi]
  have herr : |r * (2*z-(x+y))| ≤ 12*d
  rw [(by linear_combination (x+y)*he - 2*hz : r * (2*z-(x+y)) = (r₁-r₂)*(x-y)), abs_mul, show 12*d
    = 6*d*2 by ring]
  grind [mul_le_mul]
  rw [abs_mul, abs_of_pos <| D.pos.trans_le hr] at herr
  have hm := (mul_le_mul_of_nonneg_right hr <| abs_nonneg _).trans herr
  constructor
  linarith  [hx.1, hy.1, (abs_lt.mp <| (mul_lt_mul_iff_right₀ D.pos).mp <| hm.trans_lt hd.low).1]
  linarith  [hx.2, hy.2, (abs_lt.mp <| (mul_lt_mul_iff_right₀ D.pos).mp <| hm.trans_lt hd.high).2]

structure Grid g D (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) <| D.hi/2, ∃ j : net, |r-j.val| ≤ d

lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) : Nonempty <| Grid g D d t := by
  obtain ⟨C,hC⟩ := exists_gt <| max 0 <| t*D.hi / d^2
  obtain ⟨N,hN,hf,h⟩ := isCompact_Icc (a := D.lo/2) (b := D.hi/2).finite_cover_balls hd.pos
  obtain ⟨hp,hC⟩ := max_lt_iff.mp hC
  refine ⟨hd,ht,C,hp,(div_le_iff₀ <| sq_pos_of_pos hd.pos).mp hC.le,hf.toFinset,
    by simp_all, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp <| h hr
  use ⟨w,hf.mem_toFinset.mpr hw⟩, hwr.le

namespace Grid
variable (G : Grid g D d t)
abbrev paid (j : G.net)  := D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2
lemma positive (j : G.net) : 0 < j.val := (half_pos D.pos).trans_le (G.subset j.prop).1
def bonus (j : G.net)  :=
  if G.paid j then t * (j.val - 3*d) else 0
lemma bonus_le j : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h => apply mul_le_mul_of_nonneg_left _ G.ht
            linarith [h.2, G.small.pos, D.hi_pos]
  exact mul_nonneg G.ht D.hi_pos.le

abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain  := G.dense _ <| left_mem_Icc.mpr <| by linarith [D.lt]
    tauto
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext <| mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he
  hpos j := mul_pos (mul_pos two_pos G.pos) <| G.positive j
  spos j := mul_pos G.pos <| sq_pos_of_pos <| G.positive j
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht <| (half_pos D.pos).le.trans h.1
    rfl
  ele j := by
    refine (G.bonus_le j).trans <| G.large.trans <| mul_le_mul_of_nonneg_left ?_ G.pos.le
    exact pow_le_pow_left₀ G.small.pos.le
      (show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos].trans (G.subset j.prop).1) _

lemma challenge (j k : G.net) {r } (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  have h : 0 ≤ r * G.mesh.G r - (r * (2*G.C*k.val) - G.C * k.val^2) := G.mesh.gap_nonneg k hr
  change _ ≤ r * G.mesh.G r - (r * (2*G.C*j.val) - G.C * j.val^2)
  linarith

lemma closer j (hp : G.paid j) {r } (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  have := G.small.pos
  obtain ⟨⟩ := G.dense (if j.val ≤ r then j.val + 2*d else j.val - 2*d) <| by grind
  grind

lemma close j {r } (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) : |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans <| G.large.trans <| le_trans ?_ <| G.challenge j k hr
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  linarith  [hh, mul_nonneg (abs_nonneg <| r-k.val) G.small.pos.le]

lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j
  grind [bonus]
  have := G.close j h₁ hp <| by linarith
  have := G.close j h₂ hp <| by grind
  have hr : r ∈ D
  constructor
  grind
  grind
  use angle_ok G.small hx hy hr.1 he hz <| by grind, hr
  change 2 * G.bonus j ≤ r*t
  rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
  apply mul_le_mul_of_nonneg_left _ G.ht
  grind

lemma active {r } (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r
  linarith [hr.1, G.small.dlo, G.small.pos]
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let  := G.mesh.ne
  rcases roof_choice G.mesh.h .. with hz | ⟨j,hj⟩
  have h := line_le_roof G.mesh.h G.mesh.s k r
  rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
  have hh : k.val < 2*r
  grind
  exact False.elim <| not_lt_of_ge h <| by
    linear_combination mul_lt_mul_of_pos_left hh <| mul_pos G.pos <| G.positive k
  use j, hj, le_trans ?_ hk
  have hh := G.challenge j k hr'.le
  rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
  exact sq_le_sq.mp <| sub_nonpos.mp <| nonpos_of_mul_nonpos_right hh G.pos

lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  apply G.mesh.gain_ge ⟨_,_, by linarith [D.pos,G.small.pos], G.small.width⟩
  intro r hr
  obtain  : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  have := G.small.pos
  obtain ⟨j,hj,hclose⟩ := G.active (r:=r) <| by grind
  use j, hj
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left <| by grind, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r
  rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
  nlinarith
  grind
end Grid

/-- Mesh gains can approach logarithmic band length times target height. -/
lemma exists_gain_gt g D {t b } (ht : 0 ≤ t) (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f d := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  obtain ⟨d,hd,h⟩ := ((eventually_small ..).and
    <| (by
    have := D.pos
    have := D.hi_pos
    fun_prop (disch := grind) : ContinuousAt ..).continuousWithinAt.eventually <| lt_mem_nhds <|
      hb.trans_eq (by
    simp [f, Band.len, div_div_div_cancel_right₀ _] : f 0 = D.len * t).symm).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, h.trans_le G.gain⟩
end Mesh
end OAI.NumberTheory.Beal.Segre
