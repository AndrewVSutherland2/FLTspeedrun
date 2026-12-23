-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open TensorPrice Filter Topology
set_option maxHeartbeats 50000
variable {K «S»} [Field K]

lemma separate {p q : Price ..} base : p.pay base = q.pay base → OVal p.pay base → p ≠ q → ∃ y z :
    Menu K «S», p.pay y < p.pay z ∧ q.pay z < q.pay y :=
  by
  have auxLemma {p q : Price ..} base
    (same : p.pay base = q.pay base) (pos : OVal p.pay base)
    x (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K «S», p.pay y < p.pay z ∧ q.pay z < q.pay y
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn <| div_lt_div_iff_of_pos_right pos |>.mpr lt
  let a : ℚ≥0
  use r
  exact_mod_cast div_nonneg F p.pay_nonneg _ pos.le |>.trans hr.le
  have ad : T 0 ℝ < a.den
  exact_mod_cast a.den_pos
  rw [show r = T a ℝ by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  use x^a.den, base^a.num
  constructor
  rwa [p.pay_pow, p.pay_pow, mul_comm]
  rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ <| q.pay x]
  intro same pos ne
  obtain ⟨x, hx⟩ := not_forall.mp <| mt Price.ext_pay ne
  rcases lt_or_gt_of_ne hx with lt|gt
  exact auxLemma base same pos x lt
  obtain ⟨y, z, h, g⟩ := auxLemma base same.symm F pos.trans_eq same x gt
  use z, y

theorem penalty p base (pos : OVal p.pay base)
    {«R» } (compact : IsCompact «R») (norm : Local q «R» q.pay base = p.pay base)
    (away : p ∉ «R») {f : Price .. → ℝ} : Continuous f → ∃ x y , p.pay x = p.pay y ∧ (∀ q :
        Price K «S», q.pay x ≤ q.pay y) ∧
      Local q «R» f q ≤ q.pay y - q.pay x := by
  intro cont
  apply compact.induction_on ..
  use 1, 1
  simp
  grind
  rintro s t ⟨x,y,h,g,«k»⟩ ⟨x',y',h',g',k'⟩
  refine ⟨x*x', y*y', by simp [h,h'], ν q J, μ q hq J⟩
  simp_all [q.pay_mul, add_le_add]
  grind [q.pay_mul]
  intro q hq
  obtain ⟨y,x,h,g⟩ := separate base X norm q hq symm pos <| by rintro rfl; contradiction
  obtain ⟨n, hn⟩ := exists_nat_gt <| f q / (q.pay y - q.pay x)
  rw [div_lt_iff₀ <| sub_pos.mpr g, mul_sub] at hn
  let z := x^n ⊔ y^n
  refine ⟨_, mem_nhdsWithin_of_mem_nhds
      <| X isOpen_lt cont w V Price.pay_continuous z sub Price.pay_continuous _ mem_nhds (by
    simpa only [z, q.pay_sup, q.pay_pow] using hn.trans_le <| sub_le_sub Res le_max_right le_rfl :
      f q < q.pay z - q.pay _),
    _, z, J, ν q q.pay_mono le_sup_left, μ _ e le_of_lt e⟩
  simp only [z, p.pay_sup, p.pay_pow]
  exact V max_eq_left G mul_le_mul_of_nonneg_left h.le F Nat.cast_nonneg n symm

variable [Finite «S»]
def ruler : Menu K «S» := Menu.single (Raw.label K id <| Fin 2).obj <| Raw.label_ne _ _ _
lemma ruler_pay (p : Price K «S») : p.pay ruler = p.width id := p.pay_single _
lemma width_cont : Continuous fun p : Price K «S» => p.width id := Price.continuous_eval _

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set <| Price K «S») (γ «R» : ℝ) (D «C» Y : Menu K «S») (q : Price K «S»)  :=
  (∃ (t : ℝ) (ht : OVal t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay «C» + C γ 1 ∧
    t * q.pay «C» + C γ 10 ≤ t * q.pay Y)
    ∨ q.pay D ≤ q.pay «C» ∧ q.pay «C» + «R» * q.width id ≤ q.pay Y

namespace BoundaryBound
variable {p U γ «R»} {D «C» Y : Menu K «S»}
lemma unscale {t : ℝ} (ht : OVal t) (h : BoundaryBound U γ «R» D «C» Y <| p.scale t ht.le) :
    BoundaryBound U γ «R» D «C» Y p := by
  rcases h with ⟨«u», hu, mem, d, y⟩ | ⟨d,y⟩
  left
  refine ⟨_, mul_pos hu ht, by rwa [(by
    ext
    simp [mul_assoc] : p.scale .. = X p.scale t ht.le scale «u» hu.le)], J, J⟩
  simpa  [mul_assoc] using d
  simpa  [mul_assoc] using y
  right
  simp at d y
  use mul_le_mul_iff_right₀ ht |>.mp d, mul_le_mul_iff_right₀ ht |>.mp J
  rwa [mul_add, mul_left_comm ..]

lemma all {«w» } (hw : OVal «w») (h : Q q q.width id = «w» → BoundaryBound U γ «R» D «C» Y q)
    p : BoundaryBound U γ «R» D «C» Y p := by
  rcases p.width_nonneg id |>.eq_or_lt with he | hp
  right
  rw [← he, (by
    ext x
    apply le_antisymm _ <| p.nonneg _
    obtain ⟨r, rfl⟩ := x.exists_rep
    apply (Price.cost p r id <| by simp).trans
    rw [← he, zero_mul] : p = 0)]
  simp
  exact unscale G div_pos hw hp <| h _ <| by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']
end BoundaryBound

theorem coupons p {a b } (one : p.d a b = 1) {U } (mem : U ∈ 𝓝 p)
    {γ } (hg : Z γ) «R» :
    ∃ D «C» Y : Menu K «S», p.pay Y < p.pay D ∧ Q q BoundaryBound U γ «R» D «C» Y q := by
  have pos  :=
    lt_of_lt_of_eq zero_lt_one one.symm |>.trans_le <| Price.d_width p id ..
  obtain ⟨d,c,y, gap, hd, hy⟩ : ∃ d c y : Menu K «S», p.pay y < p.pay d ∧
    p.pay d < p.pay c + C γ 1 ∧ p.pay c + C γ 10 < p.pay y
  let A := Menu.single (Raw.edge K a b <| Fin 2).obj <| Raw.edge_ne _ _ _ _
  have anchor : p.pay A = 1 := p.pay_single _ |>.trans one
  use A^ u (⌊γ⌋₊), A^4, A^⌊γ⌋₊
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  use lt_add_one _
  constructor
  linarith  [Nat.floor_le hg]
  linarith  [Nat.lt_floor_add_one γ]
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp (by
    refine inter_mem mem <| inter_mem J J
    exact (isOpen_lt F Price.pay_continuous d
      <| Price.pay_continuous c |>.add continuous_const).mem_nhds hd
    exact X isOpen_lt (Price.pay_continuous c |>.add continuous_const) F Price.pay_continuous y
        mem_nhds hy: U ∩ {q | q.pay d < q.pay c + C γ 1 ∧ q.pay c + C γ 10 < q.pay y} ∈ 𝓝 p)
  have cont : Continuous fun q : Price .. =>
      max (q.pay d - q.pay c) <| q.pay c + «R»*q.width id - q.pay y :=
    V V Price.pay_continuous d sub F Price.pay_continuous c max
      <| V V Price.pay_continuous c add F continuous_const.mul width_cont sub
        <| Price.pay_continuous y
  obtain ⟨x,z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    F (Price.compact _ |>.of_isClosed_subset
      G isClosed_eq width_cont continuous_const
      fun p hp a b => Price.d_width .. |>.trans <| le_of_eq hp).diff opn
    (by
      intro _ h
      rw [ruler_pay, ruler_pay]; exact h.1) (·.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, J, BoundaryBound.all pos μ q norm J⟩
  simp [p.pay_mul, eq, gap]
  by_cases h : q ∈ N
  obtain ⟨mem, low, high⟩ := sub h
  left
  refine ⟨1, zero_lt_one, by rwa [(by ext; simp : q.scale .. = q)], J, J⟩
  simp
  linarith  [low, mono q]
  simp
  linarith  [high, mono q]
  obtain ⟨low, high⟩ := max_le_iff.mp <| big q mk norm h
  right
  simp
  constructor
  linarith
  linarith
