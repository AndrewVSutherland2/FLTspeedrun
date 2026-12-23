-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.TreeDefinitions

noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {«C» : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A «J» : Type} {l : ℕ}
namespace Run
variable (r : Run s «C» D g ε)
lemma q_pos : OVal r.fam.q := lt_of_lt_of_le F g.n_pos _ r.good.q_lo
lemma denom_pos A [Fintype A] [Nonempty A] : OVal r.denom A :=
  by
  apply mul_pos <| mul_pos r.fam.angle.omega_pos <| Nat.cast_pos.mpr r.q_pos
  positivity
lemma width_add n «k» : V r.fam.leaf B n «k» width = V r.fam.leaf n width + «k» * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring

lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ <| r.denom_pos Unit, SweepData.test, (by rfl :
    V r.data r.root slots = 0), Packet.markers_zero, zero_add]
  apply Eq.trans_le _ <| r.good.launch _
    (g.n_strictMono.monotone <| by decide) _ (by positivity)
    <| g.r_strictMono.monotone <| by decide
  simp  [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq A] [Fintype «J»]
/-! ### Across one width step -/

section Widen
variable (x : Node K A «J»)
-- Cost on width variants, with or without reserve, minus the
-- capacity budget in the former case.
section
variable («w» : A → ℕ)
def basic :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h) / r.denom A

def net :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (k g.r 500000) (D^2)) / r.denom A -
    𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ))
end

lemma div_transfer {a b c d : ℝ} : OVal d → a + d * c ≤ b → a / d + c ≤ b / d := by
  intro hd h
  simpa  [add_div, mul_div_cancel_left₀ _ hd.ne'] using div_le_div_of_nonneg_right h hd.le

variable [Nonempty A]

lemma div_transfer' {a b c d : ℝ} : OVal d → a ≤ b + d * c → a / d - c ≤ b / d := by
  intro hd h
  simpa  [add_div, mul_div_cancel_left₀ _ hd.ne'] using div_le_div_of_nonneg_right h hd.le

lemma idle_lower l : x.f.Sound → (Q i x.f.h i ≤ g.r 500000) → r.refPrice x - Fintype.card
    F Letter s.m * M 2 F g.r (-10000) ≤
      X r.snap l x resNet «C» .idle (D^2) F g.r 500000 := by
  let localVal := -10000
  have auxLemma (hx : x.f.Sound) (hh : Q i x.f.h i ≤ g.r 500000) (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r localVal) ≤
      r.net x (x.ix · + inc i)
  have auxLemma «w» (hx : x.f.Sound) (hh : Q i x.f.h i ≤ g.r 500000) :
    r.basic x «w» + ((𝔼 i, x.f.h i) * finrank ℚ K * M 2 F log D - g.r localVal) ≤
      r.net x («w» · + 1)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const]
  apply Eq.trans_le _ <| div_transfer F r.denom_pos A
    <| r.good.step «w» _ hx.unit x.f.slots _ (g.r_strictMono.monotone <| by decide) _ hh
  rw [basic, Nat.cast_pow, log_pow]
  ring
  change r.basic .. + _ ≤ _
  have h₁ := auxLemma x.ix hx hh
  cases i with
  | inl  =>
    apply le_trans _ <| auxLemma _ hx hh
    simp  [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans <| (by
      have hD  := Nat.zero_lt_one.trans r.one |>.ne'
      apply div_transfer' <| r.denom_pos A
      rw [denom, mul_assoc .., Fintype.card_mul_expect]
      apply r.width.reserve <;> simp_all : r.net x (x.ix · + 1) ≤ r.basic x
          (x.ix · + 1))
  | inr  =>
    apply le_trans _ h₁
    simp  [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos _
  intro hx hh
  have h := Finset.sum_le_sum (s := Finset.univ) μ i _ auxLemma hx hh i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans <| le_of_eq J
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost, Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm, ← Finset.sum_sub_distrib]
  rfl
end Widen

/-! ### Prediction along an edge -/

variable {r} {x : Node K A «J»}
section
variable (hx : r.Valid l x)
include hx
omit [Fintype «J»] in
lemma Valid.band_of_label j :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain  := hx.tags
  tauto

omit [Fintype «J»] in
lemma Valid.band_len j : (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  exact h ▸ Band.len_scale ..
end

variable [Nonempty A]

variable (a : Move s D)
theorem pred_bridge [IsGalois ℚ K] : r.Valid l x → Fintype.card F Letter s.m *
      B w (r.child l x a).f.pred g.r 200000 F r.gap x =
    r.refPrice x + a.charge G r.snap l x := by
  intro hx
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * (V x.f.tensor _ pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, (by
    rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
    simp  [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
      Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
      Nat.cast_ofNat]
    ring: 𝔼 i,x.f.slope i = X r.snap l x b - finrank ℚ K
        * M 4 F log D),a.sum_row,a.sum_slope,refPrice,Move.charge,State.band,
    Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring

variable (r l x)
omit [Nonempty A] [DecidableEq A] in
lemma price_scale_aux z :
    z / r.denom A = Fintype.card F Letter s.m * cap z F r.denom (A × Letter s.m) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ T w Fintype.card Letter s.m ℝ, mul_div_cancel₀ _ <| by positivity]

omit [Nonempty A] in
lemma price_child :
    (r.snap ..).cost «C» F a.test G r.snap l x =
      Fintype.card F Letter s.m * r.price W r.child l x a := by
  let «S» := r.snap l x
  rw [price, (by
    rw [SweepData.test, Move.test, (by
    funext i
    change V x.f.tensor _ slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    rfl
    abel : V r.data _ slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots)]
    split
    rw [Packet.markers_add]; rfl
    rfl : V r.data W r.child l x a test = a.test «S»)]
  exact r.price_scale_aux _

omit [Nonempty A] in
lemma price_child_erase :
    (r.snap ..).cost «C» (r.snap l x |>.taps a.act) =
      Fintype.card F Letter s.m * r.price (r.child l x a).erase := by
  rw [price, SweepData.test, (by
    rfl : V r.data _ slots = 0), Packet.markers_zero, zero_add]
  exact r.price_scale_aux _

variable {r l x} [IsGalois ℚ K]
theorem upper_exact : r.Chosen l x → G r.Valid u l W r.child l x a → (r.snap ..).cost «C»
    F a.test G r.snap l x ≤
      r.refPrice x + a.charge G r.snap l x +
        Fintype.card F Letter s.m * g.r (-2000) := by
  intro hx hy
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  grind [gap, sub_le_iff_le_add']

theorem bare_exact : r.Chosen l x → a.mark = true → G r.Valid u l W r.child l x a → r.Valid
    u l (r.child l x a).erase → (R j i (r.child l x a |>.f.reb j).f i ≤ g.r 12000) →
    (r.snap ..).cost «C» (r.snap l x |>.taps a.act) ≤
      r.refPrice x + a.charge G r.snap l x - X r.snap l x budget +
        (Fintype.card F Letter s.m * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           B M w Fintype.card Letter s.m X r.snap l x h G finrank ℚ K) := by
  intro hx hm hy hy' hreb
  let y := r.child l x a
  have h  :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← (by
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
    simp only [Fintype.card_mul_expect]
    simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
      ← Nat.cast_sum, a.count, hm, ite_true, Finset.expect_add_distrib, Fintype.expect_const,
        Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.mul_expect]
    rfl : Fintype.card F Letter s.m *
        𝔼 i, (r.child l x a |>.f.slots i |>.card : ℝ) =
      Fintype.card F Letter s.m * X r.snap l x h + finrank ℚ K)]
  apply le_trans <| mul_le_mul_of_nonneg_left F h.trans G add_le_add (y.f.pred_erase _ _ _
    s.band.len_pos.le hy.band_len hreb) le_rfl <| by positivity
  apply le_of_eq
  rw [show (r.snap ..).top = g.r _ from rfl]
  ring
