import OAI.NumberTheory.Beal.Cyclic.Directions
-- Revised for ShortFLT9, adapted from OpenAI.

namespace OAI.NumberTheory.Beal
variable {«p» : ℕ} [Fact p.Prime]
/-- Slope estimate from the jet Wronskian. -/
theorem JBound.of_wronskian {x y b d } : VExact «p» x b → VBound «p» y b → d ≤ 0 → (∀ j :
    Jet «p», VBound «p» (x * j.D y - y * j.D x) <| 2*b+d) → JBound J C y x 0 d :=
  by
  intro hx hy hd h
  rw [div_eq_mul_inv]
  constructor
  simpa using hy.mul hx.inv.bound
  intro j
  have := j.proxy hy K mul j.proxy hx.bound |>.inv hx
  rw [add_neg_cancel] at this
  rw [this.der_iff hd]
  have := hx.coe.inv.pow 2 K bound.mul h j
  grind [ PadicComplex.coe_eq, map_inv₀]

namespace Cyclic
namespace Shape
open Spectral
variable {«w» z : PadicAlgCl «p»} {t D g}

local notation "L" => row «w» z
local notation "names" => wild «p»
local notation "tail" => bare !![0, 1; -1, 0]
local notation "Local" => min 0 t
local notation "cap" => bare !![1,0;0,1]
local notation "u" => g ≤ names - D + |t|
theorem inactive_aux {q } (hq : 1 < q) : Root «w» → W JExact z t C t D → z ^ 2 ≠ 1 → g = - names →
    u → Witness hq «w» z g :=
  by
  have auxLemma (hw : Root «w») (hz : JExact z t C t D)
    (hg : g ≤ - names) (hg' : u) (j : Jet «p») :
    VBound «p» (row «w» z 0 * j.D F L 1 -
      L 1 * j.D F L 0) B M 2 G min 0 t g
  rw [row_zero, row_one]
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy «w» 0 (- names) :=
    mk hw.jet.bound.der_val by rw [sub_zero]; exact hw.jet.der j
  have := j.proxy hz.val.bound
  have hx := Jet.Proxy.one.mono hmin |>.sub F this.mono hmin'
  have hy := hwlock.mono (show - names + Local ≤ _ by linarith) |>.add
    w hwlock.mul this.mono hmin'
  have herr := hx.val.coe.mul hy.err |>.sub_min F hy.val.coe.mul hx.err
  have := (hw.jet_det.val).coe.bound.mul F hz.der j
  apply herr.mono (show 2 * Local + g ≤ _ from le_min (by linarith) (by linarith)) |>.add
    F this.mono J |>.congr
  · simp  [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · grind
  intro hw hz hne hg hg'
  obtain ⟨b, blo, bhi, hx, hy, he⟩ : E b Local ≤ b ∧ b - Local ≤ names ∧
    VBound «p» F L 0 b ∧ VBound «p» F L 1 b ∧
    (VExact «p» F L 0 b ∨ VExact «p» F L 1 b)
  have hw' := hw.jet.val.bound
  have := hw'.add_min <| hw'.mul hz.val.bound
  simp at this
  have hx : 1 - z ≠ 0
  grind
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : E b min .. ≤ b ∧
      VBound .. ∧ VBound .. ∧
      (VExact .. ∨ VExact ..) := by
    rcases le_total ‖«w» + «w» * z‖ _ with h | h
    obtain ⟨b, hb⟩ := VExact.exists («p»:=«p») hx
    use b, hb.bound_iff.mp <| VExact.one.bound.sub_min hz.val.bound, hb.bound, hb.bound.of_norm_le
        h,
      Or.inl hb
    obtain ⟨b, hb⟩ := VExact.exists («p»:=«p») p norm_pos_iff.mp
        norm_pos_iff.mpr hx |>.trans_le h
    use b, hb.bound_iff.mp this, hb.bound.of_norm_le h, hb.bound, Or.inr hb
  refine receipt b hb receipt J hb₀ mk hb₁ he
  have h := hw'.mul hb₀
  simp at h
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff, ← (hw.jet_det.val).bound_iff,
    ← (hw.jet_det.val).mul hz.val |>.bound_iff]
  use hb₁.add h K congr by unfold det; ring, hb₁.sub h K congr by unfold det; ring
  have hd : g - 2*C b Local ≤ 0
  grind
  have h j := auxLemma hw hz hg.le hg' j K mono show 2*b + C g M 2 C b Res min ≤ _ by linarith
  rcases he with he | he
  let «F» := cap <| rfl
  have hp : F.pivot L = L 0
  simp [«F», bare, Flag.pivot, Flag.β]
  have hc : F.cross L = L 1
  simp [«F», bare, Flag.cross, Flag.α]
  have : VExact «p» F F.pivot L b
  rwa [hp]
  apply Witness.zero hq hg (corr_eq hz.val this <| by rwa [hc]) bhi «F» this.ne hd
  simpa  [Flag.slope, hc, hp] using JBound.of_wronskian he hy hd h
  let «F» := tail <| rfl
  have hp : F.pivot L = L 1
  simp [«F», bare, Flag.pivot, Flag.β]
  have hc : F.cross L = - L 0
  simp [«F», bare, Flag.cross, Flag.α]
  have : VExact «p» F F.pivot L b
  rwa [hp]
  apply Witness.zero hq hg (corr_eq hz.val this <| hc ▸ hx.neg) bhi «F» this.ne hd
  rw [Flag.slope, hc, hp, neg_div]
  exact (JBound.of_wronskian he hx hd ν j by simpa using h j |>.neg).neg

theorem witness_inactive {q m } (hq : 1 < q) : Root «w» → z ^ 2 ≠ 1 →  JExact J G z 2 m C m D →
    g = - names → g ≤ |m| / 2 - D → Witness hq «w» z g :=
  by
  intro hw hne hz hg hg'
  have := hz.of_sq (b := names) VExact.two
  rw [sub_sub] at this
  apply inactive_aux hq hw this hne hg
  grind

open Real
variable {b x «M» } {«F»}
namespace TargetRow
variable (h : TargetRow «w» x b «F» «M»)
include h in
theorem cross_eq z :
    «M» * F.cross G row «w» z = det «w» * C z x := by
  rw [Flag.cross,row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc , ← h.left, ← h.right]
  ring

include h in
theorem pivot_err (hw : Root «w») {t } (hz : JBound C z x t <| t - 1) :
    JBound C F F.pivot L «M» t <| t - 1 := by
  have hi i : JBound (F.β i : PadicAlgCl «p») 0 <| 0 - 1
  apply JBound.intCast _ |>.mono le_rfl
  norm_num
  have := hw.loss.bound.mul_loss <| hi 0
  rw [add_zero] at this
  rw [(by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination F.β 1*h.left - F.β 0*h.right +
      «M» * F.det_cast («R» := PadicAlgCl «p») :  _ - «M» = C z x * (-F.β 1 - «w» * F.β 0))]
  simpa   using hz.mul_loss <| hi 1 |>.neg.sub this

theorem denom {«P» t r δ } : Content «M» r δ →  JBound C «P» «M» t C t 1 → r ≤ δ → δ < t → JExact
    M «M» «P» M 2 r C M 2 r 1 :=
  fun h he hr ht => show «M» * «P» = «M»^2 + «M» * C «P» «M» by ring ▸ (h.sq.add_of_lt
      F h.jet.bound.mul he <| by linarith).mono
    <| by grind

include h in
theorem slope (hw : Root «w»)
    {m } (hz : JBound C z x C m names <| m - names - 1) (ht : names < m - names) :
    JBound F F.slope L W depth «p» b m <| depth «p» b m - 1 := by
  rw [Flag.slope, ← P mul_div_mul_left h.content.jet.val.ne, h.cross_eq, mul_comm ]
  simpa  [depth, sub_add_cancel] using hz.mul_loss hw.jet_det.bound K div_loss denom
    h.content G h.pivot_err hw hz Res vf_le ht
end TargetRow

theorem active_slope (hw : Root «w») {m } :
    W JExact (z ^ 2 - ε b) m C m 1 → names < m - names →
    z ^ 2 ≠ ε b → corr «w» z = vf «p» b * log «p» ∧ ‖z ^ 2 - ε b‖ < 1 ∧
    E «F» penalty «F» = weightLog b ∧
      F.pivot L ≠ 0 ∧ F.cross L ≠ 0 ∧
      JBound F F.slope L W depth «p» b m C W depth «p» b m 1 := by
  intro hz ht hne
  obtain ⟨x', F', M', h, hx⟩ := ((by
    have auxLemma {«M» : PadicAlgCl «p»} {r δ }
      (h : JExact «M» r <| r - 1) (hr : r ≤ δ) : Content «M» ..
    use h.mono <| by linarith
    exact_mod_cast h.pow_loss 2
    intro hz hm
    have  := sub_pos.mp <| wild_nonneg «p» |>.trans_lt hm
    cases b
    rcases (by rwa [hw.sq] : JExact (z^2 - «w»^2) ..).peel_sq hw.loss VExact.two this hm.le with h
        | h
    · refine receipt «w» p F bare !![1,-1;0,1]
        by simp receipt _ ⟨hw.sq, hw.jet.val, J, J, J, long_content hw⟩ h.bound
      all_goals norm_num [penalty, Flag.α, bare, weightLog]
      linear_combination hw.sq
    · have : Root <| -«w»
      simpa [Root]
      use -«w», bare !![1,1;0,1] <| by simp , 1-J M«w», ⟨this.sq, this.jet.val, J, J, J,
          long_content
          this⟩
      simp; exact h.bound
      all_goals norm_num [penalty, Flag.α, bare, weightLog]
      linear_combination -hw.sq
    rcases hz.peel_sq_one VExact.two this hm.le with h | h
    · refine receipt 1 p tail
        by simp receipt _ ⟨one_pow _, VExact.one, J, J, J, auxLemma hw.jet_det le_rfl⟩ h.bound
      all_goals norm_num [penalty, Flag.α, bare, weightLog, det]
    use -1, cap <| by simp , 2, ⟨J, VExact.one.neg, J, J, J, auxLemma
        F JExact.two_of VExact.two le_rfl⟩
    simp; exact h.bound
    all_goals norm_num [penalty, Flag.α, bare, weightLog, ε] : W JExact (z ^ 2 - ε b) m C m 1 →
        wild «p» < m - wild «p» →         ∃ x «F» «M»,TargetRow «w» x b «F» «M» ∧
            JBound C z x C
            m F wild «p» C C m F wild «p» 1) hz ht)
  have := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt X h.pivot_err hw hx val <| fee vf_le trans_lt ht
  have hu := h.unit.add_of_lt hx.val <| wild_nonneg «p» |>.trans_lt ht
  simp at hp hu
  refine ⟨J, J, F', h.penalty, hp.ne, J, this⟩
  have := this.val.mono (depth_pos «p» b ht).le |>.mul hp.bound
  rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at this
  simpa using corr_eq hu hp this
  simpa using VExact.one.norm_lt hz.val.bound <| by grind [wild_nonneg]
  intro he
  have := h.cross_eq z
  rw [he, mul_zero] at this
  exact mul_ne_zero (hw.jet_det.val).ne (sub_ne_zero.mpr <|
      by rintro rfl; exact hne h.pow) this.symm
end Shape

open Shape
theorem localBridge : LocalBridge := by
  intro «p» q hq «w» z t g hw he h₁ h₂ h
  subst t
  have hn b : z ^ 2 ≠ ε b
  cases b <;> assumption
  cases h with
  | inactive  => apply witness_inactive <;> assumption
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, «F», hσ, hp, hne, hs⟩ := active_slope hw hz ht <| hn b
    rw [← hσ] at hg
    exact Witness.mark hq hcorr Res vf_le «F» hp hne
      w hσ.ge.trans' weightLog_nonneg b hd₀ hdc G hs.mono hc hd hg b hcl
