-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Local expansions and bounds on the span of tensors
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice Arith NumberField
open scoped Classical
set_option maxHeartbeats 50000
variable {K «S» «X» Y} [Field K] [NumberField K] [Places K] [Fintype «X»] [Fintype Y]
/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev WeightTest K «S» [Field K] := Obj K «S» → ℤ → Prop

section
variable (L : Layout «S» «X») (v : «X» → K) (a b : ℝ) («W» : WeightTest K «S»)
/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def LocalExpansion :=
  IntegralEntries v ∧ E «u» tax «u» ≤ a ∧
  Q t ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ («w» : I → «X» → K) (j : I → ℤ),
      (Q x v x = S i «w» i x) ∧
      Q i LocalBound t F «w» i («u» t + j i) ∧
        (X Raw.of L F «w» i obj ≠ 0 → «W» X Raw.of L F «w» i obj F j i)

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def SpanBound :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ (c : I → K) (y : I → «X» → K),
      (Q x v x = S i c i * y i x) ∧
      Q i LocalExpansion L F y i B a F bits «X» b «W»
end

/-- The span bound holds for every representative. -/
def HasSpanBound (r : Obj K «S») (a b : ℝ) («W» : WeightTest K «S»)  :=
  ∀ ⦃«X»⦄ [Fintype «X»] L (v : «X» → K),
    X Raw.of L v obj = r → SpanBound L v a b «W»

variable {L : Layout «S» «X»} {«M»} {v : «X» → K} {z : Y → K}
  {a b a' b' : ℝ} {«W» W' W'' : WeightTest K «S»}
namespace LocalExpansion
theorem mono : LocalExpansion L v a b «W» → a ≤ a' → b ≤ b' → (R r j «W» r j → W' r j) →
    LocalExpansion L v a' b' W' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ea eb ew
  use hv, «u», hu.trans ea
  intro t
  obtain ⟨I, tI, hi, «w», j, e, g⟩ := h t
  use I, tI, hi.trans <| two_mono eb, «w», j, e, ν i ⟨g i |>.1, ν h ew _ _ <| g i |>.2 h⟩

theorem trivial : IntegralEntries v → (Q t LocalBound t v a) → «W» X Raw.of L v obj 0 →
    LocalExpansion L v a 0 «W» :=
  names hv h hw ⟨hv, _, tax_const a |>.le, ν t ⟨Unit, inferInstance, by simp, _, _, by simp,
      Function.const _ ⟨by simpa using h t, k hw⟩⟩⟩

theorem prod : LocalExpansion L v a b «W» → LocalExpansion «M» z a' b' W' → (∀ r j s i, «W» r j →
    W' s i → r*s ≠ 0 → W'' M r s B j i) →
        LocalExpansion F L.prod «M» G tmul v z B a a' B b b' W'' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ⟨hz, u', hu', h'⟩ hw
  refine ⟨hv.prod hz, _, tax_add .. |>.le.trans <| add_le_add hu hu', ν t J⟩
  obtain ⟨I, tI, hi, «w», i, e, g⟩ := h t
  obtain ⟨«J», tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × «J», inferInstance, J,
    ν p tmul F «w» p.1 <| w' p.2, ν p i p.1 + j p.2, ν x J,
    ν p mk J J⟩
  rw [Fintype.card_prod, Nat.cast_mul, two_add]
  apply mul_le_mul hi hj
  positivity
  positivity
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp [Finset.mul_sum]
  simpa [add_add_add_comm] using (g _).1.prod (g' _).1
  intro hn
  change (Raw.of ..).obj * (Raw.of ..).obj ≠ 0 at hn
  exact hw _ _ _ _ (g _ |>.2 <| left_ne_zero_of_mul hn) (g' _ |>.2 <| right_ne_zero_of_mul hn) hn

theorem comap (h : LocalExpansion L v a b «W») (e : Y ≃ «X») : M.Local L e → LocalExpansion «M»
    (v ∘ e) a b «W» :=
  by
  intro he
  obtain ⟨hv, «u», hu, h⟩ := h
  use ν y hv _, «u», hu
  intro t
  obtain ⟨I, tI, hi, «w», i, f, g⟩ := h t
  use I, tI, hi, («w» · ∘ e), i, ν y f _, ν «k» mk F (g «k»).1.comap e J
  simpa  [(Raw.obj_eq.mpr <| .inl ⟨e, he, _⟩ : (Raw.of ..).obj = (Raw.of ..).obj)] using g «k» |>.2
end LocalExpansion

namespace SpanBound
theorem zero : SpanBound L 0 a b «W» :=
  ⟨Empty, inferInstance, by simp; positivity, Empty.elim, Empty.elim,
    by simp, ν i i.elim⟩

theorem liquid : SpanBound L v a b «W» → HasSpanBound X Raw.of L v obj a b «W» := by
  intro h Y _ «M» z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  exact (show z = v ∘ e from funext hz).symm ▸ (by
    obtain ⟨I, tI, hi, c, y, f, g⟩ := h
    use I, tI, hi, c, (y · ∘ e), k f _
    intro i
    exact bits_congr e ▸ g i |>.comap e he)
  exact (show z = 0 from hz).symm ▸ zero
end SpanBound

namespace HasSpanBound
variable {x y}
theorem mono : HasSpanBound x a b «W» → a ≤ a' → b ≤ b' → (R r j «W» r j → W' r j) →
    HasSpanBound x a' b' W' :=
  fun h ea eb ew ⦃_⦄ _ L v e => by
    obtain ⟨I, tI, hi, c, y, e, g⟩ := h L v e
    use I, tI, hi.trans <| two_mono eb, c, y, e, ν i g i |>.mono (by gcongr) eb ew

theorem zero: HasSpanBound 0 a b «W»:= fun «X» _ L v e => (show v = 0 from Raw.obj_zero.mp e).symm ▸
  SpanBound.zero

theorem one : «W» 1 0 → HasSpanBound 1 0 0 «W» := by
  intro hw
  apply SpanBound.liquid ..
  refine ⟨Unit, inferInstance, by simp, Function.const _ 1, k Raw.one K «S» |>.val,
    by simp, k J⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial G Function.const _ isIntegral_one (k LocalBound.unit _) hw

theorem mul : HasSpanBound x a b «W» → HasSpanBound y a' b' W' → (∀ r j s i, «W» r j → W' s i →
    r*s ≠ 0 → W'' M r s B j i) → HasSpanBound M x y B a a' B b b' W'' :=
  by
  intro hx hy hw
  by_cases e : x*y = 0
  exact e ▸ zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨V Raw.exists_ne F left_ne_zero_of_mul e choose⟩
  have : Nonempty s.X := ⟨V Raw.exists_ne F right_ne_zero_of_mul e choose⟩
  have hLocal : SpanBound F r.lay.prod s.lay G tmul r.val s.val B a a' B b b' W''
  obtain ⟨I, tI, hi, c, «w», e, g⟩ := W hx r.lay r.val rfl
  obtain ⟨«J», tJ, hj, c', w', e', g'⟩ := W hy s.lay s.val rfl
  refine ⟨I × «J», inferInstance, J, ν p c p.1 * c' p.2,
    ν p tmul F «w» p.1 <| w' p.2, ν x J, ν p J⟩
  rw [Fintype.card_prod, Nat.cast_mul, two_add]
  apply mul_le_mul hi hj
  positivity
  positivity
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp [tmul_apply, Finset.mul_sum, mul_mul_mul_comm]
  simpa [bits_prod, add_add_add_comm] using g _ |>.prod F g' _ hw
  exact hLocal.liquid
end HasSpanBound

section -- LocalFinite
open Filter
variable {I} {«V» : I → WeightTest K «S»} {l}
/-- Payout eligibility is only needed for finitely many payouts. -/
theorem LocalExpansion.finite_mono : LocalExpansion L v a b «W» → (R r j r ≠ 0 → «W» r j →
    tail i l «V» i r j) → tail i l LocalExpansion L v a b <| «V» i :=
  by
  rintro ⟨hv, «u», hu, h⟩ ew
  choose «J» tJ hi «w» j e g using h
  filter_upwards [(by
    simpa only [eventually_all] using names t «k» hx ew _ _ hx
        <| g .. |>.2 hx: tail i l R t «k» X Raw.of L G «w» t «k» obj ≠ 0 → «V» ..)] with i gi
  use hv, «u», hu, ν t ⟨_, _, hi t, _, _, e t, ν «k» ⟨g .. |>.1, gi t «k»⟩⟩

theorem HasSpanBound.finite_mono {x } : HasSpanBound x a b «W» → (R r j r ≠ 0 → «W» r j →
    tail i l «V» i r j) → tail i l HasSpanBound x a b <| «V» i :=
  by
  intro h ew
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨«J», tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr ν j g j |>.finite_mono ew] with i gi
  exact SpanBound.liquid   ⟨«J», tJ, hi, c, y, e, gi⟩
end -- LocalFinite

-- DiskExit
variable {c A}
lemma count_union {I «Z»: Type} [Fintype I] [DecidableEq «Z»] («R»: I →
    Finset «Z»): Fintype.card I ≤
    T 2 ℝ ^a → (Q i V «R» i card ≤ T 2 ℝ ^b) → V Finset.univ.biUnion «R» card ≤ T 2 ℝ ^ B a b :=
  by
  intro hi small
  rw [two_add]
  apply ((by
    exact_mod_cast Finset.card_biUnion_le: V Finset.univ.biUnion «R» card
        ≤ S i T V «R» i card ℝ).trans <| Finset.sum_le_sum μ i _ small i).trans
  simpa using mul_le_mul_of_nonneg_right hi <| by positivity

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem LocalExpansion.exit : LocalExpansion L v a b «W» → Z b → Z c → a + B B b c F bits «X» < 0 →
    (R r j «W» r j → r ≠ 0 → Z j → r ∈ A) → Tests A c B w bits LocalIndex K b L v :=
  by
  rintro ⟨hv, «u», hu, h⟩ _ _ _ _
  choose I tI hi «w» j e g using h
  let U t := Finset.univ.filter ν i Z j t i ∧ X Raw.of L G «w» t i obj ≠ 0
  let «R» t := U t |>.image <| «w» t
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  refine count_union «R» F card_le_rpow_bits _ ν t le_trans J <| hi t
  exact_mod_cast Finset.card_image_le.trans V U t card_le_univ
  grind
  intro f hf hz
  have hf'  := (hf · inferInstance |>.1)
  have eq t : S x f x * v x = S i S x f x * «w» t i x
  simpa only [e t, Finset.mul_sum] using Finset.sum_comm
  have hterm t i : S x f x * «w» t i x = 0 ∨ LocalBound t G «w» t i F «u» t
  rcases lt_or_ge G j t i 0 with h|h
  right
  exact (g ..).1.mono <| add_le_of_nonpos_right <| by exact_mod_cast h.le
  left
  by_cases hne : X Raw.of L G «w» t i obj = 0
  simp [show «w» t i = 0 from Raw.obj_zero.mp hne]
  exact hz _ <| Finset.mem_biUnion.mpr receipt t F Finset.mem_univ _ Finset.mem_image_of_mem _
      <| Finset.mem_filter.mpr
      receipt F Finset.mem_univ _ h hne
  apply exit_zero («u» · + B B b c   F bits «X») _ <| solid_dot hf' hv
  rw [tax_add, tax_const]
  linarith
  rintro (w'|σ)
  rw [eq _]
  apply finite_sum
  intro i
  rcases hterm F .inl w' i with h|h
  rw [h, map_zero]; positivity
  refine (finite_sum w'.val  ν x J).trans
    <| two_mono <| le_add_of_nonneg_right <| by have := bits_nonneg «X»; positivity
  simp
  exact (mul_le_of_le_one_left F w'.val.abv.nonneg _ <| w'.val.abv_le_one
    mk _ hf' x).trans <| h x
  let t : LocalIndex K := .inr σ
  change σ _ ≤ _
  rw [← InfinitePlace.norm_embedding_eq σ, eq t, map_sum]
  calc
    _ ≤ S _i 2^ bits «X» * M eK c eK F «u» t := by
      refine norm_sum_le .. |>.trans <| Finset.sum_le_sum μ i _ J
      rcases hterm .. with h|h
      rw [h, map_zero, norm_zero]
      positivity
      rw [map_sum]
      apply le_trans _ <| mul_le_mul_of_nonneg_right F card_le_rpow_bits «X»
        <| by positivity
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine norm_sum_le .. |>.trans <| Finset.sum_le_sum μ x _ J
      simp
      apply mul_le_mul (hf x inferInstance |>.2 σ.embedding) <| h.entry x
      positivity
      positivity
    _ ≤ T 2 ℝ ^b * M eK F bits «X» M eK c eK F «u» t := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right <| hi _
      positivity
    _ = _ := by rw [two_add, two_add, two_add]; ring

theorem SpanBound.exit : SpanBound L v a b «W» → Z b → Z c → a + b + c + 2 * bits «X» < 0 →
    (R r j «W» r j → r ≠ 0 → Z j → r ∈ A) → Tests A c B b B w bits LocalIndex K b L v :=
  by
  rintro ⟨I, tI, hi, d, y, e, g⟩ hb hc _ hw
  choose «R» small inA test using
    ν i g i |>.exit hb hc (by linarith  ) hw
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  exact count_union «R» hi small
  grind
  intro f hf hz
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [mul_left_comm .., ← Finset.mul_sum]
  rw [test i f hf _, mul_zero]
  exact μ z h hz z <| Finset.mem_biUnion.mpr receipt i F Finset.mem_univ _ h
