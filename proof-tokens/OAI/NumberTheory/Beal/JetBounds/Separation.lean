-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Aligned
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
variable {p K} [Field K]
  {α β : Type*} {«S» : Finset α} {I}
namespace ProbeCalculus.BProbe
variable {«X» : ι → Type} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
theorem additive_down {A «B» : α → BProbe L I «X»} : V S.sup «B» «cap» = ∑ i ∈ «S», V «B» i «cap» →
    (Local i «S» A i ≤ «B» i) → V S.sup A «cap» = ∑ i ∈ «S», V A i «cap» :=
  by
  intro h hle
  apply cap_finset_sup_le .. |>.antisymm
  rw [← sub_le_sub_iff_left _]
  calc
    _ ≤ V S.sup «B» defect _ := cap_sub_le_defect ..
    _ ≤ _ := defect_finset_sup ..
    _ = _ := by
      rw [h, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply defect_of_ge
      grind

theorem additive_fiberwise [Fintype β] [DecidableEq β]
    (A : α → BProbe ..) (f : α → β) («B» : β → BProbe L I «X») : (Local i «S» A i ≤ «B» F f i) →
        V Finset.univ.sup «B» «cap» = S j V «B» j «cap» → (Q j ((S.filter (f · = j)).sup A).«cap» =
      ∑ i ∈ «S» with f i = j, V A i «cap») → V S.sup A «cap» = ∑ i ∈ «S», V A i «cap» := by
  intro hle h hf
  let «F» j := S.filter (f · = j)
  rw [← (by
    refine le_antisymm (Finset.sup_le <| by grind) <| Finset.sup_le μ i hi J
    exact Finset.le_sup_of_le w Finset.mem_univ f i
      <| Finset.le_sup <| by grind : Finset.univ.sup (ν j «F» j |>.sup A) = S.sup A),
        additive_down h, ← Finset.sum_fiberwise «S» f]
  exact Finset.sum_congr rfl μ j _ hf j
  grind [Finset.sup_le]
end ProbeCalculus.BProbe

namespace Jets
variable {b : Budget p}
namespace Strip
instance : DistribLattice <| Strip b where
  le_sup_inf _ _ _ _ := le_sup_inf
end Strip

namespace Frame
variable [NumberField K] {«P» : Prism p K} («T» : Frame L «P» b)
variable {m j}

theorem additive_split (g : α → Strip b) (A : α → BProbe ..) (hle : Local i «S» A i ≤ T.F I F g i)
    (hd : («S» : Set α).Pairwise μ i «k» Disjoint F g i <| g «k») :
    V S.sup A «cap» = ∑ i ∈ «S», V A i «cap» := by
  classical
  induction «S» using Finset.induction_on with
  | empty => simp
  | insert i «S» hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    have h₀ := μ «k» hk hle «k» <| Finset.mem_insert_of_mem hk
    rw [Finset.sum_insert hi, Finset.sup_insert,
      T.cap_split I (Finset.disjoint_sup_right.mpr μ _ hk (hd.2 _ hk <| by grind).1) (by grind)
          <| Finset.sup_le μ i hi h₀ i hi |>.trans
            <| T.F_mono I <| Finset.le_sup hi, ih h₀ hd.1]

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj
theorem additive_unram I g :
    (T.joint I j Finset.univ (ν σ (m,σ)) g).«cap» =
      S σ (T.jet I (m,σ) j g).«cap» := by
  let : LinearOrder <| K →+* ℂ_[p] := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, hd⟩ := g.exists_on
  have hc : P.contacts Finset.univ (ν σ (m,σ)) = 0
  refine Finset.sum_eq_zero μ σ _ Finset.sum_eq_zero μ τ hτ J
  rw [Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ).2.ne',
    Real.log_one, neg_zero, zero_div]
  rw [T.cap_joint I (by omega)
    (show Function.Injective _ from
      k k congrArg Prod.snd).injOn hj₀ hj ,
    hc, mul_zero, mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl μ σ _ T.cap_jet I hm hj g |>.symm
  rw [hc, mul_zero]
  use hd, μ r hr mul_nonneg V D.mem_pos hr le <| g.nonneg _

theorem joint_unram I g :
    T.joint I j Finset.univ (ν σ (m,σ)) g = T.block I m j g := by
  apply eq_of_cap_le
  exact Finset.sup_le μ σ _ T.jet_le_block I _ j g
  rw [T.additive_unram hu hm hj₀ hj, T.cap_block I hm <| hj.trans b.big]
  simp_rw [T.cap_jet I (s := (m,_)) hm hj]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, mul_left_comm]

theorem additive_slots (σ : α → K →+* ℂ_[p]) (g : α → Strip b) (A : α → BProbe ..)
    (hle : Local i «S» A i ≤ T.jet I (m,σ i) j F g i)
    (hd : («S» : Set α).Pairwise μ i «k» σ i = σ «k» → Disjoint F g i F g «k») :
    V S.sup A «cap» = ∑ i ∈ «S», V A i «cap» := by
  classical
  apply additive_fiberwise A σ _ (μ i hi hle i hi |>.trans <| T.jet_mono I _ _ <| Finset.le_sup
    hi) <| T.additive_unram hu hm hj₀ hj ..
  refine k T.additive_split g A J J
  exact μ i hi (hle i <| by simp_all).trans <| T.jet_le _ _ _ _
  intro i hi «k» hk hik
  apply hd <;> simp_all
