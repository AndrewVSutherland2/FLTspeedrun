-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
structure ScoreSystem (A : Type*) [AddCommMonoid A] «X» where
  shift : A → «X» → «X»
  base x : shift 0 x = x
  compose a b x : shift B a b x = shift a G shift b x
  score : AddSubmonoid <| «X» → ℝ
  stable {f} : f ∈ score → Q a f ∘ shift a ∈ score
  win {f} : f ∈ score → E x Z f x

namespace ScoreSystem
variable {A : Type*} [AddCommMonoid A] {«X» : Type*} («E» : ScoreSystem A «X»)
/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : «X» → ℝ)  :=
  Q ε OVal ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      Q x g x ≤ S i B F f G E.shift F a i x ε

lemma score_approx {f} : f ∈ E.score → E.ScoreApprox f := by
  intro h ε he
  use Unit, inferInstance, inferInstance, Function.const _ 0, f, h
  simp [E.base, he.le]

lemma add {f g} : E.ScoreApprox f → E.ScoreApprox g → E.ScoreApprox B f g := by
  intro hf hg ε he
  obtain ⟨I,_,_,a,«F»,hF,fF⟩ := hf _ <| half_pos he
  obtain ⟨«J»,_,_,b,«G»,hG,gG⟩ := hg _ <| half_pos he
  use I × «J», inferInstance, inferInstance, ν p a p.1 + b p.2, S j «F» ∘ E.shift F b j + S i «G» ∘
    E.shift F a i, E.score.add_mem (E.score.sum_mem μ _ _ E.stable hF _)
      <| E.score.sum_mem μ _ _ E.stable hG _
  intro
  simp
  apply (add_le_add (Finset.sum_le_sum μ _ _ fF _) <| Finset.sum_le_sum μ _ _ gG _).trans
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← E.compose, ← E.compose, add_comm _ <| a i]
  apply le_of_eq
  ring

variable [TopologicalSpace «X»] [CompactSpace «X»]
variable {f}
lemma pick : Continuous f → E.ScoreApprox f → E x Z f x := by
  intro cf hf
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  use x
  by_contra!
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) <| by linarith
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge <| hz.trans <| hgf z
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro i _
  have : f G E.shift F a i z ≤ f x := hx trivial
  linarith

/-- Spendable, continuous, nonpositive. -/
def penalties («E» : ScoreSystem A «X») : AddSubmonoid <| «X» → ℝ where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ Q x g x ≤ 0}
  zero_mem' := receipt F E.score_approx E.score.zero_mem continuous_const k le_rfl
  add_mem' hf hg:= receipt G E.add hf.1 hg.1 F hf.2.1.add hg.2.1 ν x add_nonpos F hf.2.2 x
      <| hg.2.2 x

theorem saturate : Continuous f → E.ScoreApprox f → E x Z f x ∧ Local g E.penalties g x = 0 :=
  by
  intro cf hf
  let t (p : E.penalties)  := {x | Z f x + p.1 x}
  have htc p : IsClosed <| t p := isClosed_le continuous_const <| cf.add p.property.2.1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t (by
    intro p q
    refine ⟨p+q, J, J⟩ <;> intro x h <;>
      change Z f x + (p.1 x + q.1 x) at h <;> change Z f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x])
    (ν p E.pick F cf.add p.property.2.1 <| E.add hf p.property.1)
    (htc · |>.isCompact) htc
  have h g (hg : g ∈ E.penalties) : Z f x + g x := Set.mem_iInter.mp hx mk g hg
  use x
  constructor
  simpa using h _ E.penalties.zero_mem
  intro g hg
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt <| f x / -g x
  rw [div_lt_iff₀ <| neg_pos.mpr <| hg.2.2 x |>.lt_of_ne he] at hn
  have := h _ <| E.penalties.nsmul_mem hg n
  simp at this
  linarith
