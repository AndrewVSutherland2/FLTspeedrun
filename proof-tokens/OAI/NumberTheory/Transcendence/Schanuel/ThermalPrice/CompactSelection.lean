-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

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
structure ScoreSystem (A : Type*) [AddCommMonoid A] X where
  shift : A → X → X
  base x : shift 0 x = x
  compose a b x : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid <| X → ℝ
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem
variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)
/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ)  :=
  ∀ ε , 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  use Unit, inferInstance, inferInstance, fun _ => 0, f, h
  simp [E.base, he.le]

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox <| f + g := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ <| half_pos he
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ <| half_pos he
  use I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2, ∑ j, F ∘ E.shift (b j) + ∑ i, G ∘
    E.shift (a i), E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      <| E.score.sum_mem fun _ _ => E.stable hG _
  intro 
  simp
  apply (add_le_add (Finset.sum_le_sum fun _ _ => fF _) <| Finset.sum_le_sum fun _ _ => gG _).trans
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← E.compose, ← E.compose, add_comm _ <| a i]
  apply le_of_eq
  ring

variable [TopologicalSpace X] [CompactSpace X]
lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  use x
  by_contra! 
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) <| by linarith
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge <| hz.trans <| hgf z
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro i _
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

/-- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid <| X → ℝ where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) <| hg.2.2 x⟩

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties)  := {x | 0 ≤ f x + p.1 x}
  have htc p : IsClosed <| t p := isClosed_le continuous_const <| cf.add p.property.2.1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t (by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x])
    (fun p => E.pick (cf.add p.property.2.1) <| E.add hf p.property.1)
    (fun p => (htc p).isCompact) htc
  have h g (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  use x
  constructor
  simpa using h _ E.penalties.zero_mem
  intro g hg
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt <| f x / -g x
  rw [div_lt_iff₀ <| neg_pos.mpr <| (hg.2.2 x).lt_of_ne he] at hn
  have := h _ <| E.penalties.nsmul_mem hg n
  simp at this
  linarith
end ScoreSystem
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
