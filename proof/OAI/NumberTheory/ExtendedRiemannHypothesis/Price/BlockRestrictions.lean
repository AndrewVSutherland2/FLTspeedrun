module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-! # Multiplexing local reindexings

Each word of a fixed type is a local pullback of every other. A shared label
selects one map per site. In the reverse direction each site tests whether
its chosen word agrees with the input block. This uses only zero-one masks.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X I J S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
  [Finite X] [Fintype I] [Fintype J] {s : Finset S} {L : Layout S X}

omit [Finite X] [Fintype J] in
/-- Glue local maps at independently chosen labels. On constant labels the
selector is exactly the selected map, by separation of the layout. -/
private lemma selector (hL : L.supp ⊆ s) (g : J → X → X) (hg : ∀ j, L.Local L (g j)) :
    ∃ f : X × (s → J) → X, (L.prod (Layout.shared Subtype.val J)).Local L f ∧
      ∀ x j, f (x,fun _ => j) = g j x := by
  choose f hf using fun z : X × (s → J) => L.glue z.1
    fun a => if h : a ∈ s then g (z.2 ⟨a,h⟩) z.1 else z.1
  refine ⟨f, fun a x y h => ?_, fun x j => L.separate fun a => ?_⟩
  · refine L.trans (hf x a) (L.trans ?_ (L.symm (hf y a)))
    split
    · rename_i ha
      rw [h.2 ⟨a,ha⟩ rfl]
      exact hg _ a h.1
    · exact h.1
  · by_cases ha : a ∈ s
    · simpa [ha] using hf (x,fun _ => j) a
    exact L.rel_of_notMem (fun h => ha (hL h)) _ _

lemma sum_pull (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : X → K} {U : J → X → K}
    (h : ∀ j, ∃ g, L.Local L g ∧ ∀ x, U j x = T (g x)) :
    p.val L (∑ j, U j) ≤ p.val (L.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul T (shared s J K)) := by
  have : Nonempty (↥s) := hs.to_subtype
  choose g hg hU using h
  obtain ⟨f,hf,e⟩ := selector hL g hg
  refine (p.val_contract_le L (Layout.shared (Subtype.val : s → S) J)
    (fun z => shared s J K z.2 * T (f z))).trans_eq' ?_ |>.trans ?_
  · congr 1
    funext x
    simpa [e, hU] using Layout.sum_shared_mul (fun y : s → J => T (f (x,y)))
  · exact p.val_le_of_pull (hf.prod (L.local_snd _)) (fun _ => mul_comm ..)

lemma extract_pull (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K} {U : X → K}
    (ht : IsBlock s L T) (e : J → I) (he : Function.Injective e)
    (h : ∀ j, ∃ g, L.Local L g ∧ ∀ x, U x = T (e j) (g x)) :
    p.val (L.prod (Layout.shared (Subtype.val : s → S) J)) (tmul U (shared s J K)) ≤
      p.val L (∑ i, T i) := by
  choose g hg hU using h
  obtain ⟨f,hf,eq⟩ := selector hL g hg
  let P (a : s) (q : X × (s → J)) := ∃ z, L.rel a (f q) z ∧ T (e (q.2 a)) z ≠ 0
  let M (q) := if ∀ a, P a q then (1 : K) else 0
  refine p.val_le_of_pull_mul hf (g := M) ?_ (by intro q; unfold M; split <;> simp) ?_
  · have mask : M = fun q => ∏ a, if P a q then (1:K) else 0 :=
      funext fun _ => Fintype.prod_boole.symm
    rw [mask]
    refine Layout.pure_prod fun a _ => Layout.At.pure (s := a.val) ?_
    intro x y r
    have hxy : P a x ↔ P a y := by
      unfold P
      rw [r.2 a rfl]
      exact exists_congr fun z => and_congr_left fun _ =>
        ⟨L.trans (L.symm (hf a r)), L.trans (hf a r)⟩
    simp only [hxy]
  rintro ⟨x,b⟩
  let a : s := ⟨hs.choose, hs.choose_spec⟩
  have uniq (i) (hi : T i (f (x,b)) ≠ 0) (hp : ∀ c, P c (x,b)) (c : s) : i = e (b c) := by
    obtain ⟨z,hz,hne⟩ := hp c
    exact ht _ c.property _ _ _ _ hz hi hne
  rw [tmul_apply, Finset.sum_apply]
  unfold M shared
  dsimp only
  split
  · rename_i hb
    have h₀ : f (x,b) = g (b a) x := by
      convert eq x (b a) using 3
      exact funext fun i => hb i a
    rw [mul_one, hU (b a) x, ← h₀]
    split
    · rename_i hp
      rw [mul_one, Finset.sum_eq_single (e (b a)) (fun i _ hi => by
        by_contra hn; exact hi (uniq i hn hp a)) (by simp)]
    · rename_i hp
      rw [mul_zero]
      exact Classical.byContradiction fun hn => hp fun c =>
        ⟨_, L.refl _ _, by change T (e (b c)) _ ≠ 0; rwa [hb c a]⟩
  · rename_i hb
    rw [mul_zero]
    split
    · rename_i hp
      rw [mul_one, Finset.sum_eq_zero]
      intro i _
      by_contra hn
      exact hb fun c d => he ((uniq i hn hp c).symm.trans (uniq i hn hp d))
    · rw [mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
