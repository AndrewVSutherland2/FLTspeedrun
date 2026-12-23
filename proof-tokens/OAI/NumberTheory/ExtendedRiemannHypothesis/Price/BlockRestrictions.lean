-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

/-! # Multiplexing local reindexings

Each word of a fixed type is a local pullback of every other. A shared label
selects one map per site. In the reverse direction each site tests whether
its chosen word agrees with the input block. This uses only zero-one masks.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {«X» I «J» «S» K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice «S» v)
  [Finite «X»] [Fintype I] [Fintype «J»] {s : Finset «S»} {L : Layout «S» «X»}

omit [Finite «X»] [Fintype «J»] in
/-- Glue local maps at independently chosen labels. On constant labels the
selector is exactly the selected map, by separation of the layout. -/
lemma selector (hL : L.supp ⊆ s) (g : «J» → «X» → «X») (hg : Q j L.Local L <| g j) :
    ∃ f : «X» × (s → «J») → «X», V L.prod G Layout.shared Subtype.val «J» «Local» L f ∧
      R x j f (x,k j) = g j x := by
  choose f hf using fun z : «X» × (s → «J») => L.glue z.1
    (if h : · ∈ s then g F z.2 _ z.1 else z.1)
  refine receipt f (fun a x y h => J) μ x j L.separate ν a J
  refine L.trans Res hf <| L.trans J <| L.symm <| hf ..
  split
  rename_i ha
  rw [h.2 ⟨a,ha⟩ rfl]
  exact hg _ a h.1
  exact h.1
  by_cases  a ∈ s
  grind
  grind [L.rel_of_notMem]

variable (hs : s.Nonempty) (hL : L.supp ⊆ s)
include hs hL
lemma sum_pull {«T» } {U : «J» → «X» → K}
    (h : Q j E g L.Local L g ∧ Q x U j x = «T» F g x) :
    p.val L (S j U j) ≤ p.val F L.prod G Layout.shared Subtype.val «J»
      G tmul «T» W shared s «J» K := by
  have  := hs.to_subtype
  choose g hg hU using h
  obtain ⟨f,hf,e⟩ := selector hL g hg
  refine (p.val_contract_le L G Layout.shared Subtype.val «J»
    ν z shared s «J» K z.2 * «T» F f z).trans_eq' J |>.trans J
  congr
  funext x
  simpa [e, hU] using Layout.sum_shared_mul ν y «T» <| f (x,y)
  exact p.val_le_of_pull w hf.prod L.local_snd _ k mul_comm ..

lemma extract_pull {«T» U }
    (ht : IsBlock s L «T») (e : «J» → I) : Function.Injective e → (Q j E g L.Local L g ∧ Q x U x
        = «T» F e j F g x) → p.val F L.prod G Layout.shared Subtype.val «J» G tmul U W shared s
            «J» K ≤
      p.val L (S i «T» i) := by
  intro he h
  choose g hg hU using h
  obtain ⟨f,hf,eq⟩ := selector hL g hg
  let «P» (a : s) q := E z L.rel a F f q z ∧ «T» w e q.2 a z ≠ 0
  let «M» q := if Q a «P» a q then T 1 K else 0
  refine p.val_le_of_pull_mul hf (g := «M») J (by grind) J
  rw [(by
    simp [«M», Finset.prod_boole] : «M» = (∏ a, if «P» a · then 1 else 0))]
  refine Layout.pure_prod μ a _ Layout.At.pure (s := a.val) J
  intro x y r
  have hxy : «P» a x ↔ «P» a y
  unfold «P»
  exact r.2 a rfl ▸ exists_congr ν z and_congr_left k mk w L.trans L.symm G hf a r L.trans <| hf a r
  simp_all
  rintro ⟨x,b⟩
  let localVal := (x,b)
  have uniq i (hi : «T» i F f localVal ≠ 0) (hp : Q c «P» c localVal) c : i = e F b c
  obtain ⟨z,hz,hne⟩ := hp c
  exact ht _ c.property _ _ _ _ hz hi hne
  rw [tmul_apply, Finset.sum_apply]
  unfold «M» shared
  split
  rw [mul_one, hU .., ← (by
    convert eq .. using 3
    grind : f localVal = g F b G .«mk» hs.choose hs.choose_spec x)]
  split
  rw [mul_one, Finset.sum_eq_single _ names i _ hi by
    by_contra ; tauto (by simp)]
  rename_i hp
  exact Classical.byContradiction ν hn hp ν c receipt _ Res L.refl by grind
  rename_i hb
  rw [mul_zero]
  split
  rename_i hp
  rw [mul_one, Finset.sum_eq_zero]
  intro i _
  by_contra hn
  exact hb μ c d he <| uniq i hn hp c |>.symm.trans <| uniq i hn hp d
  simp
