-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter 
  Classical unitInterval
variable {«K» «S» «T»} [Field «K»]
variable ( «p» : Price «K» «S» )
lemma pull_id : p.pull id = «p» := by
  ext; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull («p» : Price «K» «T») (f : «S» → «T») : V p.pull f d = Distance.pull p.d f :=
  funext ν a funext ν b Price.d_pull ..

/-- The distance map is proper even on infinite site sets. -/
theorem proper : IsProperMap (Price.d : Price «K» «S» → Distance «S») := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi k continuous_pi k Price.continuous_d .., J⟩
  intro «F» d hd
  obtain ⟨«p»,hp⟩:= Price.ultralimit _ id «F» μ a b tendsto_pi_nhds.mp G tendsto_pi_nhds.mp hd a b
      p ge_mem_nhds lt_add_one _
  use «p», tendsto_id'.mp hp

section
variable [Finite «S»] [Nonempty «S»]
/-- Stretch, with incidence conclusion. -/
theorem stretch [Finite «T»] [Nonempty «T»]
    «p» i (f g : «T» → «S»)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i) {t } : t ∈ Icc 0 1 → ∃ q :
        Price «K» «T», q.pull i = «p» ∧
      (Q x q x ≤ C 1 t * «p» G Obj.map f x + t * «p» G Obj.map g x) ∧
      Q z Between q.d w i f z w i g z z t := by
  intro ht
  obtain ⟨q, eq, h⟩ := TensorPrice.stretch «p» i f g hf hg t ht
  use q, eq, h
  intro z
  have d x y : q.d x y ≤ C 1 t*p.d F f x .. + t*p.d F g x ..
  rw [← Price.d_pull, ← Price.d_pull]
  exact h _
  let localVal := i <| f z
  have a := d localVal z
  have b := d z p i g z
  have : q.d .. = p.d F f z F g z
  rw [← Price.d_pull, eq]
  rw [hf, hg, p.wirelaws.self] at a b
  have := q.wirelaws.triangle localVal z p i g z
  grind [Between]

theorem addSite «p» a b {t } (ht : t ∈ Icc 0 1) :
    ∃ q : Price «K» <| Option «S», q.pull some = «p» ∧ Between q.d F some a F some b none t :=
  let ⟨q, e, _, h⟩ := stretch «p» some (·.getD a) (·.getD b) (k rfl) (k rfl) ht
  receipt q e h none
end

def family «K» [Field «K»] : Family := ⟨fun {«S»} _ _ d => ∃ «p» : Price «K» «S», p.d = d,
    names _ _ _ proper.isClosed_range,
    by
        rintro _ _ _ _ _ _ _ ⟨«p», rfl⟩ f; exact mk _ dist_pull ..,
    by
        rintro _ _ _ _ ⟨«p», rfl⟩ s hs; exact mk G p.scale s hs.le rfl,
    by
        rintro _ _ _ _ ⟨«p», rfl⟩ a b t ht
        obtain ⟨q, e, h⟩ := addSite «p» a b ht
        use q.d, .intro q rfl
        constructor
        rwa [← dist_pull, e],
    by
        rintro _ _ _ _ ⟨«p», rfl⟩; exact p.wirelaws⟩

/-! ### Compactness construction of geodesic hulls

The price on the term space will supply both the metric realizations used
in sector comparison and the price-preserving CAT hull for amplification.
-/

inductive Term («S» : Type)
| leaf (s : «S»)
| join (a b : Term «S») (t : I)

open Term
def Term.height : Term «S» → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1

def request «K» [Field «K»] : Term «S» → Set G Price «K» F Term «S»
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b W join a b t t}

section
variable [Finite «S»] [Nonempty «S»]
lemma extension «p» a b (t : I)
    {«M» } (hd : R x y p.d x y ≤ «M») :
    ∃ q : Price «K» <| Option «S», (R x y q.d x y ≤ «M») ∧
      q.pull some = «p» ∧ Between q.d F some a F some b none t := by
  let f (x : Option «S») := x.getD a
  let g (x : Option «S») := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch «p» some f g (k rfl) (k rfl) t.2
  refine ⟨q, μ x y J, eq, h' none⟩
  calc
    _ ≤ C 1 t * (p.pull f).d .. + t * (p.pull g).d .. := h _
    _ ≤ C 1 t * «M» + t * «M» := by
      simp
      exact add_le_add G mul_le_mul_of_nonneg_left Res hd F sub_nonneg.mpr t.2.2
        <| mul_le_mul_of_nonneg_left Res hd t.2.1
    _ = «M» := by ring

def pull_eq («p» : Price «K» «T») (f g : «S» → «T») (h : Q i p.d F f i F g i = 0) :=
  Price.ext ν x (by
    obtain ⟨r, rfl⟩ := x.exists_rep
    simpa [h] using p.move r r.lay.finite_supp.toFinset (by simp) f g : p.pull f x
        ≤ p.pull g x).antisymm <| (by
    obtain ⟨r, rfl⟩ := x.exists_rep
    simpa [ν i p.wirelaws.comm .. K trans h i] using p.move r r.lay.finite_supp.toFinset
        (by simp) g f : p.pull g x ≤ p.pull f x)

lemma segments «p» :
    ∃ («X» : Type) (_ : MetricSpace «X») (q : Price «K» «X») (f : «S» → «X»),
      q.d = dist ∧ q.pull f = «p» ∧ ∀ (a b : «X») (t : I), E z Between dist a b z t := by
  obtain ⟨q, he, req⟩ : ∃ q : Price «K» <| Term «S», q.pull leaf = «p» ∧ Q v q ∈ request «K» v
  have auxLemma (v : Term «S») : IsClosed <| request «K» v
  cases v with
  | leaf => exact isClosed_univ
  | join  =>
    exact isClosed_eq Res Price.continuous_d F continuous_const.mul Res Price.continuous_d K inter
        isClosed_eq Res Price.continuous_d p continuous_const.mul Price.continuous_d ..
  obtain ⟨«M», hM⟩ := V finite_range F Function.uncurry p.d bddAbove
  obtain ⟨r,⟨-,hr⟩,h⟩:= V V Price.compact _ inter_right G isClosed_eq F Price.continuous_pull leaf
      continuous_const inter_iInter_nonempty _
      auxLemma ν s by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ : ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q :
        Price ..) (f : Term «S» → A),
      (R x y q.d x y ≤ «M») ∧ q.pull (f ∘ leaf) = «p» ∧
      Local v s q.pull f ∈ request «K» v
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hne
      let : Term «S» → «S»
        | .leaf i => i
        | _ => Classical.arbitrary «S»
      use «S», inferInstance, inferInstance, «p», this, (μ x y hM <| mem_range_self (x, y)),
          pull_id «p»
      simp
      obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
      obtain ⟨A, _, _, q, this, hq, he, req⟩ := ih _ <| Finset.erase_ssubset hv
      cases v with
      | leaf i =>
        use A, inferInstance, inferInstance, q, this, hq, he
        intro «w» hw
        rcases eq_or_ne «w» <| leaf i with rfl|ne
        trivial
        exact req _ <| Finset.mem_erase.mpr mk ne hw
      | join a b t =>
        let v := join a b t
        obtain ⟨q', hq', e, bet⟩ := extension q _ _ t hq
        let g «u» := if «u» = v then none else some <| this «u»
        use Option A, inferInstance, inferInstance, q', g, hq'
        constructor
        rw [show g ∘ leaf = some ∘ this ∘ leaf by ext; simp [g], Price.pull_comp, e, he]
        intro «w» hw
        cases «w» with
        | leaf => trivial
        | join x y z =>
          have : u Res max ≤ v.height := hmax _ hw
          change Between ..
          simp  [Between, g, ite_eq_right (ne_of_apply_ne Term.height <| by omega :
              x ≠
            v), ite_eq_right (ne_of_apply_ne Term.height <| by omega : y ≠ v)]
          split
          rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          assumption
          rename_i hh
          have r : Between .. := req _ <| Finset.mem_erase.mpr mk hh hw
          simpa  [← e, Between] using r
    rw [Price.pull_comp] at he
    exact receipt _ ⟨μ x y q.d_pull .. K le.trans hq .., he⟩ mem_iInter₂.mpr req
  use r, hr, mem_iInter.mp h
  let := q.wirelaws.space
  let «X» := SeparationQuotient <| Term «S»
  let : Term «S» → «X» := SeparationQuotient.mk
  choose g hg using show Function.Surjective this from SeparationQuotient.surjective_mk
  have iso x y : q.d .. = dist F this x F this y := rfl
  refine ⟨«X», inferInstance, q.pull g, this ∘ leaf, by
    funext
    rw [Price.d_pull, iso, hg, hg], J, names x y t J⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro ; rw [iso, Function.comp_apply, hg]; exact dist_self _
  rw [← hg x, ← hg y]
  use this <| join F g x F g y t
  exact req <| join ..

instance : Realizable <| family «K» where
  embed := by
    rintro _ _ _ _ ⟨«p», rfl⟩
    obtain ⟨«X», _, q, f, e, rfl, seg⟩ := segments «p»
    use «X», inferInstance, f, ν g by
      use q.pull g
      rw [dist_pull, e]
    constructor
    intro x y
    rw [Price.d_pull, e]
    exact fun x y t ht => seg x y mk t ht

theorem plane («p» : Price «K» «S») : NonTree p.d → ∃ q : Price «K» Plane, q.d
    = dist :=
  by
  intro h
  let := Fintype.ofFinite «S»
  let site (s : Finset Plane) : Option s → Plane := ν x x.elim 0 Subtype.val
  let f (s : Finset Plane) x : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d s x y := dist G site s G f s x <| site s <| f s y
  apply proper.isClosed_range.mem_of_tendsto (by
    refine tendsto_pi_nhds.mpr ν x tendsto_pi_nhds.mpr ν y tendsto_const_nhds.congr' J
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy] : Tendsto d atTop _)
  apply Eventually.of_forall
  intro s
  obtain ⟨q, e⟩ := family «K» |>.plane ⟨«p», rfl⟩ h <| site s
  use q.pull <| f s
  rw [dist_pull, e]; rfl
end

lemma space_of_segments [MetricSpace «S»] (e : p.d = dist)
    (h : ∀ (a b : «S») (t : I), E c Between dist a b c t) : CAT.Space «S» where
  wires := e ▸ p.wirelaws
  segment a b t := by
    obtain ⟨c, hc⟩ := h ..
    use c, hc
    intro z
    let  := ![a, b, c, z]
    rw [dist_comm .., dist_comm z a, dist_comm z b, mul_comm _ T t ℝ]
    exact family «K» |>.cat (x := 0) (y := 1) (o := 2) (⟨_, by rw [dist_pull, e]; rfl⟩ : family
      «K» |>.good μ i j dist F this i <| this j) t.2 hc 3

/-- Geodesic hull for a finite price. No completeness asserted. -/
theorem realize [Finite «S»] [Nonempty «S»] «p» :
    ∃ («X» : Type) (_ : MetricSpace «X») (_ : CAT.Space «X»)
      (p' : Price «K» «X») (f : «S» → «X»), p'.d = dist ∧ p'.pull f = «p» := by
  obtain ⟨«X», _, q, f, e, h, seg⟩ := segments «p»
  use «X», inferInstance, space_of_segments q e seg, q, f

/-! ### Joint convexity of price -/

theorem joint («p» : Price ..) (a b c : «S» → «T») {t } (ht : t ∈ Icc 0 1)
    (hb : Q i Between p.d F a i F b i F c i t) (x : Obj «K» «S») :
    p.pull c x ≤ C 1 t*p.pull a x + t*p.pull b x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  have := p.asPrice.real_between r.lay r.val a b c ht <| by
    intro i _
    simp  [p.overhead_pair]
    exact hb i
  rw [p.real_map, p.real_map, p.real_map, ← mul_assoc, ← mul_assoc, ← add_mul] at this
  exact le_of_mul_le_mul_right this p Real.log_pos by norm_num

theorem chord [MetricSpace «T»] [CAT.Space «T»] («p» : Price ..) (e : p.d = dist)
    (a b : «S» → «T») t (x : Obj «K» «S») :
    p.pull (ν i CAT.chord F a i F b i t) x ≤
      C 1 t*p.pull a x + t*p.pull b x := by
  apply joint «p» a b _ t.2 ..
  intro
  exact e ▸ CAT.between ..
