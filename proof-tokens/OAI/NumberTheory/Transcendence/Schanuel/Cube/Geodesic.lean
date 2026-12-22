-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval
variable {K S T : Type} [Field K]
lemma pull_id (p : Price K S) : p.pull id = p := by
  ext; rw [Price.pull_apply, Obj.map_id]

lemma dist_pull (p : Price K T) (f : S → T) : (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull ..

/-- The distance map is proper even on infinite site sets. -/
theorem proper : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  obtain ⟨p,hp⟩ := Price.ultralimit _ id F fun a b =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd a) b <| ge_mem_nhds <| lt_add_one _
  use p, tendsto_id'.mp hp

/-- Stretch, with incidence conclusion. -/
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    p i (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i) {t } (ht : t ∈ Icc 0 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i <| f z) (i <| g z) z t := by
  obtain ⟨q, eq, h⟩ := TensorPrice.stretch p i f g hf hg t ht
  use q, eq, h
  intro z
  have d x y : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y)
  rw [← Price.d_pull, ← Price.d_pull]
  exact h _
  have a := d (i <| f z) z
  have b := d z <| i <| g z
  have e : q.d .. = p.d (f z) (g z)
  rw [← Price.d_pull, eq]
  rw [hf, hg, p.wirelaws.self] at a b
  have c := q.wirelaws.triangle (i <| f z) z <| i <| g z
  grind [Between]

theorem addSite [Finite S] [Nonempty S] p a b {t } (ht : t ∈ Icc 0 1) :
    ∃ q : Price K <| Option S, q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩

def family K [Field K] : Family := ⟨fun {S} _ _ d => ∃ p : Price K S, p.d = d,
    fun _ _ _ => proper.isClosed_range,
    by
        rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull ..⟩,
    by
        rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩,
    by
        rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
        obtain ⟨q, e, h⟩ := addSite p a b ht
        use q.d, .intro q rfl
        constructor
        rwa [← dist_pull, e],
    by
        rintro _ _ _ _ ⟨p, rfl⟩; exact p.wirelaws⟩

/-! ### Compactness construction of geodesic hulls

The price on the term space will supply both the metric realizations used
in sector comparison and the price-preserving CAT hull for amplification.
-/

inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)

open Term
def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1

def request K [Field K] : Term S → Set (Price K <| Term S)
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}

lemma closed_request (v : Term S) : IsClosed <| request K v := by
  cases v with
  | leaf => exact isClosed_univ
  | join  =>
    exact (isClosed_eq (Price.continuous_d ..) <| continuous_const.mul <| Price.continuous_d
      ..).inter
      <| isClosed_eq (Price.continuous_d ..) <| continuous_const.mul <| Price.continuous_d ..

lemma extension [Finite S] [Nonempty S] p a b (t : I)
    {M } (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K <| Option S, (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-t) * (p.pull f).d .. + t * (p.pull g).d .. := h _
    _ ≤ (1-t) * M + t * M := by
      simp
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) <| sub_nonneg.mpr t.2.2)
        <| mul_le_mul_of_nonneg_left (hd ..) t.2.1
    _ = M := by ring

lemma finiteRequests [Finite S] [Nonempty S] p {M }
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset _) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price ..) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    let f : Term S → S
      | .leaf i => i
      | _ => Classical.arbitrary S
    use S, inferInstance, inferInstance, p, f, hd, pull_id p
    simp
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ <| Finset.erase_ssubset hv
    cases v with
    | leaf i =>
      use A, inferInstance, inferInstance, q, f, hq, he
      intro w hw
      rcases eq_or_ne w <| leaf i with rfl|ne
      trivial
      exact req _ <| Finset.mem_erase.mpr ⟨ne, hw⟩
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q _ _ t hq
      let g u := if u = v then none else some <| f u
      use Option A, inferInstance, inferInstance, q', g, hq'
      constructor
      rw [show g ∘ leaf = some ∘ f ∘ leaf by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max .. + 1 ≤ v.height := hmax _ hw
        change Between ..
        simp  [Between, Price.d_pull, g, ite_eq_right (ne_of_apply_ne Term.height <| by omega : x ≠
          v), ite_eq_right (ne_of_apply_ne Term.height <| by omega : y ≠ v)]
        split
        rename_i hh
        obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
        assumption
        rename_i hh
        have r : Between .. := req _ <| Finset.mem_erase.mpr ⟨hh, hw⟩
        simpa  [← e, Between] using r

lemma terms [Finite S] [Nonempty S] p :
    ∃ q : Price K <| Term S, q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  obtain ⟨M, hM⟩ := (finite_range <| Function.uncurry p.d).bddAbove
  obtain ⟨r, ⟨-, hr⟩, h⟩ := ((Price.compact _).inter_right
    <| isClosed_eq (Price.continuous_pull leaf) <| continuous_const ).inter_iInter_nonempty _
      closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM <| mem_range_self (x, y)) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull ..).le.trans <| hq .., he⟩, mem_iInter₂.mpr req⟩
  use r, hr, mem_iInter.mp h

lemma pull_le (p : Price ..) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using p.move r r.lay.finite_supp.toFinset (by simp) f g

lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) : p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm <| pull_le _ _ _
    (fun i => (p.wirelaws.comm ..).trans <| h i) _

lemma segments [Finite S] [Nonempty S] p :
    ∃ (X : Type) (_ : MetricSpace X) (q : Price K X) (f : S → X),
      q.d = dist ∧ q.pull f = p ∧ ∀ (a b : X) (t : I), ∃ z, Between dist a b z t := by
  obtain ⟨q, he, req⟩ := terms p
  let := q.wirelaws.space
  let X := SeparationQuotient <| Term S
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using show Function.Surjective π from SeparationQuotient.surjective_mk
  have iso x y : q.d .. = dist (π x) (π y) := rfl
  refine ⟨X, inferInstance, q.pull g, π ∘ leaf, by
    funext 
    rw [Price.d_pull, iso, hg, hg], ?_, fun x y t => ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro ; rw [iso, Function.comp_apply, hg]; exact dist_self _
  rw [← hg x, ← hg y]
  use π <| join (g x) (g y) t
  exact req <| join ..

instance : Realizable <| family K where
  embed := by
    rintro _ _ _ _ ⟨p, rfl⟩
    obtain ⟨X, _, q, f, e, rfl, seg⟩ := segments p
    use X, inferInstance, f, fun g => by
      use q.pull g
      rw [dist_pull, e]
    constructor
    intro x y
    rw [Price.d_pull, e]
    exact fun x y t ht => seg x y ⟨t, ht⟩

theorem plane [Finite S] [Nonempty S] (p : Price K S) (h : NonTree p.d) :
    ∃ q : Price K Plane, q.d = dist := by
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s : A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : A) x : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d s x y := dist (site s <| f s x) <| site s <| f s y
  apply proper.isClosed_range.mem_of_tendsto (by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy] : Tendsto d atTop _)
  apply Eventually.of_forall
  intro s
  obtain ⟨q, e⟩ := (family K).plane ⟨p, rfl⟩ h <| site s
  use q.pull <| f s
  rw [dist_pull, e]; rfl

lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  wires := e ▸ p.wirelaws
  segment a b t := by
    obtain ⟨c, hc⟩ := h ..
    use c, hc
    intro z
    let f  := ![a, b, c, z]
    rw [dist_comm .., dist_comm z a, dist_comm z b, mul_comm _ (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) (⟨_, by rw [dist_pull, e]; rfl⟩ : (family
      K).good fun i j => dist (f i) <| f j) t.2 hc 3

/-- Geodesic hull for a finite price. No completeness asserted. -/
theorem realize [Finite S] [Nonempty S] p :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨X, _, q, f, e, h, seg⟩ := segments p
  use X, inferInstance, space_of_segments q e seg, q, f

/-! ### Joint convexity of price -/

theorem joint (p : Price ..) (a b c : S → T) {t } (ht : t ∈ Icc 0 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h := p.asPrice.real_between r.lay r.val a b c ht <| by
    intro i _
    simp  [p.overhead_pair]
    exact hb i
  rw [p.real_map, p.real_map, p.real_map, ← mul_assoc, ← mul_assoc, ← add_mul] at h
  exact le_of_mul_le_mul_right h <| Real.log_pos <| by norm_num

theorem chord [MetricSpace T] [CAT.Space T] (p : Price ..) (e : p.d = dist)
    (a b : S → T) t (x : Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-t)*p.pull a x + t*p.pull b x := by
  apply joint p a b _ t.2 ..
  intro 
  exact e ▸ CAT.between ..
end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
