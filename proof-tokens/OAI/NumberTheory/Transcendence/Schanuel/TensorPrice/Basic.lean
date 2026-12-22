-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
open Filter Topology
open scoped Pointwise
/-- Entry test for an obstruction vector to be short. Precision in bits. -/
def ShortEntry (c : ℝ) (x : K)  :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c

/-- A dual ticketing of `t` by objects in `A`: choose at most
`2^b` terms, realized in the same layout, such that any short dual
vector annihilating them annihilates the target. -/
def Tests (A : Set <| Obj K S) (c b : ℝ) [Fintype X] (L : Layout S X) (t : X → K)  :=
  ∃ W : Finset _, (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c <| f x) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0

/-- Dual ticket. Test in any representative (equivalent, test
in some representative). -/
def DualBound A c b (x : Obj K S)  :=
  ∀ X [Fintype X] L (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t

/-- Alphabet of packets, tagged by length. -/
abbrev Alpha K S [Field K] := Set <| ℕ × Obj K S

/-- Words are products of positive-length packets, graded by total length. -/
def Alpha.generators (A : Alpha K S)  :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})
def Words (A : Alpha K S) (n : ℕ)  :=
  {x | (Multiplicative.ofAdd n, x) ∈ Submonoid.closure A.generators}

/-- Primitive packets. -/
def Packets (U : Set <| Obj K S) : Alpha K S := {p | ∃ y ∈ U ^ p.1, y.Res p.2}

/-- Purchase of singular `x` from a menu `U`. -/
def AsymptoticSpan (x : Obj K S) U  :=
  ∀ c , ∀ ε , 0 < ε →
    ∃ A , A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) <| x^n

/-- Asymptotic transaction. Includes closure under spectators,
restrictions and site maps as part of the test. -/
def AsymptoticOrder (U V : Set <| Obj K S)  :=
  ∀ T [Finite T] [Nonempty T] f (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)

/-- Live menu (can include zero harmlessly). -/
def Live (U : Set <| Obj K S) := ∃ x ∈ U, x ≠ 0

/-- Predicate for log price (in bits; by convention log price of zero
is assigned 0, as a dummy value). -/
structure IsPrice (p : Obj K S → ℝ)  where
  zero : p 0 = 0
  nonneg x : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y

/-- Log prices, as subtype. -/
def Price K S [Field K] := {p : Obj K S → ℝ // IsPrice p}
instance : CoeFun (Price K S) fun _ => Obj K S → ℝ := .mk Subtype.val
instance : TopologicalSpace <| Price K S := by unfold Price; infer_instance

namespace Price
variable (p : Price K S)
@[ext]
lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext <| funext h
lemma spec : IsPrice p := p.2
@[simp] lemma zero : p 0 = 0 := p.spec.zero
lemma nonneg x : 0 ≤ p x := p.spec.nonneg x
lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul
lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res
lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx
@[simp] lemma one : p 1 = 0 := by
  have := p.mul   one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma mul_le x y : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le

@[simp] lemma pow x (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {J } s (f : J → Obj ..) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 <| Finset.prod_ne_zero_iff.mpr h.2, ih h.2]

lemma prod_le {J } s (f : J → Obj ..) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  simpa [h] using Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ <| Finset.prod_ne_zero_iff.mp h).le

/-- Wire distance. -/
def d a b := p (Raw.edge K a b <| Fin 2).obj

/-- Width. -/
def width [Finite I] (g : I → S) := p (Raw.label K g <| Fin 2).obj
end Price

/-! ### Changing the sites and scale -/

lemma AsymptoticOrder.map {U V : Set <| Obj K S} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) <| Obj.map f '' V := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  simpa [funext <| Obj.map_map  f g] using h T _ m

lemma Live.map {U : Set <| Obj K S} (h : Live U) (f : S → S') : Live <| Obj.map f '' U :=
  let ⟨x,hx,z⟩ := h
  ⟨_, ⟨_,hx,rfl⟩, by simpa ⟩

def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨_, by simp,
    fun _ => p.nonneg _,
    by
        intro x y hx hy
        simpa   using p.mul (by simpa ) <| by simpa,
    fun h => p.res <| h.map _,
    by
        intro x V hf hl h
        obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        <| by simpa using h.map f
        exact ⟨_,hy,g⟩⟩

@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') x :
    p.pull f x = p (Obj.map f x) := rfl
lemma Price.pull_comp (p : Price K S'') (f : S → S') g :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  ext 
  simp [Obj.map_map]

namespace Price
variable (p : Price K S)
@[simp] lemma d_pull (f : S' → S) a b : (p.pull f).d a b = p.d (f a) (f b) := by
  simp  [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]

@[simp] lemma width_pull [Finite I] f (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp  [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]

def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  by
  use fun x => c * p x
  constructor
  simp
  exact fun _ => mul_nonneg h <| p.nonneg _
  intro x y hx hy; rw [p.mul hx hy, mul_add]
  exact fun g => mul_le_mul_of_nonneg_left (p.res g) h
  intro x V hf hl t
  obtain ⟨y,hy,g⟩ := p.tx hf hl t
  exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩

@[simp] lemma scale_apply c h x : p.scale c h x = c * p x := rfl
@[simp] lemma d_scale c h a b : (p.scale c h).d a b = c * p.d a b := rfl
@[simp] lemma width_scale [Finite I] c h (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl
instance : Zero <| Price K S := .mk ⟨_, rfl,
    fun _ => le_rfl,
    by simp,
    fun _ => le_rfl,
    by
        rintro x V _ ⟨y,h,_⟩ _
        use y⟩

@[simp] lemma zero_apply x : (0 : Price K S) x = 0 := rfl
instance : Nonempty <| Price K S := .intro 0

/-! ### Pointwise topology -/

lemma continuous_val : Continuous fun p : Price .. => (p : Obj K S → ℝ) := continuous_subtype_val
lemma continuous_eval x : Continuous fun p : Price K S => p x :=
  (continuous_apply x).comp continuous_val
lemma continuous_of {A } [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, Continuous fun a => f a x) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr <| continuous_pi h

lemma continuous_pull (f : S → S') : Continuous fun p : Price K S' => p.pull f :=
  continuous_of fun _ => continuous_eval _
lemma continuous_d a b : Continuous fun p : Price K S => p.d a b := continuous_eval _
instance : T2Space <| Price K S := inferInstanceAs (T2Space {p  // IsPrice p})
lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux E hc hs : q ∈ E := closure_minimal hs hc h
  have e x : Continuous fun p : Obj K S → ℝ => p x := continuous_apply x
  use aux _ (isClosed_eq (continuous_apply _) continuous_const)
        fun _ g => g.zero, fun x =>
        aux _ (isClosed_le continuous_const <| continuous_apply _)
        fun _ g => g.nonneg _, fun {x y} hx hy =>
        aux _
        (isClosed_eq (continuous_apply _) <| (e x).add <| e y)
        fun _ g => g.mul hx hy, fun {x y} hxy =>
        aux _
        (isClosed_le (continuous_apply _) <| continuous_apply _) fun _ g => g.res hxy, fun {x V} hf
          hl t =>
        aux {p | ∃ y ∈ V, p x ≤ p y} ((by ext; simp : {p : Obj .. → ℝ | ∃ y ∈ V, p x ≤ p y} = ⋃ y ∈
          V, {p | p x ≤ p y}) ▸ hf.isClosed_biUnion fun y _ => isClosed_le (e x) <| e y)
        fun _ g => g.tx hf hl t

lemma compact_of (E : Set <| Price K S) (he : IsClosed E)
    (hb : ∀ x, ∃ M, ∀ p ∈ E, p x ≤ M) : IsCompact E := by
  choose M h using hb
  have emb : IsClosedEmbedding fun p : Price .. => (p : Obj K S → ℝ) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  apply (isCompact_univ_pi fun x => isCompact_Icc ..).of_isClosed_subset <| emb.isClosedMap _ he
  rintro _ ⟨p,hp,rfl⟩ x _
  use p.nonneg _, h x _ hp

lemma d_nonneg a b : 0 ≤ p.d a b := p.nonneg _
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _
end Price
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
