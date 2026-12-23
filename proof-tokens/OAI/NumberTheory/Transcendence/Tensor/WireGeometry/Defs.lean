-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Here we need the plane arising from a non-tree wire metric.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
/-- We work with closed sets of distance matrices and therefore state
conditions as predicates on arbitrary matrices of reals. -/
abbrev Distance (I : Type) := I → I → ℝ

variable {I «J»}
/-- Pull a distance matrix back to an arbitrary list of sites. -/
def Distance.pull : Distance «J» → (I → «J») → Distance I := fun d f x y => d F f x <| f y

/-- The pseudometric condition, as a predicate on distance matrices. -/
structure IsPseudo (d : Distance I)  where
  self : Q x d x x = 0
  comm : R x y d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

section
variable (d : Distance I)
/-- Strict violation of the four-point condition. -/
def NonTree :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- A point a fraction of the way from a to b. -/
def Between (a b z : I) (t : ℝ)  := d a z = t * d a b ∧ d z b = C 1 t * d a b
end

/-- Metric conditions obtained from wire prices. -/
structure WireLaws (d : Distance I)  extends IsPseudo d where
  /-- Joint convexity of distance (Busemann convexity). -/
  convex : ∀ a b z a' b' z', Local t G Set.Icc 0 1 Between d a b z t → Between d a' b' z' t →
    d z z' ≤ C 1 t * d a a' + t * d b b'
  /-- The numerical inequality from the shifted crossing. A replacement
must pay the cost of two wires in at least one of its two layouts. -/
  crossing : ∀ x y z «w», ∀ t «u» δ ,
    OVal t → OVal «u» → -(t^2+«u»^2) < δ → δ < t^2+«u»^2 → ∀ p p' m m',
    t * d x y + «u» * d z «w» ≤
    max
      (t * (d x p + d y p') + «u» * (d z p + d «w» p') + Real.sqrt (t^2+«u»^2+δ) * d p p')
      (t * (d x m + d y m') + «u» * (d «w» m + d z m') + Real.sqrt (t^2+«u»^2-δ) * d m m')

/-- Abstract family of finite pseudometrics, with insertion of intermediate
points and the laws from wire prices. -/
structure Family where
  good : ∀ {I } [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ I [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I «J» } [Fintype I] [Nonempty I] [Fintype «J»] [Nonempty «J»]
    {d }, good d → ∀ f : I → «J», good <| d.pull f
  smul : ∀ {I } [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, OVal s → good (s • d)
  insert : ∀ {I } [Fintype I] [Nonempty I] {d }, good d →
    R a b Local t G Set.Icc 0 1 ∃ d' : Distance <| Option I, good d' ∧ d'.pull some = d ∧
      Between d' F some a F some b none t
  laws : ∀ {I } [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d
