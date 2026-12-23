-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice Filter Topology
open scoped Classical BigOperators
variable {K «S»} [Field K]
/--
Coarse data for amplification. Boundary sites mapped to the plane,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure Outline (H : Price K Plane) where
  «B» : Type
  [fintype : Fintype «B»] [nonempty : Nonempty «B»]
  b : «B» → Plane
  unit : ∃ i j, dist F b i F b j = 1
  U : Set _
  nhds : U ∈ 𝓝 F H.pull b
  β : ℝ
  nonneg : Z β
  «C» : ℕ
attribute [instance] Outline.fintype Outline.nonempty
/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor.
-/
structure Device (K «S» «B» : Type) [Field K] where
  N : ℕ
  «J» : ℕ
  Npos : OVal N
  Jpos : OVal «J»
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*«J»
  «X» : Type
  [hidden : Fintype «X»]
  tile : Tile → «S» → «X»
  scaffold : Raw K <| «B» ⊕ «X»
  live : scaffold.obj ≠ 0
  indicator : Q x scaffold.val x = 0 ∨ scaffold.val x = 1
attribute [instance] Device.tiles Device.hidden
def Device.place {«B» } (d : Device K «S» «B») (i : d.Tile) : Obj K «S» →*₀ Obj K («B» ⊕ d.X) :=
  Obj.map <| Sum.inr ∘ d.tile i

/--
Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U.
-/
structure Good {H : Price K Plane} («w» : Outline H) s «T»
    (L : Finset _) (d : Device K «S» w.B)  where
  sparse : V Function.support d.scaffold.val ncard ≤ eK M w.C d.J
  lower (q : Price ..) : q.pull Sum.inl ∈ w.U →
    d.J * C B w.β G H.pull s «T» 1 ≤
      q d.scaffold.obj + S i q G d.place i «T»
  upper {B' } [Finite B'] f p : p.pull f ∈ w.U →
    ∃ q' : Price K <| B' ⊕ d.X, q'.pull Sum.inl = p ∧
      let q := q'.pull <| Sum.map f id
      q d.scaffold.obj ≤ d.J * u w.β ∧
      ∃ e : d.Tile → ℝ, (Q i Z e i) ∧ S i e i ≤ d.N*d.J ∧
        Q i Local «W» L d.N * q G d.place i «W» ≤ H.pull s «W» + e i
  rough {B' } f p :
    ∃ q' : Price K <| B' ⊕ d.X, q'.pull Sum.inl = p ∧
      let q := q'.pull <| Sum.map f id
      q d.scaffold.obj ≤ w.C*d.J*p.width f ∧
        R i «W» q G d.place i «W» = 0

/--
Square-style amplification ability for a price on the plane.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def Square (H : Price K Plane)  :=
  ∀ {«S» } [Finite «S»] [Nonempty «S»] s
    «T» L,
    ∃ «w» : Outline H, Q t ∃ d : Device K «S» w.B, t ≤ d.N ∧ Good «w» s «T» L d

/-- Positive homogeneity. -/
def Homog (p : Price K Plane)  := Q t Z t → Q x p.pull (t • ·) x = t * p x
def Amplification  :=
  ∀ K [Field K] [NumberField K],
    ∃ H : Price K Plane, H.d = dist ∧ Homog H ∧ Square H
