-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepSetup
import OAI.NumberTheory.Beal.ProbeCalculus.Residue
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K} [Field K] [NumberField K] {q A «J»}
namespace SweepData
/-- Alphabet of noise symbols. -/
structure Noise (K : Type) [Field K] where
  α : Type
  [fin : Finite α] [ne : Nonempty α]
  play : α → 𝓞 K
attribute [instance] Noise.fin Noise.ne
variable [Fintype A] (s : SweepData K q A «J») (n : Noise K)
/-- Independent noise on every coordinate. -/
abbrev noise : Env <| Fin q × A → n.α := .pi k .atom s.P.angle.mid n.α
abbrev Assign := s.P.Assign × (Fin q × A → n.α)
abbrev context : Env <| s.Assign n := s.P.env.prod <| s.noise n

section
variable (i : Fin q)
/-- Vector of pure outputs. -/
def output (x : s.P.Assign) (a : A)  := s.P.out a i x
def Noise.vec (z : Fin q × A → n.α) (a : A)  := n.play <| z (i, a)

/-- Vector of noisy outputs. -/
def mix (y : s.Assign n)  := s.output i y.1 + n.vec i y.2
end
theorem noise_typed {Y } (f : (Fin q × A → n.α) → Y) : s.noise n |>.Typed s.P.angle.mid f :=
  names _ _ h congrArg f <| funext (h · le_rfl)
theorem context_typed {Y } (f : s.Assign n → Y) : s.context n |>.Typed s.P.angle.all f :=
  names _ _ h congrArg f <| Prod.ext G s.P.typed id h.1
    <| s.noise_typed n id |>.mono s.P.angle.mid_le h.2

variable {ι} {«u» : Ultrafilter ι} (L : Series «u»)
abbrev OnPacket := Read L k s.P.env
abbrev OnNoise := Read L k s.noise n
abbrev OnBoth := Read L k s.context n

/-- Taps on combinations of pure outputs, at the originally requested depths. -/
def raw : s.OnPacket L :=
  Finset.univ.sup ν a Finset.univ.sup ν i Read.tapMod s.P.angle.cut F s.h a 0 ν x
      (s.B *ᵥ s.output i x) a

/-- Full tap on packet letters, at base depth. -/
def basal : s.OnPacket L := Read.tap F up s.base k id

/-- Full tap on noise letters. -/
def noiseTap (d : ℝ) : s.OnNoise n L := Read.tap F up d k id

/-- Full tap on all letters, at base depth. -/
def jointBasal : s.OnBoth n L := Read.tap F up s.base k id

/-- Taps on combinations of noisy outputs, at clipped depths. -/
def noisy : s.OnBoth n L :=
  Finset.univ.sup ν i Finset.univ.sup ν a Read.tapMod s.P.angle.cut F s.depth a 0 ν y
      (s.B *ᵥ s.mix n i y) a

/-- Specification and cost of `noisy`. -/
structure NoiseBound c e  where
  taps {«W» : World L} {y } (h : W.Sees Res s.noisy y)
      i a :
    W.HasTapMod s.P.angle.cut F s.depth a 0
      μ «k» «w» (s.B *ᵥ s.mix n i G y «k» «w») a
  bound : s.noisy .. |>.Bound G s.jointBasal n L <| Asymptotic.const «u» <| s.entropy c e

/-- Tagging scheme. -/
structure Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : «J» → ℝ → Probe L s.P.angle.mid k ModO K N
attribute [instance] Tags.ne
variable {s L} (t : s.Tags L) [DecidableEq A] [Fintype «J»]
section
variable (s : SweepData K q A «J»)
abbrev OnAtom (n : Noise K) (L : Series «u») :=
  Read L k Env.atom s.P.angle.mid n.α

/-- Single letter of noise observed at base depth. -/
def atomTap n (L : Series «u») : s.OnAtom n L :=
  Read.tap F up s.base k id
end

/-- All tags through depth `H` on a single letter. -/
def Tags.single: ℝ → A → s.OnAtom n L:= μ H a s.labels a |>.sup ν j t.probe j H |>.read μ _ z modO
    t.N <| n.play z

/-- Requirements on tags.

* Markers cost little over basal.
* Markers supply tags on outputs, for labels active there.
* Tags at full depth are jointly saturated on a fresh noise letter,
  known already at base depth.
* Raising a tag's depth to full costs at most the nominal capacity increment.
* Scalar stability allows working with linear combinations.
-/
structure Tags.Valid H  where
  markers : t.markers.Bound F s.basal L <| Asymptotic.const «u» s.markerCost
  supply {«W» : World L} {x } (hx : W.Sees t.markers x)
      {a j } (ha : j ∈ s.labels a) {d } (hd : d ∈ Set.Icc s.base H) i :
    W.HasResidue (t.probe j d |>.focus s.P.angle.all 0)
      μ «k» «w» s.output i G x «k» «w» a
  joint a :
    (s.atomTap .. ⊔ t.single n H a).cost =
      X s.atomTap n L cost + Asymptotic.const «u»
        (s.P.angle.ω * ∑ j ∈ s.labels a, 2 * V s.band j len * C H s.base)
  defect j {d } : d ∈ Set.Icc s.base H → X t.probe j H defect G t.probe j d ≤
      Asymptotic.const «u» M s.P.angle.ω M M 2 V s.band j len C H d
  ceil j {d } : d ∈ Set.Icc s.base H → t.probe j d ≤ Probe.tap F up d
  stable j {d } (hd : d ∈ Set.Icc s.base H) :
    t.probe j d |>.ScalarStable
