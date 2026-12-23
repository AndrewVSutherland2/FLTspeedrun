-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Covers
import OAI.NumberTheory.Beal.Residue
import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
import OAI.NumberTheory.Beal.Jets.Prism
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile Filter NumberField
/-- A budget: how much energy (relative frequency × profile height),
how many shifts by p, and what precision (as a power of p). Divisibility
of this last integer simplifies an exact nilpotence argument. -/
structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : OVal energy
  shifts : ℕ
  n : ℕ
  big : 2 ≤ n
  enough : ∃ d ≤ n, p.val ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ C d 1 * d.factorial ∣ n

variable {p}
/-- Rectangular fundamental band for log-period log p. -/
def Period (p : Nat.Primes) (D : Band)  := D.hi = p.val * D.lo

/-- Window profile (at floor zero, in relative frequency) respecting
the energy budget. Normalized to zero at nonpositive frequencies. -/
@[ext]
structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r } : OVal r → r * val r ≤ b.energy
  off {r } : r ≤ 0 → val r = 0

namespace Strip
variable {b : Budget p}
instance : CoeFun F Strip b k ℝ → ℝ := .«mk» val

section
variable (g : Strip b)
/-- Normalized mass. -/
def area := ∫ r, g r ∂logHaar

/-- Constant height on a band, zero elsewhere. -/
def Flat (D : Band) (t : ℝ)  := Z t ∧ Q r OVal r → g r = D.up 0 t r

/-- Energy bound. -/
def Low («E» : ℝ)  := Q r OVal r → r * g r ≤ «E»
end

/-- Energy condition, for all radii in the indicated ratio range. -/
def Gate (a : Angle) (g₁ g₂ g : Strip b)  :=
  ∀ {r₁ r₂ r }, OVal r → r₁+r₂=r →
    r₁ ∈ Set.Icc M cap C 1 a.η 2  r M cap B 1 a.η 2  r →
    r₂ ∈ Set.Icc M cap C 1 a.η 2  r M cap B 1 a.η 2  r →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂

def Chord (t : ℝ) (f g h : Strip b)  := t ∈ Set.Icc 0 1 ∧ Q r OVal r → h r = C 1 t*f r + t*g r
end Strip

variable {ι : Type}
/-- A map inducing a ring hom on germs. -/
structure Coeff («u» : Ultrafilter ι) («R» : Type) («X» : ι → Type)
    [CommRing «R»] [Q i CommRing <| «X» i] where
  rep : «R» → Q i «X» i
  one : tail i «u» rep 1 i = 1
  add a b : tail i «u» rep B a b i = rep a i + rep b i
  mul a b : tail i «u» rep M a b i = rep a i * rep b i

variable {«u» : Ultrafilter ι}
/-- Multiplier action. -/
def Coeff.act {«R» «X» } [CommRing «R»] [Q i CommRing <| «X» i]
    («C» : Coeff «u» «R» «X») (a : «R») i : «X» i →+ «X» i := .mulLeft <| C.rep a i

/-- Interpolation property, tested on readings in atomic alphabets. -/
def Curved {b : Budget p} {L : Series «u»} {I «X» }
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] («P» : Strip b → BProbe L I «X»)  :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [Q i Finite <| Y i] [Q i Nonempty <| Y i]
      x,
      Read.Interp t («P» f |>.raw.read x : Read L (Env.atom I <| Y ·))
        («P» g |>.raw.read x) <| «P» h |>.raw.read x

variable {K} [Field K] [NumberField K]
/-- A frame: finite ring sequence with a literal map (global integers),
coefficient action (prism), main and ghost profile probes. -/
structure Frame (L : Series «u») («P» : Prism p K) (b : Budget p) where
  «X» : ι → Type
  [ring : Q i CommRing <| «X» i] [finite : Q i Finite <| «X» i]
  literal i : ModO K (p.val ^ b.n) →+* «X» i
  «C» : Coeff «u» P.R «X»
  compatible a : tail i «u» C.rep F P.of a i = literal i G modO _ a

  /-- Main profile reading. -/
  «F» I : Strip b → BProbe L I «X»
  cap_F I g : X «F» I g «cap» = b.n * M G Module.finrank ℚ K g.area
  ceil_F I g {t} : (Q r OVal r → g r ≤ t) → X «F» I g Ceil t
  sup_F I {f g h} : (Q r OVal r → h r = max F f r F g r) → «F» I h = «F» I f ⊔ «F» I g
  cool_F I {f g t} : Z t →
    (Q r OVal r → g r = max 0 C F f r t) → X «F» I f cool t = «F» I g
  interp_F I : Curved <| «F» I
  /-- Saturation on the literal ring, for a rectangular fundamental period.
  Even a tiny rectangle suffices in applications. -/
  saturate I g {D t} :
    Period p D → g.Flat D t →
    X «F» I g pull (literal · |>.toAddMonoidHom) = BProbe.tap t
  stable I g (x : Q i «X» i) :
    X «F» I g pull (.mulLeft <| x ·) ≤ «F» I g
  teich I {c} s {f g} : P.isTeich c → c ≠ 0 →
    (Q r OVal r → g r = max 0 (f r - P.w s c / r)) →
    X «F» I f pull F C.act c = «F» I g
  gate a {f g h} {«W» : World L} {x y } :
    Strip.Gate a f g h →
    W.Has X «F» a.left f raw x →
    W.Has X «F» a.right g raw y →
    W.Has («F» a.mid h |>.raw.focus a.all 0) M x y

  /-- Ghost, giving the ordinary window on literal arguments
  (identification required separately). Only at shifts ≤ the budget. -/
  ghost s I g : BProbe L I «X»
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ «F» I g
  ghost_killed {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull w C.act P.eta s = ⊥
  sup_ghost {s } (hs : s.1 ≤ b.shifts) I {f g h} :
    (Q r OVal r → h r = max F f r F g r) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s } (hs : s.1 ≤ b.shifts) I : Curved <| ghost s I
  cap_ghost_le {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).«cap» ≤ g.area
  le_cap_ghost {s } (hs : s.1 ≤ b.shifts) I g {D t} :
    Period p D → g.Flat D t → g.area ≤ (ghost s I g).«cap»
attribute [instance] Frame.ring Frame.finite
