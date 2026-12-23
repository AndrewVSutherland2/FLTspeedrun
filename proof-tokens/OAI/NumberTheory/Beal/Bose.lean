-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.Shears
import OAI.NumberTheory.Beal.Bose.SeedBasic
import OAI.NumberTheory.Beal.Profile.Covers

noncomputable section
namespace OAI.NumberTheory.Beal
open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology
namespace Seed
/-- Binary entropy of the bit revealing the duplicate. -/
def bitFee (q : ℕ)  := Real.negMulLog q⁻¹ + Real.negMulLog (1 - (q : ℝ)⁻¹)
/-- Upper bound for the shortfall when testing a power query on the common seed. -/
def loss (p : Nat.Primes) (h b s : ℝ)  :=
  if p.val < cutoff b then
    boseCost h M G q p F cutoff b s + max h 0 * bitFee G q p F cutoff b
  else
    boseCost h s
end Seed

namespace BoseDist
open scoped Classical
variable («F» : ℝ → ℝ)
/-- For a convex C¹ function, the Stieltjes function given by its derivative.
We will use this in the height coordinate at score 1. -/
def cdf :=
  if h : Monotone <| deriv «F» then h.stieltjesFunction else .const ℝ 0

/-- Change to zoomed frequency, height `x` corresponding to `b / x`. -/
def zoom (b : ℝ)  :=
  if OVal b then cdf «F» |>.measure.map (b / ·) else 0
end BoseDist

variable {«B»} [Field «B»] [CharZero «B»] {p}
namespace LocalModel
section
variable (L : LocalModel «B» p)
/-- Radial Bose measure in a sector, at zoom parameter `b`. -/
def «μ» (I : Sector) : ℝ → Measure ℝ := BoseDist.zoom (L.pot I · 1)
theorem μ_def I : L.μ I = BoseDist.zoom (L.pot I · 1) := by
  rw [«μ»]
end

/-- Query laws. -/
structure QueryLaws (L : LocalModel «B» p)  where
  shift_query {I «S» a c s} (hs : Z s) d :
    (L.query I «S» a c s).shift d = L.query I «S» B a d B c d s
  res_query {I «J» «S» a c s}: Z s → «J» ≤ I → (L.query I «S» a c s).res «J» = L.query «J» «S» a c s
  tap_le_query {I «S» a c s} : Z s → Probe.tap a ≤ L.query I «S» a c s
  query_le_taps {I «S» a c s} : Z s → L.query I «S» a c s ≤ Probe.tap a ⊔ Probe.tap c
  query_floor {I «S» a b c s} : Z s → (Local r I temp r a ≤ temp r b) →
      L.query I «S» a c s ⊔ Probe.tap b = L.query I «S» b c s
  query_mono {I «S» a c c' s s'} : Z s' → s' ≤ s → (Local r I temp r c ≤ temp r c') →
      L.query I «S» a c s ≤ L.query I «S» a c' s'
  query_interp {I «S» a c d s s' t} : Z s → Z s' → t ∈ Set.Icc 0 1 → L.query I «S» a (C 1 t • c
      + t • d) B M C 1 t s M t s' ≤
      L.query I «S» a c s ⊔ L.query I «S» a d s'
  pull_query_scale {I «S» a c s «k» «u»} : Z s → «u» ∈ L.O → L.av «u» = Real.exp (-«k») →
      (L.query I «S» a c s).pull a (ν i S.scale <| L.red i «u») = L.query I «S» a c B s «k»
  pull_query_unary_le {I «S» «T» a c s m n } (g : Shape.Unary m n ..) : Z s → (L.query I «T» a c
      <| n*s).pull a (k g.f) ≤ L.query I «S» a c M m s
  pull_query_unary {I «S» «T» a c s m n } {g : Shape.Unary m n ..}
      : g.Reflects → Z s → (L.query I «T» a c <| n*s).pull a (k g.f) = L.query I «S» a c M m s
  has_query_bilin {«W» : World L.series} {I «S» «T» «V» a c s t x y} (g : Shape.Bilin ..)
      : Z s → Z t → W.Has (L.query I «S» a c s) x → W.Has (L.query I «T» a c t) y → W.Has
          (L.query I «V» a c <| s+t) μ i z g.f G x i z <| y i z
  cap_query {I a c s} «S» [Fintype S.D] : Z s → (L.query I «S» a c s).«cap» a = S d (L.ask I a c
      <| S.w d * s).«cap» a
  /-- Raw realization using any lifts in the stage subring (floor 0). -/
  realizes_read_ask {I c s «u»} {«X» : ι «B» → Type} [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
      {A } {x : Q i «X» i → «B»}
      : (tail i F U «B» V A i Typed I F x i ∧ Q z x i z ∈ L.S i) → L.av «u» = Real.exp (-s) → Z s →
          ((L.ask I 0 c s).read μ i z L.red i <| x i z : Read L.series A).Realizes
      ν i (Leg.power L.lab ν z «u» * x i z).atSite c
  /-- Vandermonde rescue for labels with distinct residues. -/
  ub_tap_read_ask {I a c s} {«X» : ι «B» → Type} [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
      {A Y } [Finite Y]
      {f : Q i «X» i → Y} (hf : tail i F U «B» V A i Typed I <| f i) {x : Q i Y → L.R i}
      (hx : tail i F U «B» Pairwise μ y z L.av (L.lift i G x i y - L.lift i G x i z) = 1)
      (hs : Z s) :
    (Read.tap c f : Read L.series A).UB
      (L.ask I a c s |>.read μ i z x i <| f i z)
      <| Asymptotic.const _ <| C F Nat.card Y 1 * s

/-- Single-lab laws. -/
structure BoseLaws (L : LocalModel «B» p)  extends QueryLaws L where
  μ_le_logHaar I b :
    L.μ I b ≤ logHaar
  μ_Ici_lt_top I b {r} : OVal r → L.μ I b F Set.Ici r < ∞
  μ_mul I b {t} : OVal t → L.μ I M b t = Measure.map (t * ·) G L.μ I b
  μ_split {I «J» K } (h : I.Split «J» K) b :
    L.μ I b = L.μ «J» b + L.μ K b
  integrable_hinge I b h {s} : OVal s → Integrable (ν r max C h cap s r 0) G L.μ I b
  cap_ask I a h {s b} : OVal b → OVal s → (L.ask I a B a F up h <| s/b).«cap» a =
      Asymptotic.const _ (∫ r, max C h cap s r 0 ∂L.μ I b)
  ask_seed I h b {s A } [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* «B») (hs : OVal s) :
    (L.ask I 0 F up h s).«cap» 0 ≤
      (L.ask I 0 F up h s |>.read μ i x L.red i <| emb <| Seed.value A x :
        Read L.series k Env.atom I <| Seed b).cost +
          Asymptotic.const _ (Seed.loss p h b s)
end LocalModel

/-- Law class: query principles, radial measure and common seed. -/
class Bose  where
  laws {«B» : Type} [Field «B»] [CharZero «B»] {p} (L : LocalModel «B» p) : L.BoseLaws
  tends_μ {«B» : Type} [Field «B»] [CharZero «B»] {p} {«Z» : Type} {z b}
      (L : «Z» → LocalModel «B» p) I (hb : Tendsto b z atTop)
      {f } : Integrable f logHaar → Tendsto (ν i ∫ r, f r ∂ V L i «μ» I F b i) z (𝓝 <| I.mass
          * ∫ r, f r ∂logHaar)
  tends_seed_loss {«Z» : Type} {z } p h {b s : «Z» → ℝ} (hb : Tendsto b z atTop)
      {c} : OVal c → (tail i z c ≤ b i * s i) → Tendsto (ν i Seed.loss p h F b i <| s i) z
          F 𝓝 0

theorem LocalModel.bose [Bose] (L : LocalModel «B» p) : L.BoseLaws := Bose.laws L
