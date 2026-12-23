import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Beal.Rate
-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField Filter
  Kronecker
namespace OAI.NumberTheory.Beal
open Cone WindowPrice
def Packet.slice {«K» } [Field «K»] {q A L } («P» : Packet «K» q <| A × L)
    (l : L) : Packet «K» q A := .«mk» P.angle P.stage ν a P.leaf (a,l)

namespace Width
/-- Prices on tests over `K`. -/
abbrev Cost «K» [Field «K»]  :=
  ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}, Test «K» A → ℝ

/-- Data, growing the leaf alphabet step by step. -/
structure Family «K» [Field «K»] where
  q : ℕ
  angle : Angle
  stage : Stage «K» q
  leaf : ℕ → Leaf «K» q

variable {«K»} [Field «K»]
namespace Family
variable («F» : Family «K») {A}
def packet (n : A → ℕ) : Packet «K» F.q A := .«mk» F.angle F.stage (F.leaf <| n ·)

@[simp] theorem packet_leaf n (a : A) : V F.packet n leaf a = F.leaf F n a := rfl
variable [NumberField «K»]
/-- Properties required at parameter `g` of the construction, for cold price `c`,
width step `log D`, and shaping slack `ε`. -/
structure Good (c : Cost «K») (g : Rate) (D : ℕ) ε  where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : E «k» T D F 𝓞 «K» ∣ F.stage.δ ^ «k»
  width_zero : V F.leaf 0 width ≤ g.r 10
  width_eq n : V F.leaf n width = V F.leaf 0 width + n * Real.log D
  shaped n : F.leaf n |>.Shaped ε
  tame n : F.stage.Tame F F.leaf n <| g.r 10

  /-- Near-saturation for launch. -/
  launch n (hn : n ≤ g.n 510000) t : Z t → t ≤ g.r 12000 → let «P» := F.packet fun _ : Unit => n
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ «K» * V F.leaf n width - g.r (-10000)) ≤
      c (P.taps 1 k t)

  /-- Width step: charge reserve at expanded width. `h` are depths of exact taps
  after taking linear combinations; `top` is the marker top. Reserve taps through
  `D²` are in the same output basis. -/
  step {A : Type} [Fintype A] [DecidableEq A] n «B» (hB : IsUnit «B»)
      s top (htop : top ≤ g.r 500000)
      (h : A → ℝ) : (Q a h a ≤ g.r 500000) → let «P» := F.packet n
    let P' := F.packet ν a n a + 1
    let H := g.r 500000
    c (P.markers s top + P.taps «B» h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ «K» * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps «B» h + P'.taps «B» (k H) (D^2))
end Family

/-- API required of cold prices on tests. -/
structure API [NumberField «K»] (c : Cost «K»)  where
  slice_reserve {q A L } [Fintype A] [Fintype L] [DecidableEq L]
      («P» : Packet «K» q <| A × L) s top
      «B» h H m :
    c (P.markers (s ·.1) top + P.taps («B» ⊗ₖ 1) (h ·.1) +
        P.taps («B» ⊗ₖ 1) (k H) m) =
      S l c (V P.slice l markers s top + V P.slice l taps «B» h +
        (P.slice l).taps «B» (k H) m)

  reserve {q A } [Fintype A] («P» : Packet «K» q A) base
      «B» h H (hh : Q a h a ≤ H) m : m ≠ 0 → c (base + P.taps «B» h + P.taps «B» (k H) m) ≤ c
          B base G P.taps «B» h +
      P.angle.ω * q * S a C H F h a * (Module.finrank ℚ «K» * Real.log m)

  eventual D (hD : 1 < D) ε : OVal ε → tail g atTop ∃ «F» : Family «K», F.Good c g D ε
