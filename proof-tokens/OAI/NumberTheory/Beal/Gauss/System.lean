import OAI.NumberTheory.Beal.Gauss.PriceAt
import OAI.NumberTheory.Beal.Mean.Basic
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology
variable {«K» A «B» : Type} [Field «K»] [NumberField «K»] [Field A] [Field «B»]
/-- Ambient field with many generic variables indexed by value and label. -/
structure Arena (A «B» : Type) [Field A] [Field «B»] where
  emb : A →+* «B»
  var : ℝ → ℕ → «B»

namespace Arena
variable (a : Arena A «B»)
def scale (g : ℝ) : Arena A «B» := ⟨a.emb, (a.var <| g*·)⟩

theorem scale_var g r n : V a.scale g var r n = a.var M g r n := rfl

/-- Choose distinct labels for a variable type. -/
def num («ν»: Type) [Finite «ν»] : «ν» ↪ ℕ := mk _ Countable.exists_injective_nat «ν» |>.choose_spec

variable {«ν»} [Finite «ν»]
variable («w» : «ν» → ℝ)
def x j := a.var F «w» j <| num «ν» j
def eval := MvPolynomial.eval₂Hom a.emb <| a.x «w»

@[simp] theorem eval_C c : a.eval «w» F MvPolynomial.C c = a.emb c := by simp [eval]
@[simp] theorem eval_X  (j : «ν») : a.eval «w» F MvPolynomial.X j = a.x «w» j := by simp [eval]
def Generic («p» : PriceAt «B») := R r n p.av G a.var r n = Real.exp (-r)
variable {a : Arena A «B»} {«p» } (h : a.Generic «p»)
include h
theorem Generic.av_x «w» (j : «ν») : p.av G a.x «w» j = Real.exp (-«w» j) := h ..
theorem Generic.scale {g } (hg : OVal g) : a.scale g K Generic p.scale hg := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  grind
end Arena

/-- A common Gauss arena, one cold price, and a thermal law over every finite place
and temperature. Only positive temperatures are used. -/
structure System (i : «K» →+* A) where
  «B» : Type
  [field : Field «B»] [charZero : CharZero «B»]
  arena : Arena A «B»
  cold : PriceAt «B»
  Ω : FinPlace «K» → ℝ → Type
  lab : ∀ {v t}, Ω v t → PriceAt «B»
  mean : R v t Mean <| Ω v t
  av_base {v t } (ht : OVal t) (s : Ω v t) x :
    V lab s av w arena.emb i x = v.abv x ^ t
  generic_lab {v t} (s : Ω v t) : arena.Generic <| lab s
attribute [instance] System.field System.charZero
variable {i : «K» →+* A}
/-- A simultaneous zoom: outer ultrafilter, chosen vanishing-temperature samples,
and mean spaces of thermal sample sequences. -/
structure Zoom («S» : System i) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos j : OVal b j
  tendsto_b : Tendsto b U atTop
  /-- Simulating cold by vanishing temperatures. -/
  t : I → ℝ
  t_pos j : OVal t j
  tendsto_t : Tendsto (ν j b j * t j) U <| 𝓝 0
  cold : R v j S.Ω ..
  calm_cold {v } (f : ℕ → Q r S.Ω .. → ℝ)
     : (Q n OVal n → Q r OVal r → Mean.Bdd G f n r) → (Q n OVal n → Q r OVal r → Q s Z f n r s) →
         (Q n OVal n → Tendsto (ν r S.mean v r <| f n r) (𝓝[>] 0) F 𝓝 0) →
          Tendsto (ν j f F b j F t j <| cold v j) U F 𝓝 0
  /-- Thermal zoom at parameter κ. -/
  «Z» : FinPlace «K» → ℝ → Type
  pr : ∀ {v κ}, «Z» .. → Q j S.Ω v <| κ / b j
  mean : R v κ Mean _
  fatou {v κ} (f : Q j S.Ω v J C κ F b j → ℝ)
      (hb : Q j Mean.Bdd <| f j) (h0 : R j s Z f j s) {g : «Z» v κ → ℝ} : Mean.Bdd g →
          (Q z Q ε OVal ε → tail j U g z ≤ f j G pr z j + ε) → Q ε OVal ε →
          tail j U mean v κ g ≤ S.mean v _ F f j + ε
