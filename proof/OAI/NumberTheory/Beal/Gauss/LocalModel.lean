module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.ScaledModel.Construction

/-!
## ZLabs for Gauss zooms

Links empirical product formula prices to zoom laboratories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

namespace Zoom
variable {S : System i} (Q : Zoom S)

theorem tendsto_b_real : Tendsto (fun j => (Q.b j : ℝ)) Q.U atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b

theorem b_pos_real (j : Q.I) : (0 : ℝ) < Q.b j := Nat.cast_pos.mpr (Q.b_pos j)

theorem thermal_bt (κ : ℝ) (j : Q.I) : Q.b j * (κ / Q.b j) = κ :=
  mul_div_cancel₀ _ (Q.b_pos_real j).ne'

end Zoom

variable [CharZero A] [IsAlgClosed A]

theorem System.hasQbar (S : System i) : Nonempty (AlgebraicClosure ℚ →+* S.B) :=
  ⟨S.arena.emb.comp (IsAlgClosed.lift (R := ℚ)).toRingHom⟩

namespace Zoom
variable {S : System i} (Q : Zoom S)

/-- Cold zoom laboratory, built on the cold-simulating samples
(so at positive temperatures). -/
def coldLab (v : FinPlace K) : ScaledModel v 0 :=
  ScaledModel.ofPrices v 0 (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.cold v j)) (fun j => Q.b j) Q.t
    Q.b_pos_real Q.t_pos Q.tendsto_b_real Q.tendsto_t
    (fun h => (lt_irrefl _ h).elim)
    (fun j => S.av_base (Q.t_pos j) (Q.cold v j))

/-- Thermal zoom laboratory attached to a thermal zoom sample. -/
def thermalLab {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (z j)) (fun j => Q.b j) (fun j => κ / Q.b j)
    Q.b_pos_real (fun j => div_pos hκ (Q.b_pos_real j)) Q.tendsto_b_real
    (by simp only [Q.thermal_bt]; exact tendsto_const_nhds) (fun _ => Q.thermal_bt κ)
    (fun j => S.av_base (div_pos hκ (Q.b_pos_real j)) (z j))

theorem coldLab_price (v : FinPlace K) (j : Q.I) :
    ((Q.coldLab v).lab j).toPriceAt = S.lab (Q.cold v j) := rfl

end Zoom
end Gauss

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ}

/-- Change units. Preserves the arena field, outer index, and prices up to
rescaling. Rebuilds inner laboratory data. -/
def scale (L : ScaledModel v κ) (g : ℝ) (hg : 0 < g) : ScaledModel v κ :=
  ofPrices v κ L.emb ((nonempty_of_neBot L.u.toFilter).elim fun i => (L.lab i).hasQbar) L.u
    (fun i => (L.lab i).toPriceAt.scale hg)
    (fun i => g * L.b i) (fun i => L.t i / g)
    (fun i => mul_pos hg (L.b_pos i)) (fun i => div_pos (L.t_pos i) hg)
    (L.tendsto_b.const_mul_atTop hg)
    (L.tendsto_bt.congr (by intro; field_simp))
    (fun hκ i => Eq.trans (by field_simp) (L.bt_eq hκ i))
    (fun i x => by rw [Cone.PriceAt.scale_av, L.av_emb,
      ← Real.rpow_mul (v.abv.nonneg _), div_eq_mul_inv])

end ScaledModel
end OAI.NumberTheory.Beal
