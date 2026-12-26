module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Cone.Geometry

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

/-- The sectors about a bilinear gate. All slopes in `[-1,1]`. Left, right
and middle sectors have equal mass, and collisions taking left and right
directions to middle use almost equal shares. A backup slightly enlarged
middle sector contains the symmetric means strictly.
-/
structure Angle where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/10
  ω : ℝ
  omega_eq : ω = η^2 / 100
  all : Sector
  left : Sector
  right : Sector
  mid : Sector
  wide : Sector
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ (1+η)*ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r : ℝ} (hx : x ∈ left) (hy : y ∈ right)
      (hz : z ∈ wide) (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
      r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r)

namespace Angle
variable (g : Angle)

lemma omega_pos : 0 < g.ω := g.mass_mid ▸ g.mid.mass_pos

lemma mid_le : g.mid ≤ g.all := g.mid_le_wide.trans g.wide_le

lemma left_lt_right : g.left.hi < g.right.lo :=
  (g.left_lt_wide.trans g.wide.lt).trans g.wide_lt_right

lemma radii {x y z r₁ r₂ r : ℝ} (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) ∧ r₂ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv

attribute [simp] mass_left mass_right mass_mid

/-- Inputs numbered zero (`false`) and one (`true`). -/
def side (b : Bool) : Sector := cond b g.right g.left

@[simp] lemma side_false : g.side false = g.left := rfl
@[simp] lemma side_true : g.side true = g.right := rfl

lemma side_le (b) : g.side b ≤ g.all := by
  cases b <;> simp [g.left_le,g.right_le]

@[simp] lemma mass_side (b) : (g.side b).mass = g.ω := by cases b <;> simp

end Angle
end OAI.NumberTheory.Beal
