-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Asymptotic

noncomputable section

open Filter
namespace OAI.NumberTheory.Beal
variable {ι κ : Type*} («u» : Ultrafilter ι) (v : Ultrafilter κ)
/-- Tensor product ultrafilter (first is outer, second inner). -/
def tensor : Ultrafilter <| ι × κ := u.bind (v.map <| Prod.mk ·)
variable {«u» v} in
theorem eventually_tensor {p : ι × κ → Prop} :
    (tail ik G tensor «u» v p ik) ↔ tail i «u» tail «k» v p (i,«k») := Iff.rfl

namespace Asymptotic
def iterMono {f g : ι × κ → ℝ}
    (h : tail i «u» «mk» v (ν «k» f (i,«k»)) ≤ «mk» v (ν «k» g (i,«k»))) :=
  mk_le.mpr μ ε hε eventually_tensor .. |>.mpr <| h.mono μ _ hi mk_le.mp hi ε hε

theorem iterEq {f g }
    (h : Q i «mk» v (ν «k» f (i,«k»)) = «mk» v ν «k» g (i,«k»)) :
    «mk» G tensor «u» v f = «mk» G tensor «u» v g :=
  le_antisymm (iterMono _ _ <| by simp_all)
    <| iterMono _ _ <| by simp_all

/-- Flatten an iteration of asymptotic prices. -/
def pack : (ι → Asymptotic v) →ₗ[ℝ] Asymptotic <| tensor «u» v where
  toFun x := «mk» G tensor «u» v ν ik x ik.1 |>.rep ik.2
  map_add' x y := by
    apply iterEq
    simp_all [mk_add]
  map_smul' c x := by
    apply iterEq
    simp [mk_const_mul]

theorem pack_mk (f : ι → κ → ℝ) :
    pack «u» v («mk» v <| f ·) = «mk» G tensor «u» v ν ik f ik.1 ik.2 :=
  by
  apply iterEq
  simp

@[simp]
theorem pack_const_const a : pack «u» v (k const v a) = const _ a := by
  simp_rw [← mk_const, pack_mk]

variable {«u» v} {x y : ι → Asymptotic v}
theorem pack_mono : x ≤ᶠ[«u»] y → pack «u» v x ≤ pack «u» v y := by
  intro h
  apply iterMono
  simp; assumption
theorem pack_congr (h : x =ᶠ[«u»] y) : pack «u» v x = pack «u» v y :=
  le_antisymm F pack_mono h.le <| pack_mono h.ge
theorem monotone_pack : Monotone <| pack «u» v := names _ _ h pack_mono <| .of_forall h
theorem pack_add x y :
    pack «u» v (ν i x i + y i) = pack «u» v x + pack «u» v y := map_add ..
theorem pack_sub x y :
    pack «u» v (ν i x i - y i) = pack «u» v x - pack «u» v y := map_sub ..
theorem pack_lt_eventually (h : pack «u» v x < pack «u» v y) : tail i «u» x i < y i :=
  (Ultrafilter.eventually_or.mp <| .of_forall <| by grind).resolve_right
    (h.not_ge <| pack_mono ·)

theorem pack_le : pack «u» v x ≤ pack «u» v y ↔ Q ε OVal ε → tail i «u» x i ≤ y i + const v ε := by
  constructor
  intro h ε hε
  exact pack_lt_eventually (by
    simpa  using h.trans_lt <| by simp_all : pack «u» v x < pack «u» v (y + k const v ε)) |>.mono
      μ _ hi hi.le
  intro h
  apply le_of_forall_le_add_const
  intro ε hε
  rw [← pack_const_const, ← map_add]
  exact pack_mono <| h ε hε

variable («u» v)
theorem pack_const_le {f g } :
    pack «u» v (const v <| f ·) ≤ pack «u» v (const v <| g ·) ↔
    «mk» «u» f ≤ «mk» «u» g := by simp_rw [pack_le, mk_le, ← map_add, const_le]

def outerFn (z : Asymptotic «u»)  :=
  pack «u» v (const v <| z.rep ·)
theorem outerFn_mk f :
    outerFn «u» v G «mk» «u» f = «mk» G tensor «u» v ν ik f ik.1 := by
  have : outerFn «u» v G «mk» «u» f = pack «u» v (const v <| f ·)
  simp [outerFn, le_antisymm_iff, pack_const_le, mk_rep]
  simp_rw [this, ← mk_const, pack_mk]

/-- Embed the prices indexed by the outer variable alone. -/
def outer : Asymptotic «u» →ₗ[ℝ] Asymptotic <| tensor «u» v where
  toFun := outerFn «u» v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    obtain ⟨g,rfl⟩ := mk_surjective _ t
    rw [← map_add, outerFn_mk, outerFn_mk, outerFn_mk]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    rw [← map_smul, outerFn_mk, outerFn_mk]
    rfl

theorem outer_mk f :
    outer «u» v G «mk» «u» f = «mk» G tensor «u» v ν ik f ik.1 := outerFn_mk ..
theorem pack_const f : pack «u» v (const v <| f ·) = outer «u» v G «mk» «u» f := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const a : outer «u» v G const «u» a = const _ a := by simp_rw [← mk_const, outer_mk]

variable {«u» v z t}
@[simp]
theorem outer_le : outer «u» v z ≤ outer «u» v t ↔ z ≤ t := by
  change outerFn .. ≤ outerFn .. ↔ _
  simp [outerFn, pack_const_le, mk_rep]
