-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws


namespace OAI.NumberTheory.Beal.Calibration.Taper
open ProbeCalculus Cone
variable {ι «u» L}
  {«X» : ι → Type} [Each Finite «X»] [Each Nonempty «X»] {A : Each Env «X»}
  {«J»} {«R» : «J» → Read L A} {e : «J» → ℝ} {«T»}

theorem collect' {s : Finset «J»} (h : Local j s V «R» j UB «T» <| Asymptotic.const «u» <| e j) :
    s.sup «R» |>.UB «T» <| Asymptotic.const «u» <| s.sum e := by
  simpa  using Read.ub_finset_sup h |>.mono le_rfl <| Finset.sup_le k k le_rfl

variable [Fintype «J»]
theorem collect (h : Q j «R» j |>.UB «T» <| Asymptotic.const «u» <| e j) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u»  S j e j := collect' μ j _ h j
theorem collect_const {c } (h : Q j «R» j |>.UB «T» <| Asymptotic.const «u» c) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u» <| Fintype.card «J» * c := by
  simpa  using collect h

/-- Buy all requests, putting one of them last to claim a rebate. -/
theorem last_rebate {b } j (h : Q i «R» i |>.UB «T» <| Asymptotic.const «u» <| e i)
    (h' : Q «S» «T» ≤ «S» → (∀ i ≠ j , «R» i ≤ «S») →
      V «R» j UB «S» G Asymptotic.const «u» C F e j b) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u» <| S i e i - b := by
  classical
  let := Finset.univ.erase j
  rw [show Finset.univ = insert j this by simp [this],
    Finset.sup_insert, Finset.sum_insert <| by simp [this], add_sub_right_comm, map_add]
  apply ((h' _ le_sup_left μ i hi le_sup_of_le_right p Finset.le_sup by simp
      [this,hi]).sup_right _ |>.mono le_rfl <| sup_le
        le_rfl le_sup_right).trans
  simpa  using (collect'  μ i _ h i).sup_left «T»
