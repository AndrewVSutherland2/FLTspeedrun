-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
open scoped PointwiseFamily

noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
section -- Prod
variable {«X» Y : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
variable [ΣK i Finite «X»] [ΣK i Nonempty «X»] [ΣK i Finite Y] [ΣK i Nonempty Y]
variable {z}
theorem World.sees_left {«R» : Read L A} :
    W.Sees F R.left «B» z ↔
      W.Assigns (ν i A i |>.prod <| «B» i) z ∧ W.Sees «R» μ i «w» z i «w» |>.1 :=
  sees_comap <| .of_forall k Env.local_fst

theorem World.sees_right {«S» : Read L «B»} :
    W.Sees F S.right A z ↔
      W.Assigns (ν i A i |>.prod <| «B» i) z ∧ W.Sees «S» μ i «w» z i «w» |>.2 :=
  sees_comap <| .of_forall k Env.local_snd

section
variable («R» : Read L A) («S» : Read L «B»)
def Read.prod :=
  R.left «B» ⊔ S.right A

theorem World.sees_prod {«R» : Read L A} {«S» : Read L «B»} :
    W.Sees F R.prod «S» z ↔ W.Sees «R» (μ i «w» z i «w» |>.1) ∧ W.Sees «S» μ i «w» z i «w» |>.2:= by
  rw [Read.prod, sees_sup, sees_left, sees_right, and_and_and_comm, and_self]
  exact and_iff_right_of_imp ν h assigns_prod.mpr mk h.1.assigns h.2.assigns

theorem Read.prod_cost : V R.prod «S» cost = R.cost + S.cost :=
  cost_prod ..
end
theorem Read.prod_tap_id a :
    (tap a k id : Read L A).prod (tap a k id : Read L «B») =
      tap a k id := by
  apply Read.ext
  intro «W» z hz
  rw [World.sees_prod, World.sees_tap, World.sees_tap, World.sees_tap]
  constructor
  exact ν h mk hz h.1.2.pair h.2.2
  intro h
  obtain ⟨h₁, h₂⟩ := World.assigns_prod.mp hz
  use mk h₁ h.2.map _
  use h₂
  exact h.2.map _
end -- Prod
section -- Pi
variable {κ} [Fintype κ] {«X» : κ → ι → Type}
variable [R j i Finite G «X» j i] [R j i Nonempty G «X» j i]
  {A : R j i Env G «X» j i}
section
variable («R» : Q j Read L <| A j)
def Read.pi : Read L ν i Env.pi (A · i) :=
  Finset.univ.sup ν j «R» j |>.comap μ _ x x j

theorem World.sees_pi {«R» : Q j Read L <| A j} {x } :
    W.Sees F Read.pi «R» x ↔ Q j W.Sees F «R» j μ i «w» x i «w» j := by
  rw [Read.pi, Read.sup_pi, sees_mk, supplies_pi, assigns_pi]
  conv_rhs =>
    enter [j]
    rw [← Read.mk_rep <| «R» j, sees_mk]
  rw [forall_and]

theorem Read.pi_cost : V pi «R» cost = S j V «R» j cost := cost_pi «R»
end

theorem Read.cost_tap_id_pi a :
    (tap a k id : Read L ν i Env.pi (A · i)).cost =
      S j (tap a k id : Read L <| A j).cost := by
  have auxLemma a :
    pi (ν j (tap a k id : Read L <| A j)) = tap a k id
  apply Read.ext
  intro «W» x hx
  simp  [World.sees_pi, World.sees_tap, hx, World.assigns_pi.mp hx,
    World.known_pi, true_and, id_eq]
  rw [← auxLemma, pi_cost]
end -- Pi

theorem Read.cost_tap_id_atom_up {I «X» } [Finite «X»] [Nonempty «X»]
    {h } : Z h → (tap F up h k id : Read L k Env.atom I «X»).cost =
      Asymptotic.const «u» M M I.mass h w Real.log Nat.card «X» := by
  intro hh
  simp [cost_tap_atom, Asymptotic.mk_const, hh]
