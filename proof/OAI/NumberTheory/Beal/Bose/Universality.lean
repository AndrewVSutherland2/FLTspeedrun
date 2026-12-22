module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Bose.Gauss

import OAI.NumberTheory.Beal.Bose.SeedTest
import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Beal.PowerPrice.Zoom

noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Gauss PowerPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def sensor (I : Sector) (b h : ℝ) : Rig A (Seed b) (fun _ : Unit => Unit) where
  env := Env.atom I (Seed b)
  tap := View.copy 0 id
  top _ := h
  coeff _ _ := Seed.value A
  tap_zero _ _ h := h rfl
  integral _ _ x := Seed.value_integral A x

variable [Costs]

theorem trial_bounds (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (b h : ℝ) :
    L.pot I h 1 - Seed.loss p h b 1 ≤ (sensor A I b h).bid a P 1 ∧
      (sensor A I b h).bid a P 1 ≤ L.pot I h 1 := by
  subst P
  let u := vars (Seed b) a (1 : Unit → Unit → ℝ) () ()
  let c (x : Seed b) := a.emb (Seed.value A x)
  have hu : L.av u = Real.exp (-1) := av_vars ha ..
  have hc (x) : c x ∈ L.O := L.mem_O_of_isIntegral ((Seed.value_integral A x).map a.emb.toIntAlgHom)
  have eq : (request L I (seedLabel L a.emb b) h 1).cost =
      Asymptotic.const (U B) ((sensor A I b h).bid a L.toPriceAt 1) := by
    rw [Rig.bid_eq _ ha, Rig.cost_eq_power]
    · have sig : (sensor A I b h).signal a.emb (vars (Seed b) a 1) () = fun x => u * c x := by
        ext x
        rw [Rig.signal, Fintype.sum_unique]
        rfl
      simp only [Fintype.sum_unique, show (default : Unit) = () from rfl, sig]
      dsimp only [sensor]
      rw [← Asymptotic.mk_const]
      exact ((queryLaws L).realizes_read_ask (x := fun _ => c)
        (etype.and (eventually_all.mpr fun x => L.eventually_mem_S (hc x))) hu zero_le_one).cost
    · rintro ⟨⟩ x
      rw [Rig.signal, Fintype.sum_unique]
      change L.av (u * c x) ≤ 1
      rw [map_mul, hu]
      exact (mul_le_of_le_one_left (L.av.nonneg _) (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (L.av_le_one (hc x))
  have lo := ask_seed L I a.emb h b one_pos
  rw [eq, ← map_add, ← zero_add (up h), cap_ask_eq L I 0 h one_pos, Asymptotic.const_le] at lo
  have hi := cost_request_le L I (seedLabel L a.emb b) h one_pos
  rw [eq, Asymptotic.const_le] at hi
  exact ⟨sub_le_iff_le_add.mpr lo, hi⟩

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* A} {S : System i}
    (Q : Zoom S) (v : FinPlace K)

def colder (j : Q.I) : LocalModel S.B v.resPrime := (Q.coldLab v).lab j

variable (hv : S.Valid) {v' : FinPlace K} {t : ℝ} (ht : 0 < t)
    (z : S.Ω v' t) (L : LocalModel S.B p) (e : L.toPriceAt = S.lab z)
include hv ht z e

/-- Each warm potential is a limit of lower bounds for the same cold sequence. -/
theorem cold_bounds (I : Sector) (h : ℝ) :
    ∃ a : Q.I → ℝ, Tendsto a Q.U (𝓝 (L.pot I h 1)) ∧
      ∀ j, a j ≤ (colder Q v j).pot I h 1 := by
  let T (n : ℕ) := (sensor A I n h).trial
  let w (n : ℕ) := extend (Seed n) (1 : Unit → Unit → ℝ) 0
  have hl := tends_seed_loss p h (s := fun _ => 1) Q.tendsto_b_real one_pos
    (by simpa using Q.tendsto_b_real.eventually (eventually_ge_atTop 1))
  have lim := (tendsto_const_nhds (x := L.pot I h 1)).sub (hl.add (Q.loss_cold hv v T w))
  rw [add_zero, sub_zero] at lim
  refine ⟨_, lim, fun j => ?_⟩
  rw [← sub_sub]
  refine le_trans ?_ (trial_bounds (colder Q v j) (Q.coldLab_price v j)
    (S.generic_lab _) I (Q.b j) h).2
  erw [sub_le_iff_le_add, System.loss, add_sub_cancel]
  exact (trial_bounds L e (S.generic_lab z) I _ h).1.trans (hv.dominated (T (Q.b j)) _ ht z)

include Q v in
/-- On a large sector, bound one laboratory's potential on I and another's on
its complement by the total cold potential. -/
theorem compare {v'' : FinPlace K} {t' : ℝ} (ht' : 0 < t')
    (z' : S.Ω v'' t') {p'} (L' : LocalModel S.B p') (e' : L'.toPriceAt = S.lab z')
    (I : Sector) (h : ℝ) : L.pot I h 1 ≤ L'.pot I h 1 := by
  have hlim := (tendsto_const_nhds (x := boseCost h 1)).sub (tends_pot L' h one_pos)
  rw [sub_self] at hlim
  refine sub_nonpos.mp (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  obtain ⟨a,ta,ha⟩ := cold_bounds Q v hv ht z L e I h
  obtain ⟨b,tb,hb⟩ := cold_bounds Q v hv ht' z' L' e' J h
  obtain ⟨c,tc,hc⟩ := cold_bounds Q v hv ht' z' L' e' K h
  have ub := le_of_tendsto' (tb.add (ta.add tc)) (b := boseCost h 1) fun j => by
    refine (add_le_add (hb j) (add_le_add (ha j) (hc j))).trans ?_
    simpa [← angular_pot _ _ one_pos h₂, ← angular_pot _ _ one_pos h₁] using pot_le _ _ _ one_pos
  have d : L'.pot D h 1 = L'.pot J h 1 + L'.pot E h 1 := angular_pot L' h one_pos h₁
  have eI : L'.pot E h 1 = L'.pot I h 1 + L'.pot K h 1 := angular_pot L' h one_pos h₂
  rw [d, eI, le_sub_iff_add_le, add_left_comm, ← add_assoc (_ - _), sub_add_cancel]
  exact ub

end

public theorem universality : UnivBose where
  μ_eq := by
    intro _ _ _ _ _ _ _ _ S hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨Q⟩ := Gauss.exists_zoom S
    funext I
    rw [μ_def, μ_def]
    exact congrArg BoseDist.zoom (funext fun h =>
      le_antisymm (compare Q v hv ht z L e ht' z' L' e' I h)
        (compare Q v hv ht' z' L' e' ht z L e I h))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
