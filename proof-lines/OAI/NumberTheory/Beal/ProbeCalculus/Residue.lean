module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.SectorTap.Basic

public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I J : Sector}
variable {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]
@[expose] def World.HasResidue (W : World L) (P : Probe L I (fun _ => ModO K N))
    (x : World.Val W (fun _ => 𝓞 K)) : Prop :=
  W.Has P (fun i w => modO N (x i w))

@[expose] def Probe.ScalarStable (P : Probe L I (fun _ => ModO K N)) : Prop :=
  ∀ c : ModO K N, P.pull 0 (fun _ => .mulLeft c) ≤ P

theorem Probe.ScalarStable.focus {P : Probe L J (fun _ => ModO K N)} (h : P.ScalarStable)
    (hle : J ≤ I) :
    (P.focus I 0).ScalarStable := by
  intro c
  rw [pull_focus _ _ _ hle]
  exact focus_mono hle (h c)

namespace World
variable {P Q : Probe L I (fun _ => ModO K N)} {x y : W.Val (fun _ => 𝓞 K)}
@[simp] theorem hasResidue_zero : W.HasResidue P 0 := by
  change W.Has P (fun _ _ => modO N 0)
  exact has_const ..

theorem HasResidue.sub (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x - y) := by
  simp only [HasResidue, Pi.sub_apply, map_sub]
  exact Has.sub hx hy

theorem HasResidue.smul (hx : W.HasResidue P x) (h : P.ScalarStable) (a : 𝓞 K) :
    W.HasResidue P (a • x) := by
  simp only [HasResidue, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (has_pull.mp (Has.mono hx (h (modO N a)))).2

theorem hasResidue_pointwise_sum {A : Type*} {x : A → (World.Val W (fun _ => 𝓞 K))} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) : W.HasResidue P (fun i w => ∑ a ∈ s, x a i w) := by
  simp only [HasResidue, map_sum]
  exact (has_sum h).congr (.of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply])

theorem hasResidue_mulVec {A B : Type*} [Fintype B] (hp : P.ScalarStable)
    (M : Matrix A B (𝓞 K)) (z : ∀ _ : ι, W.Ω → B → 𝓞 K) (a : A)
    (hz : ∀ b, M a b ≠ 0 → W.HasResidue P (fun i w => z i w b)) :
    W.HasResidue P (fun i w => (M *ᵥ z i w) a) := by
  refine hasResidue_pointwise_sum (x := fun b i w => M a b * z i w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasResidue_zero
  · exact (hz b h).smul hp _

theorem hasResidue_focus {P : Probe L J (fun _ => ModO K N)} (hle : J ≤ I) (ht : W.Typed J x) :
    W.HasResidue (P.focus I 0) x ↔ W.HasResidue P x := by
  have h := has_res (x := fun i w => modO N (x i w)) (P := P.focus I 0) hle
  rw [Probe.res_focus _ _ hle, and_iff_right (ht.map _)] at h
  exact h.symm

theorem HasTapMod.hasResidue {c : Cut} {d : ℝ} {m : ℕ} {P : Probe L c.J (fun _ => ModO K N)}
    (hx : W.HasTapMod c d m x) (hd : N ∣ m) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x := (hx.dvd hd).send_mod.mono (Probe.focus_mono c.le hp)

theorem HasTapMod.hasResidue_exact {c : Cut} {d : ℝ} {P : Probe L c.J (fun _ => ModO K N)}
    (hx : W.HasTapMod c d 0 x) (hp : P ≤ Probe.tap (up d)) : W.HasResidue (P.focus c.I 0) x :=
  hx.hasResidue (dvd_zero _) hp
end World
end OAI.NumberTheory.Beal.ProbeCalculus
