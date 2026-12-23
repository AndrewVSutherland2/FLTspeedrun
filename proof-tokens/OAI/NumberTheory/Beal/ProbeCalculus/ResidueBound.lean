-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Basic

noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Probe Cone Real NumberField
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
section
variable {«X» Y : ι → Type}
  [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i] {I «J» «W» a}

variable {b}
  {«Z» : ι → Type} [Q i Finite F «Z» i] [Q i Nonempty F «Z» i] {A} {g : Q i «Z» i → «X» i}

open Filter
/-- Upgrade ambient-sector floor to a ceiling. If an auxiliary
quotient of the signal is already read by a probe `Q` in the interval,
then the cost is reduced by the capacity of `Q`. -/
lemma Probe.mask_upgrade (h : «J» ≤ I) (hg : tail i «u» V A i Typed I <| g i)
    (hab : Local r «J» temp r a ≤ temp r b)
    (f : Q i «X» i →+ Y i) (hf : tail i «u» Function.Surjective <| f i)
    {«Q»: Probe L «J» Y}: tap a ≤ «Q» → «Q» ≤ tap b → (mask (I := I) «J» 0 b |>.read g: Read L A).UB
      ((mask (I := I) «J» 0 a).read g ⊔
       X Q.focus I 0 read μ i z f i <| g i z) ((tap b : Probe L «J» «X»).«cap» a - Q.cap a) := by
  intro h₀ h₁
  have hu := read_ub hg W mask «J» 0 b <| Q.pull a f |>.focus I 0
  rw [← cap_pull_of_surjective f «Q» h₀ hf, «cap», «cap», sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge <| pull_mono _ h₁ |>.trans <| sup_le_iff.mp (by rw [←
    pull_raise _ _ hab, pull_tap]) |>.1] at hu
  refine hu.mono le_rfl <| Read.le_iff.mpr μ «W» z J
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read <| by exact hg.mono μ i hi hi.post _]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  use ha, by
    apply World.has_sup.mpr ⟨hx, World.has_pull (f :=
        f).mpr mk (World.has_tap.mpr mk hx.typed ha.zero.map _) hy⟩ |>.mono
    rw [focus_le_iff h <| le_sup_of_le_right <| tap_le_pull _ _ _, res_sup _ _ h,
        res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
    intro «W» z hz
    obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
    exact World.has_pull.mpr mk h₁ World.has_pull.mp h₂ |>.2
end

variable {K} [Field K] [NumberField K]
  {c «Z»} [Finite «Z»] [Nonempty «Z»] {A} {g : «Z» → 𝓞 K} {a b «M» m}

open Module
lemma Probe.cap_modO I «M» [NeZero «M»] a b :
    (Probe.tap <| up b : Probe L I k ModO K «M»).«cap» F up a =
      Asymptotic.const «u» M M I.mass C b a (finrank ℚ K * log «M») := by
  rw [«cap», len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  grind

open Read (tapMod) in
/-- Cost to upgrade residue height, given auxiliary quotient precision. -/
lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : «M» ≠ 0) (hm : m ∣ «M») [NeZero m] {«Q» : Probe L c.J _} : Probe.tap F up a ≤ «Q» → «Q»
        ≤ Probe.tap F up b → (tapMod c b «M» g : Read L k A).UB
      (tapMod c a «M» g ⊔ X Q.focus c.I 0 read μ _ z modO m
          <| g z) C G Asymptotic.const «u» M M c.J.mass C b a (finrank ℚ K
          * log «M») w Q.cap up a :=
  by
  intro h₀ h₁
  let : NeZero «M» := .«mk» hM
  have hk (y : ModO K m) : «M» • y = 0
  obtain ⟨⟩ := hm
  simp_all
  let f := ModO.liftAdd V modO m toAddMonoidHom hk
  have hs : Function.Surjective f
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  use modO «M» x, ModO.liftAdd_modO ..
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    mask_upgrade  c.le
      (.of_forall k hg.post <| modO «M») (by simp_all)
      (k f) (by simp_all) h₀ h₁

namespace Read
/-- Cost of raising residue height when a coarser precision is supplied. -/
lemma tapMod_upgrade : A.Typed c.I g → a ≤ b → «M» ≠ 0 → m ∣ «M» → (tapMod c b «M» g :
    Read L k A).UB
      (tapMod c a «M» g ⊔ tapMod c b m g) G Asymptotic.const «u» M M c.J.mass C b a M G finrank ℚ
          K (log «M» - log m) :=
  by
  intro hg hab hM hm
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hM hm⟩
  rw [mul_sub _ <| log «M», mul_sub, map_sub, tapMod_ne_zero c b m, ← cap_modO c.J m]
  exact tapMod_upgrade_probe hg hab hM hm (Probe.tap_mono <| by simp_all) le_rfl

/-- Cost of raising residue height. -/
lemma tapMod_grow : A.Typed c.I g → a ≤ b → «M» ≠ 0 → (tapMod c b «M» g : Read L k A).UB
      (tapMod c a «M» g) G Asymptotic.const «u» M M c.J.mass C b a (finrank ℚ K * log «M») := by
  intro hg hab hM
  let : NeZero «M» := .«mk» hM
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl <| Probe.tap_mono <| by simp
    [hab]
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  assumption
