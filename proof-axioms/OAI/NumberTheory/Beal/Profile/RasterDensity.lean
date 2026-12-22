module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.RasterExpression
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G

open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}

section

local notation "Q" => q L I S
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

lemma bend_line : bend b k (line a h s) = line b a k ⊔ line b h (s + k) := by
  funext r
  rw [Pi.sup_apply]
  dsimp only [line, bend]
  rw [← max_sub_sub_right, sub_sub, add_div]
  exact sup_sup_distrib_left _ _ _

lemma eventual_cost_bend (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) (hg : Radial a g) (hk : 0 ≤ k) :
    ∀ᶠ b in atBot, cost μ (bend b k f) (bend b k g) = cost μ f g := by
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  filter_upwards [eventually_le_atBot (a - k / l)] with b hb
  refine cost_congr _ fun r hr => ?_
  dsimp only [bend]
  rcases lt_or_ge r l with h | h
  · obtain ⟨hf', hg'⟩ := he ⟨hr, h⟩
    rw [hf', hg', sub_self, sub_self]
  · have hd : k / r ≤ k / l := div_le_div_of_nonneg_left hk hl h
    rw [max_eq_right (hb.trans (sub_le_sub (hf.le hr) hd)),
      max_eq_right (hb.trans (sub_le_sub (hg.le hr) hd)), sub_sub_sub_cancel_right]

/-- Any radial profile fits under a line of any given slope. -/
lemma exists_majorant (hf : Radial a f) (hs : 0 ≤ s) : ∃ h, ∀ r, 0 < r → f r ≤ line a h s r := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  refine ⟨M + s / l, fun r hr => ?_⟩
  rcases lt_or_ge r l with h | h
  · rw [he r hr h]
    exact le_max_left ..
  · exact le_max_of_le_right <| le_sub_iff_add_le.mpr
      (add_le_add (hM r hr) (div_le_div_of_nonneg_left hs hl h))

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) (h s : ℝ) (c : B) (k b : ℝ) : Prop :=
  ∃ X,
    Q b a 0 ≤ X ∧
    X ≤ Q b a 0 ⊔ Q b h s ∧
    X ⊔ Probe.tap (up a) = P ∧
    Rep b (bend b k f) (X.pull (up b) (sc L S c))

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure Cert (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  test : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
    ∀ᶠ b in atBot, Test a f P h s c k b

/-- Open the parameters of a certificate or a pair of compatible certificates. -/
private lemma use_parameters {T : ℝ → ℝ → B → ℝ → Prop} {M : Prop}
    (ht : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧ T h s c k)
    (next : ∀ h s c k, 0 < s → Score L c k → 0 < k → T h s c k → M) : M := by
  obtain ⟨h, s, c, k, hs, hc, hk, ht⟩ := ht
  exact next h s c k hs hc hk ht

/-- Work directly with a probe realizing a test inside its prescribed interval. -/
private lemma Test.use_probe {M : Prop} (ht : Test a f P h s c k b)
    (next : ∀ X, Q b a 0 ≤ X → X ≤ Q b a 0 ⊔ Q b h s → X ⊔ Probe.tap (up a) = P →
      Rep b (bend b k f) (X.pull (up b) (sc L S c)) → M) : M := by
  obtain ⟨X, xl, xu, xa, xp⟩ := ht
  exact next X xl xu xa xp

variable [Bose]

/-- At the low floor, the zero-score query has the same effect
on the interval length as the tap at `a`. Approximate the former
from below by small positive scores. -/
lemma gap (hb : b ≤ a) (hs : 0 < s) :
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len = (Q a h s).cap (up a) := by
  rw [sup_comm, ← Probe.defect, ← q_floor hs.le hb, Probe.cap, ← Probe.defect]
  apply le_antisymm _ (Probe.defect_mono le_rfl (q_le_tap le_rfl hb le_rfl))
  rw [defect_q_tap hs hb]
  have ht : Tendsto (fun t => cost ν (line b h s) (line b a t)) (𝓝[>] (0 : ℝ))
      (𝓝 (cost ν (line b h s) (fun _ => a))) := by
    apply tendsto_cost _ (radial_line hs)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(radial_line ht).measurable, fun _ _ => le_max_left ..⟩
    · intro r _
      apply Tendsto.max _ tendsto_const_nhds
      apply Tendsto.const_sub
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [line, bend, hb] using
        tendsto_const_nhds (x := b) |>.max (((@tendsto_id ℝ (𝓝 0)).div_const r).const_sub a)
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  exact le_trans (Probe.defect_mono le_rfl (q_mono le_rfl le_rfl ht.le))
    ((Rep.atom hs).defect (Rep.atom ht)).le

/-! ### The two intervals -/

lemma lower_pull (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (fun _ => a)) ((Q b a 0).pull (up b) (sc L S c)) := by
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk

lemma upper_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (line a h s)) ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)) := by
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact (lower_pull hc hk).sup (.atom (add_pos hs hk))

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect (hf : Radial a f) (hg : Radial a g)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot, ∀ {P R : L.Screen I S},
      Test a f P h s c k b → Test a g R h s c k b → P.defect R = C (cost ν f g) := by
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend ν (radial_line (a := a) (b := h) hs) (.const _) hk.le,
    eventual_cost_bend ν hf hg hk.le] with b hb hline he
  intro P R hP hR
  refine hP.use_probe fun X xl xu xa xp => ?_
  refine hR.use_probe fun Y yl yu ya yp => ?_
  subst P R
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ ?_ xl xu yl yu,
    ← Probe.defect_pull_interval (a := up b) (sc L S c) _ _ ?_ xl xu yl yu, xp.defect yp, he]
  · rw [← Probe.defect_of_ge (Probe.pull_mono _ le_sup_left),
      (upper_pull hs hc hk).defect (lower_pull hc hk), hline, gap hb hs, cap_q hs]
  · rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
      q_eq_tap le_rfl le_rfl, sup_eq_right.mpr (tap_le_q hs.le), Probe.cap]

lemma Test.expand (hf : Test a f P h s c k b) (hc : Score L c k)
    {d : B} {j t h' : ℝ} (hd : Score L d j) (hh : h ≤ h') (ht : 0 < t) (hs : t ≤ s) :
    Test a f P h' t (c * d) (k + j) b := by
  refine hf.use_probe fun X xl xu xa xp => ?_
  refine ⟨X, xl, xu.trans (sup_le_sup le_rfl (q_mono hh ht.le hs)), xa, ?_⟩
  rw [← pull_sc_mul hc hd]
  exact (xp.pull le_rfl hd).congr fun _ => bend_bend le_rfl hd.nonneg

lemma Cert.common (hf : Cert a f P) (hg : Cert a g R) :
    ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
      ∀ᶠ b in atBot, Test a f P h s c k b ∧ Test a g R h s c k b := by
  refine use_parameters hf.test fun h s c k hs hc hk hf => ?_
  refine use_parameters hg.test fun h' t d j ht hd hj hg => ?_
  refine ⟨max h h', _, _, _, lt_min hs ht, hc.mul hd, add_pos hk hj, ?_⟩
  filter_upwards [hf, hg] with b hf hg
  refine ⟨hf.expand hc hd (le_max_left ..) (lt_min hs ht) (min_le_left ..), ?_⟩
  rw [mul_comm, add_comm]
  exact hg.expand hd hc (le_max_right ..) (lt_min hs ht) (min_le_right ..)

lemma Cert.defect (hf : Cert a f P) (hg : Cert a g R) : P.defect R = C (cost ν f g) := by
  refine use_parameters (hf.common hg) fun h s c k hs hc hk he => ?_
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    (eventual_test_defect (h := h) (I := I) (S := S) hf.radial hg.radial hs hc hk)).exists
  exact hd hx hy

lemma Cert.sup (hf : Cert a f P) (hg : Cert a g R) : Cert a (f ⊔ g) (P ⊔ R) := by
  refine use_parameters (hf.common hg) fun h s c k hs hc hk he => ?_
  refine ⟨hf.radial.sup hg.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  intro b h
  refine h.1.use_probe fun X xl xu xa xp => ?_
  refine h.2.use_probe fun Y _ yu ya yp => ?_
  refine ⟨X ⊔ Y, xl.trans le_sup_left, sup_le xu yu, ?_, ?_⟩
  · rw [← xa, ← ya, sup_sup_sup_comm, sup_idem]
  · simpa [Probe.pull_sup, bend_sup] using xp.sup yp

/-! ### Producing certificates by inverting pull -/

lemma exists_test (hf : Radial a f) (hh : ∀ r, 0 < r → f r ≤ line a h s r)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) (hrep : ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Test a f P h s c k b := by
  obtain ⟨Y, hy⟩ := hrep
  obtain ⟨X, xl, xu, xp⟩ := Probe.exists_pull_interval (sc L S c)
    (Q b a 0) (Q b a 0 ⊔ Q b h s) le_sup_left
    ((lower_pull hc hk).le hy (fun _ hr =>
      max_le_max_left _ (sub_le_sub_right (hf.le hr) _)))
    (hy.le (upper_pull hs hc hk) (fun r hr =>
      max_le_max_left _ (sub_le_sub_right (hh r hr) _)))
  exact ⟨_, X, xl, xu, rfl, xp.symm ▸ hy⟩

/-- To represent a (possibly nonmonotone) profile, it's enough that
it is representable by expressions after bending. -/
lemma exists_cert (hf : Radial a f) (hk : 0 < k)
    (hrep : ∀ b, ∃ Y : L.Screen I S, Rep b (bend b k f) Y) : ∃ P : L.Screen I S, Cert a f P := by
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := exists_majorant hf zero_le_one
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := ((eventually_le_atBot a).and
    (eventual_test_defect (h := h) (I := I) (S := S) hf hf one_pos hc hk)).exists
  obtain ⟨P, hp⟩ := exists_test hf hh one_pos hc hk (hrep b)
  refine ⟨P, hf, h, 1, c, k, one_pos, hc, hk, ?_⟩
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨R, hr⟩ := exists_test hf hh one_pos hc hk (hrep b')
  have hr' : Test a f R h 1 c k b := by
    refine hr.use_probe fun X xl xu xa xp => ?_
    refine ⟨X ⊔ Probe.tap (up b), ?_, ?_, ?_, ?_⟩
    · rw [← q_floor le_rfl hb']
      exact sup_le_sup xl le_rfl
    · rw [← q_floor le_rfl hb', ← q_floor zero_le_one hb']
      exact sup_le (xu.trans (sup_le_sup le_sup_left le_sup_left)) (le_sup_right.trans le_sup_right)
    · rw [sup_assoc, sup_eq_right.mpr (Probe.tap_mono (up_le hb)), xa]
    · rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb']
      refine (xp.raise hb').congr fun r _ => ?_
      simp only [bend, ← max_assoc, max_eq_left hb']
  have : P = R := le_antisymm (by simpa using huniq hp hr') (by simpa using huniq hr' hp)
  rwa [this]

lemma Cert.line (hs : 0 < s) : Cert a (G.line a h s) (Q a h s) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨radial_line hs, h, s, c, 1, hs, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, ?_, upper_pull hs hc one_pos⟩
  rw [sup_comm (Q b a 0), sup_assoc, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl), q_floor hs.le hb]

lemma Cert.const : Cert a (fun _ => a) (Probe.tap (up a) : L.Screen I S) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨.const _, a, 1, c, 1, one_pos, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
    lower_pull hc one_pos⟩

/-! ### Stability -/

lemma Cert.res (hf : Cert a f P) (hj : J ≤ I) : Cert a f (P.res J) := by
  refine use_parameters hf.test fun h s c k hs hc hk he => ?_
  refine ⟨hf.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  intro b h
  refine h.use_probe fun X xl xu xa xp => ?_
  refine ⟨X.res J, ?_, ?_, ?_, ?_⟩
  · simpa [← res_q le_rfl hj] using Probe.res_mono hj xl
  · simpa [← res_q le_rfl hj, ← res_q hs.le hj, ← Probe.res_sup _ _ hj] using Probe.res_mono hj xu
  · rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  · simpa [← Probe.res_pull _ _ _ hj] using xp.res hj

lemma Test.shift (hf : Test a f P h s c k b) (hs : 0 < s) (t : ℝ) :
    Test (a + t) (fun r => f r + t) (P.shift (up t)) (h + t) s c k (b + t) := by
  refine hf.use_probe fun X xl xu xa xp => ?_
  refine ⟨X.shift (up t), ?_, ?_, ?_, ?_⟩
  · rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  · rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  · rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  · simpa [up_add, ← Probe.shift_pull, bend_shift] using xp.shift t

lemma Cert.shift (hf : Cert a f P) (t : ℝ) : Cert (a + t) (fun r => f r + t) (P.shift (up t)) := by
  refine use_parameters hf.test fun h s c k hs hc hk he => ?_
  refine ⟨hf.radial.shift t, h + t, s, c, k, hs, hc, hk, ?_⟩
  have ht : Tendsto (fun b => b - t) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually he] with b hb
  simpa only [sub_add_cancel] using hb.shift hs t

lemma Cert.pull (hf : Cert a f P)
    {a' : ℝ} (ha : a ≤ a') {d : B} (hd : Score L d t) :
    Cert a' (bend a' t f) (P.pull (up a') (sc L S d)) := by
  refine use_parameters hf.test fun h s c k hs hc hk he => ?_
  refine ⟨radial_bend hf.radial ha hd.nonneg, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he, eventually_le_atBot a']
  intro b h hb
  refine h.use_probe fun X _ xu xa xp => ?_
  refine ⟨Q b a' 0 ⊔ X.pull (up b) (sc L S d), le_sup_left, ?_, ?_, ?_⟩
  · apply sup_le le_sup_left
    apply (Probe.pull_mono _ xu).trans
    rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
    exact sup_le_sup
      (q_mono ha le_rfl (le_add_of_nonneg_right hd.nonneg))
      (q_mono le_rfl hs.le (le_add_of_nonneg_right hd.nonneg))
  · rw [sup_comm (Q b a' 0), sup_assoc,
      sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
      ← xa, pull_sc_sup_tap ha, ← pull_sc_raise hb]
  · rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm d c, ← pull_sc_mul hc hd]
    refine ((lower_pull hc hk).sup (xp.pull le_rfl hd)).congr fun r hr => ?_
    rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr, add_comm k t]
    -- Subtract the common tilt from both branches before taking the maximum.
    simp only [bend, add_div, ← max_sub_sub_right, sub_sub]
    exact (sup_sup_distrib_left _ _ _).symm

end

local notation "ν" => L.μShape I S 1

section
variable (μ : Measure ℝ) [Spectrum μ] {ε : ℝ}

/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma approx_of_countable (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ) (hg : ∀ i, Radial a (g i) ∧ p (g i))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r) (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  classical
  let j (s : Finset α) := (insert (Classical.arbitrary α) s).sup' (Finset.insert_nonempty ..) g
  have hj (s) : Radial a (j s) ∧ p (j s) :=
    Finset.sup'_induction (p := fun x => Radial a x ∧ p x) _ g
      (fun _ hx _ hy => ⟨hx.1.sup hy.1, hsup hx.1 hy.1 hx.2 hy.2⟩) (fun i _ => hg i)
  have ht : Tendsto (fun n => cost μ f (j n)) atTop (𝓝 0) := by
    rw [← cost_self μ f]
    refine tendsto_cost μ hf
      (Eventually.of_forall fun n => ⟨(hj n).1.measurable, fun _ hr => (hj n).1.le hr⟩)
      (fun r hr => ?_)
    rw [sub_self, max_self, tendsto_order]
    refine ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_right ..), fun δ hδ => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_self (f r) hδ)
    have hx : ∀ᶠ n in atTop, t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall fun n => h.trans ((hj n).1.le hr)
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        filter_upwards [eventually_ge_atTop ({i} : Finset α)] with s hs
        exact hi.trans
          (Finset.le_sup' g (Finset.mem_insert_of_mem (hs (Finset.mem_singleton_self _))) r)
    exact hx.mono fun _ hn => max_lt (sub_lt_comm.mpr (ht.trans_le hn)) hδ
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, (hj n).1, (hj n).2, hn⟩

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma approx_of_local (hf : Radial a f) (p : (ℝ → ℝ) → Prop) (hc : p (fun _ => a))
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r →
      ∃ g, Radial a g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x)
    (hε : 0 < ε) : ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  let s := {x : ℝ × ℝ | 0 < x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let V (g : {g // Radial a g ∧ p g}) := interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty {g // Radial a g ∧ p g} := ⟨_, .const _, hc⟩
  have hcov : s ⊆ ⋃ g, V g := by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t (ha.trans ht) ht'
    refine mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually (ge_mem_nhds ht)] with y h k
    exact k.trans h
  obtain ⟨g, hg⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    V (fun _ => isOpen_interior) hcov
  refine approx_of_countable μ hf p hsup (fun n => (g n).val) (fun n => (g n).property) ?_ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
  have hx := interior_subset hn
  exact ⟨n, hx⟩

/-- A lower semicontinuous majorant by countably many level sets. -/
private lemma level_lsc (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0) (hf : AEMeasurable f μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ g : ℝ → ℝ≥0∞, (∀ x, (f x : ℝ≥0∞) < g x) ∧ LowerSemicontinuous g ∧
      ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x ∂μ + ε := by
  obtain ⟨δ, h0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, ENNReal.one_ne_top⟩) hε
  obtain ⟨η, hη, hs⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  let A (k : ℕ) : Set ℝ := {x | ((k + 1 : ℕ) : ℝ≥0) ≤ f x / δ}
  choose U hU ho hm using fun k => (A k).exists_isOpen_le_add μ (hη k).ne'
  have hA (k) : AEMeasurable ((A k).indicator (1 : ℝ → ℝ≥0∞)) μ :=
    aemeasurable_one.indicator₀ (nullMeasurableSet_le aemeasurable_const (hf.div_const δ))
  have hm' (k x) : x ∈ A k ↔ k < ⌊f x / δ⌋₊ :=
    (Nat.le_floor_iff' (a := f x / δ) k.succ_ne_zero).symm
  have hN (x) : ∑' k, (A k).indicator (1 : ℝ → ℝ≥0∞) x = (⌊f x / δ⌋₊ : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range ⌊f x / δ⌋₊) fun k hk => indicator_of_notMem
      (fun h => hk (Finset.mem_range.2 ((hm' k x).1 h))) _,
      Finset.sum_congr rfl fun k hk => indicator_of_mem ((hm' k x).2 (Finset.mem_range.1 hk)) _]
    simp
  refine ⟨fun x => δ * (1 + ∑' k, (U k).indicator 1 x), fun x => ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_right (add_le_add_right ((hN x).symm.trans_le
      (ENNReal.tsum_le_tsum fun k =>
        indicator_le_indicator_of_subset (hU k) (fun _ => zero_le) x)) 1)
      (δ : ℝ≥0∞))
    have := (div_lt_iff₀' h0).1 (Nat.lt_floor_add_one (f x / δ))
    rw [add_comm]
    exact_mod_cast this
  · exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      (lowerSemicontinuous_const.add (lowerSemicontinuous_tsum fun k =>
        (ho k).lowerSemicontinuous_indicator zero_le_one)) fun x y h => mul_le_mul_right h _
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
      lintegral_one, lintegral_tsum fun k =>
        (measurable_one.indicator (ho k).measurableSet).aemeasurable]
    simp only [lintegral_indicator_one (ho _).measurableSet]
    have h1 : ∑' k, μ (U k) ≤ ∑' k, μ (A k) + 1 :=
      (ENNReal.tsum_le_tsum hm).trans (ENNReal.tsum_add.trans_le (add_le_add_right hs.le _))
    have h2 : δ * ∑' k, μ (A k) ≤ ∫⁻ x, f x ∂μ := by
      have : ∑' k, μ (A k) = ∫⁻ x, (⌊f x / δ⌋₊ : ℝ≥0∞) ∂μ := by
        simp only [← hN]
        rw [lintegral_tsum hA]
        exact tsum_congr fun k => (lintegral_indicator_one₀
          (nullMeasurableSet_le aemeasurable_const (hf.div_const δ))).symm
      rw [this, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun x => ?_
      have := (le_div_iff₀' h0).1 (Nat.floor_le (zero_le (a := f x / δ)))
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 this
    calc _ ≤ (δ : ℝ≥0∞) * (μ univ + (∑' k, μ (A k) + 1)) := by gcongr
      _ = δ * ∑' k, μ (A k) + δ * (μ univ + 1) := by rw [← mul_add, add_left_comm]
      _ ≤ _ := add_le_add h2 hδ.le

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma exists_lsc (hf : Radial a f) (hε : 0 < ε) :
    ∃ g, Radial a g ∧ LowerSemicontinuous g ∧
      (∀ r, 0 < r → f r ≤ g r) ∧ cost μ g f ≤ ε := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict (Ioi l)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ioi_subset_Ici_self).trans_lt (Spectrum.tail _ hl)).ne
  have int (j) (hj : Radial a j) : Integrable j ρ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_base μ hj).mono_measure (show ρ ≤ μ from Measure.restrict_le_self)).add
        (integrable_const a)
  have fm : AEMeasurable (fun r => (f r - a).toNNReal) ρ :=
    ((int _ hf).1.aemeasurable.sub_const a).real_toNNReal
  obtain ⟨F, hF, hFl, hFε⟩ := level_lsc ρ
    (fun r => (f r - a).toNNReal) fm (ENNReal.ofReal_pos.2 hε).ne'
  let k (x : ℝ≥0∞) : ℝ := (min x (M - a).toNNReal).toReal + a
  have hk : Continuous k := (ENNReal.continuousOn_toReal.comp_continuous
    (continuous_id.min continuous_const) fun _ => (min_le_right _ _).trans_lt
      ENNReal.coe_lt_top |>.ne).add_const a
  have km : Monotone k := fun x y h => add_le_add_left (ENNReal.toReal_mono
    ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne (min_le_min_right _ h)) a
  let g (r : ℝ) := k ((Ioi l).indicator F r)
  have ga (r) : a ≤ g r := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hg0 {r} (hr : ¬ l < r) : g r = a := by
    simp only [g, k, indicator_of_notMem (show r ∉ Ioi l from hr), zero_min, ENNReal.toReal_zero,
      zero_add]
  have hgf (r : ℝ) (hr : 0 < r) : f r ≤ g r := by
    by_cases h : l < r
    · refine sub_le_iff_le_add.1 ?_
      rw [indicator_of_mem (show r ∈ Ioi l from h)]
      exact (Real.le_coe_toNNReal _).trans (ENNReal.toReal_mono (a := (f r - a).toNNReal)
        ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne (le_min (hF r).le
          (ENNReal.coe_le_coe.2 (Real.toNNReal_mono (sub_le_sub_right (hM r hr) a)))))
    · exact le_of_eq ((he r hr ((not_lt.mp h).trans_lt hl')).trans (hg0 h).symm)
  have hgl : LowerSemicontinuous g := hk.comp_lowerSemicontinuous (fun r t ht => by
    change t < (Ioi l).indicator F r at ht
    by_cases h : l < r
    · rw [indicator_of_mem (show r ∈ Ioi l from h)] at ht
      filter_upwards [hFl r _ ht, lt_mem_nhds h] with x hx kx
      exact hx.trans_eq (indicator_of_mem (show x ∈ Ioi l from kx) F).symm
    · rw [indicator_of_notMem (show r ∉ Ioi l from h)] at ht
      exact absurd ht not_lt_zero) km
  have hg : Radial a g := by
    refine ⟨hgl.measurable, fun r _ => ga r, ⟨M, fun r hr => ?_⟩, ?_⟩
    · refine le_sub_iff_add_le.1 ((ENNReal.toReal_mono ENNReal.coe_ne_top
        (min_le_right _ _)).trans_eq
        (Real.coe_toNNReal _ (sub_nonneg.2 ((hf.le hr).trans (hM r hr)))))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hl)]
      exact fun r hr => hg0 (not_lt.mpr hr)
  refine ⟨g, hg, hgl, hgf, ?_⟩
  rw [cost_of_ge μ hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi l)]
  · have hfa := (int _ hf).sub (integrable_const a)
    have h0 : ∀ᵐ r ∂ρ, 0 ≤ f r - a := (ae_restrict_mem measurableSet_Ioi).mono
      fun r hr => sub_nonneg.2 (hf.le (hl.trans hr))
    have hp : ∫⁻ r, ((f r - a).toNNReal : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ r, f r - a ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hfa h0).symm
    rw [hp, ← ENNReal.ofReal_add (integral_nonneg_of_ae h0) hε.le] at hFε
    have hga : ∫ r, g r - a ∂ρ ≤ ∫ r, f r - a ∂ρ + ε := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun r => sub_nonneg.2 (ga r))
        ((int _ hg).sub (integrable_const a)).1]
      refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg_of_ae h0) hε.le)
        ((lintegral_mono fun r => ?_).trans hFε)
      rw [show g r - a = _ from add_sub_cancel_right _ _]
      exact ENNReal.ofReal_toReal_le.trans ((min_le_left _ _).trans (indicator_le_self _ _ r))
    have := integral_sub ((int _ hg).sub (integrable_const a)) hfa
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at this
    exact this.trans_le (sub_le_iff_le_add'.2 hga)
  · refine Spectrum.positive.mono fun r hr hlo => ?_
    rw [hg0 hlo, he r hr ((not_lt.mp hlo).trans_lt hl'), sub_self]

end

lemma radial_tent (hs : 0 < s) : Radial a (line a b s ⊓ line a h (-s)) := by
  apply (radial_line hs).of_le
  · simp only [Pi.inf_def, line, bend]
    fun_prop
  · exact fun _ _ => le_min (le_max_left ..) (le_max_left ..)
  · exact fun _ _ => min_le_left ..

variable [Bose]

/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent (hs : 0 < s) : ∃ P : L.Screen I S, Cert a (line a b s ⊓ line a h (-s)) P := by
  obtain ⟨k, hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert ?_ hk' ?_
  · exact radial_tent hs
  · intro d
    have be : ∀ f g, bend d k (f ⊓ g) = bend d k f ⊓ bend d k g := by
      intro f g
      funext r
      simp only [bend, Pi.inf_apply, ← min_sub_sub_right, max_min_distrib_left]
    rw [be, bend_line, bend_line]
    exact ⟨_, ((Rep.atom hk').sup (.atom (add_pos hs hk'))).inf
      ((Rep.atom hk').sup (.atom (show 0 < -s + k by rw [neg_add_eq_sub]; exact sub_pos.mpr hk)))⟩

omit [Bose] in
lemma local_tent (hf : Radial a f) (hf' : LowerSemicontinuous f)
    {r : ℝ} (hr : 0 < r) (ha : a < t) (ht : t < f r) :
    ∃ j, (∃ b h s, 0 < s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (∀ x, 0 < x → j x ≤ f x) ∧
      ∀ᶠ x in 𝓝 r, t ≤ j x := by
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (hi.eventually (hf' r _ hh'))
  let s := (h - a) / δ
  have hs : 0 < s := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j (x : ℝ) := max a (h - s * |x⁻¹ - r⁻¹|)
  refine ⟨j, ?_, ?_, ?_⟩
  · have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s) := by
      funext x
      simp only [j, line, bend, Pi.inf_apply]
      rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
        ← min_sub_sub_left, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
    exact ⟨_, _, _, hs, he⟩
  · intro x hx
    refine max_le (hf.le hx) ?_
    rcases lt_or_ge |x⁻¹ - r⁻¹| δ with hd' | hd'
    · have hhx : h < f x := by simpa using hf' (y := x⁻¹) (by rwa [Real.dist_eq])
      exact (sub_le_self _ (mul_nonneg hs.le (abs_nonneg _))).trans hhx.le
    · have he : s * δ = h - a := div_mul_cancel₀ _ hd.ne'
      exact (sub_le_comm.mpr (he.ge.trans (mul_le_mul_of_nonneg_left hd' hs.le))).trans (hf.le hx)
  · have hj : ContinuousAt j r := by unfold j; fun_prop (disch := exact hr.ne')
    exact hj.tendsto.eventually (le_mem_nhds (by simp [j, hh]))

lemma cert_dense (hf : Radial a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, (∃ P : L.Screen I S, Cert a j P) ∧
      cost ν f j ≤ ε ∧ cost ν j f ≤ ε := by
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc ν hf hε
  let p j := (∃ P : L.Screen I S, Cert a j P) ∧ ∀ r, 0 < r → j r ≤ g r
  have hp : ∃ j, Radial a j ∧ p j ∧ cost ν f j ≤ ε := by
    refine approx_of_local _ hf p ⟨⟨_, .const⟩, fun _ hr => hg.le hr⟩ ?_ ?_ hε
    · rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, k⟩
      exact ⟨⟨_, c.sup d⟩, fun _ hr => max_le (h _ hr) (k _ hr)⟩
    · intro r hr t ha ht
      obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, k⟩ := local_tent hg hg' hr ha (ht.trans_le (hgf _ hr))
      exact ⟨_, radial_tent hs, ⟨cert_tent hs, h⟩, k⟩
  obtain ⟨j, hj, ⟨c, h⟩, k⟩ := hp
  refine ⟨_, c, k, (cost_triangle ν hj hg hf).trans ?_⟩
  rwa [cost_of_le _ h, zero_add]

end OAI.NumberTheory.Beal.LocalModel.G
