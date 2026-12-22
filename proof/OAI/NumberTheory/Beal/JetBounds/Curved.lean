module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.Strip

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

section

open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}

namespace ProbeCalculus.BProbe

/-- Closed under pull by arbitrary sequences of scalars. -/
def Stable (P : BProbe L I X) : Prop := ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P

theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))

theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) : (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)

theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) : (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le

theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le

end ProbeCalculus.BProbe

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by simpa using C.add 0 0

omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl

/-- Pull by a coefficient. -/
def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)

theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q := pull_mono _ h

theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P := h _

theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable := h.pull_mul _

@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ := pull_bot _

theorem star_sup (a : R) (P Q : BProbe L I X) : C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..

theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) := pull_finset_sup ..

theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) : (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..

@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]

theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply, h, mul_assoc]

theorem star_swap (a b : R) (P : BProbe L I X) : C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]

theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _

theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]

theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)

theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]

@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ := C.star_zero_of P C.zero

theorem star_add (a b : R) (P : BProbe L I X) : C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le _ _ _)
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]

theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add _ _ _).trans (sup_le_sup le_rfl ih)

theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum _ _ _).trans (Finset.sup_le fun i hi => (h i hi).le)

theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))

/-! ## Kernel -/

/-- Largest subprobe killed by a coefficient. -/
def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff _ _ _ le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le _ _ _)⟩

theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) := World.has_transfer

theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff _ _ _ le_rfl

theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P := (C.le_ker.mp le_rfl).1

@[simp] theorem kill_ker (a : R) (P : BProbe L I X) : C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2

theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le _ _).trans h, C.kill_ker ..⟩

theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) : C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker ..⟩)

theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le _ _, C.kill_dvd (C.kill_ker ..) hd⟩

/-! ## Loss -/

def loss (a : R) (P : BProbe L I X) : ℝ := P.cap - (C.star a P).cap

theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm

theorem cap_ker (a : R) (P : BProbe L I X) : (C.ker a P).cap = C.loss a P := by
  rw [loss, ← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer _ _ le_rfl

theorem cap_add (a : R) (P : BProbe L I X) : (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]

/-- Adding the whole kernel leaves only the image to be counted separately. -/
theorem cap_ker_sup {A : BProbe L I X} (he : A = C.ker a P) (h : Q ≤ P) :
    (A ⊔ Q).cap = (C.star a Q).cap + A.cap := by
  rw [he, ← C.cap_add a, C.ker_interval le_sup_left (sup_le (C.ker_le _ _) h),
    C.star_sup, C.kill_ker, bot_sup_eq]

@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]

theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]

theorem loss_eq_defect (a : R) (h : P.Stable) : C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm

theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]

theorem loss_mul (h : P.Stable) (a b : R) : C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))

theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]

theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) : C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)

theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X) (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)

/-! ## Full rank -/

/-- A nilpotent attaining full rank (morally, with all Jordan blocks
of maximal size). -/
structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P

namespace Full

variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h

theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))

theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]

/-- A single layer lies in the image, so the losses of its factors add. -/
theorem loss_mul_eq_of_dvd (hn : 2 ≤ n) (hd : a*b ∣ x) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  apply C.loss_mul_of_le h.stable
  refine (C.ker_dvd (dvd_of_mul_left_dvd hd) _).trans ?_
  rw [← pow_one x, h.ker_pow (one_le_two.trans hn)]
  exact C.star_anti h.stable ((dvd_of_mul_right_dvd hd).trans
    (dvd_pow_self x (Nat.ne_of_gt (Nat.le_sub_one_of_lt hn))))

theorem loss_prod_eq_of_dvd (hn : 2 ≤ n) (s : Finset κ) (f : κ → R) (hd : (∏ i ∈ s, f i) ∣ x) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hn hd, ih (dvd_of_mul_left_dvd hd)]

/-- Additivity for one layer suffices at every depth. The two power
loss bounds sum to the exact loss of the product. -/
theorem ker_factor (hn : 2 ≤ n) (hi : i ≤ n) (he : b*a = x) :
    C.ker (a^i) P = C.star (x^(n-i)*b^i) P := by
  rw [star_mul, ← h.ker_pow hi]
  symm
  refine eq_of_cap_le (C.le_ker.mpr
    ⟨(C.star_mono _ (C.ker_le _ _)).trans (C.star_le h.stable _), ?_⟩) ?_
  · rw [← star_mul, ← mul_pow, he, kill_ker]
  have loss := h.loss_mul_eq_of_dvd hn (dvd_of_eq he)
  rw [he] at loss
  rw [cap_ker, cap_star, cap_ker, le_sub_iff_add_le', h.loss_pow_eq hi, loss, mul_add]
  exact add_le_add ((pull_loss_mono _ (C.ker_le _ _)).trans (C.loss_pow h.stable ..))
    (C.loss_pow h.stable ..)

end Full

end Jets.Coeff

end

open ProbeCalculus Cone Profile Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X Y Z : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

/-- Reading a bounded probe on an atomic alphabet. -/
def read (P : BProbe L I X) (g : ∀ i, Z i → X i) : Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} : ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom

theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed

theorem cost_read_id (P : BProbe L I X) : (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using (scale_defect P ⊥).symm

theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]

variable (g : ∀ i, Z i → X i)

theorem read_bot : (⊥ : BProbe L I X).read g = ⊥ := by
  rw [read, raw_bot, Probe.read_tap atom_typed, Read.tap_zero]

theorem cost_read_sub (P Q : BProbe L I X) :
    (P.read g).cost - (Q.read g).cost ≤ scale u I (P.defect Q) := by
  rw [sub_le_iff_le_add', scale_defect]
  exact (Probe.read_ub atom_typed ..).cost

theorem cost_read_le (P : BProbe L I X) : (P.read g).cost ≤ scale u I P.cap := by
  simpa only [read_bot, Read.cost_bot, sub_zero, defect_bot] using cost_read_sub g P ⊥

theorem cost_read_eq_of_le {P Q : BProbe L I X} (h : P ≤ Q)
    (he : (Q.read g).cost = scale u I Q.cap) : (P.read g).cost = scale u I P.cap :=
  (cost_read_le ..).antisymm (by
    simpa only [he, defect_of_ge h, map_sub, sub_le_sub_iff_left] using cost_read_sub g Q P)

end ProbeCalculus.BProbe

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

namespace Curved

variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}

theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _

/-- Read cost saturation extends from tiny rectangles. -/
theorem cost_sat {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    (h : Curved P) (c : ℝ) (y : ∀ i, Z i → X i) (hE : 0 < E)
    (upper : ∀ g, ((P g).read y).cost ≤ scale u I (c * g.area))
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      scale u I (c * g.area) ≤ ((P g).read y).cost)
    (hs : g.Simple) : ((P g).read y).cost = scale u I (c * g.area) := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! lt
  exact lt_irrefl _ <| calc
    scale u I (c * k.area) ≤ ((P k).read y).cost := lower k hd hf hl
    _ ≤ (1-t) • ((P f).read y).cost + t • ((P g).read y).cost := (h hc y).cost hc.1
    _ < (1-t) • scale u I (c * f.area) + t • scale u I (c * g.area) :=
      add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (upper f) (sub_nonneg.mpr hc.1.2))
        (smul_lt_smul_of_pos_left lt ht)
    _ = _ := by
      rw [← map_smul, ← map_smul, ← map_add, hc.area, smul_eq_mul, smul_eq_mul]
      rw [mul_left_comm _ c, mul_left_comm t c, mul_add c]

end Curved

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  rw [mul_comm t, mul_assoc, mul_assoc, mul_left_comm]

namespace Frame

variable (I)

theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g

@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]

theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g := T.sup_F I (fun _ _ => rfl)

theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X} (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add, add_eq_left] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]

/-- Saturation on tiny rectangles covering a period suffices. First
interpolate on one period, then sum over disjoint periods. -/
theorem saturation {A : Strip b → BProbe L I T.X} (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (motive := fun f => (A f).cap = c * f.area) ?_ ?_ g
  · intro f hs
    apply scale_inj u I
    rw [← cost_read_id]
    refine curved.cost_sat c _ hE ?_ ?_ hs
    · intro f
      simpa only [cost_read_id, scale_le] using upper f
    · intro f D t hd hf hl
      simpa only [cost_read_id, scale_le] using lower f hd hf hl
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]

theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    b.pos
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf _ => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf)) g

theorem F_cool (g : Strip b) (ht : 0 ≤ t) : (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)

theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0) (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)

/-- Literal map (additively). -/
def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i := (T.literal i).toAddMonoidHom

variable {I}

theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]

end Frame
end Jets

end OAI.NumberTheory.Beal
