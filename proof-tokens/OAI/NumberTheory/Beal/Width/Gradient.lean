-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Width.Setup
import OAI.NumberTheory.Beal.Segre.Twin
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Matrix
variable {K : Type} [Field K] {q : ℕ}
def twist (S : Stage K q) (k i j : Fin q)  :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0
theorem mul_sum (S : Stage K q) x y k :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by simp [Stage.mul, twist, ite_mul]

variable [NumberField K] {D : ℕ}
namespace Setup
variable (P : Setup K D)
theorem gate_mix x y z w k :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h x z : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact ordinary convolution at launch. -/
theorem launch_red x k :
    Res.red P.aux (P.stage.gate (P.S.sig fun i => x (false, i))
      (P.S.sig fun i => x (true, i)) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q
  omega
  have miss i (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨.mk _ e, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) fun i => ?_
  simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) fun j => ?_
  simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q
  omega
  simp [twist, e, ite_mul]

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩
theorem twist_slot r a b :
    ∃ c , (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  simp [hc, le_of_not_gt hc, (by omega : a % P.q + b % P.q - P.q = r % P.q ↔ a % P.q + b % P.q = r %
    P.q + P.q), show a % P.q + b % P.q ≠ r % P.q by omega]
  split <;> simp_all

abbrev N i := P.L.len P.q i
abbrev Idx i := Fin (P.N i) ⊕ Fin P.q
def deg {i } : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i : P.L.ι)
/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k , P.L.δ ^ k.val * P.L.rep i (z i <| finProdFinEquiv (k, j))

theorem term_mem x z a : P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl  => exact Ideal.mul_mem_right _ _ <| P.L.delta_pow_mem ..
  | inr j =>
    rw [term, deg, (by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero] : (P.N i +
        j.val) / P.q = P.L.m i), ← sub_add_sub_cancel ..]
    apply add_mem _ <| P.L.signal_lead ..
    apply (P.L.dvd_iff _).mp ..
    rw [← sub_add_sub_cancel ..]
    apply dvd_add <| dvd_trans (dvd_pow_self _ two_ne_zero) <| P.S.sub_dvd ..
    rw [mix, add_sub_cancel_right]; exact dvd_mul_right ..

theorem sum_term x z j :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin <| P.L.m i) j : P.slot _ = j :=
    congrArg Prod.snd <| finProdFinEquiv.symm_apply_apply (k, j)
  have s2 j : P.slot (P.N i + j.val) = j
  ext
  change _ % _ = _
  rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin <| P.L.m i) (j : Fin P.q) : (finProdFinEquiv _).val / P.q = k.val :=
    congrArg (fun a => a.1.val) <| finProdFinEquiv.symm_apply_apply (k, j)
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp <| finProdFinEquiv
    .., Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, add_sub_cancel]

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ) (a b : P.Idx i)  :=
  twist P.stage (P.slot r) (P.slot <| P.deg a) (P.slot <| P.deg b) *
    (P.term i x z a * P.term i y w b)

theorem gate_contrib x y z w r :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  simp only [Stage.gate, mul_sum, ← P.sum_term i .., ← P.sum_term ..,
    Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_comm (s :=
      Finset.univ (α := Fin P.q)) ,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte, contrib]
  rw [Finset.sum_comm]

theorem contrib_high x y z w r a b (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot ..
  rw [contrib, ht]
  split
  rename_i he
  rw [Low.clip_zero]
  apply Ideal.pow_le_pow_right (by
    by_contra! hf
    apply h.not_ge
    simpa  [Nat.mod_add_div] using Nat.add_le_add he.le <| Nat.mul_le_mul_left P.q hf : r / P.q <
      (P.deg a + P.deg b) / P.q)
  rw [hc, pow_add, pow_add, mul_comm ..]
  exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
    <| Ideal.mul_mem_mul (P.term_mem ..) <| P.term_mem ..
  simp

theorem contrib_head x y z w r a b (h : a.val + b.val = r) :
    P.L.clip i _ (P.contrib i x y z w r (.inl a) <| .inl b) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot ..
  rw [contrib, deg, deg, term, term, ht]
  conv_rhs => rw [← P.L.red_rep i <| z .., ← P.L.red_rep i <| w .., ← map_mul, Low.insertLast_red]
  grind 
end Setup

/-- Gradient weights for inputs to a length-`n` convolution. -/
def wi n a := 2 * n - 1 - 2 * a
/-- Gradient weights for outputs. -/
def wo n r := 2 * n - 1 - r

namespace Setup
variable (P : Setup K D) (i : P.L.ι)
/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    r (hr : r < 2 * P.N i - 1) :
    P.L.clip i _
      (P.stage.gate (P.mix (x false) <| z false) (P.mix (x true) <| z true) <| P.slot r) =
    P.L.insertLast i _ (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) <| P.contrib i (x false) (x true) (z false) (z true) r a b
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a
  cases a with
  | inl  => exact (ha ⟨_, rfl⟩).elim
  | inr  => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ fun a => ?_
  intro a ha
  apply Finset.sum_eq_zero
  intro b _
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high a ha; omega
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ fun b => ?_
  intro b hb
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high b hb; omega
  rw [deg, deg]
  split
  rename_i h
  rw [ite_eq_right <| by omega, sub_zero, P.contrib_head _ _ _ _ _ _ _ _ h]
  simp
  split
  exact (sub_self _).symm
  simp
  exact (P.contrib_high i _ _ _ _ _ _ _ <| by rw [deg, deg]; omega).symm
end Setup

open Real
def ig n (s : ℝ) a := 2 * s * wi n a
def og n (s H : ℝ) r := 2 * s * wo n r + H
def widen (g : Angle) x := (1 + 2 * g.η) * x
def cap g n H a := widen g <| ig n (2 * H) a + H

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n : ℕ} {s H : ℝ}
theorem ig_nonneg (hs : 0 ≤ s) n a : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  by
  apply le_mul_of_one_le_right
  positivity
  exact_mod_cast by unfold wi; omega
theorem ig_high {a } (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi .. = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : 0 ≤ s) n : 0 ≤ center n s := by
  unfold center; positivity

theorem ig_rev s (a : Fin n) : ig n s a + ig n s a.rev = 2 * center n s := by
  rw [ig, ig, ← mul_add, ← Nat.cast_add, (by unfold wi; simp; omega : wi .. + wi .. = 2 * n),
    Nat.cast_mul, center]
  ring

theorem og_rev s H (r : Fin <| 2 * n - 1) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, (by unfold wo; rw [Fin.val_rev]; omega :
    wo .. + wo .. = 2 * n), Nat.cast_mul, center]
  ring

@[simp] theorem og_zero n H r : og n 0 H r = H := by simp [og]
@[simp] theorem ig_zero n a : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r } (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  unfold og ig
  linarith  [hs', mul_le_mul_of_nonneg_left (by exact_mod_cast h : 2 * wo .. + 1 ≤ wi .. + (wi .. :
    ℝ)) hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq s H (a b : Fin n) :
    2 * og n s H (a.val + b.val) = ig n s a + H + (ig n s b + H) := by
  rw [og, ig, ig, add_add_add_comm .., ← mul_add, ← Nat.cast_add, (by unfold wi wo; omega : wi .. +
    wi .. = 2 * wo n (a.val + b.val)), Nat.cast_mul]
  ring

variable (g : Angle)
@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _
theorem widen_mono : Monotone <| widen g :=
  by
  intro _ _ h
  apply mul_le_mul_of_nonneg_left h
  have := g.pos; positivity
theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s := by
  apply le_mul_of_one_le_left hx
  linarith [g.pos]

/-- Widening compensates for angular loss. -/
theorem widen_compensates (hx : 0 ≤ s) : s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith  [mul_nonneg g.pos.le <| show 0 ≤ 1 - 2 * g.η by linarith [g.small]]

theorem le_cap (hH : 0 ≤ H) n a : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g <| le_add_of_nonneg_right hH
theorem cap_nonneg (hH : 0 ≤ H) n a : 0 ≤ cap g n H a := widen_zero g ▸ (widen_mono g <| ig_nonneg
  (by positivity) ..).trans <| le_cap g hH ..

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin <| 2 * n - 1) : Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ fun b => ?_
  simp [(by grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) H h := H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * n))

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val n H h := seg g n H h + center n H * g.ω * (2 * n * h)

/-- Budget for the input taps at the right endpoint. -/
def spent n H h := ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain n H h := 2 * val g n H h - spent g n H h
theorem sum_ig n s : ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ <| two_ne_zero
  calc
    _ = ∑ a : Fin n, ig n s a + ∑ a : Fin n, ig .. := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a  => ig n s a.rev)
        (fun a => ig ..) fun _ => rfl]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem spent_eq n H h :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  grind [center]

/-- The two losses, square-root and angular. -/
def loss u := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u
theorem gain_eq n H h :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg n {H h } (hH : 0 ≤ H) (hh : 0 ≤ h) : gain g n H h ≤ seg g n H h := by
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  have hp := g.pos
  unfold loss
  linarith  [show 0 ≤ (12 * g.η + 4 * g.η * 2 * n) * 2 * n + √(2 * n)
    by positivity]
  have := g.omega_pos; positivity

/-! ### Price target -/

open NumberField WindowPrice

def Setup.totalGain (P : Setup K D) H :=
  ∑ i, gain P.angle (P.N i) H (log <| Nat.card <| P.L.k i)

/-- Parameters for the width step. -/
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A <| 𝓞 K
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H

namespace Run
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)
def old := P.packet r.l
def large := P.packet fun a => P.expand <| r.l a
def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) <| D ^ 2
end Run
end OAI.NumberTheory.Beal.Width
