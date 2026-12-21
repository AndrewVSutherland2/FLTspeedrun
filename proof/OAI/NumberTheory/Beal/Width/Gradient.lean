module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Width.Setup
public import OAI.NumberTheory.Beal.Segre.Twin
import OAI.Arithmetic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Width

open NumberField Matrix

variable {K : Type} [Field K] {q : ℕ}

def twist (S : Stage K q) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

theorem mul_sum (S : Stage K q) (x y) (k) :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by simp [Stage.mul, twist, ite_mul]

variable [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

theorem gate_mix (x y z w k) :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h (x z) : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by grobner

/-- Exact ordinary convolution at launch. -/
theorem launch_red (x : Bool × Fin P.S.d → Res P.aux) (k : Fin P.q) :
    Res.red P.aux (P.stage.gate (P.S.sig (fun i => x (false, i)))
      (P.S.sig (fun i => x (true, i))) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q := by rw [two_mul] at h; exact (Nat.le_add_right ..).trans h.ge
  have miss (i : Fin P.q) (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨⟨_, e⟩, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q := by
    have hsum := Nat.add_lt_add i.isLt j.isLt
    rw [← two_mul, ← h] at hsum
    exact (hsum.trans_le (Nat.le_add_left _ _)).ne
  simp [twist, e, ite_mul]

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩

private theorem twist_slot (r a b : ℕ) :
    ∃ c : ℕ, (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  · simp [hc, not_le.mpr hc, (hc.trans_le (Nat.le_add_left (P.q) (r % P.q))).ne]
  · have he : a % P.q + b % P.q - P.q = r % P.q ↔ a % P.q + b % P.q = r % P.q + P.q :=
      Nat.sub_eq_iff_eq_add (le_of_not_gt hc)
    simp [hc, le_of_not_gt hc, he, (hr.trans_le (le_of_not_gt hc)).ne']
    split <;> simp_all

abbrev N (i : P.L.ι) := P.L.len P.q i

abbrev Idx (i : P.L.ι) := Fin (P.N i) ⊕ Fin P.q

def deg {i : P.L.ι} : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i : P.L.ι)

/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k : Fin (P.L.m i), P.L.δ ^ k.val * P.L.rep i (z i (finProdFinEquiv (k, j)))

private theorem term_mem (x z) (a : P.Idx i) : P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl a => exact Ideal.mul_mem_right _ _ (P.L.delta_pow_mem i _)
  | inr j =>
    have hd : (P.N i + j.val) / P.q = P.L.m i := by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [term, deg, hd]
    have h : (P.stage.M *ᵥ P.mix x z) j - P.L.signal z j ∈ P.L.prime i ^ P.L.m i := by
      refine (P.L.dvd_iff _).mp ?_ i
      rw [← sub_add_sub_cancel _ (P.mix x z j)]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
        (by rw [mix, add_sub_cancel_right]; exact dvd_mul_right _ _)
    rw [← sub_add_sub_cancel _ (P.L.signal z j)]
    exact add_mem h (P.L.signal_lead z j i)

private theorem sum_term (x z) (j : Fin P.q) :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin (P.L.m i)) (j : Fin P.q) : P.slot (finProdFinEquiv (k, j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j))
  have s2 (j : Fin P.q) : P.slot (P.N i + j.val) = j := by
    ext
    rw [slot]
    change _ % _ = _
    rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin (P.L.m i)) (j : Fin P.q) : (finProdFinEquiv (k, j)).val / P.q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k, j))
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (finProdFinEquiv
    (m := P.L.m i) (n := P.q)), Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_sub_cancel]

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ) (a b : P.Idx i) : 𝓞 K :=
  twist P.stage (P.slot r) (P.slot (P.deg a)) (P.slot (P.deg b)) *
    (P.term i x z a * P.term i y w b)

private theorem gate_contrib (x y) (z w) (r : ℕ) :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  simp only [Stage.gate, mul_sum, ← P.sum_term i y w, ← P.sum_term i x z,
    Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
  simp only [Finset.sum_comm (s := Finset.univ (α := Fin P.q)) (t := Finset.univ (α := P.Idx i)),
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, contrib]
  exact Finset.sum_comm

private theorem contrib_high (x y) (z w) (r : ℕ) (a b : P.Idx i) (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r (P.deg a) (P.deg b)
  rw [contrib, ht]
  split
  · rename_i he
    have hs : r / P.q < (P.deg a + P.deg b) / P.q := by
      by_contra! hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le (Nat.mul_le_mul_left P.q hf)
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc, pow_add, pow_add, mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
      (Ideal.mul_mem_mul (P.term_mem ..) (P.term_mem ..))
  · rw [zero_mul, map_zero]

private theorem contrib_head (x y) (z w) (r : ℕ) (a b : Fin (P.N i)) (h : a.val + b.val = r) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r (.inl a) (.inl b)) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r a.val b.val
  rw [contrib, deg, deg, term, term, ht, ite_eq_left (by rw [h])]
  conv_rhs => rw [← P.L.red_rep i (z i a), ← P.L.red_rep i (w i b), ← map_mul, Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc, pow_add, pow_add]
  rw [mul_mul_mul_comm, ← mul_assoc, mul_comm _ (P.L.δ ^ c)]

end Setup

/-- Gradient weights for inputs to a length-`n` convolution. -/
def wi (n a : ℕ) := 2 * n - 1 - 2 * a
/-- Gradient weights for outputs. -/
def wo (n r : ℕ) := 2 * n - 1 - r

private lemma length_pos {n : ℕ} (r : Fin (2 * n - 1)) : 1 ≤ 2 * n :=
  Nat.le_trans (Nat.le_trans (Nat.succ_pos _) r.isLt) (Nat.sub_le ..)

private lemma double_lt {n : ℕ} (a : Fin n) : 2 * a.val < 2 * n - 1 := by
  apply Nat.lt_sub_of_add_lt
  change 2 * a.val + 2 ≤ 2 * n
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left 2 a.isLt

-- Adding back the degrees exposes the common weight before truncation.
private lemma input_weights {n : ℕ} (a b : Fin n) :
    wi n a + wi n b = 2 * wo n (a.val + b.val) := by
  have hs : a.val + b.val ≤ 2 * n - 1 := by
    rw [two_mul]
    exact Nat.le_sub_one_of_lt (Nat.add_lt_add a.isLt b.isLt)
  apply Nat.add_right_cancel (m := 2 * (a.val + b.val))
  unfold wi wo
  rw [← Nat.mul_add, Nat.sub_add_cancel hs, Nat.mul_add 2 a.val, add_add_add_comm,
    Nat.sub_add_cancel (double_lt a).le, Nat.sub_add_cancel (double_lt b).le, two_mul (2 * n - 1)]

-- At degree at most r, terms outside the strict correction must be leading terms.
private lemma at_degree {n a b r : ℕ} (hr : r < 2 * n - 1)
    (h : ¬ 2 * wo n r < wi n a + wi n b) (hle : a + b ≤ r) :
    a < n ∧ b < n ∧ a + b = r := by
  have room (k : ℕ) : 2 * n - 1 ≤ wi n k + 2 * k := by
    rw [wi, Nat.sub_add_eq_max]
    exact le_max_left ..
  -- Both coordinates must attain the lower bound, since the sum does.
  have sum := add_le_add (le_of_not_gt h) (Nat.mul_le_mul_left 2 hle)
  rw [← Nat.mul_add, wo, Nat.sub_add_cancel hr.le, Nat.mul_add 2 a, add_add_add_comm,
    two_mul (2 * n - 1)] at sum
  obtain ⟨ha, hb⟩ := (add_eq_add_iff_eq_and_eq (room a) (room b)).mp
    (le_antisymm (add_le_add (room a) (room b)) sum)
  have fit (j : ℕ) (hj : 2 * n - 1 = wi n j + 2 * j) : j < n := by
    have pos : 0 < 2 * n := ((Nat.zero_le _).trans_lt hr).trans_le (Nat.sub_le ..)
    exact Nat.lt_of_mul_lt_mul_left
      (((Nat.le_add_left _ _).trans hj.ge).trans_lt (Nat.sub_lt pos one_pos))
  refine ⟨fit _ ha, fit _ hb, le_antisymm hle ?_⟩
  have h' := (input_weights ⟨a, fit _ ha⟩ ⟨b, fit _ hb⟩).ge.trans (le_of_not_gt h)
  exact (Nat.sub_le_sub_iff_left hr.le).mp (Nat.le_of_mul_le_mul_left h' two_pos)

namespace Setup
variable (P : Setup K D) (i : P.L.ι)

/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    (r : ℕ) (hr : r < 2 * P.N i - 1) :
    P.L.clip i (r / P.q)
      (P.stage.gate (P.mix (x false) (z false)) (P.mix (x true) (z true)) (P.slot r)) =
    P.L.insertLast i (r / P.q) (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) (P.contrib i (x false) (x true) (z false) (z true) r a b)
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a := by
    cases a with
    | inl a => exact (ha ⟨_, rfl⟩).elim
    | inr j => exact Nat.le_add_right ..
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun a => ?_)
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · exact sub_self _
    rename_i h
    rw [sub_zero]
    apply P.contrib_high
    exact lt_of_not_ge fun he => (high a ha).not_gt (at_degree hr h he).1
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun b => ?_)
  · intro b hb
    split
    · exact sub_self _
    rename_i h
    rw [sub_zero]
    apply P.contrib_high
    exact lt_of_not_ge fun he => (high b hb).not_gt (at_degree hr h he).2.1
  rw [deg, deg]
  split
  · rename_i h
    rw [ite_eq_right (by rw [input_weights, h]; exact lt_irrefl _), sub_zero,
      P.contrib_head _ _ _ _ _ _ _ _ h]
  rename_i h
  rw [map_zero]
  split
  · exact (sub_self _).symm
  rename_i hs
  rw [sub_zero]
  symm
  apply P.contrib_high
  rw [deg, deg]
  exact lt_of_not_ge fun he => h (at_degree hr hs he).2.2

end Setup

open Real

def ig (n : ℕ) (s : ℝ) (a : ℕ) := 2 * s * wi n a

def og (n : ℕ) (s H : ℝ) (r : ℕ) := 2 * s * wo n r + H

def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x

def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n : ℕ} {s H : ℝ}

theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by
    exact_mod_cast (show 1 ≤ wi n a from Nat.sub_pos_of_lt (double_lt a)))

theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  have h := (Nat.sub_le (2 * n) 1).trans (Nat.mul_le_mul_left 2 ha)
  rw [ig, wi, Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity

-- Reversing a zero-based index complements it to the last index.
private lemma rev_sum (a : Fin n) : a.val + a.rev.val + 1 = n := by
  rw [Fin.val_rev, Nat.add_right_comm, Nat.add_sub_of_le a.isLt]

theorem ig_rev (s) (a : Fin n) : ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    rw [input_weights, wo]
    congr 1
    rw [Nat.sub_sub, Nat.add_comm 1, rev_sum, two_mul, Nat.add_sub_cancel]
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center, mul_left_comm]

theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    have weight (i : Fin (2 * n - 1)) : wo n i = i.rev.val + 1 := by
      apply Nat.sub_eq_of_eq_add
      rw [Nat.add_comm _ i.val, ← Nat.add_assoc]
      exact (rev_sum i).symm
    rw [weight, weight, Fin.rev_rev, ← Nat.add_assoc, Nat.add_comm _ r.val,
      ← Nat.add_assoc, rev_sum, Nat.sub_add_cancel (length_pos r)]
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center,
    mul_add, two_mul H, mul_left_comm (2*s) 2]

@[simp] theorem og_zero (n : ℕ) (H : ℝ) (r : ℕ) : og n 0 H r = H := by simp [og]

@[simp] theorem ig_zero (n a : ℕ) : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ} (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  -- The strict inequality of integer weights supplies one full step.
  have step := mul_le_mul_of_nonneg_left h' hs
  rw [mul_add s, mul_one, ← mul_assoc s, mul_comm s 2] at step
  rw [og, ig, ig, ← mul_add]
  exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hs').trans step) two_pos.le).trans_eq
    (mul_assoc _ _ _).symm

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h := input_weights a b
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    mul_add, two_mul H, mul_left_comm (2*s) 2]

variable (g : Angle)

@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)

theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (le_add_of_nonneg_right (mul_nonneg two_pos.le g.pos.le))

/-- Widening compensates for angular loss. -/
theorem widen_compensates (hx : 0 ≤ s) : s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  rw [sub_mul, one_mul, le_sub_iff_add_le, add_le_add_iff_left, mul_comm 2 g.η]
  apply mul_le_mul_of_nonneg_left _ g.pos.le
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right g.small two_pos.le)).trans (by norm_num)

theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)

theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) : Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    -- Reversing both inputs and reversing the output have the same total.
    have hr : r.val + r.rev.val + 1 + 1 = 2 * n := by
      rw [rev_sum]
      exact Nat.sub_add_cancel (length_pos r)
    have h := congrArg₂ (· + ·) (rev_sum a) (rev_sum b)
    rw [add_add_add_comm, add_add_add_comm a.val, ← two_mul n, ← hr, ← add_assoc] at h
    have eq := Nat.add_right_cancel (Nat.add_right_cancel h)
    constructor <;> intro he <;> rw [he] at eq
    · exact Nat.add_left_cancel eq
    · exact Nat.add_right_cancel eq
  simp [e]

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) (H h : ℝ) := H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val (n : ℕ) (H h : ℝ) := seg g n H h + center n H * g.ω * (2 * n * h)

/-- Budget for the input taps at the right endpoint. -/
def spent (n : ℕ) (H h : ℝ) := ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain (n : ℕ) (H h : ℝ) := 2 * val g n H h - spent g n H h

private theorem sum_ig (n : ℕ) (s : ℝ) : ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_left_comm ..

theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  grobner

/-- The two losses, square-root and angular. -/
def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u

theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  grobner

theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) : gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤ 2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    let u : ℝ := 2 * n
    have hu : 0 ≤ u := by unfold u; positivity
    have hp := g.pos
    rw [loss, mul_sub _ 1, mul_one, sub_sub, mul_comm _ (10 * g.η)]
    refine sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_right ?_ hu)
      (le_mul_of_one_le_left (sqrt_nonneg _) one_le_two)) _
    exact (mul_le_mul_of_nonneg_right (by norm_num) hp.le).trans (le_add_of_nonneg_right
      (by positivity))
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)

/-! ### Price target -/

open NumberField WindowPrice


def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))

/-- Parameters for the width step. -/
structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H

namespace Run

variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

def old := P.packet r.l
def large := P.packet (fun a => P.expand (r.l a))

def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)

end Run

end OAI.NumberTheory.Beal.Width
