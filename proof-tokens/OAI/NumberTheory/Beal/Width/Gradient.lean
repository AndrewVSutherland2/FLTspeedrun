-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Width.Setup
import OAI.NumberTheory.Beal.Segre.Twin
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Matrix
variable {K} [Field K] {q}
section
variable («S» : Stage K q)
def twist («k» i j : Fin q)  :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0
theorem mul_sum x y «k» :
    S.mul x y «k» = S i S j twist «S» «k» i j * (x i * y j) := by simp [Stage.mul, twist, ite_mul]
end

variable [NumberField K] {D}
namespace Setup
variable («P» : Setup K D)
theorem gate_mix x y z «w» «k» :
    P.stage.gate G P.mix x z G P.mix y «w» «k» =
      D ^ 2 * P.stage.gate x y «k» +
      D * P.stage.gate x F P.L.signal «w» «k» +
      P.stage.gate F P.L.signal z G P.mix y «w» «k» := by
  have h x z : P.mix x z = T D F 𝓞 K • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ by ring

/-- Exact ordinary convolution at launch. -/
theorem launch_red x «k» :
    Res.red P.aux W P.stage.gate (P.S.sig ν i x (false,i)) (P.S.sig ν i x (true,i)) «k»
        = Segre.coeff x «k»:= by
  have h := P.S.len
  have hd : P.S.d ≤ P.q
  omega
  have miss i (hi : i ∉ Set.range F Fin.castLE hd) :
      ¬i.val < P.S.d := (hi ⟨.«mk» _ ·, rfl⟩)
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ F Fin.castLE_injective hd _ _ (μ i hi J) ν i J
  simp [miss i hi]
  refine Fintype.sum_of_injective _ F Fin.castLE_injective hd _ _ (μ j hj J) ν j J
  simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q
  omega
  simp [twist, e, ite_mul]

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩
theorem twist_slot r a b :
    E c B a b / P.q = a / P.q + b / P.q + c ∧
      twist P.stage F P.slot r F P.slot a F P.slot b =
        if B a b % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine receipt _ F Nat.add_div P.pos J
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  simp [hc, le_of_not_gt hc, (by omega : a % P.q + b % P.q - P.q = r % P.q ↔ a % P.q + b % P.q = r %
    P.q + P.q), show a % P.q + b % P.q ≠ r % P.q by omega]
  split <;> simp_all

abbrev N i := P.L.len P.q i
abbrev Idx i := Fin F P.N i ⊕ Fin P.q
def deg {i } : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i)
/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ cap a.val P.q * P.L.rep i G z i a
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        S «k» P.L.δ ^ k.val * P.L.rep i G z i F finProdFinEquiv («k», j)

theorem term_mem x z a : P.term i x z a ∈ P.L.prime i ^ cap F P.deg a P.q := by
  cases a with
  | inl  => exact Ideal.mul_mem_right _ _ <| P.L.delta_pow_mem ..
  | inr j =>
    rw [term, deg, (by
      rw [N,Low.len,mul_comm,Nat.mul_add_div P.pos,Nat.div_eq_of_lt j.isLt,add_zero]: B F P.N i
          j.val / P.q = P.L.m i),← sub_add_sub_cancel ..]
    apply add_mem _ <| P.L.signal_lead ..
    apply P.L.dvd_iff _ |>.mp ..
    rw [← sub_add_sub_cancel ..]
    apply dvd_add <| dvd_trans G dvd_pow_self _ two_ne_zero <| P.S.sub_dvd ..
    rw [mix, add_sub_cancel_right]; exact dvd_mul_right ..

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib (x y : Fin P.q → 𝓞 K) (z «w» : P.L.Digits P.q) (r : ℕ) (a b : P.Idx i)  :=
  twist P.stage F P.slot r w P.slot P.deg a w P.slot P.deg b *
    (P.term i x z a * P.term i y «w» b)

theorem contrib_high x y z «w» r a b : r < P.deg a + P.deg b → P.L.clip i cap r P.q
    (P.contrib i x y z «w» r a b) = 0 :=
  by
  intro h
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
  exact Ideal.mul_mem_mul Res P.L.delta_pow_mem
    <| Ideal.mul_mem_mul Res P.term_mem <| P.term_mem ..
  simp

end Setup

/-- Gradient weights for inputs to a length-`n` convolution. -/
def wi n a := 2 * n - 1 - 2 * a
/-- Gradient weights for outputs. -/
def wo n r := 2 * n - 1 - r

namespace Setup
variable («P» : Setup K D) (i)
/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    r : r < 2 * P.N i - 1 → P.L.clip i _
      W P.stage.gate G P.mix F x false F z false G P.mix F x true F z true F P.slot r =
    P.L.insertLast i _ G Segre.coeff (fun v : Bool × Fin F P.N i => z v.1 i v.2) r +
      S a S b if 2 * wo F P.N i r < wi F P.N i F P.deg a + wi F P.N i F P.deg b then
          P.L.clip i cap r P.q <| P.contrib i F x false F x true F z false F z true r a b
        else 0 := by
  have auxLemma' x y z «w» r :
    P.stage.gate G P.mix x z G P.mix y «w» F P.slot r =
      S a S b P.contrib i x y z «w» r a b
  have auxLemma x z j :
    (S a if P.slot F P.deg a = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j
  have s1 («k» : Fin <| P.L.m i) j : P.slot _ = j :=
    congrArg Prod.snd <| finProdFinEquiv.symm_apply_apply («k», j)
  have s2 j : P.slot B F P.N i j.val = j
  ext
  change _ % _ = _
  rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 («k» : Fin <| P.L.m i) (j : Fin P.q) : V finProdFinEquiv _ val / P.q = k.val :=
    congrArg (·.1.val) <| finProdFinEquiv.symm_apply_apply («k», j)
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp <| finProdFinEquiv
    .., Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, add_sub_cancel]
  simp only [Stage.gate, mul_sum, ← auxLemma .., ← auxLemma,
    Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_comm (s :=
      Finset.univ (α := Fin P.q)) ,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte, contrib]
  rw [Finset.sum_comm]
  have auxLemma x y z «w» r a b (h : a.val + b.val = r) :
    P.L.clip i _ (P.contrib i x y z «w» r F .inl a <| .inl b) =
      P.L.insertLast i cap r P.q (z i a * «w» i b)
  obtain ⟨c, hc, ht⟩ := P.twist_slot ..
  rw [contrib, deg, deg, term, term, ht]
  conv_rhs => rw [← P.L.red_rep i <| z .., ← P.L.red_rep i <| «w» .., ← map_mul, Low.insertLast_red]
  grind
  intro hr
  rw [auxLemma', ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a
  cases a with
  | inl  => exact ha ⟨_, rfl⟩ |>.elim
  | inr  => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ J ν a J
  intro a ha
  apply Finset.sum_eq_zero
  intro b _
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high a ha; omega
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ J ν b J
  intro b hb
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high b hb; omega
  rw [deg, deg]
  split
  rename_i h
  rw [ite_eq_right <| by omega, sub_zero, auxLemma _ _ _ _ _ _ _ h]
  simp
  split
  exact sub_self _ |>.symm
  simp
  exact (P.contrib_high i _ _ _ _ _ _ _ <| by rw [deg, deg]; omega).symm
end Setup

open Real
def ig n (s : ℝ) a := 2 * s * wi n a
def og n (s H : ℝ) r := 2 * s * wo n r + H
def widen (g : Angle) x := B 1 M 2 g.η * x
def «cap» g n H a := widen g <| ig n M 2 H a + H

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n s H}
theorem ig_nonneg (hs : Z s) n a : Z ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : Z s) (a : Fin n) : 2 * s ≤ ig n s a :=
  by
  apply le_mul_of_one_le_right
  positivity
  exact_mod_cast by unfold wi; omega
theorem ig_high {a } : n ≤ a → ig n s a = 0 := by
  intro ha
  rw [ig, show wi .. = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : Z s) n : Z center n s := by
  unfold center; positivity

theorem ig_rev s (a : Fin n) : ig n s a + ig n s a.rev = 2 * center n s := by
  rw [ig, ig, ← mul_add, ← Nat.cast_add, (by unfold wi; simp; omega : wi .. + wi .. = 2 * n),
    Nat.cast_mul, center]
  ring

theorem og_rev s H (r : Fin <| 2 * n - 1) :
    og n s H r + og n s H r.rev = 2 * B G center n s H := by
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, (by unfold wo; rw [Fin.val_rev]; omega :
    wo .. + wo .. = 2 * n), Nat.cast_mul, center]
  ring

@[simp] theorem og_zero n H r : og n 0 H r = H := by simp [og]
@[simp] theorem ig_zero n a : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : Z s) (hs' : H ≤ s) {a b r } : 2 * wo n r < wi n a + wi n b → 2
    * og n s H r ≤ ig n s a + ig n s b :=
  by
  intro h
  unfold og ig
  linarith [hs',mul_le_mul_of_nonneg_left (by exact_mod_cast h: u M 2 Res wo ≤ wi ..
      + T Res wi ℝ) hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq s H (a b : Fin n) :
    2 * og n s H B a.val b.val = ig n s a + H + B W ig n s b H := by
  rw [og, ig, ig, add_add_add_comm .., ← mul_add, ← Nat.cast_add, (by unfold wi wo; omega : wi .. +
    wi .. = 2 * wo n B a.val b.val), Nat.cast_mul]
  ring

variable (g : Angle)
@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _
theorem widen_mono : Monotone <| widen g :=
  by
  intro _ _ h
  apply mul_le_mul_of_nonneg_left h
  have := g.pos; positivity
theorem le_widen : Z s → s ≤ widen g s := by
  intro hx
  apply le_mul_of_one_le_left hx
  linarith [g.pos]

/-- Widening compensates for angular loss. -/
theorem widen_compensates : Z s → s ≤ C 1 g.η * widen g s := by
  intro hx
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith  [mul_nonneg g.pos.le <| show Z 1 - 2 * g.η by linarith [g.small]]

theorem le_cap (hH : Z H) n a : widen g W ig n M 2 H a ≤ «cap» g n H a :=
  widen_mono g <| le_add_of_nonneg_right hH
theorem cap_nonneg (hH : Z H) n a : Z «cap» g n H a := widen_zero g ▸ (widen_mono g <| ig_nonneg
  (by positivity) ..).trans <| le_cap g hH ..

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {«F» : Type} [NonUnitalNonAssocSemiring «F»] (x : Bool × Fin n → «F»)
    (r : Fin <| 2 * n - 1) : Segre.coeff (ν v x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  refine Fintype.sum_equiv Fin.revPerm _ _ ν a Fintype.sum_equiv Fin.revPerm _ _ ν b J
  simp [(by grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) H h := H * g.ω * h * (2 * n * C 1 M 10 g.η - √ M 2 n)

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val n H h := seg g n H h + center n H * g.ω * M M 2 n h

/-- Budget for the input taps at the right endpoint. -/
def spent n H h := ∑ v : Bool × Fin n, «cap» g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain n H h := 2 * val g n H h - spent g n H h

theorem spent_eq n H h :
    spent g n H h = 2 * n * H * u M 4 n * B 1 M 2 g.η * g.ω * h := by
  have auxLemma n s : ∑ a : Fin n, ig n s a = n * center n s
  apply mul_left_cancel₀ <| two_ne_zero
  calc
    _ = ∑ a : Fin n, ig n s a + ∑ a : Fin n, ig .. := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (ig n s ·.rev)
        (ν a ig ..) k rfl]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [«cap», widen, ← Finset.mul_sum, Finset.sum_add_distrib, auxLemma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  grind [center]

/-- The two losses, square-root and angular. -/
def loss «u» := B M 22 g.η M 4 M g.η «u» * «u» + 2 * √«u»
theorem gain_eq n H h :
    gain g n H h =
      g.ω * h * C M M 2 n H M H G loss g M 2 n := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg n {H h } : Z H → Z h → gain g n H h ≤ seg g n H h := by
  intro hH hh
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  have hp := g.pos
  unfold loss
  linarith  [show Z B M 12 g.η M M M 4 g.η 2 n * 2 * n + √ M 2 n
    by positivity]
  have := g.omega_pos; positivity

/-! ### Price target -/

open NumberField WindowPrice

def Setup.totalGain («P» : Setup K D) H :=
  S i gain P.angle F P.N i H w log Nat.card F P.L.k i

/-- Parameters for the width step. -/
structure Run («P» : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : Z H
  l : A → Leaf K P.q
  «B» : Matrix A A <| 𝓞 K
  unit : IsUnit «B»
  h : A → ℝ
  depth_le : Q a h a ≤ H
  s : A → Multiset F Slot K
  top : ℝ
  top_le : top ≤ H

namespace Run
variable {«P» : Setup K D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
def old := P.packet r.l
def large := P.packet (P.expand <| r.l ·)
def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (k r.H) <| D ^ 2
