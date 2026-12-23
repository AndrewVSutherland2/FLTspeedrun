-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
set_option exponentiation.threshold 6000
open Codec
variable (s : Scale)
/-- Bit length for amounts and labels. -/
def span := s.B <| 10^610

/-- Log letters per site. -/
def ch := C peak  cap gap 20 * s.T
theorem pow_ch : 2 ^ ch s = s.B C peak  cap gap 20 := s.B_eq _ |>.symm
abbrev Label := Fin F span s → Bool
abbrev labelCodec : Codec <| Label s := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec <| Box s := bool.prod <| labelCodec s

/-- Boxes carry all soup constraints. The remaining addresses count requests. -/
abbrev Addr := Box s ⊕ s.pid
abbrev addrCodec : Codec <| Addr s := boxCodec s |>.sum s.pidCodec
abbrev Amt := Signed <| span s
abbrev amtCodec : Codec <| Amt s := signed _
structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := V V addrCodec s prod F amtCodec s equiv <| letterEquiv s

variable {s}
def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := threshold d |>.toNat

section
variable (l : Letter s)
def charge (d : Addr s)  := postAt l.addr l.amt.val d

theorem charge_eq_zero {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h
end

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block F ch s F Letter s)  := Q d S p S i charge G x p i d ≤ limit d

namespace Letter
def rank (l : Letter s) := toLex (addrCodec s |>.encNat l.addr, amtCodec s |>.encNat l.amt)
instance : LinearOrder <| Letter s :=
  LinearOrder.lift' rank names _ _ h let h1 := Prod.mk.inj <| toLex.injective h
    letterEquiv s |>.injective <| Prod.ext
      (addrCodec s |>.encNat.injective h1.1)
      <| amtCodec s |>.encNat.injective h1.2

theorem addr_middle {l m n : Letter s} : l ≤ m → m ≤ n → l.addr = n.addr → l.addr = m.addr :=
  names hl hn e addrCodec s |>.encNat.injective <| le_antisymm W Prod.Lex.monotone_fst _ _ hl
    <| e ▸ Prod.Lex.monotone_fst _ _ hn
end Letter

namespace Cargo
abbrev b s := s.L + ch s
def accBits s := b s + span s
abbrev Acc s := Signed <| accBits s
abbrev accCodec s : Codec <| Acc s := signed _
abbrev Bundle s := Letter s × Acc s
abbrev bundleCodec s : Codec <| Bundle s := letterCodec s |>.prod <| accCodec s

/-- New segment? -/
def Cut (i : Pos <| b s) (l m : Letter s)  := i.val = 0 ∨ l.addr ≠ m.addr

open Classical
/-- The accumulator recurrence plus the test at segment end. -/
def Step i (curr before : Bundle s)  :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block F b s F Letter s)
/-- Correct accumulator value on a sorted array. -/
def running (i : Pos <| b s) : Acc s :=
  by
  use ∑ j ∈ Finset.Iic i, charge F a j V a i addr
  apply Int.natAbs_sum_le .. |>.trans
  apply Finset.sum_le_sum (g := k 2 ^ span s) _ |>.trans
  simpa [accBits, pow_add] using i.isLt
  intro j _
  rw [charge, postAt_apply]
  split <;> simp [a j |>.amt.property]

variable (ha : Monotone a)
include ha
theorem total_at_cut {i} (hc : Cut i F a i <| a <| prev i) :
    X running a F prev i val = S j charge F a j V a F prev i addr := by
  refine Finset.sum_subset F Finset.subset_univ _ names j _ hj charge_eq_zero _ ν e J
  simp only [Finset.mem_Iic, Fin.le_def, prev] at hj
  split at hj
  omega
  next hi =>
    have hp : V prev i val = i.val - 1 := ite_eq_right hi
    exact hc.resolve_left hi (Letter.addr_middle (ha <| show V prev i val ≤ i.val by omega)
      (ha <| show i.val ≤ j.val by omega) e).symm

theorem steps_iff (z : Block ..) :
    (Q i Step i (a i, z i) (a <| prev i, z <| prev i)) ↔
      z = running a ∧ Q d S i charge F a i d ≤ limit d := by
  have auxLemma (ha : Monotone a) i :
    X running a i val = (a i).amt.val +
      if Cut i F a i <| a <| prev i then 0 else X running a F prev i val
  have auxLemma (l : Letter s) : charge l l.addr = l.amt.val
  simp [charge, postAt_apply]
  dsimp  [running]
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, auxLemma]
  congr
  by_cases hi : i.val = 0
  exact ite_eq_left (show Cut .. from .inl hi) ▸ Finset.sum_eq_zero μ j hj by
    simp only [Finset.mem_Iio, Fin.lt_def] at hj; omega
  have hp : V prev i val = i.val - 1 := ite_eq_right hi
  rw [(by grind : Finset.Iio i = Finset.Iic F prev i)]
  split
  next hc =>
    refine Finset.sum_eq_zero μ j hj charge_eq_zero _ ν e hc.resolve_left hi J
    exact e.trans <| Letter.addr_middle w ha Finset.mem_Iic.mp hj
      (ha <| show V prev i val ≤ i.val by omega) e.symm
  next hn => simp  [not_or, not_not, Cut] at hn; rw [hn.2]
  constructor
  intro h
  have e : z = running a
  funext i
  induction i using wellFounded_lt (α := Pos _).induction with
  | _ i ih =>
    apply Subtype.ext
    apply (h i).1.trans
    rw [auxLemma ha]
    split
    rfl
    next hn =>
      have hi : i.val ≠ 0 := (hn <| Or.inl ·)
      let localVal := prev i
      have hp : localVal.val = i.val - 1 := ite_eq_right hi
      rw [ih _ <| show localVal.val < i.val by omega]
  use e
  subst z
  intro d
  by_cases hd : E j d = V a j addr
  obtain ⟨i, hc, rfl⟩ : E i Cut i F a i w a prev i ∧ d = V a F prev i addr
  obtain ⟨j, hj, hmax⟩ := Finset.univ.filter _ |>.exists_max_image Fin.val
    <| by simpa [Finset.Nonempty]
  have e := Finset.mem_filter.mp hj |>.2
  by_cases hl : u j.val < 2^ b s
  let i := (.«mk» _ hl : Pos _)
  use i
  use Or.inr ν h Nat.not_succ_le_self j.val
    <| hmax i <| Finset.mem_filter.mpr mk F Finset.mem_univ _ e.trans h.symm, e
  use 0, Or.inl rfl
  rwa [(Fin.ext <| by simp [prev]; omega : prev 0 = j)]
  simpa  [ total_at_cut a ha hc] using h i |>.2 hc
  exact Finset.sum_eq_zero (μ j _ charge_eq_zero _ (hd ⟨j, ·⟩)) ▸
      F Int.natCast_nonneg _
  rintro ⟨rfl, h⟩ i
  use auxLemma ha i, ν hc total_at_cut a ha hc |>.le.trans <| h _
end Running

/-! ## Certificate -/

abbrev sortNet s := sorter B s.L F ch s <| Letter s
abbrev shiftNet s := shift B s.L F ch s <| Bundle s
abbrev CargoBlock s := Block F ch s <| Letter s
abbrev AccBlock s := Block F ch s <| Acc s
abbrev Cert s := V sortNet s Trace × AccBlock s × V shiftNet s Trace
abbrev certCodec s : Codec <| Cert s :=
  w V V sortNet s traceCodec F letterCodec s prod X blockCodec _ F accCodec s prod w V shiftNet s
      traceCodec bundleCodec s

def bundle : V sortNet s Trace → AccBlock s → Block F ch s F Bundle s :=
  names t z i (sortNet s |>.last t i, z i)
def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s)  :=
  let y := bundle (v none).1 (v none).2.1
  V sortNet s Check p x (v · |>.1) ∧
  V shiftNet s Check p y (ν d (v d).2.2) ∧
  Q i Step W slot s _ (p, i) F y i <| shiftNet s |>.last (v none).2.2 i

section
variable (x : s.pid → CargoBlock s)
def sorted := sortNet s |>.output <| flatten s _ x
def totals := flatten .. |>.symm <| running <| sorted x
def message (z : s.pid → AccBlock s) p := bundle (sortNet s |>.trace x p) <| z p
def cert (p : s.pid) : Cert s :=
  (sortNet s |>.trace x p, totals x p, shiftNet s |>.trace G message x F totals x p)
theorem pass_iff z :
    (R p i Step W slot s _ (p, i) (message x z p i)
      <| shiftNet s |>.last (shiftNet s |>.trace G message x z p) i) ↔
      z = totals x ∧ Fits x := by
  have sum d : S i charge G sorted x i d = S p S i charge G x p i d
  apply (sorter_sum _ (charge · d)).trans
  rw [← slot .. |>.sum_comp, Fintype.sum_prod_type]
  simp  [flatten_slot]
  have msg i : flatten s _ G message x z i = (sorted x i, flatten s _ z i)
  obtain ⟨⟨⟩,rfl⟩ := slot .. |>.surjective i
  rw [flatten_slot, flatten_slot]
  rfl
  simp only [Fits, ← sum]
  rw [totals, ← flatten .. |>.injective.eq_iff, Equiv.apply_symm_apply,
    ← steps_iff F sorted x <| sorter_monotone _]
  conv => rhs; rw [← slot .. |>.forall_congr_right, Prod.forall]
  refine forall_congr' ν p forall_congr' ν i J
  rw [Net.last_trace, shift_output, msg, flatten_slot]
  rfl

theorem check_iff v : (Q p Check p F x p <| star v p) ↔ v = cert x ∧ Fits x := by
  constructor
  intro h
  have ht := (sortNet s |>.check_iff x (v · |>.1)).mp (h · |>.1)
  let z p := (v p).2.1
  have ey p : bundle _ _ = message x z p :=
    congrArg (bundle · _) <| congrFun ht p
  have hu := (shiftNet s |>.check_iff _ ν p (v p).2.2).mp
    ν p ey p ▸ (h p).2.1
  obtain ⟨ez, hf⟩ := pass_iff .. |>.mp μ p i by
    rw [← hu, ← ey]
    exact (h p).2.2 i
  rw [ez] at hu
  use funext ν p Prod.ext G congrFun ht p <| Prod.ext G congrFun ez p <| congrFun hu p
  rintro ⟨rfl, hf⟩ p
  use sortNet s |>.trace_check .., shiftNet s |>.trace_check .., pass_iff .. |>.mpr ⟨rfl, hf⟩ p
end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin «w» n : V word F Fin n Fast «w» n := by
  simpa only [Nat.card_fin] using fast_word <| Fin n

section
variable (s «w»)
theorem fast_label : labelCodec s |>.Fast «w» <| span s := fast_word_fin ..
theorem fast_box : boxCodec s |>.Fast «w» <| s.B <| 10^611 :=
  by
  apply V fast_bool.prod Res fast_label mono
  diag_bound s
theorem fast_addr : addrCodec s |>.Fast «w» <| s.B <| 10^612 :=
  by
  apply (fast_box .. |>.sum <| fast_word_fin ..).mono
  diag_bound s
theorem fast_amt : amtCodec s |>.Fast «w» <| s.B <| 10^612 :=
  by
  apply fast_signed _ |>.mono
  diag_bound s
theorem fast_letter : letterCodec s |>.Fast «w» <| s.B <| 10^613 :=
  by
  apply (fast_addr .. |>.prod <| fast_amt ..).equiv _ |>.mono
  diag_bound s

namespace Cargo
theorem fast_acc : accCodec s |>.Fast «w» <| s.B <| 10^613 :=
  by
  apply fast_signed _ |>.mono
  diag_bound s
theorem fast_bundle : bundleCodec s |>.Fast «w» <| s.B <| 10^614 :=
  by
  apply (fast_letter .. |>.prod <| fast_acc ..).mono
  diag_bound s
theorem sort_depth : V sortNet s depth ≤ b s^2 := sorter_depth ..
theorem sh_depth : V shiftNet s depth ≤ b s := shift_depth .. |>.le
theorem fast_cert : certCodec s |>.Fast «w» <| s.B <| peak-gap/30 :=
  by
  apply V V V sortNet s fast_trace Res fast_letter prod w X fast_pi_fin _ Res fast_acc prod V
      shiftNet s fast_trace Res fast_bundle mono
  rw [pow_ch]
  diag_bound s [sort_depth s, sh_depth s]
end Cargo
end

variable {σ «w» «k»} {«S» : Signals σ}
theorem digits_limit {d }: V addrCodec s Easy «w» «S» «k» d → Digits «w» «S» u «k» (limit <| d ·) :=
  μ hd i (V hd w .inl .inr F .inl () congr ν a by cases d a <;> rfl).map ν b b.toNat.testBit i

theorem easy_letter_iff {f } :
    V letterCodec s Easy «w» «S» «k» f ↔
      V addrCodec s Easy «w» «S» «k» (f · |>.addr) ∧
      V amtCodec s Easy «w» «S» «k» (f · |>.amt) := easy_equiv_iff.trans easy_prod_iff

namespace Cargo
theorem test_letter_le {f g }: V letterCodec s Easy «w» «S» 1 f → V letterCodec s Easy «w» «S» 1 g →
    Test «w» «S» (s.B <| 10^615) ν a f a ≤ g a :=
  by
  intro hf hg
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  apply (fx.order_lt gx |>.or <| fx.eq gx |>.and <| fy.order_le gy).congr .. |>.mono
  diag_bound s [fast_addr s «w» |>.len_le, fast_amt s «w» |>.len_le]
  intro a
  change _ ↔ V f a rank ≤ V g a rank
  rw [Prod.Lex.le_iff]
  simp  [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p}
open Classical
theorem test_step {x y } (hp : s.pidCodec.Easy «w» «S» 1 p)
    (hx : bundleCodec s |>.Easy «w» «S» 1 x) (hy : bundleCodec s |>.Easy «w» «S» 1 y) i :
    Test «w» «S» (s.B <| 10^620) ν a Step W slot s _ (p a, i) F x a <| y a := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let «C» a := Cut W slot s _ (p a, i) (x a).1 (y a).1
  have hc : Test «w» «S» (s.B <| 10^615) «C»
  apply test_slot_zero hp i |>.or V xd.eq yd not |>.mono
  diag_bound s [fast_addr s «w» |>.len_le]
  have hbd a : ((x a).1.amt.val + if «C» a then 0 else (y a).2.val).natAbs ≤ eK  u F accBits s
  apply Int.natAbs_add_le .. |>.trans
  rw [pow_succ, mul_two]
  apply Nat.add_le_add
  exact (x a).1.amt.property.trans <| Nat.pow_le_pow_right (by decide) <| Nat.le_add_left ..
  grind
  apply (hx.snd.signed_val.eq W xm.signed_val.add W Digits.ite hc (.const
      («k»:= 0) 0) hy.snd.signed_val _ hbd _
    (ν a (x a).2.property.trans
      <| Nat.pow_le_pow_right (by decide) <| Nat.le_succ _) hbd |>.and <| hc.imp <|
        hy.snd.signed_val.le F digits_limit yd _ (ν a (y a).2.property)
    k (by
      unfold limit
      cases threshold _ <;> decide : V limit _ natAbs ≤ 1).trans Nat.one_le_two_pow).mono
  diag_bound s

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s} : s.pidCodec.Easy «w» «S» 1 p →
    X blockCodec _ F letterCodec s Easy «w» «S» 1 x → (Q d certCodec s |>.Easy «w» «S» 1 (v · d)) →
        Test «w» «S» (s.B <| 10^1020) ν a Check F p a
    F x a <| v a :=
  by
  intro hp hx hv
  have hy  :=
    easy_pi_iff.mpr ν i (hv none |>.fst.apply <| Fin.last _).apply i |>.prod
        <| hv none |>.snd.fst.apply i
  have hstep i := test_step hp F hy.apply i F (hv none |>.snd.snd.apply <| Fin.last _).apply i i
  apply (sortNet s |>.test
    (sorter_quick hp μ _ _ test_letter_le) hx (hv · |>.fst) |>.and <| shiftNet s |>.test
    G shift_quick hp F bundleCodec s hy (hv · |>.snd.snd) |>.and <| test_all_fin hstep).mono
  diag_bound s [sort_depth s, sh_depth s, fast_letter s «w» |>.len_le, fast_bundle s «w» |>.len_le]
