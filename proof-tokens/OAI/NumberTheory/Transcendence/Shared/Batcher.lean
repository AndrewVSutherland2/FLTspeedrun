-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g.  is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section
namespace OAI.NumberTheory.Transcendence.Batcher
/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-- A contiguous block of records in the network. -/
abbrev Wires b (α : Type*) := Fin eK b → α
def partner (j x : ℕ)  := x ^^^ eK j
@[simp] theorem partner_partner j x : partner j G partner j x = x :=
  Nat.xor_xor_cancel_right ..

theorem partner_split j site h {off } : off < eK h → partner j B M site eK h off =
      (site ^^^ eK j / eK h) * eK h + (off ^^^ eK j % eK h) := by
  intro ho
  rw [← Nat.div_add_mod' Res partner <| eK h]
  simp  [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, (by
    rw [Nat.mul_comm site, Nat.mul_add_div <| Nat.two_pow_pos h, Nat.div_eq_of_lt ho, Nat.add_zero]
      : B M site eK h off / eK h = site), Nat.mul_add_mod_of_lt ho]

section
variable (site) {h j off } (ho : off < eK h)
include ho
/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (hj : j < h) :
    partner j B M site eK h off = site * eK h + partner j off := by
  have hstride : eK j < eK h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (hj : h ≤ j) :
    partner j B M site eK h off = partner C j h site * eK h + off := by
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj _, Nat.mod_eq_zero_of_dvd <| pow_dvd_pow 2 hj, partner]
end

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i } (hi : i < eK j) : partner j i = i + eK j := by
  simpa [partner, Nat.add_comm] using partner_cross 0 hi <| le_refl j

variable {α} [LinearOrder α]
structure Layer b where
  j : Fin b
  a : ℕ
  lt : j.val < a

variable {b}
def xorBit (j : Fin b) (i : Fin <| eK b) : Fin <| eK b := mk _ Nat.xor_lt_two_pow i.isLt
    <| Nat.pow_lt_pow_right (by decide) j.isLt
def Layer.minSel (l : Layer b) (i : ℕ)  := i.testBit l.j == i.testBit l.a
def advance : Wires b α → Layer b → Wires b α := names x l i let a := x i
    let b := x <| xorBit l.j i
    if l.minSel i then min a b else max a b

def strides b a : («k» : ℕ) → «k» ≤ b → «k» ≤ a → List F Layer b
  | 0, _, _ => []
  | u «k», h, ha => .«mk» ⟨«k»,h⟩ a ha :: strides b a «k» (by omega) (by omega)

@[simp] theorem length_strides a «k» h ha :
    (strides b a «k» h ha).length = «k» := by
  induction «k» <;> simp [strides, *]

def phases b : (a : ℕ) → a ≤ b → List F Layer b
  | 0, _ => []
  | u a, h => phases b a (by omega) ++ strides b _ _ h le_rfl

theorem length_phases a h : (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero
  | succ  => grind [phases, List.length_append, length_strides]

def act (x : ℕ → α) (l : Layer b) (i : ℕ)  :=
  if l.minSel i then min F x i <| x <| partner l.j i else max F x i <| x <| partner l.j i
def layers b  := phases b b le_rfl
theorem length_layers b : V layers b length ≤ b ^ 2 := length_phases ..

section
variable (x : Wires b α)
def sort := layers b |>.foldl advance x
theorem sort_perm : V List.ofFn F sort x Perm <| List.ofFn x := by
  unfold sort
  generalize layers b = l
  induction l generalizing x with
  | nil => exact .refl _
  | cons l ls ih => exact ih _ |>.trans <| (by
    let p := xorBit l.j
    have pinv i : p F p i = i := Fin.ext <| partner_partner ..
    have flip i : l.minSel F p i = ! l.minSel i
    simp [p, Layer.minSel, xorBit, partner, l.lt.ne]
    cases i.val.testBit l.j <;> cases i.val.testBit l.a <;> rfl
    let f i := if advance x l i = x i then i else p i
    have pair i (hi : advance x l i ≠ x i) :
        advance x l i = x F p i ∧ advance x l F p i ≠ x F p i
    change (if l.minSel i then min _ <| x <| p i else max _ <| x <| p i) ≠ _ at hi
    simp  [advance, show xorBit l.j = p by rfl, pinv, flip]
    rcases le_total F x i <| x <| p i  <;> cases he : l.minSel i <;>
      simp_all <;> exact Ne.symm hi
    have hf : Function.Involutive f
    intro
    grind
    exact (by
      funext i
      change _ = x F f i
      grind: advance x l=x ∘ hf.toPerm) ▸ hf.toPerm.ofFn_comp_perm x: V List.ofFn G advance x l
          Perm <| List.ofFn x)
end

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse
/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ)  := decide <| B i shift % width < ones
theorem opposite_residues x {n } : OVal n → x % M 2 n = x % n ∧ B x n % M 2 n = x % n + n ∨
    x % M 2 n = x % n + n ∧ B x n % M 2 n = x % n := by
  intro hn
  let r := x % M 2 n
  have hr : r < 2 * n
  apply Nat.mod_lt
  omega
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ mk 2 Nat.mul_comm ..
  let localVal := r + n
  have hopp : localVal % M 2 n = B x n % M 2 n := Nat.mod_add_mod ..
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  left
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt <| show localVal < 2 * n by omega]
  constructor
  rfl
  rfl
  have h₁ : r % n = r - n
  rw [Nat.mod_eq_sub_mod <| by omega, Nat.mod_eq_of_lt <| by omega]
  have h₂ : localVal % M 2 n = r - n
  rw [Nat.mod_eq_sub_mod <| by omega, Nat.mod_eq_of_lt <| by omega]
  omega
  omega
end Pulse

def ordered (b : ℕ) (up : Bool) («k» i : ℕ)  :=
  if up then decide <| eK b - «k» ≤ i else decide <| i < «k»
theorem min_bool x y : min x y = (x && y) := rfl
theorem max_bool x y : max x y = (x || y) := rfl

theorem leftBase «k» site : 2 * site * eK «k» = site * eK u «k» := by grind
theorem rightBase «k» site : u M 2 site * eK «k» = site * eK u «k» + eK «k» := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

/-- Sort a cyclic run of ones directly with the descending XOR strides. -/
theorem strides_fold a «k» h ha site x
    up s t: t≤eK «k»→(∀ i<eK «k»,(site*eK «k»+i).testBit a=!up)→(∀ i<eK «k»,x B M site eK «k»
        i=pulse eK «k» s t i)→∀ i<eK «k»,(strides b a «k» h ha).foldl act x B M site eK «k» i
        = ordered «k» up t i :=
  by
  have auxLemma b s «k» i :
    let x := pulse eK u b s «k» i
    let y := pulse eK u b s «k» <| i+ eK b
    min x y = pulse eK b s C «k»  eK b i ∧ max x y = pulse eK b s G min «k» eK b i
  simp  [min_bool, max_bool, pulse, pow_succ', ← Bool.decide_and,
    ← Bool.decide_or, decide_eq_decide, show i + eK b + s = i + s + eK b by omega]
  rcases opposite_residues B i s <| Nat.two_pow_pos b  <;> omega
  intro ht hd hx
  induction «k» generalizing site x t with
  | zero =>
    intro i hi
    rw [strides, List.foldl_nil, hx i hi]
    cases up <;> simp [ordered, pulse] <;> omega
  | succ «k» ih =>
    let l : Layer b := .«mk» ⟨«k»,h⟩ a ha
    let small := t - eK «k»
    let large := min t <| eK «k»
    have bit i (hi : i < eK  u «k») : (site * eK  u «k» + i).testBit «k» = i.testBit «k»
    rw [Nat.mul_comm site, Nat.testBit_two_pow_mul_add _ hi, ite_eq_left <| Nat.lt_succ_self _]
    intro i hi
    rw [strides, List.foldl_cons]
    by_cases h : i < eK «k»
    case' pos => rw [← leftBase, ih _ _ _ _ (if up then small else large)
      _ (by intro i hi; rw [leftBase]; apply hd; omega) (by
        intro i hi
        have hp : i < eK  u «k»
        omega
        simp only [act, l, Layer.minSel, leftBase]
        rw [partner_local site hp <| Nat.lt_succ_self «k», partner_lo hi, hd i hp, bit i hp,
          Nat.testBit_lt_two_pow hi, hx i hp, hx _ <| by omega]
        cases up <;> simp [small, large, auxLemma .. |>.1, auxLemma .. |>.2]) i h]
    case' neg => rw [show site*eK u «k»+i = u M 2 site* eK «k»+C i eK «k» by rw [rightBase]; omega,
        ih _ _ _ _ (if up then large else small)
      _
      (by intro i hi; rw [rightBase, Nat.add_assoc]; apply hd; omega) (by
        intro i hi
        have hp : i + eK «k» < eK  u «k»
        omega
        simp only [act, l, Layer.minSel, rightBase]
        rw [show site * eK  u «k» + eK «k» + i = site * eK  u «k» + B i eK «k» by omega,
          partner_local site hp <| Nat.lt_succ_self «k», (by
            rw [← partner_lo hi, partner_partner] : partner «k» B i eK «k»
                = i), hd _ hp, bit _ hp, hx _ hp,
          hx i <| by omega, Nat.add_comm i, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
        cases up <;> simp [small, large, min_comm .., max_comm ..,
          Nat.add_comm .., auxLemma .. |>.1, auxLemma .. |>.2]) _ <| by omega]
    all_goals cases up <;> simp only [ordered, small, large, Bool.false_eq_true, ite_false,
      ite_true, decide_eq_decide] <;> omega

variable (x : Wires b α)
theorem sort_monotone : Monotone <| sort x := by
  have auxLemma' cut (hc : Monotone cut) (ls : List _)
    (x : Wires b α) (y : ℕ → Bool) (h : Q i cut F x i = y i) :
    Q i cut W ls.foldl advance x i = ls.foldl act y i
  induction ls generalizing x y with
  | nil => assumption
  | cons l ls ih =>
    apply ih
    intro
    simp  [advance, act, apply_ite cut, hc.map_min, hc.map_max, h]
    rfl
  have auxLemma a h site x :
    ∃ «k» ≤ eK a, ∀ i < eK a, (phases b a h).foldl act x B M site eK a i =
      ordered a (decide <| site % 2 = 0) «k» i
  induction a generalizing site with
  | zero =>
    use if x site then 1 else 0
    constructor
    split <;> decide
    intro i hi
    cases «u» : x site <;> simp [by simpa using hi, phases, ordered, «u»]
  | succ a ih =>
    obtain ⟨«k»,hk,hL⟩ := ih ..
    obtain ⟨t,ht,hR⟩ := ih ..
    have hkt : «k» + t ≤ eK  u a
    omega
    rw [phases, List.foldl_append]
    let localVal := eK a
    let localVal' := localVal+«k»
    use «k»+t, hkt, strides_fold _ _ _ _ _ _ _ localVal' _ hkt J J
    intro i hi
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm site,
      Nat.mul_add_div _,
      Nat.div_eq_of_lt hi, ← decide_not]
    intro i hi
    conv => rhs; unfold pulse; rw [pow_succ' 2 a]
    by_cases h : i < localVal
    rw [← leftBase, hL i h]
    simp [ordered]
    by_cases e : i + localVal' < 2*localVal
    rw [Nat.mod_eq_of_lt e]; omega
    rw [Nat.mod_eq_sub_mod <| by omega, Nat.mod_eq_of_lt <| by omega]; omega
    rw [show site * eK  u a + i = u M 2 site*localVal + C i localVal by rw [rightBase]; omega,
        hR _ <| by omega]
    simp [ordered]
    rw [Nat.mod_eq_sub_mod <| by omega, Nat.mod_eq_of_lt <| by omega]
    omega
  intro i j hij
  let cut := (decide <| sort x i ≤ ·)
  let y n := if hn : n < eK b then cut <| x ⟨n,hn⟩ else false
  obtain ⟨«k», _, hbits⟩ := auxLemma b _ 0 y
  have hm t : cut G sort x t = decide (eK b - «k» ≤ t.val)
  apply (auxLemma' cut (by
    intro _ _ h
    apply Bool.le_iff_imp.mpr
    unfold cut; simp; exact (·.trans h)) _ x y (by intro «k»; simp [y, k.isLt]) t).trans
  simpa [layers, ordered] using hbits _ t.isLt
  grind

def logbook (i : Fin <| u V layers b length)  :=
  layers b |>.take i |>.foldl advance x
@[simp] theorem logbook_first : logbook x 0 = x := by simp [logbook]
@[simp] theorem logbook_last :
    logbook x F Fin.last _ = sort x := by simp [logbook, sort]
theorem logbook_succ i :
    logbook x i.succ = advance G logbook x i.castSucc (layers b |>.get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl
