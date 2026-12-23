-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {A : Type*} [CommMonoid A] [SemilatticeSup A]
class SupDistrib A [CommMonoid A] [SemilatticeSup A]  where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible («R» : A → A → Prop)  where
  of_le {x y} : x ≤ y → «R» x y
  trans {x y z} : «R» x y → «R» y z → «R» x z
  mul_right {x y} z : «R» x y → «R» M x z M y z
  sup_le {x y z} : «R» x z → «R» y z → «R» (x ⊔ y) z
  one_le x : «R» 1 x

/-- A tropical price. -/
structure IsPrice («R» : A → A → Prop) (v : A → ℝ)  where
  mono {x y} : «R» x y → v x ≤ v y
  mul x y : v M x y = v x + v y
  sup x y : v (x ⊔ y) = max F v x F v y

section
variable («R» : A → A → Prop)
def IsPowerUnit («u» : A)  := Q x E n «R» x <| «u» ^ n

/-- Catalytic preorder. -/
def catalytic (x y : A)  := E c «R» M x c <| y * c
end

variable {«R» : A → A → Prop} {«u» x y z a b : A}
namespace Compatible
variable (hR : Compatible «R»)
include hR
lemma refl x : «R» x x := hR.of_le le_rfl
lemma mul_left z (h : «R» x y) : «R» M z x <| z * y := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

def mul (h : «R» x a) (g : «R» y b) := hR.trans G hR.mul_right _ h <| hR.mul_left _ g
lemma le_mul_right x y : «R» x <| x * y := by simpa   using hR.mul_left x <| hR.one_le y
lemma pow n (h : «R» x y) : «R» (x ^ n) <| y ^ n := by
  induction n with
  | zero => simp; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono x {m n } (h : m ≤ n) : «R» (x ^ m) <| x ^ n := by
  obtain ⟨«k», rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right ..

lemma powers_of_catalytic : IsPowerUnit «R» «u» → catalytic «R» x y → E «k» Q n «R» (x ^ n) <| y ^ n
    * «u» ^ «k» :=
  by
  rintro hu ⟨c, hc⟩
  obtain ⟨«k», hk⟩ := hu c
  use «k», ν n hR.trans Res hR.le_mul_right <| hR.trans (by
    induction n with
    | zero => simp; exact hR.refl _
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
      apply hR.trans <| hR.mul_left _ ih
      simpa [mul_left_comm] using hR.mul_left _ hc) <| hR.mul_left _ hk
end Compatible

namespace IsPrice
variable {v} (hv : IsPrice «R» v)
include hv
lemma one : v 1 = 0 := by simpa using hv.mul 1 1 |>.symm
lemma nonneg (hR : Compatible «R») x : Z v x := hv.one ▸ hv.mono F hR.one_le x
lemma pow x (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma weaken {«S» } (h : «S» ≤ «R») : IsPrice «S» v :=
  .«mk» (hv.mono <| h _ _ ·) hv.mul hv.sup
lemma scale {c } (hc : Z c) : IsPrice «R» (c * v ·) where
  mono h := mul_le_mul_of_nonneg_left F hv.mono h hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]
end IsPrice

lemma isPrice_zero : IsPrice «R» k 0 where
  mono _ := le_rfl
  mul _ _ := by simp
  sup _ _ := by simp

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

structure CancelOrder («R» : A → A → Prop)  extends Compatible «R» where
  cancel {x y c } : «R» M x c M y c → «R» x y
structure TotalOrder («R» : A → A → Prop)  extends CancelOrder «R» where
  total x y : «R» x y ∨ «R» y x

omit [SemilatticeSup A] in
lemma le_catalytic : «R» ≤ catalytic «R» := by
  intro _ _ h
  use 1
  simpa

/-- Multiplying witnesses combines two comparisons. The same argument handles
free cancellation and adjoining one comparison. -/
lemma Compatible.relax [SupDistrib A] (hR : Compatible «R») {I : Type*}
    (l r : I → A) : (Q i «R» F l i <| r i) → (E i l i = 1 ∧ r i = 1) → (R i j E «k» l «k» = l i
        * l j ∧ r «k» = r i * r j) → Compatible μ x y E i «R» M x F l i <| y * r i :=
  by
  rintro hl ⟨o, ho, ho'⟩ mul
  refine ⟨ν h by
    use o
    simpa [ho, ho'] using hR.of_le h, J, J, J,
    ν x by
    use o
    simpa [ho, ho'] using hR.one_le x⟩
  rintro x y z ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨«k», hk, hk'⟩ := mul ..
  use «k»
  rw [hk, hk', ← mul_assoc, mul_comm <| r i, ← mul_assoc]
  apply hR.trans <| hR.mul_right _ hi
  rw [mul_right_comm]
  exact hR.mul_right _ hj
  rintro x y z ⟨i, hi⟩
  use i
  rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hi
  rintro x y z ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨«k», hk, hk'⟩ := mul ..
  use «k»
  rw [hk, hk', SupDistrib.sup_mul, ← mul_assoc, ← mul_assoc z]
  apply hR.sup_le <| hR.mul hi <| hl j
  simpa  [mul_comm, mul_left_comm] using hR.mul hj <| hl i

/-- Impose comparison `a ≤ b`. -/
def impose («R» : A → A → Prop) (a b x y : A)  := E n «R» (x * b ^ n) <| y * (a ⊔ b) ^ n

section Impose
variable [SupDistrib A]
lemma CancelOrder.imposed (hR : CancelOrder «R») a b : CancelOrder <| impose «R» a b := by
  use hR.relax _ _
        (hR.pow · <| hR.of_le le_sup_right) ⟨0,pow_zero _,pow_zero _⟩
        μ i j receipt _ Res pow_add pow_add ..
  rintro x y c ⟨n, hn⟩
  rw [mul_right_comm, mul_right_comm _ c] at hn
  use n, hR.cancel hn

/-- A comparison implied by both choices already holds. Cancel one factor of
the join after shortening each branch by a single power. -/
lemma CancelOrder.of_both: CancelOrder «R» → impose «R» a b x y → impose «R» b a x y → «R» x y := by
  have auxLemma [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c
  grind [mul_comm, SupDistrib.sup_mul]
  rintro hR ⟨n, hn⟩ ⟨m, hm⟩
  rw [sup_comm b] at hm
  induction n generalizing m x y with
  | zero => simp_all
  | succ n ih =>
    induction m generalizing x y with
    | zero => simp_all
    | succ m ih' =>
      apply hR.cancel
      rw [auxLemma]
      rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc] at hn hm
      refine hR.sup_le G ih' J hm <| ih hn u m J
      simpa  [pow_succ', mul_comm, mul_assoc, mul_left_comm] using
        hR.mul hn <| hR.of_le (le_sup_left : a ≤ a ⊔ b)
      simpa  [pow_succ', mul_comm, mul_assoc, mul_left_comm] using
        hR.mul hm <| hR.of_le (le_sup_right : b ≤ a ⊔ b)
end Impose

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop)  :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    Q «S» Compatible «S» → «S» x y ∨ «S» a b → «S» p q

lemma CancelOrder.directedUnion {c : Set <| A → A → Prop}
    (hs : Local s c CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder μ x y ∃ s ∈ c, s x y where
  of_le h :=
    let .intro s hsc := hne
    receipt s hsc hs s hsc |>.of_le h
  one_le x :=
    let .intro s hsc := hne
    receipt s hsc hs s hsc |>.one_le x
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    use s, hsc, hs s hsc |>.cancel h
  mul_right z := fun receipt s hsc h => receipt s hsc hs s hsc |>.mul_right z h
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    use r, hrc, hs r hrc |>.trans W hsr _ _ h <| htr _ _ g
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    use r, hrc, hs r hrc |>.sup_le W hsr _ _ h <| htr _ _ g

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible «R»)
    {bad}: BadDirected bad → (R x y bad x y → ¬ catalytic «R» x y) → E «S» TotalOrder «S» ∧ «R»
        ≤ «S»
        ∧ R x y bad x y → ¬ «S» x y :=
  by
  intro hd ha
  obtain ⟨«S»,hRS,⟨hS,hs⟩,hmax⟩:= zorn_le_nonempty₀ {«S» | CancelOrder «S» ∧ R x y bad x y → ¬ «S» x
    y} (by
    intro c hc hchain t ht
    refine receipt _ ⟨CancelOrder.directedUnion (by grind) ⟨t, ht⟩ hchain.directedOn,
      J⟩ by
        intro s h _ _ p
        grind
    grind) _ ⟨by
      use hR.relax id id hR.refl (by simp) <| by simp
      rintro x y c ⟨d, hd⟩
      use c * d
      grind, ha⟩
  have violation a b (hn : ¬ «S» a b) : ∃ x y, bad x y ∧ impose «S» a b x y
  by_contra! h
  exact hn <| hmax ⟨hS.imposed .., h⟩ (by
    intro _ _ h
    use 0
    simpa) _ _ <| by
    use 1
    rw [pow_one, pow_one, mul_comm]
    exact hS.mul_left _ <| hS.of_le le_sup_left
  use «S», mk hS μ a b J, le_catalytic.trans hRS
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r <| hS.of_both   W hu _ (hS.imposed ..).toCompatible F .inl f J
  exact hu _ (hS.imposed ..).toCompatible <| .inr g

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y } (c : ℝ) (h : ∀ n : ℕ, OVal n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  let localVal := x - y
  obtain ⟨n, hn⟩ := exists_nat_gt <| max 0 <| c / localVal
  simp_all
  have hlt : c < n * localVal
  apply V div_lt_iff₀ F sub_pos.mpr hy mp
  grind
  grind

namespace TotalOrder
variable (hR : TotalOrder «R») (hu : IsPowerUnit «R» «u») (hn : ¬ «R» «u» 1)
include hR
lemma bracket (hu : IsPowerUnit «R» «u») x : E m «R» («u» ^ m) x ∧ «R» x («u» ^ u m) := by
  obtain ⟨«k», hk⟩ := hu x
  induction «k» with
  | zero =>
    use 0
    constructor
    simp; exact hR.one_le _
    exact hR.trans hk <| hR.pow_mono _ <| Nat.zero_le _
  | succ «k» ih =>
    rcases hR.total x <| «u» ^ «k»
    grind
    grind

include hn

include hu

lemma normalize : E v IsPrice «R» v ∧ v «u» = 1 := by
  have auxLemma x : ∃ p : ℝ, ∀ n : ℕ, OVal n → ∀ m : ℕ,
    («R» («u» ^ m) (x ^ n) → m ≤ n * p) ∧ («R» (x ^ n) («u» ^ m) → n * p ≤ m)
  have auxLemma {m n } (h : «R» («u» ^ m) <| «u» ^ n) : m ≤ n
  by_contra! hnm
  have g := hR.trans G hR.pow_mono _ hnm h
  exact hn <| hR.cancel (c := «u» ^ n) <| by simp_all [one_mul, pow_succ']
  let s := {a  | ∃ n : ℕ, OVal n ∧ ∃ m : ℕ, «R» («u» ^ m) (x ^ n) ∧ a = m / T n ℝ}
  have upper {n m : ℕ} (hn' : OVal n) (h : «R» (x ^ n) <| «u» ^ m) : m / T n ℝ ∈ upperBounds s
  rintro _ ⟨«k», hk, i, g, rfl⟩
  apply X div_le_div_iff₀ F Nat.cast_pos.mpr hk F Nat.cast_pos.mpr hn' mpr
  norm_cast
  apply auxLemma
  rw [pow_mul, pow_mul]
  apply hR.trans <| hR.pow n g
  rw [← pow_mul, mul_comm «k», pow_mul]
  exact hR.pow «k» h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu _
  use sSup s, names n hpos m ⟨ν h J, ν h J⟩
  exact V div_le_iff₀' F Nat.cast_pos.mpr hpos mp <| le_csSup ⟨_, upper Nat.one_pos hhi⟩ ⟨n, hpos,
    m, h, rfl⟩
  exact V le_div_iff₀' F Nat.cast_pos.mpr hpos mp <| csSup_le ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩ <|
    upper hpos h
  choose v hv using auxLemma
  have mono {x y} (h : «R» x y) : v x ≤ v y
  apply le_of_amortized 1
  intro n hpos
  obtain ⟨m, hl, hr⟩ := hR.bracket hu _
  apply hv x n hpos _ |>.2 hr |>.trans
  rw [Nat.cast_succ]
  exact add_le_add_left (hv y n hpos m |>.1 <| hR.trans hl <| hR.pow n h) _
  refine ⟨v, receipt mono J J, J⟩
  · intro x y
    apply le_antisymm
    all_goals
      apply le_of_amortized <| u 1
      intro n hp
      obtain ⟨i, hil, hir⟩ := hR.bracket hu _
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu _
      rw [mul_add]
    refine (hv _ n hp <| u i + u j).2 J |>.trans J
    rw [mul_pow, pow_add]; exact hR.mul hir hjr
    grind
    apply (add_le_add (hv x n hp _ |>.2 hir) <| hv y n hp _ |>.2 hjr).trans
    rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
    refine add_le_add_left (hv _ n hp _ |>.1 J) _
    simpa  [pow_add, mul_pow] using hR.mul hil hjl
  intro x y
  apply le_antisymm _ <| max_le w mono hR.of_le le_sup_left <| mono <| hR.of_le le_sup_right
  rcases hR.total .. with h|h
  exact le_max_of_le_right <| mono <| hR.sup_le h <| hR.refl _
  exact le_max_of_le_left <| mono <| hR.sup_le F hR.refl _ h
  obtain ⟨l, r⟩ := hv «u» 1 Nat.one_pos 1
  simpa using le_antisymm w r hR.refl _ <| l <| hR.refl _
end TotalOrder

/-! ### Comparison -/

section
variable [SupDistrib A]
lemma Compatible.weak_separate : Compatible «R» → IsPowerUnit «R» «u» →
    ¬ catalytic «R» x y → E v IsPrice «R» v ∧ v «u» = 1 ∧ v y ≤ v x :=
  by
  intro hR hu h
  let bad a b := a = x ∧ b = y
  obtain ⟨«S», hs, hRS, hbad⟩ := hR.exists_total (by
    rintro a b c d ⟨⟩ ⟨⟩
    grind : BadDirected bad) <| by grind
  have hn := hbad x y <| by grind
  obtain ⟨v, hv, hvu⟩ := hs.normalize (ν x let .intro n hn := hu x
    mk n hRS _ _ hn) <| by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    simp at g
    exact hn <| hs.trans W hRS _ _ hm <| hs.trans g <| hs.one_le _
  use v, hv.weaken hRS, hvu, hv.mono <| hs.total .. |>.resolve_left hn

/-- Tropical comparison principle. -/
theorem Compatible.iterates (hR : Compatible «R») (hu : IsPowerUnit «R» «u»)
    (h : Q v IsPrice «R» v → v x ≤ v y) m :
    E j OVal j ∧ «R» (x ^ M m j) (y ^ M m j * «u» ^ j) := by
  let localVal := m * 2
  obtain ⟨«k», hk⟩ := hR.powers_of_catalytic hu <| (by
    by_contra hn
    obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
    rw [hv.mul, hvu, hv.pow, hv.pow] at hle
    exact not_lt_of_ge hle <| lt_add_of_le_of_pos
      G mul_le_mul_of_nonneg_left (by simp_all) F Nat.cast_nonneg _ zero_lt_one : catalytic «R»
          (x ^ localVal) <| y ^ localVal * «u»)
  have hi := hk <| u «k»
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  use 2 * u «k»
  constructor
  omega
  exact hR.trans hi <| hR.mul_left _ <| hR.pow_mono _ <| by omega
end

/-! ### Price extension -/

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop)  where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L M x y B p q
  mul_upper {x y : A} {p q} : U x p → U y q → U M x y B p q
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) G max p q

def Consistent («R» : A → A → Prop) (L U : A → ℝ → Prop)  :=
  ∀ ⦃x y p q⦄, L x p → U y q → «R» x y → p ≤ q

variable {L U c p}
lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) <| n * p := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) <| n * p := by
  induction n with
  | zero => simpa using hC.upper hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

/-- Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] : Compatible «R» → IsPowerUnit «R» «u» → U «u» c →
    Constraints L U → Consistent «R» L U → E v IsPrice «R» v ∧ (R x p L x p → v x = p)
    ∧ R x p U x p → v x ≤ p :=
  by
  intro hR hu hc hC h
  by_cases hex : ∃ «w» d, L «w» d ∧ OVal d
  swap
  have hn {x p} (hx : U x p)  := h hC.one hx <| hR.one_le _
  exact ⟨_, isPrice_zero, by
    intro _ _ hx
    apply le_antisymm <| hn <| hC.upper hx
    grind, by omega⟩
  obtain ⟨«w», d, hw, hd⟩ := hex
  obtain ⟨«S», hs, hRS, g⟩ : E «S» TotalOrder «S» ∧ «R» ≤ «S» ∧ Consistent «S» L U
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  obtain ⟨«S», hs, hRS, hall⟩ := hR.exists_total (by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    use x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup G hC.mul_upper hy F hC.upper ha
      <| hC.mul_upper F hC.upper hx hb, by grind⟩
    rintro «S» hs (g|g)
    exact hs.trans G hs.mul_right _ g <| hs.of_le le_sup_left
    exact hs.trans G hs.mul_left _ g <| hs.of_le le_sup_right) (by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨«k», hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp <| le_of_amortized M «k» c μ n _ J
    exact h G hC.pow hx n G hC.mul_upper G hC.pow_upper hy n G hC.pow_upper hc «k»
        <| hk n: R x y bad x y → ¬ catalytic ..)
  use «S», hs, hRS
  intro
  grind
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit «S» «w»
  obtain ⟨«k», hk⟩ := exists_nat_gt <| c / d
  intro x
  obtain ⟨n, hn⟩ := hu x
  use «k» * n
  rw [pow_mul]; exact hs.trans W hRS _ _ hn <| hs.pow n
      <| hs.total .. |>.resolve_right ν huv not_lt_of_ge W g G hC.pow hw «k» hc huv
      <| div_lt_iff₀ hd |>.mp hk
  obtain ⟨v, hv, hvw⟩ : E v IsPrice «S» v ∧ v «w» = d
  obtain ⟨v, hv, hvw⟩ := hs.normalize hwu ν hw1 not_lt_of_ge W g hw F hC.upper hC.one hw1 hd
  exact receipt _ F hv.scale hd.le by grind
  -- The bounds follow by consistency on powers.
  have upper x p (hx : U x p) : v x ≤ p
  apply le_of_amortized d
  intro n _
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu _
  rw [← hv.pow]
  apply hv.mono hr |>.trans
  rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
  exact add_le_add_left W g G hC.pow hw m G hC.pow_upper hx n hl _
  refine ⟨v, hv.weaken hRS, names x p hx J, upper⟩
  refine le_antisymm W upper _ _ F hC.upper hx <| le_of_amortized d μ n _ J
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu _
  apply g G hC.pow hx n F hC.upper G hC.pow hw _ hr |>.trans
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left F hv.mono hl _
