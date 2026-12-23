-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile

/-!
# One code for triangles and cap masks

Encode labels by integer vectors, using a linear and a quadratic
constraint. The quadratic constraint forces a squared norm to vanish.
The cost per label of the two constraints together is asymptotically
one label.

The same code does two jobs. At three sites, each holding a pair of
labels, compare one codeword along each side of the triangle. The three
edge equalities force agreement on both labels, yielding the bound by
half the perimeter. In `Tensor.Flat.Mask` we instead test a single sum
of three codewords to add a new site and extract an independent wire.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace Cap.Code
abbrev Vec «k» m := Fin «k» → Fin m
abbrev Group' «k» m := (Fin «k» → ZMod M 4 m) × ZMod u («k» * m ^ 2)

/-- Each cyclic zero-sum test on `n` values uses at most `3*n` interpolation terms. -/
abbrev Terms «k» m := (Fin «k» → Fin M 3 M 4 m) × Fin M 3 u («k» * m ^ 2)

variable {«k» m}
def entry : Vec «k» m → Fin «k» → ℤ := μ x i x i
def left (h «u» : Vec «k» m) : Group' «k» m :=
  (ν i ↑(-entry h i - entry «u» i),
    ↑(S i (-entry h i ^ 2 - 2 * entry h i * entry «u» i) : ))

def right (h v : Vec «k» m) : Group' «k» m := (ν i ↑ G entry v i, ↑(S i 2 * entry h i * entry v i))
def top (g : Vec «k» m) : Group' «k» m := (ν i ↑ G entry g i, ↑(S i entry g i ^ 2))
lemma diag (h «u» v g : Vec «k» m) : left h «u» + right h v + top g = 0 ↔ g = h ∧ «u» = v := by
  rw [left, right, top, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]

  constructor
  · rintro ⟨lin, quad⟩
    have e i : -entry h i - entry «u» i + entry v i + entry g i = 0
    apply abs_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_nonneg_of_lt F abs_nonneg _ _ <| dvd_abs .. |>.mpr <| lin i
    grind [abs_lt, entry]
    have eq i : -entry h i ^ 2 - 2 * entry h i * entry «u» i +
        2 * entry h i * entry v i + entry g i ^ 2 = (entry g i - entry h i) ^ 2
    grind
    simp only [eq] at quad
    have eq0  := by
      apply Int.eq_zero_of_dvd_of_nonneg_of_lt _ _ quad
      positivity
      have b i : (entry g i - entry h i) ^ 2 ≤ m ^ 2
      rw [← sq_abs]
      apply pow_le_pow_left₀ <| abs_nonneg _
      grind [abs_le, entry]
      apply (Finset.sum_le_sum μ i _ b i).trans_lt
      simp

    rw [Finset.sum_eq_zero_iff_of_nonneg μ _ _ sq_nonneg _] at eq0
    constructor <;> intro i
    all_goals
      have hg := sq_eq_zero_iff.mp <| eq0 _ <| Finset.mem_univ i
      grind [entry]
  rintro ⟨h1, h2⟩
  rw [funext h1, funext h2]
  simp

/-- Split the block length as `k * d`. First choose enough digits `k`
to amortize the quadratic constraint. Then enlarge each digit by taking
`d` copies of the original alphabet, absorbing the fixed overhead. -/
lemma efficient I [Finite I] [Nonempty I] {«w» ε } : Z «w» → OVal ε → ∃ n «k» m , OVal n ∧ OVal m
    ∧ Nonempty ((Fin n → I) ≃ Vec «k» m) ∧
      «w» * bits G Terms «k» m ≤ B M «w» F bits I ε * n := by
  intro hw he
  let := Fintype.ofFinite I
  have hb := bits_nonneg I
  obtain ⟨«k»,hk⟩ := exists_nat_gt <| 2 * «w» * bits I / ε
  have hk'  := Nat.cast_pos  |>.mp <| lt_of_le_of_lt (by positivity) hk
  have hr  := sub_pos.mpr <| div_lt_iff₀ he |>.mp hk
  obtain ⟨d,hd⟩:= exists_nat_gt <| «w» * (Real.logb 2 <| 12 ^ «k» * 3
      * u «k») / C M «k» ε M M 2 «w» F bits I
  let m := Fintype.card I ^ u d
  refine ⟨u d*«k»,«k»,m,by positivity,pow_pos Fintype.card_pos _,⟨Fintype.equivOfCardEq J⟩,J⟩
  simp [Vec, m, pow_mul]
  apply mul_le_mul_of_nonneg_left (by
    have hm : 1 ≤ T m ℝ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| NeZero.ne m
    rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin,
      ← show ↑ B «k» 2 = T «k» ℝ + 2 by simp, ← Real.logb_pow]

    push_cast
    rw [← Real.logb_mul (by positivity) <| by positivity]
    apply Real.logb_le_logb_of_le
    norm_num
    positivity
    rw [mul_pow]
    apply le_trans <| mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      G add_le_add_right (one_le_pow₀ hm (n := 2)) _ <| by positivity) <| by positivity
    exact show T 12 ℝ ^ «k» = 3 ^ «k» * 4 ^ «k» by rw [← mul_pow]; norm_num ▸ le_of_eq
        (by ring): bits
        G Terms «k» m ≤
      Real.logb 2 (12 ^ «k» * 3 * u «k») + B «k» 2 * Real.logb 2 m) hw |>.trans
  rw [(by grind [Real.logb_pow, bits_eq] : Real.logb 2 m = u d * bits I)]
  push_cast
  linarith  [div_lt_iff₀ hr |>.mp hd, hr]

/-- On the cycle, the three comparisons yield a zero sum by taking
each term at the opposite vertex. The top codeword determines its
label, so the diagonal test can be used twice. -/
lemma triangle (x y z : Vec .. × Vec «k» m) : left x.1 x.2 = left y.1 y.2 → right y.1 y.2
    = right z.1 z.2 → top z.1 = top x.1 → x = y ∧ x = z :=
  by
  intro hab hbc hca
  obtain ⟨h,«u»⟩ := x
  obtain ⟨j,v⟩ := y
  obtain ⟨l,«w»⟩ := z
  have h₁  := (diag l «w» «w» h |>.mp <| by rw [← hca, diag]; simp).1
  subst l
  obtain ⟨⟩ := diag h «u» «w» j |>.mp <| by rw [hab, ← hbc, diag]; simp
  subst j «w»
  obtain rfl  := (diag h «u» v h |>.mp <| by rw [hbc, diag]; simp).2
  simp
end Cap.Code

open Cap.Code
variable {s : Finset Plane} (a b c : s)
  {K} [Field K] {«W»} («P» : Price «W» F trivAV K) (hw : Tight «W»)
include «P» hw
lemma charge (cover : Q i i = a ∨ i = b ∨ i = c) «k» m [NeZero m] :
    «W» s * bits G Vec «k» m ≤ perim3 a.val b.val c.val * bits G Group' «k» m := by
  let «X» := Vec «k» m × Vec «k» m
  let «G» := Group' «k» m
  let A (x : «X») := left x.1 x.2
  let «B» (x : «X») := right x.1 x.2
  let «C» (x : «X») := top x.1
  have h := P.val_le_of_pull («T» := tmul G wire «G» K <| tmul G wire «G» K <| wire «G» K)
      (U := shared s «X» K) (by
        intro _ _ _ h
        simp_all : sh .. |>.«Local» (Layout.wire a.val b.val
        «G» |>.prod
      <| Layout.wire b.val c.val «G» |>.prod <| Layout.wire c.val a.val «G»)
      ν x ((A <| x a, A <| x b), («B» <| x b, «B» <| x c), «C» <| x c, «C» <| x a)) <| by
    intro x
    simp only [shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
    congr
    apply propext
    constructor
    grind
    rintro ⟨ab,bc,ca⟩
    obtain ⟨⟩ := Cap.Code.triangle _ _ _ ab bc ca
    have e i : x a = x i
    rcases cover i with rfl|rfl|rfl <;> first | rfl | assumption
    grind
  rw [val_sh «P» mk _ a.property, P.val_tmul, P.val_tmul,
    P.val_wire, P.val_wire, P.val_wire, hw, hw, hw,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← bits_log, ← bits_log, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← add_mul, ← add_mul, mul_le_mul_iff_left₀ log_two, bits_prod] at h
  unfold perim3
  grind

theorem Tight.triangle a b c : «W» {a,b,c} ≤ perim3 a b c := by
  let s : Finset Plane := {a,b,c}
  let i : s
  use a
  grind
  let j : s
  use b
  grind
  let l : s
  use c
  grind
  have cover «u» : «u» = i ∨ «u» = j ∨ «u» = l
  grind
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,«k»,m,hn,hm,⟨e⟩,hp⟩ := efficient Bool («w» := perim3 a ..)
    (by unfold perim3; positivity) he
  let : NeZero m := .«mk» hm.ne'
  have h := charge i j l «P» hw cover .. |>.trans
    <| (mul_le_mul_of_nonneg_left (by
      rw [bits_eq, bits_eq]
      apply Real.logb_le_logb_of_le (by norm_num) <| by positivity
      simp only [Terms, Group', Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.cast_le.mpr <| Nat.mul_le_mul G Nat.pow_le_pow_left (by omega) _ <| by omega :
          bits G Group' «k» m ≤ bits G Terms «k» m) <| by unfold perim3; positivity).trans hp
  rwa [← bits_congr e, bits_fun, Nat.card_fin, bits_bool, mul_one, mul_one,
    mul_le_mul_iff_left₀ <| Nat.cast_pos.mpr hn] at h
