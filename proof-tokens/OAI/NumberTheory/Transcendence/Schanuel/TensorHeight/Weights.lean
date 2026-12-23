-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Powers
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteGeneration
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# Grouping words and restricting to nonnegative weights
-/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open Filter Multiplicative
abbrev GradedTensor «K» «S» [Field «K»] := (Multiplicative ℕ × Obj «K» «S») × Multiplicative ℤ

variable {«K» «S»} [Field «K»] {I}
abbrev issue : ℕ → Obj «K» «S» → ℤ → GradedTensor «K» «S» := names n x j ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank («P»: WeightedPrices «K» «S» I) (b: I → ℝ): Submonoid
    <| GradedTensor «K» «S» where
  carrier := {t | P.within (toAdd t.1.1 * b ·) t.1.2 F toAdd t.2 ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨ν i J, k rfl⟩
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, «k»⟩ ⟨h, hx⟩ ⟨g, hy⟩
    constructor
    intro i
    simp
    linarith  [h i, g i, P.price i |>.mul_le x y]
    simp_all

/-- Payouts from an inventory, at a given length. -/
def issues: F Submonoid G GradedTensor «K» «S» → ℕ → WeightTest «K» «S»:=
    fun «M» n x j => issue n x j ∈
  «M»

variable [NumberField «K»] [Places «K»]
variable («P» : WeightedPrices «K» «S» I) (b )
def reserve (s : Set <| GradedTensor «K» «S»)  := Submonoid.closure <| s ∩ P.bank b
def Cashable a δ 
    (t : Multiplicative ℕ × Obj «K» «S») s c  :=
  let := toAdd t.1
  HasSpanBound t.2 B M this a B M this δ  c B M this δ  c <| issues W reserve «P» b s this

lemma batch  b a δ :
    Batch <| Cashable «P» b a δ where
  mono h hs le := by
    apply P h.mono names _ _ hx Submonoid.closure_mono G Set.inter_subset_inter_left _ hs hx
    gcongr
    gcongr
  one := by
    simp  [Cashable]
    exact HasSpanBound.one <| Submonoid.one_mem _
  mul hx hy := by
    simp  [Cashable, add_mul]
    rw [add_add_add_comm <| _*δ, add_add_add_comm _]
    exact hx.mul hy k k k k μ hr hs k Submonoid.mul_mem _ hr hs

variable {«P» : WeightedPrices «K» «S» I} {b : I → ℝ} {a δ}
lemma cash {n : ℕ} {x } {e c } : OVal n → HasSpanBound x B M n a e e (P.within
    (n * b ·)) → e ≤ n*δ + c → E s s.Finite ∧ Cashable «P» b a δ (ofAdd n, x) s c :=
  by
  intro hn h le
  have key : ∀ᶠ s : Finset G GradedTensor «K» «S» in atTop,
      HasSpanBound x B M n a e e G issues W reserve «P» b s n := by
    refine h.finite_mono fun y j _ hy => J
    filter_upwards [eventually_finset_mem_atTop <| issue ..] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, (hn.ne' · |>.elim)⟩
  obtain ⟨s, hs⟩ := key.exists
  exact receipt s s.finite_toSet hs.mono G add_le_add_right le _ le k k id

variable [Finite «S»] {A : Alpha ..} (hf : A.Finite) (hb : R n x (n,x) ∈ A → PowerBound «P» x
    M n a ν i n * b i)
include hf hb
/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock (hd : OVal δ) :
    E «M» M.FG ∧ «M» ≤ P.bank b ∧
      E c Q n Local x G Words A n HasSpanBound x B M n a B M n δ  c B M n δ  c <| issues «M» n := by
  refine (ν H J) <| batch «P» b a δ |>.uniformly
    (hf.inter_of_left _ |>.image _ : A.generators.Finite) J
  obtain ⟨s, fs, c, g⟩ := H
  refine ⟨reserve .., J,
    Submonoid.closure_le.mpr Set.inter_subset_right,
    c, μ n x g _⟩
  use V fs.inter_of_left F P.bank b toFinset
  simp; rfl
  rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
  change OVal n at hn
  obtain ⟨⟨c, h⟩, m, hm, g⟩ := hb n x hx |>.liquid (by positivity : OVal n*δ)
  obtain ⟨s, fs, t⟩ := cash   hn h p le_add_of_nonneg_left by positivity
  simp  [← mul_assoc _, ← Nat.cast_mul] at g
  obtain ⟨«u», fu, «k»⟩ := cash (δ:=δ)  G Nat.mul_pos hm hn g
    <| by rw [Nat.cast_mul, add_zero]; exact le_of_eq <| by ring
  have «B» := batch «P» b a δ
  refine receipt _ F fs.union fu B.allpowers W B.mono t Set.subset_union_left le_rfl hm J
  exact B.mono «k» Set.subset_union_right le_rfl

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem (r : Raw ..) {c ε } : OVal c → OVal ε → a + ε/2 + c + 2 * bits r.X ≤ 0 → ∃ «B» :
        Alpha .., B.Finite ∧
      (R n x (n,x) ∈ «B» → Q i P.price i x ≤ n * b i) ∧
      tail n atTop DualBound G Words A n M c n M cap ε 2  n (r.obj ^ n) →
        DualBound G Words «B» n M c n M ε n (r.obj ^ n) := by
  intro hc he room
  have : OVal ε/8
  positivity
  obtain ⟨«M», fg, ok, d, stock⟩ := stock hf hb this
  obtain ⟨«B», fb, cheap, bank⟩ : ∃ «B» : Alpha .., B.Finite ∧
    (R n x (n,x) ∈ «B» → Q i P.price i x ≤ n * b i) ∧
    ∀ n x j, issues «M» n x j → Z j → x ∈ Words «B» n
  let : GradedTensor «K» «S» →* _ := MonoidHom.snd ..
  obtain ⟨s, hs⟩ := fg_cut this fg
  let «B»  := (ν t (toAdd t.1.1, t.1.2)) '' T s F Set G GradedTensor «K» «S»
  have good t ht : t ∈ P.bank b ∧ Z toAdd t.2
  have : t ∈ cut ..
  exact hs ▸ Submonoid.subset_closure ht
  use ok this.1, this.2
  use «B», s.finite_toSet.image _
  constructor
  rintro n x ⟨t, ht, e⟩ i
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨this, _⟩, pos⟩ := good t ht
  exact le_trans (le_add_of_nonneg_right <| mul_nonneg F P.nonneg _ <| by exact_mod_cast pos) <|
      this i
  have all t (ht : t ∈ cut this «M») : t.1.2 ∈ Words «B» F toAdd t.1.1
  rw [← hs] at ht
  induction ht using Submonoid.closure_induction with
  | mem t ht =>
    rcases Nat.eq_zero_or_pos _ with hz | hp
    rw [(good t ht).1.2 hz, hz]; exact word_one
    exact word_single ⟨t, ht, rfl⟩ hp
  | one => exact word_one
  | mul _ _ _ _ this «k» => exact word_mul this «k»
  exact fun n x j this hj => all _ mk this hj
  use «B», fb, cheap
  have large x : ∀ᶠ n : ℕ in atTop, x < n*cap ε 8 :=
    tendsto_natCast_atTop_atTop.atTop_mul_const this K eventually eventually_gt_atTop _
  filter_upwards [large <| -d, large <| d + bits F LocalIndex «K»] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  apply P t _ rfl |>.trans
  intro this hw
  refine (stock n _ hw _ this rfl |>.exit (by linarith  )
    G mul_nonneg hc.le F Nat.cast_nonneg n J
    names y j hy k bank n y j hy).mono
    Set.Subset.rfl le_rfl J
  rw [bits_fun, Nat.card_fin]
  linarith  [mul_nonpos_of_nonneg_of_nonpos F Nat.cast_nonneg n room,
     bits_nonneg <| LocalIndex «K»]
  linarith  [ bits_nonneg <| LocalIndex «K»]
