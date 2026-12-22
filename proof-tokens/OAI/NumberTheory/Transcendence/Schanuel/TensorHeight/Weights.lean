-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Powers
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteGeneration
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# Grouping words and restricting to nonnegative weights
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative
set_option maxHeartbeats 50000
abbrev GradedTensor K S [Field K] := (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}
abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S := ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank (P : WeightedPrices K S I) (b : I → ℝ) : Submonoid <| GradedTensor K S where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    constructor
    intro i
    simp
    linarith  [h i, g i, (P.price i).mul_le x y]
    simp_all

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid <| GradedTensor K S) (n : ℕ) : WeightTest K S := fun x j => issue n x j ∈
  M

variable [NumberField K] [Places K]
def reserve (P : WeightedPrices K S I) (b : I → ℝ)
    (s : Set <| GradedTensor K S)  := Submonoid.closure <| s ∩ P.bank b
def Cashable (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) s c  :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) <| issues (reserve P b s) n

lemma batch (P : WeightedPrices K S I) b a δ :
    Batch <| Cashable P b a δ where
  mono h hs le := by
    apply h.mono _ _ fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx
    gcongr
    gcongr
  one := by
    simp  [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero, zero_mul, add_zero]
    exact HasSpanBound.one <| Submonoid.one_mem _
  mul hx hy := by
    simp  [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add, add_mul] 
    rw [add_add_add_comm <| _*δ, add_add_add_comm _]
    exact hx.mul hy fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs

variable {P : WeightedPrices K S I} {b : I → ℝ} {a δ : ℝ}
lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ} (hn : 0 < n)
    (h : HasSpanBound x (n*a + e) e (P.within (fun i => n * b i))) (le : e ≤ n*δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a + e) e (issues (reserve P b s) n) := by
    refine h.finite_mono fun y j _ hy => ?_
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha ..} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) fun i => n * b i) (hd : 0 < δ) :
    ∃ M , M.FG ∧ M ≤ P.bank b ∧
      ∃ c , ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a + (n*δ+c)) (n*δ+c) <| issues M n := by
  refine (fun H => ?_) <| (batch P b a δ).uniformly
    ((hf.inter_of_left _).image _ : A.generators.Finite) ?_
  obtain ⟨s, fs, c, g⟩ := H
  refine ⟨reserve .., ?_,
    Submonoid.closure_le.mpr Set.inter_subset_right,
    c, fun n x => g _⟩
  use (fs.inter_of_left <| P.bank b).toFinset
  simp; rfl
  rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
  change 0 < n at hn
  obtain ⟨⟨c, h⟩, m, hm, g⟩ := (hb n x hx).liquid (by positivity : 0 < n*δ)
  obtain ⟨s, fs, t⟩ := cash   hn h <| le_add_of_nonneg_left <| by positivity
  simp  [← mul_assoc _, ← Nat.cast_mul] at g
  obtain ⟨u, fu, k⟩ := cash (δ:=δ)  (Nat.mul_pos hm hn) g
    <| by rw [Nat.cast_mul, add_zero]; exact le_of_eq <| by ring
  have B := batch P b a δ
  refine ⟨_, fs.union fu, B.allpowers (B.mono t Set.subset_union_left le_rfl) hm ?_⟩
  exact B.mono k Set.subset_union_right le_rfl

omit [NumberField K] [Places K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M } (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha .., B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : GradedTensor K S →* _ := MonoidHom.snd ..
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B  := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set <| GradedTensor K S)
  have good t ht : t ∈ P.bank b ∧ 0 ≤ toAdd t.2
  have h : t ∈ cut w M
  exact hs ▸ Submonoid.subset_closure ht
  use ok h.1, h.2
  use B, s.finite_toSet.image _
  constructor
  rintro n x ⟨t, ht, e⟩ i
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨h, _⟩, pos⟩ := good t ht
  exact le_trans (le_add_of_nonneg_right <| mul_nonneg (P.nonneg _) <| by exact_mod_cast pos) <| h i
  have all t (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1)
  rw [← hs] at ht
  induction ht using Submonoid.closure_induction with
  | mem t ht =>
    rcases Nat.eq_zero_or_pos _ with hz | hp
    rw [(good t ht).1.2 hz, hz]; exact word_one
    exact word_single ⟨t, ht, rfl⟩ hp
  | one => exact word_one
  | mul _ _ _ _ h k => exact word_mul h k
  exact fun n x j h hj => all _ ⟨h,hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha ..} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) fun i => n * b i)
    (r : Raw ..) {c ε } (hc : 0 < c) (he : 0 < ε) (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha .., B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj ^ n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 0 < ε/8
  positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  use B, fb, cheap
  have large x : ∀ᶠ n : ℕ in atTop, x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually <| eventually_gt_atTop _
  filter_upwards [large <| -d, large <| d + bits (LocalIndex K)] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket  
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  apply (t _ _ _ rfl).trans
  intro w hw
  refine ((stock n _ hw _ w rfl).exit (by linarith  )
    (mul_nonneg hc.le <| Nat.cast_nonneg n) ?_
    fun y j hy _ => bank n y j hy).mono
    Set.Subset.rfl le_rfl ?_
  rw [bits_fun, Nat.card_fin]
  linarith  [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
    h2, bits_nonneg <| LocalIndex K]
  linarith  [h2, bits_nonneg <| LocalIndex K]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
