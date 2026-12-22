-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
namespace Step
open Classical CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K} (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg <| x i) := (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I
abbrev desc (s : Parts P) := (P s.1).d s.2
abbrev J s := (A s.1).J <| desc P s
abbrev Choices := ∀ s, J A P s
abbrev alt s (t : J A P s) := (A s.1).alt _ t
def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry fun i s => J A P ⟨i,s⟩).trans
    <| Equiv.piCongrRight fun i => (A i).equiv _

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices ..) i := (A i).expand (P i) fun s => z ⟨i,s⟩
abbrev Data w := ∀ i, (P i).Data <| p.bits w

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans <| size_le_volume p.qpos c

theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans <| size_le_volume p.qpos c

theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(p.bits w * N) := by
  rw [Fintype.card_pi]
  simp_rw [Exhibit.data_card]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right <| by decide
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans <| (arity P).trans hv
  rwa [Fintype.sum_sigma] at h

variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h
theorem bill_next z :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s <| z s).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost ..).trans
      <| Finset.sum_congr rfl fun _ _ => (h i).charge ..

theorem accept_next z :
    (p.gate w N G).Accept j (bill <| nextTuple A P z) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j <| bill c)
        fun s => (alt A P s <| z s).e := by rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]

include P in
/-- Numerical value over an entire fiber. -/
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j <| bill c) (hv : volume p.q c ≤ N) :
    Near (err <| 4 * patchBits w * N)
      (G.coeff j (bill c) * ∏ i, (L i).weight (c i))
      <| ∑ u : Fiber A c, (p.gate w N G).coeff j (bill fun i => (u i).1) *
        ∏ i, (A i).output.weight (u i).1 := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    <| ∑ z , (p.gate ..).coeff j (bill <| nextTuple A P z) *
      ∏ i, (A i).output.weight (nextTuple ..)
  simp_rw [bill_next P h, fun i => (A i).weight _
    fun d t => ((h i).alt ..).small, fun i => (P i).weight <| p.wide (h i).ready]
  simp only [Fintype.prod_sum]
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
     ?_ (by simpa using data_count P  hv) ?_
  intro y _
  have hc := clip_prod p.B p.C p.L (patchBits w) N _ 
    _
    _
    _
    p.bpos (Nat.mul_pos (by decide) hw) (le_max_left ..)
    (hg.nonpos ha) ((parts_le P).trans hv) (fun s => (h s.1).factor_count _)
    fun s => by exact_mod_cast (h s.1).factor_old _ <| (y s.1).get s.2
    (fun s t => (h s.1).factor_alt ..) fun s => (h s.1).exact_expansion ..
  rw [Finset.sum_filter] at hc
  simp only [CostGate.coeff, Params.accept_sum, Params.exponent_sum,
    sum_cost P, sum_mass P, ha, hv, true_and, reduceIte, ite_mul, zero_mul]
  simpa only [Fintype.prod_sigma, Int.cast_prod] using hc
  unfold Params.C Params.bits
  ring_nf
  omega

variable [HasOpenLift] [SparseGenus]
theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j <| bill fun i => (u i).1) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -p.depth w N ≤ (p.gate w N G).exponent j (bill fun i => (u i).1) := by
  let P i := Classical.choice <| exhibit <| c i
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  change p.a * volume p.q (nextTuple A P z) ≤ N ∧
    _ ≤ (p.gate ..).exponent j (bill <| nextTuple A P z)
  obtain ⟨-,hv,hclip⟩ := (accept_next P h ..).mp ha
  rw [(by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (A i).mass .. : volume .. = ∑ s, (alt A P s _).mass p.q),
      bill_next P h, p.exponent_sum, sum_cost]
  obtain ⟨lower,hi⟩ := hclip.high_bound (fun s => ((h s.1).alt ..).lower)
    ((parts_le P).trans hv) p.lpos <| Nat.mul_pos (by decide) hw
  constructor
  have lo := hclip.2.1
  rw [← Params.sum_low, Params.B] at lo
  rw [← Params.sum_high, Params.B] at hi
  have har := (arity P).trans hv
  have cost := Finset.sum_le_sum (s := Finset.univ) fun s _ => ((h s.1).alt _ <| z s).shrink
  simp only [Params.allowance, Finset.sum_add_distrib,
    ← Finset.mul_sum, (by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (P i).terms : ∑ s, (desc P s).terms = ∑ i, b i), sum_mass
      P] at cost
  grind 
  unfold Params.depth
  push_cast
  simpa only [neg_mul] using lower

theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' }
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      fun e => -S ≤ e := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  obtain ⟨hv,he⟩ := bounds h hw ht  (fun i => .mk _ rfl) ha
  use Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he

theorem near {P } (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err <| 2*N)
      (bundleValue (fun i => (L i).full) G x j)
      <| bundleValue (fun i => (A i).output.full) (p.gate w N G) x j := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber fun i => (A i).back]
  let B := Finset.univ.filter fun c : ∀ i, (L i).Cfg <| x i =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N
  have hB c : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N
  simp [B]
  rw [← Finset.sum_subset B.subset_univ .., ← Finset.sum_subset B.subset_univ ..]
  refine Near.sum_budget (n := 4 * patchBits w * N)  ?_
    (Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      fun c hc => ((hB c).mp hc).2) ?_
  intro c hc
  obtain ⟨ha,hv⟩ := (hB c).mp hc
  exact fiber (fun i => Classical.choice <| exhibit _) h hw hg ha hv
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  unfold patchBits; omega
  intro c _ hc
  let P i := Classical.choice <| exhibit <| c i
  rw [← (equiv A P).sum_comp]
  apply Finset.sum_eq_zero
  intro z _
  erw [CostGate.coeff, ite_eq_right fun ha => hc <| (hB c).mpr <| ((accept_next P h z).mp
    ha).imp_right And.left, zero_mul]
  intro c _ hc
  by_cases hz : ∏ i, (L i).weight (c i) = 0
  rw [hz, Int.cast_zero, mul_zero]
  erw [CostGate.coeff, ite_eq_right fun ha => hc <| (hB c).mpr ⟨ha,hb.on_deck c ha hz⟩, zero_mul]
end Step

/-! ## The round schedule -/

namespace Params
variable (p : Params)
/-- Area allowance per slab, after `r` rounds. -/
def area m (s : Scale) r := 12^r * s.B m
def width t (s : Scale) r := 4096^r * s.B (t+1)
def cap t (s : Scale) r := (p.K+2)^r * s.B (t+50)
def dim r := 1 + 4*r
def terminals z (s : Scale) := s.N * s.B z
def quota z s r := p.a^(s.T-r) * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Bounds are checked directly at each round. -/
structure Plan m z t (s : Scale) e  where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^ s.B t ≤ 2^ s.B (t+1)
  basic_width r : 12*p.K ≤ width t s r
  buffer_le_cap {r} : r ≤ s.T → p.buffer (width t s r) ≤ p.cap t s r
  depth_ok {r} : r ≤ s.T → p.depth (width t s r) (p.quota z s r) ≤ s.D
  labels_ok {r d} : r ≤ s.T → d ≤ dim r →
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^ width t s r
  patch r : p.CanPatch <| width t s r
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^ s.B 1

variable (m z t : ℕ) (s : Scale)
theorem quota_step {r} (hr : r < s.T) : p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]

theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by simp [quota, terminals]

namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem quota_drop {r} (hr : r < s.T) : p.quota z s (r+1) < p.quota z s r := by
  rw [quota_step p z s hr]
  have hp : 0 < p.quota z s (r+1) :=
    Nat.mul_pos (Nat.pow_pos p.apos)
      <| Nat.mul_pos (Nat.mul_pos s.N_pos <| s.B_pos _) <| s.B_pos _
  simpa using Nat.mul_lt_mul_of_pos_right (π.shrink ▸ Nat.one_lt_two_pow <| by omega : ) hp
end Plan

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit ..
  well x : Well (U x) p.K (width t s r) (p.cap t s r) <| area m s r
  invariant {I } [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s) x j (hj : j ≤ 0) :
    Near (err <| p.quota z s r) (2^j * ∏ i, (S _).value (x i))
      (bundleValue (fun i => U <| a i) G x j) ∧
    Budgeted (fun i => U _) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -s.D ≤ v)
attribute [instance] Stage.finite
namespace Plan
variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) <| s.B t) :
    Nonempty <| p.Stage m z t s S 0 := by
  refine ⟨Unit,
      by simp [dim],
      Init.gate,
      ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩,
      fun x => Init.kit _ (hb x) <| hs x,
      fun x => ?_,
      ?_⟩
  simpa [width, area] using Init.well   _ _ _ π.initial
  intro I _ a ha x j hj
  constructor
  simpa  [Init.bundle _ _ _ hj] using (Near.refl _).mono <| err_nonneg _
  apply Init.budgeted _ _ _ <| (Nat.mul_le_mul_right _ ha).trans ..
  simp
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  apply s.B_mono
  omega

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r } (hr : r < s.T) (u : p.Stage m z t s S r) (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K) (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty <| p.Stage m z t s S <| r+1 := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r
  have := p.kpos; omega
  have hpos : 0 < width t s r
  omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep <| π.labels_ok hr.le u.dim_le
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r) u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_,
      ?_,
      _,
      p.gate_ok u.ok hpos <| π.depth_ok hr.le,
      fun x => (A x).output.full,
      ?_,
      ?_⟩
  rw [extended_card]
  apply (Nat.add_le_add_right u.dim_le 4).trans
  unfold dim; omega
  intro x
  rw [width, cap, area, pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
  exact (h x).well hw <| π.buffer_le_cap hr.le
  intro I _ a ha x j hj
  obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
  have ht : 4*p.a*p.K * ∑ i, b _ ≤ p.quota z s r :=
    (Nat.mul_le_mul_left _ ha).trans <| by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ π.reserve).trans
        <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos p.apos
  constructor
  rw [← Kit.Refines.value fun i => refines _] at hn
  have drop := π.quota_drop hr
  apply hn.trans_budget (Step.near (fun i => h _) hpos ((Nat.le_mul_of_pos_left _ <| Nat.mul_pos
    (Nat.mul_pos (by decide) p.apos) p.kpos).trans ht) u.ok <| hb.of_proj fun i => (refines
      _).toProj) drop
  omega
  exact Step.budgeted (fun i => h _) hpos ht (p.quota_step _ _ hr).le <| π.depth_ok hr.le

theorem finish (u : p.Stage m z t s S s.T) : Nonempty <| Compression s z t S := by
  refine ⟨.mk u.D (u.dim_le.trans π.dimensions) u.G u.ok.slope u.ok.limit u.U (fun x => (u.well
    x).tiny π.final_width π.final_cap) ?_ ?_⟩
  intro I _ a ha x j hj
  simpa [ p.quota_end] using (u.invariant a ha x j hj).1
  intro I _ a ha x j hj c
  change u.G.Accept .. → _
  intro h
  have hb := (u.invariant a ha x j hj).2
  rw [ite_eq_right s.T_pos.ne', quota_end] at hb
  obtain ⟨hv,hd⟩ := hb c h
  use (size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) <| s.B t) :
    Nonempty <| Compression s z t S := by
  suffices h : ∀ r ≤ s.T, Nonempty _ from
    π.finish <| Classical.choice <| h s.T le_rfl
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih <| by omega
    obtain ⟨sp,hsp⟩ := sep _
    apply π.advance hr u _ sp hsp
    intro x
    calc
      b x ≤ Nat.card _ := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
end Plan
/-! ## Comparing costs at large scales -/

open Filter
/-- Take one explicit threshold exceeding all fixed parameters. Upper bounds
on the round and dimension feed directly into the logarithmic estimates. -/
theorem plan e (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s , T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  use m + t+50 + z + e + p.K + p.a + p.L + w + 4*p.a*p.K + 12*p.K +
    p.K*p.q^p.K + p.B + (p.H+p.M)*2 + p.K+1
  intro s hs
  have hm : m ≤ s.T
  omega
  have ht : t+50 ≤ s.T
  omega
  have hK : p.K ≤ s.T
  omega
  have hT : s.T ≤ s.B 1
  diag_bound s
  have hlo r : s.B 1 ≤ width t s r :=
    (s.B_mono <| by omega).trans <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
  have hhi {r} (hr : r ≤ s.T) : width t s r ≤ s.B (t+13)
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ <| Nat.pow_le_pow_right (by decide) hr
  have slack C Z (h : Z+C ≤ s.B 1) {r} (hr : r ≤ s.T) : Z + C * width t s r ≤ s.B (t+14)
  rw [show t+14 = 1+(t+13) by omega, s.B_add 1]
  apply le_trans _ <| Nat.mul_le_mul_right _ h
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ <| s.B_pos _) <| Nat.mul_le_mul_left _ <| hhi hr
  refine ⟨ha, by omega, ?_, fun r => le_trans (by omega) <| hlo r, ?_, ?_, ?_, ?_,
    by diag_bound s, ?_, ?_⟩
  rw [s.B_eq m, ← pow_add, s.B_add]
  apply Nat.pow_le_pow_right <| by decide
  apply le_trans _ <| Nat.mul_le_mul_left _ (by diag_bound s [hm] : m*s.T+1 ≤ s.B 1)
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ <| s.B_pos _) _
  intro r hr
  rw [buffer, patchBits, ← mul_assoc]
  exact (slack _ _ (by omega) hr).trans <| (s.B_mono <| by omega).trans
    <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by omega
  intro r hr
  rw [depth, width, quota, terminals, Scale.D, pow_two,
    show ∀ a b c d , a * (b * (s.N * c * d)) = s.N * (a * b * c*d)
      from fun _ _ _ _ => by ac_rfl, s.B_eq _, s.B_eq z]
  diag_bound s [hr, show p.L ≤ s.T by omega, show t+1 ≤ s.T by omega,
    show p.a ≤ s.T by omega, show z ≤ s.T by omega]
  intro r d hr hd
  apply le_trans _ <| Nat.pow_le_pow_right (by decide) <| hlo r
  rw [cap, area, s.B_eq m, s.B_eq _]
  diag_bound s [hm,ht,show e ≤ s.T by omega,hK,hr,hd]
  intro r
  exact hw _ <| (le_trans (by omega) <| hlo r).trans <| by unfold patchBits; omega
  simpa using (slack _ 0 (by omega) le_rfl).trans <| s.B_mono <| by omega
  rw [cap, s.B_eq _]
  diag_bound s [hK,ht]
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] : PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme <| 12 * 2^(m+1)
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := .mk (2^(m+1)) K M (Nat.pow_pos <| by decide) hK
  obtain ⟨T,hT⟩ := p.plan m z t e rfl <| exp p.L p.H p.ML <| p.ML.trans_le p.LH
  use T, fun s hs _ _ _ => (hT s hs).compress sep
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
