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
    {L : Q i CutDeck F b i D p.rate p.K} (A : Q i V L i Catalog F Extended D)
    {x : Q i Fin F b i → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : Q i L i |>.Cfg <| x i) := (i : I) → {«u» // V A i back «u» = c i}

variable {c : Q i V L i Cfg F x i}
  («P» : Q i V L i Exhibit F c i)

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × V «P» i I
abbrev desc (s : Parts «P») := «P» s.1 |>.d s.2
abbrev «J» s := A s.1 |>.«J» <| desc «P» s
abbrev Choices := Q s «J» A «P» s
abbrev alt s (t : «J» A «P» s) := A s.1 |>.alt _ t
def equiv : Choices A «P» ≃ Fiber A c :=
  (Equiv.piCurry μ i s «J» A «P» mk i s).trans
    <| Equiv.piCongrRight ν i A i |>.equiv _

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices ..) i := A i |>.expand F «P» i (z ⟨i,·⟩)
abbrev Data «w» := Q i «P» i |>.Data <| p.bits «w»

variable {«w» «Z» n N «S» «G» j} [Fintype I]
theorem parts_le : Fintype.card F Parts «P» ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum μ i _ «P» i |>.parts).trans <| size_le_volume p.qpos c

theorem sum_mass : S s X desc «P» s mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ «P» i |>.mass p.q

theorem sum_cost : S s X desc «P» s cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ «P» i |>.cost

theorem arity [SparseGenus] : p.rate * S s X desc «P» s «k» ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum μ i _ «P» i |>.bound).trans <| size_le_volume p.qpos c

variable {A} (h : Q i p.Correct «w» «Z» n «G» F A i)
include h
theorem bill_next z :
    bill W nextTuple A «P» z =
      S s p.tariff «w» «G» X desc «P» s cost (desc «P» s |>.mass p.q) (alt A «P» s <| z s).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ A i |>.cost .. |>.trans
      <| Finset.sum_congr rfl μ _ _ h i |>.charge ..

theorem accept_next z :
    (p.gate «w» N «G»).Accept j F bill W nextTuple A «P» z ↔
      G.Accept j F bill c ∧ volume p.q c ≤ N ∧
      Clip p.B p.L F patchBits «w» N G G.exponent j F bill c
        ν s (alt A «P» s <| z s).e := by rw [bill_next «P» h, p.accept_sum, sum_mass, sum_cost]

include «P» in
/-- Numerical value over an entire fiber. -/
theorem fiber [SparseGenus] : OVal «w» → GateOK «G» «S» → G G.Accept j F bill c → volume p.q c ≤ N →
    Near F err M M 4 F patchBits «w» N
      (G.coeff j F bill c * ∏ i, V L i weight F c i) (∑ «u» : Fiber A c, (p.gate «w» N «G»).coeff j
          (bill («u» · |>.1)) *
        ∏ i, (A i).output.weight («u» i).1) := by
  intro hw hg ha hv
  rw [← equiv A «P» |>.sum_comp]
  change Near _ _
    <| S z (p.gate ..).coeff j F bill W nextTuple A «P» z *
      ∏ i, (A i).output.weight Res nextTuple
  simp_rw [bill_next «P» h, ν i A i |>.weight _
    μ d t h i |>.alt .. |>.small, ν i «P» i |>.weight <| p.wide V h i ready]
  simp only [Fintype.prod_sum]
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits «w» * N)
     J (by simpa using (by
       rw [Fintype.card_pi]
       simp_rw [Window.Boundary.card]
       rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
       apply Nat.pow_le_pow_right <| by decide
       apply Nat.mul_le_mul_left
       have h := Nat.le_mul_of_pos_left _ p.rate_pos |>.trans <| arity «P» |>.trans hv
       rwa [Fintype.sum_sigma] at h : Fintype.card G Data «P» «w» ≤ eK  M F p.bits «w» N)) J
  intro y _
  have hc := clip_prod p.B p.C p.L F patchBits «w» N _
    _
    _
    _
    p.bpos G Nat.mul_pos (by decide) hw Res le_max_left
    F hg.nonpos ha (parts_le «P» |>.trans hv) (ν s h s.1 |>.factor_count _)
    ν s by exact_mod_cast h s.1 |>.factor_old _ <| y s.1 |>.get s.2
    (μ s t h s.1 |>.factor_alt ..) ν s h s.1 |>.exact_expansion ..
  rw [Finset.sum_filter] at hc
  simp only [CostGate.coeff, Params.accept_sum, Params.exponent_sum,
    sum_cost «P», sum_mass «P», ha, hv, true_and, reduceIte, ite_mul, zero_mul]
  simpa only [Fintype.prod_sigma, Int.cast_prod] using hc
  unfold Params.C Params.bits
  ring_nf
  omega

variable [HasOpenLift] [SparseGenus]
section
variable (hw : OVal «w») (ht : 4*p.a*p.K * S i b i ≤ N)
include hw ht
theorem bounds («u» : Fiber A c) (ha : p.gate «w» N «G» |>.Accept j <| bill («u» · |>.1)) :
    p.a * volume p.q («u» · |>.1) ≤ N ∧
      -p.depth «w» N ≤ (p.gate «w» N «G»).exponent j (bill («u» · |>.1)) := by
  let «P» i := Classical.choice <| exhibit <| c i
  obtain ⟨z,rfl⟩ := equiv A «P» |>.surjective «u»
  change p.a * volume p.q W nextTuple A «P» z ≤ N ∧
    _ ≤ (p.gate ..).exponent j F bill W nextTuple A «P» z
  obtain ⟨-,hv,hclip⟩ := accept_next «P» h .. |>.mp ha
  rw [(by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl μ i _ A i |>.mass .. : volume .. = S s (alt A «P» s _).mass p.q),
      bill_next «P» h, p.exponent_sum, sum_cost]
  obtain ⟨lower,hi⟩ := hclip.high_bound (ν s h s.1 |>.alt .. |>.lower)
    (parts_le «P» |>.trans hv) p.lpos <| Nat.mul_pos (by decide) hw
  constructor
  have lo := hclip.2.1
  rw [← Params.sum_low, Params.B] at lo
  rw [← Params.sum_high, Params.B] at hi
  have har := arity «P» |>.trans hv
  have cost := Finset.sum_le_sum (s := Finset.univ) μ s _ (h s.1 |>.alt _ <| z s).shrink
  simp only [Params.allowance, Finset.sum_add_distrib,
    ← Finset.mul_sum, (by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl μ i _ «P» i |>.terms : S s X desc «P» s terms = S i b i), sum_mass
      «P»] at cost
  grind
  unfold Params.depth
  push_cast
  simpa only [neg_mul] using lower

theorem budgeted {N' } : N ≤ p.a * N' → p.depth «w» N
    ≤ «S» → Budgeted (A · |>.output.full) W p.gate «w» N «G» x j p.q N'
      (-«S» ≤ ·) := by
  intro hf _ «u»
  let pr i := A i |>.output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  obtain ⟨hv,he⟩ := bounds h hw ht  (ν i .«mk» _ rfl) ha
  use Nat.le_of_mul_le_mul_left F hv.trans hf p.apos, le_trans (by omega) he
end

theorem near {«P»}: OVal «w» → S i b i ≤ N → GateOK «G» «S» → Budgeted
    (L · |>.full) «G» x j p.q N «P» →
    Near F err M 2 N
      (bundleValue (L · |>.full) «G» x j) (bundleValue (A · |>.output.full)
          W p.gate «w» N «G» x j) :=
  by
  intro hw ht hg hb
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (A · |>.back)]
  let «B» := Finset.univ.filter fun c : Q i L i |>.Cfg <| x i =>
    G.Accept j F bill c ∧ volume p.q c ≤ N
  have hB c : c ∈ «B» ↔ G.Accept j F bill c ∧ volume p.q c ≤ N
  simp [«B»]
  rw [← Finset.sum_subset B.subset_univ .., ← Finset.sum_subset B.subset_univ ..]
  refine Near.sum_budget (n := 4 * patchBits «w» * N)  J
    (Ready.count (h · |>.ready) p.qpos p.kpos hw ht «B»
      μ c hc hB c |>.mp hc |>.2) J
  intro c hc
  obtain ⟨ha,hv⟩ := hB c |>.mp hc
  exact fiber (ν i Classical.choice <| exhibit _) h hw hg ha hv
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  unfold patchBits; omega
  intro c _ hc
  let «P» i := Classical.choice <| exhibit <| c i
  rw [← equiv A «P» |>.sum_comp]
  apply Finset.sum_eq_zero
  intro z _
  erw [CostGate.coeff, ite_eq_right ν ha hc <| hB c |>.mpr <| accept_next «P» h z |>.mp
    ha |>.imp_right And.left, zero_mul]
  intro c _ hc
  by_cases hz : ∏ i, V L i weight F c i = 0
  rw [hz, Int.cast_zero, mul_zero]
  erw [CostGate.coeff, ite_eq_right ν ha hc <| hB c |>.mpr mk ha hb.on_deck c ha hz, zero_mul]
end Step

/-! ## The round schedule -/

namespace Params
variable (p : Params)
/-- Area allowance per slab, after `r` rounds. -/
def area m (s : Scale) r := 12^r * s.B m
section
variable (t) (s : Scale)
def width r := 4096^r * s.B u t
def «cap» r := B p.K 2^r * s.B B t 50
end
def dim r := 1 + 4*r
def terminals z (s : Scale) := s.N * s.B z
def quota z s r := p.a^ C s.T r * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Bounds are checked directly at each round. -/
structure Plan m z t (s : Scale) e  where
  shrink : p.a = eK  u m
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^ s.B t ≤ 2^ s.B u t
  basic_width r : 12*p.K ≤ width t s r
  buffer_le_cap {r} : r ≤ s.T → p.buffer W width t s r ≤ p.cap t s r
  depth_ok {r} : r ≤ s.T → p.depth W width t s r W p.quota z s r ≤ s.D
  labels_ok {r d} : r ≤ s.T → d ≤ dim r →
    overhead p.K e W area m s r W p.cap t s r d ≤ 2^ width t s r
  patch r : p.CanPatch <| width t s r
  dimensions : dim s.T ≤ s.B 1
  final_width : u p.K * width t s s.T ≤ s.B B t 100
  final_cap : p.cap t s s.T ≤ 2^ s.B 1

variable (m z t) (s : Scale)
theorem quota_step {r} : r < s.T → p.quota z s r = p.a * p.quota z s u r := by
  intro hr
  rw [quota, quota, show s.T-r = u C s.T u r  by omega, pow_succ', mul_assoc]

theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by simp [quota, terminals]

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {«X» : Type} {b : «X» → ℕ}
  («S» : Q x Slab F b x)

structure Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  «G» : CostGate D
  ok : GateOK «G» s.D
  U : Q x Kit ..
  well x : Well F U x p.K W width t s r W p.cap t s r <| area m s r
  invariant {I } [Fintype I] (a : I → «X»)
      (ha : S i b F a i ≤ terminals z s) x j : j ≤ 0 → Near F err W p.quota z s r (eK j * ∏ i,
          V «S» _ value F x i)
      (bundleValue (ν i U <| a i) «G» x j) ∧
    Budgeted (ν i U _) «G» x j p.q W p.quota z s r
      (if r = 0 then k True else ν v -s.D ≤ v)
attribute [instance] Stage.finite
namespace Plan
variable {p m z t s «S»} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem finish («u» : p.Stage m z t s «S» s.T) : Nonempty <| Compression s z t «S» := by
  refine ⟨.«mk» u.D F u.dim_le.trans π.dimensions u.G u.ok.slope u.ok.limit u.U (ν x u.well
    x |>.tiny π.final_width π.final_cap) J J⟩
  intro I _ a ha x j hj
  simpa [ p.quota_end] using u.invariant a ha x j hj |>.1
  intro I _ a ha x j hj c
  change u.G.Accept .. → _
  intro h
  have hb := u.invariant a ha x j hj |>.2
  rw [ite_eq_right s.T_pos.ne', quota_end] at hb
  obtain ⟨hv,hd⟩ := hb c h
  use size_le_volume p.qpos c |>.trans hv, hd, u.ok.nonpos h

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : Q n ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ B n 2^e)
    (hb : Q x OVal b x) (hs : Q x «S» x |>.Small F s.B m <| s.B t) :
    Nonempty <| Compression s z t «S» := by
  have auxLemma [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r } (hr : r < s.T) («u» : p.Stage m z t s «S» r) (hb : Q x b x ≤ area m s r)
    (sep : SepScheme W area m s r p.rate p.K) (hsep : Nat.card sep.alphabet ≤ B W area m s r 2^e) :
    Nonempty <| p.Stage m z t s «S» <| u r
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r
  have := p.kpos; omega
  have hpos : OVal width t s r
  omega
  choose L ref ready using ν x reset F u.well x h4 F hb x sep hsep <| π.labels_ok hr.le u.dim_le
  choose A h using ν x p.catalog F ready x F π.patch r u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_,
      J,
      _,
      p.gate_ok u.ok hpos <| π.depth_ok hr.le,
      (A · |>.output.full),
      J,
      J⟩
  rw [extended_card]
  apply Nat.add_le_add_right u.dim_le 4 |>.trans
  unfold dim; omega
  intro x
  rw [width, «cap», area, pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
  exact h x |>.well hw <| π.buffer_le_cap hr.le
  intro I _ a ha x j hj
  obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
  have ht : 4*p.a*p.K * S i b _ ≤ p.quota z s r :=
    Nat.mul_le_mul_left _ ha |>.trans <| by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ π.reserve |>.trans
        <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos p.apos
  constructor
  rw [← Kit.Refines.value ν i refines _] at hn
  let localVal := p.quota z s u r
  have drop : localVal < p.quota z s r
  rw [quota_step p z s hr]
  have hp : OVal localVal :=
    Nat.mul_pos F Nat.pow_pos p.apos
      <| Nat.mul_pos G Nat.mul_pos s.N_pos F s.B_pos _ <| s.B_pos _
  simpa using Nat.mul_lt_mul_of_pos_right (π.shrink ▸ Nat.one_lt_two_pow <| by omega : ) hp
  apply hn.trans_budget (Step.near (ν i h _) hpos F X Nat.le_mul_of_pos_left _ G Nat.mul_pos G
      Nat.mul_pos (by decide) p.apos p.kpos trans ht u.ok <| hb.of_proj ν i refines
      _ |>.toProj) drop
  omega
  exact Step.budgeted (ν i h _) hpos ht (p.quota_step _ _ hr).le <| π.depth_ok hr.le
  suffices h : ∀ r ≤ s.T, Nonempty _ from
    π.finish <| Classical.choice <| h s.T le_rfl
  intro r hr
  induction r with
  | zero => refine ⟨Unit,
                by simp [dim],
                Init.gate,
                ⟨k by simp [Init.gate], k by simp [Init.gate], rfl, rfl⟩,
                ν x Init.kit _ F hb x <| hs x,
                ν x J,
                J⟩
            simpa [width, area] using Init.well   _ _ _ π.initial
            intro I _ a ha x j hj
            constructor
            simpa  [Init.bundle _ _ _ hj] using Near.refl _ |>.mono <| err_nonneg _
            apply Init.budgeted _ _ _ <| Nat.mul_le_mul_right _ ha |>.trans ..
            simp
            rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
            apply Nat.mul_le_mul_left
            rw [← s.B_add]
            apply s.B_mono
            omega
  | succ r ih =>
    obtain ⟨«u»⟩ := ih <| by omega
    obtain ⟨sp,hsp⟩ := sep _
    apply auxLemma hr «u» _ sp hsp
    intro x
    calc
      b x ≤ Nat.card _ := by
        simpa using Nat.card_le_card_of_injective _ («S» x).panel.root_injective
      _ ≤ s.B m := V hs x size
      _ ≤ _ := Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
end Plan
/-! ## Comparing costs at large scales -/

open Filter
/-- Take one explicit threshold exceeding all fixed parameters. Upper bounds
on the round and dimension feed directly into the logarithmic estimates. -/
theorem plan e : p.a = eK  u m → (tail «w» atTop Patch.CanExpand p.K p.M p.L p.H «w») →
    E «T» Q s «T» ≤ s.T → p.Plan m z t s e :=
  by
  intro ha patch
  obtain ⟨«w»,hw⟩ := eventually_atTop.mp patch
  use m + t+50 + z + e + p.K + p.a + p.L + «w» + 4*p.a*p.K + 12*p.K +
    p.K*p.q^p.K + p.B + B p.H p.M*2 + p.K+1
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
  let localVal := t+13
  have hhi {r} (hr : r ≤ s.T) : width t s r ≤ s.B localVal
  rw [show localVal = 12+u t by omega, s.B_add 12, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ <| Nat.pow_le_pow_right (by decide) hr
  have slack «C» «Z» (h : «Z»+«C» ≤ s.B 1) {r} (hr : r ≤ s.T) : «Z» + «C» * width t s r ≤ s.B B t 14
  rw [show t+14 = 1+localVal by omega, s.B_add 1]
  apply le_trans _ <| Nat.mul_le_mul_right _ h
  rw [add_mul]
  exact Nat.add_le_add G Nat.le_mul_of_pos_right _ F s.B_pos _ <| Nat.mul_le_mul_left _ <| hhi hr
  refine ⟨ha, by omega, J, ν r le_trans (by omega) <| hlo r, J, J, J, J,
    by diag_bound s, J, J⟩
  rw [s.B_eq m, ← pow_add, s.B_add]
  apply Nat.pow_le_pow_right <| by decide
  apply le_trans _ <| Nat.mul_le_mul_left _ (by diag_bound s [hm] : u M m s.T  ≤ s.B 1)
  exact Nat.add_le_add_right G Nat.le_mul_of_pos_left _ F s.B_pos _ _
  intro r hr
  rw [buffer, patchBits, ← mul_assoc]
  exact slack _ _ (by omega) hr |>.trans <| (s.B_mono <| by omega).trans
    <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by omega
  intro r hr
  rw [depth, width, quota, terminals, Scale.D, pow_two,
    show ∀ a b c d , a * M b M M s.N c d = s.N * M M M a b c  d
      from fun _ _ _ _ => by ac_rfl, s.B_eq _, s.B_eq z]
  diag_bound s [hr, show p.L ≤ s.T by omega, show u t ≤ s.T by omega,
    show p.a ≤ s.T by omega, show z ≤ s.T by omega]
  intro r d hr hd
  apply le_trans _ <| Nat.pow_le_pow_right (by decide) <| hlo r
  rw [«cap», area, s.B_eq m, s.B_eq _]
  diag_bound s [hm,ht,show e ≤ s.T by omega,hK,hr,hd]
  intro r
  exact hw _ <| X le_trans (by omega) F hlo r trans <| by unfold patchBits; omega
  simpa using slack _ 0 (by omega) le_rfl |>.trans <| s.B_mono <| by omega
  rw [«cap», s.B_eq _]
  diag_bound s [hK,ht]
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] : PatchImpliesCompression := by
  intro patch m z t _
  let localVal := eK  u m
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme <| 12 * localVal
  obtain ⟨«M», -, exp⟩ := patch K
  let p : Grammar.Params := .«mk» localVal K «M» (Nat.pow_pos <| by decide) hK
  obtain ⟨«T»,hT⟩ := p.plan m z t e rfl <| exp p.L p.H p.ML <| p.ML.trans_le p.LH
  use «T», fun s hs _ _ _ => hT s hs |>.compress sep
