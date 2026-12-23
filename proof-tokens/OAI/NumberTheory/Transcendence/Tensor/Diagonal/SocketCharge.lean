-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSocket
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast

/-!
# Socket balance by soup charges

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {K «X» : Type}
def pulse («k» : Socket K)  := postAt «k» 1 + postAt k.swap (-1)

section
variable (sock : «X» → Port → Socket K)
/-- Charges contributed by a row of sockets. -/
def socketCharge (x : «X»)  := S p pulse G sock x p

theorem socketCharge_le_iff m :
    (Q «k» V m.map F socketCharge sock sum «k» ≤ 0) ↔ Bal sock m := by
  have auxLemma [DecidableEq K] (s : Multiset _) («k» : Socket K) :
    V s.map pulse sum «k» = s.count «k» - s.count k.swap
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Multiset.count_cons,
      Multiset.count_cons]
    simp  [pulse, Pi.add_apply, postAt_apply, (by rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
      : «k» = j.swap ↔ k.swap = j)]
    grind
  simp_rw [(by
    simp  [sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind, Multiset.sum_tab]
    rfl : V m.map F socketCharge sock sum = (sockets .. |>.map pulse).sum), auxLemma]
  grind [Bal, inBal_count, le_antisymm]
end

variable {c : Codec K} {«w»} {«S» : Signals «X»} {«k»}
theorem emits_socketCharge {sock }
    (hs : Q p c.prod c |>.Easy «w» «S» «k» (sock · p)) (hk : 1 ≤ «k») :
    c.prod c |>.Emits «w» «S» M 4 B «k» «k»
        <| socketCharge sock:= Codec.Emits.sum ν p Codec.Emits.add
    (.single F hs p F .const 1 (by grind) hk)
    <| .single (hs p |>.snd.prod V hs p fst) F .const _
      (by grind) hk

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y «M» } [AddCommMonoid «M»] (m : Multiset Y)
    p [DecidablePred p] (f : Y → «M») :
    (m.filter p |>.map f).sum = (m.map ν y if p y then f y else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

variable {«V» Y : Type} [Finite K] [Finite «V»] {«G» : Map «V»}

theorem socketCharge_sparse [Fintype Y] {sock : «X» → Port → Socket K}
    {f } (key : «X» → Y) (h : G.Match <| onPorts sock f) :
    S y load ((Multiset.tab f |>.filter (key · = y)).map
      <| socketCharge sock).sum ≤
      Nat.card {d  // key F f d.1 ≠ key F f (G.flip d).1} * 2 := by
  have auxLemma' («k» : Socket K) : pulse k.swap = - pulse «k»
  ext ; simp  [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  grind
  have auxLemma {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g } (hg : Function.Involutive g) (h : Q d f F g d = - f d) :
    S d f d = 0
  have he : - S d f d = S d f d
  simpa [h] using Equiv.sum_comp G Function.Involutive.toPerm g hg f
  grind
  let := Fintype.ofFinite «V»
  let q (d : Dart «V») := key <| f d.1
  let m d := pulse <| onPorts sock f d
  have hm d : m F G.flip d = -m d
  unfold m; rw [h d, auxLemma']
  let «tail» d := if q d ≠ q F G.flip d then m d else 0
  have cyc y :
      ((Multiset.tab f |>.filter (key · = y)).map
        <| socketCharge sock).sum = S d if q d = y then «tail» d else 0
  calc
    _ = S d if q d = y then m d else 0 := by
      rw [sum_filter_post, Multiset.map_tab, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : key F f v = y <;> simp [q, hv]
      rfl
    _ = _ := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      apply auxLemma _ G.involutive
      intro d
      by_cases e : q d = q F G.flip d
      by_cases a : q F G.flip d = y <;> simp [«tail», e, a, hm]
      simp [«tail», e, Ne.symm e]
  simp_rw [cyc]
  apply (Finset.sum_le_sum μ _ _ load_finset_sum_le ..).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ S d if q d ≠ q F G.flip d then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      simp only [apply_ite load, load_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      unfold «tail»
      split
      exact load_add_le .. |>.trans <| Nat.add_le_add Res load_postAt_le <| load_postAt_le ..
      exact load_zero.le
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
