module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.Partition
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeValuation

import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open World

variable {P Q R : Probe L I X}

section
variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f := le_iff.mpr fun _ _ h => (has_pull.mp h).1

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a := by
  refine le_antisymm ?_ (tap_le_pull f _ a)
  intro W x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr ⟨hx, has_tap.mpr ⟨ht.map _, ha.map _⟩⟩

theorem pull_sup (a : Plane) : (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_sup,has_pull,has_pull, ← and_and_left]

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) : F.pull a f ≤ G.pull a f := by
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull (a b : Plane) : (F.pull a f).shift b = (F.shift b).pull (a+b) f := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  change (W.shift b).Has _ _ ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) : F.pull b f = F.pull a f ⊔ tap b := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_pull]
  exact ⟨fun k => ⟨⟨k.1.mono (tap_mono h),k.2⟩,k.1⟩, fun k => ⟨k.2,k.1.2⟩⟩

theorem has_pull_send :
    W.Has (F.pull a f) x ↔
      W.Has (tap a : Probe L I X) x ∧ W.Has F (W.send f x) := has_pull

theorem has_transfer_send :
    W.Has (F.transfer f P) y ↔
      ∃ x, W.Has P x ∧ W.Has F (y - W.send f x) := has_transfer

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F := by
  exact fun _ _ hx => has_transfer_send _ _ |>.mpr ⟨0, has_zero, by simpa⟩

theorem len_transfer (h : tap a ≤ P) : (F.transfer f P).len = F.len - (F.pull a f).defect P := by
  have hsup : F.pull a f ⊔ P = P.ask F f := by
    refine ext fun W x => ?_
    rw [has_sup, has_pull_send, has_ask le_rfl]
    exact ⟨fun k => ⟨k.2,k.1.2⟩, fun k => ⟨⟨k.1.mono h,k.2⟩,k.1⟩⟩
  rw [transfer, defect, hsup, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  rw [add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer (h : tap a ≤ P) : (F.transfer f P).pull a f = P ⊓ F.pull a f := by
  refine ext fun W x => ?_
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  · rintro ⟨hx,z,hz,hf⟩
    refine ⟨z,hz,?_⟩
    rw [has_pull_send, map_sub]
    exact ⟨hx.sub (hz.mono h),hf⟩
  · rintro ⟨z,hz,hg⟩
    rw [has_pull_send,map_sub] at hg
    exact ⟨by simpa using hg.1.add (hz.mono h), z, hz, hg.2⟩

theorem le_transfer_iff (h : tap a ≤ P) : G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P := by
  constructor
  · intro k
    refine ⟨k.trans (transfer_le f F P), (pull_mono f k).trans ?_⟩
    rw [pull_transfer f F h]
    exact inf_le_left
  · rintro ⟨h₁,h₂⟩
    rw [le_iff]
    intro W y
    rw [has_transfer_send]
    rintro ⟨x,hx,hy⟩
    have k := hx.mono h₂
    rw [has_pull_send] at k
    simpa using (hy.mono h₁).add k.2

theorem exists_pull_interval (h : F ≤ G) (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P := by
  have ht := (tap_le_pull f F a).trans hp
  exact ⟨G.transfer f P, (le_transfer_iff f G F ht).mpr ⟨h,hp⟩,
    transfer_le f G P, by rw [pull_transfer f G ht, inf_eq_left.mpr hq]⟩

theorem defect_pull_le (a : Plane) : (F.pull a f).defect (G.pull a f) ≤ F.defect G := by
  have ht := tap_le_pull f G a
  have k := len_mono ((le_transfer_iff f F (F ⊓ G) ht).mpr ⟨inf_le_left,pull_mono f inf_le_right⟩)
  rw [len_transfer f F ht, le_sub_comm] at k
  rwa [defect_eq_sub_inf F G]

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a := by
  rw [← defect_tap_right (tap_le_pull f F a), ← defect_tap_right h, ← pull_tap (Y := Y) f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (h : tap a ≤ F) (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a := by
  have e : F.transfer f (tap a) = tap a := by
    refine le_antisymm ?_ ((le_transfer_iff f F _ le_rfl).mpr ⟨h,(pull_tap f a).le⟩)
    rw [le_iff]
    intro W y hy
    rw [has_transfer]
    let g := fun i => Function.invFun (f i)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine ⟨_, has_tap.mpr ⟨ht.map g,ha.map g⟩, has_zero.congr ?_⟩
    filter_upwards [hf] with i hi
    funext w
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl
  have k := len_transfer f F (a := a) le_rfl
  rw [e, defect_tap_right (tap_le_pull f F a)] at k
  change _ = F.len - (tap a : Probe L I Y).len
  rw [k, sub_sub_cancel]

theorem defect_pull_interval (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V := by
  -- The length change is antitone, so equality at the endpoints forces constancy.
  have swap {a b c d : Asymptotic u} (k : a - b ≤ c - d) : a - c ≤ b - d := by
    rw [sub_le_sub_iff, add_comm b]
    exact sub_le_sub_iff.mp k
  have constant {T} (h₀ : F ≤ T) (h₁ : T ≤ G) :
      (T.pull a f).len - T.len = (F.pull a f).len - F.len := by
    have lo := defect_pull_le f T F a
    have hi := defect_pull_le f G T a
    rw [defect_of_ge (pull_mono f h₀), defect_of_ge h₀] at lo
    rw [defect_of_ge (pull_mono f h₁), defect_of_ge h₁] at hi
    exact le_antisymm (swap lo) ((sub_eq_sub_iff_sub_eq_sub.mp h).ge.trans (swap hi))
  rw [defect, ← pull_sup, defect]
  exact sub_eq_sub_iff_sub_eq_sub.mp
    ((constant (hu₀.trans le_sup_left) (sup_le hu₁ hv₁)).trans (constant hv₀ hv₁).symm)

end

/-! ### Restriction to a subsector -/

@[simp] theorem res_self (P : Probe L I X) : P.res I = P := mk_rep P

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) : (P.res J).res K = P.res K := by
  refine ext fun _ _ => ?_
  rw [has_res k, has_res h, has_res (k.trans h)]
  exact ⟨fun x => ⟨x.1,x.2.2⟩, fun x => ⟨x.1,x.1.mono k,x.2⟩⟩

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J := by
  rw [le_iff]
  intro W x
  rw [has_res h, has_res h]
  exact fun hx => ⟨hx.1,hx.2.mono hle⟩

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) : (tapSeq s : Probe L I X).res J = tapSeq s :=
  (mk_res (Raw.tap s) h).symm

theorem res_tap (a : Plane) (h : J ≤ I) : (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q := by
  rw [← mk_rep P, ← mk_rep Q]
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect ((Q.rep.typed_port J).mono (fun _ ht => ht.mono h))
    (Q.rep.supplies_port J)

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) : (P ⊔ Q).res J = P.res J ⊔ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  exact and_and_left

theorem res_shiftSeq (P : Probe L I X) (s : ι → Plane) (h : J ≤ I) :
    (P.shiftSeq s).res J = (P.res J).shiftSeq s := by
  rw [← mk_rep P]
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

theorem res_ask (P : Probe L I X) (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (P.ask Q f).res J = (P.res J).ask (Q.res J) f := by
  refine ext fun W x => ?_
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, h.1.send _, h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f := by simp [pull, res_ask _ _ _ h, res_tap _ h]

/-! ### Additivity on sectors -/

open MeasureTheory Topology

private theorem separator_point (h : I.Split J K) (p q M ε : ℝ) (hε : 0 < ε) :
    ∃ a, (∀ r ∈ J, temp r a ≤ 0) ∧
      K.width (fun r => max (q - (p + temp r a)) 0) * M ≤ ε := by
  let a (n : ℕ) : Plane := (n : ℝ) • !₂[1,-K.lo]
  have ht n r : temp r (a n) = n * (r-K.lo) := by
    unfold a
    rw [temp_smul]
    simp [temp, sub_eq_add_neg]
  let f n r := max (q - (p + temp r (a n))) 0
  have hd : Tendsto (fun n => K.width (f n)) atTop (𝓝 0) := by
    unfold Sector.width
    rw [← integral_zero (G := ℝ) (μ := slopeVol.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => max (q-p) 0)
      (fun n => (show Continuous (f n) by unfold f; fun_prop).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem K.measurableSet] with r hr
      unfold f
      rw [Real.norm_of_nonneg (le_max_right ..), ht]
      have hb : 0 ≤ (n:ℝ) * (r-K.lo) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.1)
      exact max_le_max (sub_le_sub le_rfl (le_add_of_nonneg_right hb)) le_rfl
    · have he : ∀ᵐ r ∂slopeVol, r ≠ K.lo := Measure.ae_ne slopeVol _
      filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae he] with r hr ne
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.mpr (lt_of_le_of_ne hr.1 ne.symm))).eventually (eventually_ge_atTop (q-p))]
        with n hn
      unfold f
      rw [ht, max_eq_right (sub_nonpos.mpr (sub_le_iff_le_add'.mp hn))]
  obtain ⟨n,hn⟩ := ((hd.mul_const M).eventually (ge_mem_nhds (by simpa using hε))).exists
  refine ⟨a n, fun r hr => ?_,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hr.2.trans h.2.1.le))

/-- A translation making a probe lower (on J) while nearly dominating
any other prescribed probe (on K). Choose it pointwise so that even
bounds of unbounded temperature and group size work. -/
theorem separator (P Q : Probe L I X) (h : I.Split J K) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, ((P.res J).shiftSeq s ≤ P.res J) ∧
      (Q.res K).defect ((P.res K).shiftSeq s) ≤ Asymptotic.const u ε := by
  obtain ⟨p,hp⟩ := (P.res K).exists_tapSeq_le
  obtain ⟨q,hq⟩ := (Q.res K).exists_le_tapSeq
  choose s hs hd using fun i =>
    separator_point h (p i) (q i) (Real.log (Nat.card (X i))) ε hε
  refine ⟨s, ?_, (defect_mono hq (shiftSeq_le_shiftSeq_iff.mpr hp)).trans ?_⟩
  · apply le_trans _ (shiftSeq_zero _).le
    exact shiftSeq_mono _ (.of_forall fun i r hr => by simpa using hs i r hr)
  · rw [shiftSeq_tapSeq, defect_tapSeq, ← Asymptotic.mk_const]
    exact Asymptotic.monotone_mk fun i => by simpa using hd i

/-- Two stages of reading pay the original cost. Here P ≤ Q. -/
theorem defect_two_stage (hle : P ≤ Q) (s : ι → Plane) :
    Q.defect P = Q.defect (P.shiftSeq s ⊔ P) +
      (Q.shiftSeq s).defect (Q ⊔ P.shiftSeq s) := by
  have h : (Q.shiftSeq s).defect Q = (P.shiftSeq s).defect P :=
    le_antisymm (displacement_le ..) (displacement_le ..)
  rw [defect_of_ge hle]
  unfold defect at *
  rw [sup_left_comm Q, sup_eq_left.mpr hle, sup_left_comm (Q.shiftSeq s),
    sup_eq_left.mpr (shiftSeq_le_shiftSeq_iff.mpr hle),
    sup_comm (P.shiftSeq s) Q, sup_comm Q (Q.shiftSeq s)]
  rw [sub_add_sub_cancel']
  exact (sub_eq_sub_iff_sub_eq_sub.mp h).symm

/-- Use the separator to charge the J-cost and K-cost to successive stages. -/
theorem add_defect_le (hle : P ≤ Q) (h : I.Split J K) :
    (Q.res J).defect (P.res J) + (Q.res K).defect (P.res K) ≤ Q.defect P := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  obtain ⟨s,hj,hk⟩ := separator P Q h ε hε
  rw [defect_two_stage hle s, add_assoc]
  refine add_le_add ?_ ?_
  · simpa only [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
      using defect_res_le Q (P.shiftSeq s ⊔ P) h.left_le
  · refine le_trans ?_ (add_le_add (defect_res_le _ _ h.right_le) hk)
    rw [← defect_shiftSeq (Q.res K) (P.res K) s, res_sup _ _ h.right_le,
      res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
    apply le_trans (defect_triangle _ (Q.res K ⊔ (P.res K).shiftSeq s) _)
    rw [defect_of_ge le_sup_right]
    exact le_rfl

theorem len_split (P : Probe L I X) (h : I.Split J K) : P.len = (P.res J).len + (P.res K).len := by
  -- The putative discrepancy is monotone, and vanishes on all taps.
  let d (Q : Probe L I X) := Q.len - ((Q.res J).len + (Q.res K).len)
  have hm : Monotone d := by
    intro P Q hle
    unfold d
    have hadd := add_defect_le hle h
    rw [defect_of_ge hle, defect_of_ge (res_mono h.left_le hle),
      defect_of_ge (res_mono h.right_le hle)] at hadd
    rw [sub_add_sub_comm, le_sub_iff_add_le, sub_add_eq_add_sub] at hadd
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, add_comm P.len]
    exact hadd
  have hz s : d (tapSeq s) = 0 := by
    unfold d
    rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
    simp only [len_tapSeq, ← Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm ((hm ht).trans (hz _).le) ((hz _).ge.trans (hm hs))

theorem len_bisect (P : Probe L I X) (h : I.Bisect J K) : P.len = (P.res J).len + (P.res K).len :=
  h.elim (len_split _) fun s => (len_split P s).trans (add_comm ..)

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len := by
  rw [← mk_rep P]
  exact (h.sum (fun I => (mk I P.rep).len)
    (fun _ _ _ s => by rw [len_split _ s, ← mk_res _ s.left_le, ← mk_res _ s.right_le])).trans
      (Finset.sum_congr rfl fun _ hj => by rw [← mk_res _ (h.le hj)])

theorem defect_partition (P Q : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.defect Q = ∑ J ∈ p, (P.res J).defect (Q.res J) := by
  rw [defect, len_partition _ h, len_partition Q h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ hj => ?_
  rw [res_sup _ _ (h.le hj)]
  rfl

theorem le_partition {p : Finset Sector} (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J := by
  simp only [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg _ _)

theorem le_split (h : I.Split J K) : P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.bisect.pair]
  simp

/-- If identical outside J, the defect is all in J. -/
theorem defect_local (h : J ≤ I) (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect Q = (P.res J).defect (Q.res J) := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr (hout K s.right_le (s.apart.mono h le_rfl)), add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    simpa [res_res _ s.left_le hu, res_res _ s.left_le hu] using hout U (hu.trans s.left_le) ha

/-- Test on a subsector and its exterior. -/
theorem le_of_res (h : J ≤ I) (h₁ : P.res J ≤ Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) : P ≤ Q := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

theorem eq_of_res (h : J ≤ I) (h₁ : P.res J = Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) : P = Q :=
  le_antisymm
    (le_of_res h h₁.le (fun K k a => (h₂ K k a).le))
    (le_of_res h h₁.ge (fun K k a => (h₂ K k a).ge))

/-! ### Splicing -/

theorem res_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).res J = P ⊓ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  · exact fun ⟨ht,y,hp,hq⟩ => ⟨y,hp,ht.sub hp.typed,hq⟩
  · exact fun ⟨y,hp,ht,hq⟩ => ⟨by simpa using ht.add hp.typed, y,hp,hq⟩

theorem res_patch_bisect (P : Probe L J X) (Q : Probe L I X) (h : I.Bisect J K) :
    (P.patch Q).res K = Q.res K := by
  have ha : P.ask Q (fun _ => .id _) = P ⊔ Q.res J := by
    refine ext fun W x => ?_
    rw [has_ask_id h.left_le, has_sup, has_res h.left_le]
    exact ⟨fun hx => ⟨hx.1,hx.1.typed,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
  have le : P.patch Q ≤ Q := fun _ _ hx => (has_patch h.left_le).mpr ⟨0,has_zero, by simpa using hx⟩
  apply eq_of_len (res_mono h.right_le le)
  have add := len_ask_add_tr P Q (fun _ => .id _) h.left_le
  rw [ha, ← patch, len_bisect _ h, len_bisect Q h, res_patch _ _ h.left_le] at add
  -- The two J contributions cancel by modularity.
  rw [← add_assoc, len_sup_add_len_inf, ← add_assoc] at add
  exact add_left_cancel add

theorem splice (P : Probe L J X) (Q : Probe L K X) (h : I.Bisect J K) :
    ∃ R : Probe L I X, R.res J = P ∧ R.res K = Q := by
  rw [← mk_rep P, ← mk_rep Q]
  rw [mk_res _ h.left_le, mk_res _ h.right_le]
  let P := mk I P.rep
  let Q := mk I Q.rep
  refine ⟨(P.res J).patch ((Q.res K).patch (P ⊔ Q)), ?_, ?_⟩
  · rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
    exact inf_eq_left.mpr (res_mono h.left_le le_sup_left)
  · rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
    exact inf_eq_left.mpr (res_mono h.right_le le_sup_right)

/-- Surgery on an arbitrary subsector. -/
theorem surgery (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    ∃ R : Probe L I X, R.res J = P ∧ ∀ K ≤ I, J.Apart K → R.res K = Q.res K := by
  induction h using Sector.subsector_induction with
  | self => exact ⟨P,res_self _,fun _ k ha => (ha.symm.not_le k).elim⟩
  | @split I I' K s h he ih =>
    obtain ⟨R,rj,rk⟩ := ih (Q.res I')
    obtain ⟨S,si,sk⟩ := splice R (Q.res K) s
    refine ⟨S, by rw [← res_res _ s.left_le h, si, rj], fun U hu ha => ?_⟩
    rcases he U hu ha with hu' | hu'
    · rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    · rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

theorem res_inf (P Q : Probe L I X) (h : J ≤ I) : (P ⊓ Q).res J = P.res J ⊓ Q.res J := by
  refine le_antisymm (le_inf (res_mono h inf_le_left) (res_mono h inf_le_right)) ?_
  obtain ⟨R,rj,rk⟩ := surgery (P.res J ⊓ Q.res J) (P ⊓ Q) h
  rw [← rj]
  exact res_mono h (le_inf
    (le_of_res h (rj.le.trans inf_le_left) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_left)))
    (le_of_res h (rj.le.trans inf_le_right) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_right))))

/-! ### Focus on a subsector -/

@[no_expose]
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  if h : J ≤ I then (surgery P (tap a) h).choose else tap a

theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) : (P.focus I a).res J = P := by
  rw [focus, dite_eq_left h]
  exact (surgery P _ h).choose_spec.1

theorem res_focus_apart (P : Probe L J X) (a : Plane) (h : J ≤ I) (k : K ≤ I) (hk : J.Apart K) :
    (P.focus I a).res K = tap a := by
  rw [focus, dite_eq_left h]
  exact ((surgery P _ h).choose_spec.2 K k hk).trans (res_tap _ k)

@[simp] theorem focus_self (P : Probe L I X) (a : Plane) : P.focus I a = P :=
  (res_self _).symm.trans (res_focus _ _ le_rfl)

theorem eq_focus {P : Probe L J X} (h : J ≤ I)
    (hj : Q.res J = P) (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) : Q = P.focus I a :=
  eq_of_res h (hj.trans (res_focus _ _ h).symm) (fun K k ha =>
    (hk K k ha).trans (res_focus_apart _ _ h k ha).symm)

theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J) (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a := by
  symm
  apply eq_focus h
  · exact eq_focus k ((res_res _ h k).trans (res_focus _ _ (k.trans h))) fun _ l ha =>
      (res_res _ h l).trans (res_focus_apart _ _ (k.trans h) (l.trans h) ha)
  · exact fun _ l ha => res_focus_apart _ _ (k.trans h) l (ha.mono k le_rfl)

theorem defect_focus (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).defect (Q.focus I a) = P.defect Q := by
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K k ha
  rw [res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha]

theorem focus_mono {P Q : Probe L J X} (h : J ≤ I) (hle : P ≤ Q) : P.focus I a ≤ Q.focus I a := by
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]

theorem focus_le_iff {P : Probe L J X} (h : J ≤ I) (hq : tap a ≤ Q) :
    P.focus I a ≤ Q ↔ P ≤ Q.res J :=
  ⟨fun hp => (res_focus _ _ h).ge.trans (res_mono h hp),
    fun hp => le_of_res h ((res_focus _ _ h).le.trans hp) (fun _ k ha => by
      rw [res_focus_apart _ _ h k ha, ← res_tap _ k]
      exact res_mono k hq)⟩

theorem focus_tap (a : Plane) (h : J ≤ I) : (tap a : Probe L J X).focus I a = tap a :=
  (eq_focus h (res_tap _ h) (fun _ k _ => res_tap _ k)).symm

theorem cap_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) : (P.focus I a).cap a = P.cap a := by
  rw [cap, ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl

theorem focus_sup (P Q : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P ⊔ Q).focus I a = P.focus I a ⊔ Q.focus I a := by
  symm
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_focus_apart _ _ h k ha, sup_idem]

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]

theorem pull_focus (Q : Probe L J Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.focus I a).pull a f = (Q.pull a f).focus I a := by
  apply eq_focus h
  · rw [res_pull _ _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_pull _ _ _ k, res_focus_apart _ _ h k ha, pull_tap]

theorem focus_raise (P : Probe L J X) (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b := by
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_tap _ k]
    exact sup_eq_right.mpr (tap_mono fun r hr => hab r (k hr))

/-! ## Masks -/

def mask (J : Sector) (a b : Plane) : Probe L I X := (tap b : Probe L J X).focus I a

@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b := focus_self _ _

theorem res_mask (a b : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).res J = tap b := res_focus _ _ h

theorem res_mask_apart (a b : Plane) (h : J ≤ I) (k : K ≤ I) (hk : J.Apart K) :
    (mask J a b : Probe L I X).res K = tap a := res_focus_apart _ _ h k hk

theorem mask_mono (h : J ≤ I) (hbc : ∀ r ∈ J, temp r b ≤ temp r c) :
    (mask J a b : Probe L I X) ≤ mask J a c := focus_mono h (tap_mono hbc)

theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b := (focus_tap _ h).ge.trans (focus_mono h (tap_mono hab))

theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b := (focus_le_iff h (tap_mono hab)).mpr (res_tap _ h).ge

theorem shift_mask (a b c : Plane) (h : J ≤ I) :
    (mask J a b : Probe L I X).shift c = mask J (a+c) (b+c) := by
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]

end Probe

/-! ### Testing masks -/

namespace World
open Probe

theorem Has.mask_map (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) := by
  -- Check on pieces that asking for the image adds nothing.
  have e : (mask J a b : Probe L I X).ask (mask J a b : Probe L I Y) f = mask J a b := by
    apply eq_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact pull_tap ..
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact pull_tap ..
  exact ((has_ask le_rfl).mp (e.symm ▸ hx)).2

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x := by
  have ht : W.Typed I x := hx.typed.of_factors (hf.mono fun _ hi _ _ e => hi e)
  obtain ⟨P,hp⟩ : ∃ P : Probe L I X, W.Has P x := by
    obtain ⟨_,ha⟩ := ht.1.exists_at
    exact ⟨_,has_tapSeq.mpr ⟨ht,ha⟩⟩
  -- Now test by asking for P and also for the masked image.
  have key {K} (Q : Probe L K X) (c : Plane) : tap c ≤ Q.ask (tap c : Probe L K Y) f := by
    intro W z hz
    obtain ⟨hq,hc⟩ := (has_ask le_rfl).mp hz
    exact has_tap.mpr ⟨hq.typed, (has_tap.mp hc).2.of_factors (hf.mono fun _ hi _ _ e => hi e)⟩
  have le : mask J a b ≤ P.ask (mask J a b : Probe L I Y) f := by
    apply le_of_res h
    · simpa only [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h] using key _ _
    · intro K k ha
      simpa [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha] using key _ _
  exact le _ _ ((has_ask le_rfl).mpr ⟨hp,hx⟩)

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

end World

end OAI.NumberTheory.Beal.ProbeCalculus
