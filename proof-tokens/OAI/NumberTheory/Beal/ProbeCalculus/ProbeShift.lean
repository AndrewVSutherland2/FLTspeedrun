-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeValuation
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
section
namespace Raw
variable {b : ∀ i, Body (L.lab i) (X i)}
/-- Seedless port context. -/
def naked (I : Sector) (h : Valid L b) : Ctx L X where
  A i := Env.atom I _
  b 
  sep := valid_sep h

theorem naked_iso I (h : Valid L b) :
    (naked I h).Iso ((ofBody h).port I) fun _ => Equiv.prodPUnit _ := ⟨.of_forall fun _ _ _ _ =>
        ⟨fun k => k.1, fun k => .intro k Env.rel_refl⟩,
    .of_forall fun _ => rfl⟩
end Raw

namespace Probe
section
variable {b : ∀ i, Body (L.lab i) (X i)}
theorem len_ofBody I (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u fun i => (b i).cost <| Env.atom I _ := by
  rw [← mk_ofBody h, len_mk, Raw.len, (Raw.naked_iso ..).price, Raw.seed_price_ofBody, sub_zero]
  rfl

theorem res_ofBody (h : Valid L b) (hji : J ≤ I) : (ofBody L I b).res J = ofBody L J b := by
  rw [← mk_ofBody h, ← mk_res _ hji, mk_ofBody]

theorem shiftSeq_ofBody I (h : Valid L b) s :
    (ofBody L I b).shiftSeq s = ofBody L I fun i => (b i).shift <| s i := by
  simp [← mk_ofBody h, ← mk_ofBody <| valid_shift h s, ← mk_shift, Raw.ofBody, Raw.shift]
end

abbrev tapPort (L : Series u) (I : Sector) X
    [∀ i, Finite <| X i] [∀ i, AddCommGroup <| X i] (s : ι → Plane) : Ctx L X :=
  Raw.naked I <| valid_tap s

theorem ofBody_tap s :
    ofBody L I (fun i => Body.tap _ (s i) (id : X i → X i)) = tapSeq s :=
  (mk_ofBody _).symm

theorem defect_mk_tap I P s :
    (mk I P).defect (tapSeq s) = (tapPort L I X s).inc P fun _ => id := by
  rw [← mk_tap s, defect_mk]
  exact (Raw.naked_iso ..).inc P fun _ => id

section
variable {a b : ι → Plane}
theorem len_tapSeq a :
    (tapSeq a : Probe L I X).len =
      Asymptotic.mk u fun i => I.dot (a i) * Real.log (Nat.card <| X i) := by
  rw [← ofBody_tap, len_ofBody _ <| valid_tap a]
  refine congrArg _ <| funext fun i => ?_
  rw [Costs.drift_tap, drift_atom <| L.lab i]

theorem defect_tapSeq a b :
    (tapSeq a : Probe L I X).defect (tapSeq b) =
      Asymptotic.mk u fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) * Real.log (Nat.card <| X i) := by
  rw [← mk_tap a, defect_mk_tap, Ctx.inc_tap, Ctx.price, Ctx.price, ← Asymptotic.mk_sub]
  refine congrArg _ <| funext fun i => ?_
  simp only [Ctx.more_A, Ctx.more_b, tapPort, Raw.naked]
  have hp := Body.taps_union (L.lab i) {a i} {b i} (id : X i → X i)
  simp at hp
  rw [add_comm, ← hp, Costs.cost_atom _ _ _ <| Finset.insert_nonempty ..,
    Costs.drift_tap, drift_atom <| L.lab i, ← sub_mul, Sector.w_pair_sub,
    Sector.w_pair]
  simp

theorem tapSeq_mono (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    (tapSeq a : Probe L I X) ≤ tapSeq b := by
  intro W x
  rw [World.has_tapSeq, World.has_tapSeq]
  exact fun k => ⟨k.1, k.2.cool_on k.1 h⟩
end

theorem len_tap a :
    (tap a : Probe L I X).len =
      Asymptotic.mk u fun i => I.dot a * Real.log (Nat.card <| X i) := len_tapSeq _

theorem defect_tap a b :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card <| X i) :=
  defect_tapSeq ..

theorem tap_mono (h : ∀ r ∈ I, temp r a ≤ temp r b) : (tap a : Probe L I X) ≤ tap b :=
  tapSeq_mono <| .of_forall fun _ => h
@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 := by
  simp [len_tap]
  exact map_zero _

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]
theorem exists_tapSeq_le (P : Probe L I X) : ∃ t : ι → ℝ, tapSeq (fun i => up <| t i) ≤ P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := (P.port I).exists_at
  use t, port_inc_eq_zero (P := Raw.tap _).mp (Ctx.supplies_tap.mpr
    <| ht.map _).inc

theorem exists_le_tapSeq (P : Probe L I X) : ∃ t : ι → ℝ, P ≤ tapSeq fun i => up <| t i := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := P.exists_high I
  use t, mk_le_mk (Q := Raw.tap _).mpr fun _ _ _ _ _ hx hs => ht hx <| Ctx.supplies_tap.mp hs
end Probe

namespace World
omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
theorem assigns_shift_iff (hx : W.Assigns A x) : (W.shift a).Assigns A x ↔ W.At (-a) x :=
  assigns_shift (s := fun _ => a).trans <| and_iff_right hx.loc
end World
end

/-! ### Shift identities -/

variable {P Q : Probe L I X}
namespace Probe
open World
/-- Compare against a shifted probe in the shifted world. -/
theorem eq_shiftSeq (h : ∀ (W : World L) (x : W.Val X),
    (W.shiftSeq s).Has P x ↔ W.Has Q x) :
    P = Q.shiftSeq s := by
  apply ext
  intro W x
  obtain ⟨W,rfl⟩ := World.shiftSeq_surjective s W
  rw [has_shiftSeq,h]

section
variable {a b : ι → Plane}
@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, Raw.shift_zero]

theorem shiftSeq_shiftSeq (P : Probe L I X) a b :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a+b) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_shift, Raw.shift_shift, mk_shift]

theorem shiftSeq_tapSeq a b : (tapSeq a : Probe L I X).shiftSeq b = tapSeq (a+b) := by
  refine (eq_shiftSeq ?_).symm
  simp_all [has_tapSeq, World.shiftSeq_typed, World.shiftSeq_atSeq, add_sub_cancel_right]

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) a :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_shift, ← mk_shift, defect_mk, defect_mk]
  exact (Q.port I).inc_shift ..

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q := by
  rw [← defect_eq_zero, defect_shiftSeq, defect_eq_zero]

theorem defect_sub_defect (P Q : Probe L I X) : P.defect Q - Q.defect P = P.len - Q.len := by
  simp [defect, sup_comm]
end

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P := shiftSeq_zero P
theorem shift_shift (P : Probe L I X) a b : (P.shift a).shift b = P.shift (a+b) :=
  shiftSeq_shiftSeq ..
theorem shift_tap a b : (tap a : Probe L I X).shift b = tap (a+b) := shiftSeq_tapSeq ..
theorem len_shift (P : Probe L I X) a :
    (P.shift a).len = P.len + (tap a : Probe L I X).len := by
  rw [← zero_add a, ← shift_tap, zero_add, ← sub_eq_iff_eq_add, ← defect_sub_defect]
  simp  [shift, defect_shiftSeq, defect_sub_defect, len_tap_zero, sub_zero]

@[simp] theorem defect_shift (P Q : Probe L I X) a :
    (P.shift a).defect (Q.shift a) = P.defect Q := defect_shiftSeq ..
@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q := shiftSeq_le_shiftSeq_iff
theorem shift_sup (P Q : Probe L I X) a : (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a := by
  refine (eq_shiftSeq  ?_).symm
  simp_all [shift, has_sup, has_shiftSeq]

theorem shift_inf (P Q : Probe L I X) a : (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a := by
  refine (eq_shiftSeq  ?_).symm
  simp_all [shift, has_inf, has_shiftSeq]
end Probe

/-! ### Displacement -/

namespace Raw
/-- Data at one index suffice for this pointwise representative of defect. -/
def defectAt (I : Sector) (P Q : Raw L X) (i : ι)  :=
  let A := (Env.atom I _).prod <| Q.B i
  ((Q.b i).comap Prod.fst + (P.b i).comap
    fun z : (X i × Q.Y i) × P.Y i => (z.1.1,z.2)).cost (A.prod <| P.B i) -
    (Q.b i).cost A - ((P.b i).comap fun y => (0,y)).cost (P.B i)
end Raw

namespace Probe
theorem defect_eq_mk I (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = Asymptotic.mk u (Raw.defectAt I P Q) := by
  rw [defect_mk, Ctx.inc, Ctx.price, Ctx.price]
  rfl

theorem defect_shift_double (P : Probe L I X) v :
    (P.shiftSeq v).defect P + (P.shiftSeq v).defect P ≤
      (P.shiftSeq <| v+v).defect P := by
  rw [← zero_add <| (P.shiftSeq <| v+v).defect P, ← defect_self P]
  obtain ⟨P,rfl⟩ := mk_surjective P
  simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) (Ctx.price_shift_double ..).ge
  refine Ctx.price_mid _ _ _ rfl rfl <| .of_forall fun i => ?_
  exact (Body.Slide.refl _).add <| (slide_mid_shift ..).comap _

theorem displacement_le (P Q : Probe L I X) s :
    (P.shiftSeq s).defect P ≤ (Q.shiftSeq s).defect Q := by
  let v (t : ι → ℝ) := fun i => t i • s i
  let F t := (P.shiftSeq <| v t).defect P - (Q.shiftSeq <| v t).defect Q
  have h₀ : F 0 = 0
  simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [F, v, ← Pi.zero_def] 
  apply ray_bound _ _ _ zero_le_one
  unfold F
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  use fun i r => Raw.defectAt I (P.shift <| v fun _ => r) P i -
                     Raw.defectAt I (Q.shift <| v fun _ => r) Q i
  intro 
  rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk]
  rfl
  intro t _
  rw [h₀, zero_add]
  unfold F
  rw [sub_add_sub_comm,(funext fun _ => add_smul .. : v (t+t) = v t + v t)]
  refine sub_le_sub (defect_shift_double _ _)
    <| (defect_triangle _ (Q.shiftSeq <| v t) _).trans ?_
  rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  use P.defect Q + Q.defect P, .of_forall fun t => ?_
  rw [sub_le_iff_le_add, add_right_comm, add_assoc]
  refine (defect_triangle _ _ _).trans
    <| add_le_add (defect_shiftSeq ..).le <| defect_triangle _ _ _

theorem shiftSeq_mono (P : Probe L I X) {a b }
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) : P.shiftSeq a ≤ P.shiftSeq b := by
  have hd := displacement_le (P.shiftSeq b) (tapSeq b) <| a-b
  rw [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel, defect_eq_zero.mpr <| tapSeq_mono h] at hd
  exact defect_eq_zero.mp <| hd.antisymm <| defect_nonneg _ _

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) : P.shift a ≤ P.shift b :=
  P.shiftSeq_mono <| .of_forall fun _ => h
end Probe

/-! ### Completeness -/

/-- Make a diagonal choice respecting countably many eventual truths. -/
theorem diagonal (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : ∀ d, ∀ᶠ k in atTop, ∀ᶠ i in u, p d k i) : ∃ k : ι → ℕ, ∀ d, ∀ᶠ i in u, p d (k i) i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  choose k hk using fun m  =>
    (show ∀ᶠ k in atTop, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i from
      by simp only [eventually_all]; exact fun _ => h _).exists
  let q i m := ∀ j : Fin m, p (d j) (k m) i
  let m i := Nat.findGreatest (q i) <| n i
  use k ∘ m
  intro d'
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk _, hn.eventually <| eventually_ge_atTop _] with i hi hni
  exact (show q .. from Nat.findGreatest_spec hni hi) ⟨j, Nat.le_findGreatest hni hi⟩

namespace Probe
theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop) (F : ℕ → Probe L I X)
    (h : ∀ ε , 0 < ε → ∃ N , ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε , 0 < ε → ∀ᶠ n in atTop, (F n).Close P <| Asymptotic.const u ε := by
  let G n := (F n).rep
  choose N hN using h
  have hpair {ε } he {m k } (hm : N ε he ≤ m) (hk : N ε he ≤ k)  := by
    have hh : (mk I <| G m).defect (mk I <| G k) ≤ Asymptotic.const u ε
    simpa [G] using hN ε he m hm k hk
    rw [defect_eq_mk] at hh
    exact Asymptotic.mk_le.mp hh ε he
  let p (z : ℚ × ℕ) k i :=
    ∀ hq ,
      Good ((G k).b i) z.1 ∧
      (N z.1 hq ≤ z.2 →
        Raw.defectAt I (G z.2) (G k) i ≤ z.1 + z.1 ∧
        Raw.defectAt I (G k) (G z.2) i ≤ z.1 + z.1)
  obtain ⟨k,hk⟩ := diagonal hu p <| by
    intro 
    simp only [p, eventually_all, eventually_and]
    intro hq
    use .of_forall fun k => (G k).valid _ hq, fun hm =>
      ⟨(eventually_ge_atTop _).mono fun _ => hpair hq hm,
       (eventually_ge_atTop _).mono fun _ h => hpair hq h hm⟩
  use mk I {
    Y i := (G _).Y i
    B i := (G _).B i
    addB i := (G _).addB i
    b i := (G _).b i
    valid := by
      intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      exact (hk (q,0)).mono fun _ hi => good_mono (hi hq).1 hqe.le
  }
  intro ε hε
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn <| half_pos hε
  have h2 : q + q ≤ ε
  linarith
  filter_upwards [eventually_ge_atTop <| N q hq] with m hm
  rw [← (mk_rep _ : mk .. = F m), Close, defect_eq_mk, defect_eq_mk]
  have hb := hk (q,m)
  use Asymptotic.mk_mono <| hb.mono fun _ hi => ((hi hq).2 hm).1.trans h2, Asymptotic.mk_mono <|
    hb.mono fun _ hi => ((hi hq).2 hm).2.trans h2
end Probe
end OAI.NumberTheory.Beal.ProbeCalculus
