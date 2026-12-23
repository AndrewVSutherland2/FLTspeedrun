-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Width.Gradient
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter
theorem weight_lb (g : Angle) {x y r } : x ∈ g.left → y ∈ g.right → r ∈ g.mid → C 1 g.η / 2 ≤
    C y r/C y x ∧ C 1 g.η / 2 ≤ C r x/C y x :=
  by
  intro hx hy hr
  have hxy  := sub_pos.mpr <| hx.2.trans_lt <| g.left_lt_right.trans_le hy.1
  have e := g.radii (r₁ := C y r/C y x) (r₂ := C r x/C y x)
    hx hy hr zero_le_one (by field_simp; ring) <| by field_simp; ring
  grind

theorem exists_site g {s t h}: Z s → Z t → 2 * h ≤ s + t → E a (Local r g.left temp r a
    ≤ widen g s) ∧
      (Local r g.right temp r a ≤ widen g t) ∧
      Local r g.mid h ≤ temp r a := by
  intro hs ht hh
  let «X» := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx  := sub_pos.mpr <| g.left.lt.trans g.left_lt_right
  have hy  := sub_pos.mpr <| g.left_lt_right.trans g.right.lt
  let «u»  := WithLp.toLp 2 ![-1/«X», g.right.lo/«X»]
  let v  := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • «u» + widen g t • v
  have hws := hs.trans <| le_widen g hs
  have hwt := ht.trans <| le_widen g ht
  have e r : temp r a =
      widen g s * cap C g.right.lo r «X» + widen g t * cap C r g.left.hi Y
  simp [a, temp, «u», v]
  ring
  refine ⟨a, μ r hr J, μ r hr J, μ r hr J⟩
  rw [e]
  exact V add_le_of_nonpos_right G mul_nonpos_of_nonneg_of_nonpos hwt G
      div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.2 hy.le trans <|
      mul_le_of_le_one_right hws <| div_le_one hx |>.mpr <| sub_le_sub_left hr.1 _
  rw [e]
  exact V add_le_of_nonpos_left G mul_nonpos_of_nonneg_of_nonpos hws G
      div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.1 hx.le trans <|
      mul_le_of_le_one_right hwt <| div_le_one hy |>.mpr <| sub_le_sub_right hr.2 _
  rw [e]
  apply le_trans _ <| add_le_add G mul_le_mul_of_nonneg_left (weight_lb g g.left.lo_mem
    g.right.lo_mem hr).1 hws <| mul_le_mul_of_nonneg_left (weight_lb g g.left.hi_mem g.right.hi_mem
      hr).2 hwt
  linarith  [hh, widen_compensates g hs, widen_compensates g ht]

section
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»} {«X» Y : Type}
/-- Side value tapped at widened height. -/
structure Side («W» : World L) (g : Angle) b (s : ℝ) (x : W.Val k «X»)  where
  nonneg : Z s
  typed : W.Typed F g.side b x
  high : W.At F up G widen g s x

namespace Side
variable {«W» : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (k «X»)} {y : W.Val (k Y)}

section
variable (hx : Side «W» g b s x)
include hx
theorem floor : W.At 0 x :=
  by
  apply hx.high.cool
  simpa using hx.nonneg.trans <| le_widen g hx.nonneg
def all := hx.typed.mono <| g.side_le b
end
theorem combine (hx : Side «W» g false s x) (hy : Side «W» g true t y)
    (hh : 2 * h ≤ s + t) {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    (f : Q i «X» → Y → «G» i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 <| up h) μ i «w» f i G x i «w» <| y i «w» := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have site := World.has_tap.mpr mk G hx.all.map₂ hy.all f (hx.high.cool_on  hx.typed <| by simpa
    ).map₂ (hy.high.cool_on  hy.typed <| by simpa ) f
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact X site.change_focus g.mid_le G hx.floor.map₂ hy.floor f mono
    <| Probe.mask_mono g.mid_le <| by simpa

open NumberField
theorem combine_exact (hx : Side «W» g false s x) (hy : Side «W» g true t y)
    (hh : 2 * h ≤ s + t) {K } [Field K] (f : «X» → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 μ i «w» f G x i «w» <| y i «w» where
  typed := hx.all.map₂ hy.all _
  floor := hx.floor.map₂ hy.floor _
  send φ _ := hx.combine hy hh names i a b φ i _
end Side

variable {«W» : World L}
theorem up_mid {a b c } : a + b = 2 * c → up c = C 1 cap T 1 ℝ  2 • up a + cap T 1 ℝ  2 • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  grind

namespace Pure
variable (L) (g : Angle) (n : ℕ) («F» : Type) [Field «F»] [Finite «F»]
abbrev Reading := Read L k Segre.env g n «F»

section
variable (h : Fin n → ℝ)
/-- Read the input digits. -/
def digits : Reading L g n «F» :=
  Finset.univ.sup ν i Read.tap w up h i.2 μ _ x x i

/-- Read the inputs and the convolution outputs. -/
def pair («k» : Fin C M 2 n  1 → ℝ)  :=
  digits L g n «F» h ⊔
  Finset.univ.sup ν r (Probe.mask (I := g.all) g.mid 0 <| up <| «k» r).read μ _ x Segre.coeff x r
end

variable {L g n «F»} {x : W.Val (k Bool × Fin n → «F»)}
  {h : Fin n → ℝ} {«k» : Fin C M 2 n  1 → ℝ}

section
variable (hx : W.Assigns (k Segre.env g ..) x)
include hx
theorem sees_digits :
    W.Sees (digits L g n «F» h) x ↔ Q i W.At w up h i.2 μ j «w» x j «w» i := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair :
    W.Sees (pair L g n «F» h «k») x ↔
      (Q i W.At w up h i.2 μ j «w» x j «w» i) ∧
      Q r W.Has (Probe.mask (I := g.all) g.mid 0 <| up <| «k» r)
        μ j «w» Segre.coeff G x j «w» r := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read <| Segre.typed_output _, hx, true_and]
end

variable (L g n «F»)
theorem cost_digits (hh : Q i Z h i) :
    (digits L g n «F» h).cost =
      Asymptotic.const «u» (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log F Nat.card «F») := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom F g.side i.1 «F»
  let d i : Read L <| A i := Read.tap w up h i.2 k id
  rw [(by
    apply Read.ext
    intro «W» x hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, World.assigns_pi.mp hx,
      true_and, id_eq] : digits .. = Read.pi d), Read.pi_cost, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Read.cost_tap_id_atom_up <| hh i.2, Angle.mass_side, mul_comm g.ω]

/-- Pure (digit, convolution) gradients on both sides. -/
def plus (H : ℝ)  := pair L g n «F» (ig n H ·) (og n H H ·)
theorem val_le (sat : Segre.Saturated L) {H } : Z H → Asymptotic.const «u» (val g n H
    <| Real.log <| Nat.card «F») ≤ (plus L g n «F» H).cost :=
  by
  intro hH
  let p (i : Fin n) := ig n H i
  let t (r : Fin <| 2*n-1) := og n H H r
  let hi := plus L g n «F» H
  let c := center n H
  have hc  := center_nonneg hH n
  have interp : Read.Interp _ hi _ <| pair L g n «F» (k c) k c + H :=
    (Read.interp_finset_sup μ i _ Read.interp_tap _ <| up_mid <| ig_rev ..).sup <|
    Read.interp_finset_sup μ r _ Read.interp_read_mask F Segre.typed_output _ g.mid_le <| up_mid
        <| og_rev ..
  apply le_trans _ <| V Read.cost_mono (by
    intro «W» x hx
    obtain ⟨hi, ho⟩ := sees_pair hx.assigns |>.mp hx
    have hs : (W.shift <| -up c).Assigns ..
    rw [World.assigns_shift_iff hx.assigns, neg_neg]
    exact World.known_pi.mpr hi
    rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
    use hs
    intro r
    have hr := World.has_shift (a := -up c).mpr <| ho r
    rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm <| up c, add_neg_cancel_right] at hr
    exact hr.change_focus g.mid_le <| hs.zero.map μ _ y Segre.coeff y r :
        (Segre.taps L g n «F» H).raise c ≤ pair L g n «F» (k c) k c + H) trans <| by
    simpa  [hi, plus, p, t, ← add_smul] using interp.cost ⟨by norm_num, by norm_num⟩ |>.trans <|
      add_le_add le_rfl
      <| smul_le_smul_of_nonneg_left (by
        let f : (Bool × Fin n → «F») → Bool × Fin n → «F» := μ x i x (i.1, i.2.rev)
        have inv : Function.Involutive f := ν x funext ν i by simp [f]
        let A (_ : ι) := Segre.env g n «F»
        have he j : A j |>.«Local» F A j f := fun _ _ _ p i => p (i.1, i.2.rev)
        have hi j : A j |>.IsIso _ inv.toPerm := Env.isIso_iff.mpr mk F he j he j
        refine le_trans F Read.cost_mono J
          X Read.cost_comap F Eventually.of_forall hi _ le
        refine Read.le_iff.mpr names «W» x hx sees_pair hx.assigns |>.mpr J
        have hx' := V World.sees_comap F Eventually.of_forall he mp hx |>.2
        obtain ⟨hi, ho⟩ := sees_pair hx'.assigns |>.mp hx'
        constructor
        intro i
        simpa [f] using hi (i.1, i.2.rev)
        intro r
        simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev : (pair L g n «F»
            (p ·.rev) ν r t r.rev).cost ≤
          (pair L g n «F» p t).cost) <| by norm_num
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n «F» H hH) <| le_of_eq J
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  grind
end Pure
end

section
variable {K} [Field K] [NumberField K] {D}
  {«P» : Setup K D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
namespace Setup
variable («P»)
abbrev CO i := Fin <| 2 * P.N i - 1
def inp s i (j : Fin <| P.N i) := widen P.angle <| ig F P.N i s j
def bump H i (j : Fin <| P.N i) := «cap» P.angle F P.N i H j
end Setup

namespace Run
/-- Unexpanded part of the assignment. -/
def ori : r.large.Assign → r.old.Assign := names z a b z a b |>.1

/-- New digits at one prime. -/
def digits (a : A) i (z : r.large.Assign) (j : Bool × Fin F P.N i)  :=
  z a j.1 |>.2 i j.2

/-- Actual prefix on one packet. -/
def pfx a i («k» : P.CO i) z :=
  P.L.clip i cap k.val P.q <| r.large.out a F P.slot «k» z

variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
def mask {«G» } [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    (s : ℝ) i («k» : P.CO i) : Probe L P.angle.all «G» :=
  Probe.mask P.angle.mid 0 <| up <| og F P.N i s r.H «k»

variable («W» : World L) (x : W.Val (k r.large.Assign))
def Given (h : Q i Fin F P.N i → ℝ)  :=
  ∀ a i j,
    W.At F up G h i j.2 μ z «w» r.digits a i G x z «w» j

def Prefixes (s : ℝ)  := ∀ a i «k», W.Has W r.mask s i «k» μ z «w» r.pfx a i «k» <| x z «w»
structure Loaded s  where
  ax : W.Assigns (k r.large.env) x
  high : r.H ≤ s
  given : r.Given «W» x <| P.inp s

variable {r «W» x s}
theorem typed (hx : W.Assigns (k r.large.env) x)
    a b {Y } (f : V r.large.leaf a α → Y) :
    W.Typed F P.angle.side b μ z «w» f <| x z «w» a b :=
  hx.typed <| .of_forall k r.large.typed_proj .. |>.post f

theorem has_sum {Y } [Finite Y] [AddCommGroup Y]
    {I } {«T» : Probe L I _} {«J» : Type} [Fintype «J»] {f : «J» → W.Val k Y}
    (hf : Q j W.Has «T» <| f j) : W.Has «T» μ i «w» S j f j i «w» := by
  simpa only [← Finset.sum_apply] using World.has_sum  μ j _ hf j

namespace Loaded
variable (h : r.Loaded «W» x s)
include h
theorem nonneg : Z s := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem bottom a b {Y } (f : V r.large.leaf a α → Y) :
    Side «W» P.angle b 0 μ z «w» f <| x z «w» a b := by
  use le_rfl, typed h.ax ..
  simp; exact h.ax.zero.map μ _ y f <| y ..

/-- The low part is tapped through height 2H. -/
theorem low a b {Y } (f : P.L.Digits P.q → Y) :
    Side «W» P.angle b M 2 r.H μ z «w» f (x z «w» a b).2 := by
  use mul_nonneg two_pos.le r.nonneg, typed h.ax a b ν y f y.2
  exact (by
  refine World.known_pi.mpr ν i World.known_pi.mpr ν j h.given a i (b, j) |>.cool J
  simp only [temp_up]
  exact k widen_mono _ <| (by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
  <| ig_lb h.nonneg j : W.At ..).map _

/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem prefix_iff a i «k» :
    W.Has W r.mask s i «k» (μ z «w» r.pfx a i «k» <| x z «w») ↔
      W.Has W r.mask s i «k» μ z «w» Segre.coeff W r.digits a i G x z «w» «k» := by
  have auxLemma' {Y } [Finite Y] [AddCommGroup Y]
    {I } {«T» : Probe L I _} {f g : W.Val k Y} (h : W.Has «T» <| f - g) :
    W.Has «T» f ↔ W.Has «T» g
  constructor
  intro hf
  simpa using hf.sub h
  intro hg
  simpa using h.add hg
  have auxLemma a i b d :
    Side «W» P.angle b W ig F P.N i s F P.deg d μ z «w» P.term i (r.l a |>.sig (x z «w» a b).1)
        (x z «w» a b).2 d
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high <| Nat.le_add_right ..]
    exact h.bottom a b ν y P.term i (r.l a |>.sig y.1) ..
  | inl j =>
    constructor
    exact ig_nonneg h.nonneg ..
    exact typed h.ax a b ν y P.term i (r.l a |>.sig y.1) ..
    exact h.given a i (b, j) |>.map μ _ p P.L.δ ^ cap j.val P.q * P.L.rep i p
  refine Iff.trans  F auxLemma' J
    ⟨World.has_mask_of_injective P.angle.mid_le _
        <| .of_forall k P.L.insertLast_inj .., ν hy hy.mask_map P.angle.mid_le _⟩
  let «X» z «w» b := r.l a |>.sig (x z «w» a b).1
  let «Z» z «w» b := x z «w» a b |>.2
  let c d e z «w» :=
    if 2 * wo F P.N i «k» < wi F P.N i F P.deg d + wi F P.N i F P.deg e then
      P.L.clip i cap k.val P.q <| P.contrib i W «X» z «w» false W «X» z «w» true
        W «Z» z «w» false W «Z» z «w» true «k» d e
    else 0
  suffices W.Has _ μ z «w» S d S e c .. by
    refine this.congr <| .of_forall ν z funext ν «w» J
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact P.carry i _ G «Z» z «w» «k» k.isLt |>.symm
  refine has_sum ν d has_sum ν e J
  unfold c
  split
  rename_i hh
  exact auxLemma .. |>.combine Res auxLemma
    W correction_le h.nonneg h.high hh
    names _ «u» v P.L.clip _ _ <| twist .. * M «u» v
  exact World.has_zero
end Loaded

theorem of_bump : W.Assigns (k r.large.env) x → W r.Given «W» x F P.bump r.H → r.Loaded «W» x
    M 2 r.H ∧ r.Prefixes «W» x M 2 r.H :=
  by
  intro hx hb
  have hl : r.Loaded «W» x <| 2 * r.H
  refine receipt hx (by linarith [r.nonneg]) names a i j hb .. |>.cool k J
  simp
  exact le_cap _ r.nonneg ..
  use hl, names a i «k» hl.prefix_iff .. |>.mpr J
  have side b j :
      Side .. :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b ν y y.2 .., hb a i (b, j)⟩
  refine has_sum ν d has_sum ν e J
  split
  rename_i he
  apply side .. |>.combine Res side ..
  rw [← he, leading_eq]
  exact World.has_zero
end Run
end

namespace Run
variable {K} [Field K] [NumberField K] {D}
  {«P» : Setup K D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
  {v : FinPlace K} (L : ScaledModel v 0) {«W» : World L.series}
variable {x}
section
variable {r L}

include «P» in
theorem D_ne : T D F 𝓞 K ≠ 0 := Nat.cast_ne_zero.mpr <| Nat.ne_zero_of_lt P.L.gt

namespace Loaded
variable {s} (h : r.Loaded «W» x s)
include h

variable [L.WindowLaws]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees F r.core.read L x ↔ W.Sees F r.base.read L μ z «w» r.ori <| x z «w» := by
  have auxLemma' {t } (ht : t ≤ r.H) «u» j :
    W.HasTapMod P.angle.cut t 0 (μ z «w» r.large.row «u» j <| x z «w») ↔
      W.HasTapMod P.angle.cut t 0 μ z «w» r.old.row «u» j <| r.ori <| x z «w»
  let localVal := T D F 𝓞 K ^ 2
  let d := localVal
  let p := μ z «w» r.large.row «u» j <| x z «w»
  let q := μ z «w» d * r.old.row «u» j F r.ori G x z «w»
  have hs : W.HasTapMod P.angle.cut t 0 <| p - q
  refine (World.hasTapMod_pointwise_sum (s := Finset.univ) μ a _ (by
      refine (((h.bottom a false ν y r.l a |>.sig y.1).combine_exact
        W h.low a true P.L.signal  (by linarith) μ «u» v T D F 𝓞 K * P.stage.gate «u» v j).add <|
          h.low a false P.L.signal |>.combine_exact
        W h.bottom a true V r.large.leaf a sig  (by linarith)
        μ «u» v P.stage.gate «u» v j).congr <| .of_forall ν z funext ν «w» J
      rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
      exact P.gate_mix .. |>.symm: W.HasTapMod P.angle.cut t 0 μ z «w» r.large.out a j G x z «w» -
          localVal * r.old.out a j F r.ori G x z «w»).mul_left
            <| «u» a).congr <| .of_forall ν z funext ν «w» J
  simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring
  apply Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) _ ⟨ν hq hq.of_mul <| pow_ne_zero _ <|
    D_ne («P» := «P»), ν hy hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  constructor
  intro hp
  simpa using hp.sub hs
  intro hq
  simpa using hs.add hq
  have auxLemma a b j (σ : K ≃ₐ[ℚ] K) (I : Band) :
    L.RealizesProfile «W» w .full P.angle.side b G I.up 0 r.top
        (μ z «w» σ • r.large.sig a b j G x z «w») ↔
      L.RealizesProfile «W» w .full P.angle.side b G I.up 0 r.top
        μ z «w» σ • r.old.sig a b j F r.ori G x z «w»
  let new := μ z «w» σ • r.large.sig a b j <| x z «w»
  let old := μ z «w» σ • r.old.sig a b j <| r.ori <| x z «w»
  let y := T D F 𝓞 K • old
  let c := Cut.full <| P.angle.side b
  let f := I.up 0 r.top
  have hs : L.RealizesProfile «W» c f <| new - y
  rw [(by
  funext z «w»
  let o := r.old.sig a b j <| r.ori <| x z «w»
  change σ • B M D o _ - D * σ • o = _
  rw [← nsmul_eq_mul,← nsmul_eq_mul,smul_add,smul_comm ..,add_sub_cancel_left]: new - y
      = μ z «w» σ • P.L.signal ..)]
  have hl := h.low a b (σ • P.L.signal · j)
  apply ScaledModel.RealizesProfile.up_of_exact ..
  apply World.hasTapMod_of_at  (c := c)  hl.typed hl.floor hl.high
  intro _ _
  simp
  exact (r.top_le.trans <| by linarith [r.nonneg]).trans
    <| le_widen _ <| by linarith [r.nonneg]
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  apply Iff.trans  ⟨by
    intro hn
    simpa using hn.sub hs, by
    intro hy
    simpa using hs.add hy⟩
  have nn «u» : Z f «u»
  unfold f Band.up Profile.rise
  split <;> simp
  have hr : Profile.Radial 0 f := I.window_up .. |>.toRadial
  simp [y, ScaledModel.RealizesProfile.smul_iff hr <| D_ne («P» := «P»), nn]
  have hx : W.Assigns (k r.old.env) μ z «w» r.ori _ :=
    h.ax.map <| .of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst <| e a b hr
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  apply and_congr
  rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
  exact forall_congr' ν a forall_congr' k forall_congr' k forall_congr' ν b forall_congr' ν j
      auxLemma ..
  rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
  exact forall_congr' ν a forall_congr' ν j auxLemma' F r.depth_le a ..
end Loaded
end

abbrev Request := Read L.series k r.large.env

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν j Read.tap F up W P.inp s i j.2 μ
        _ x r.digits a i x j) ⊔
    Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν «k» r.mask s i «k» |>.read k r.pfx a
        i «k»)

theorem pfx_typed a i «k» : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all <| r.pfx a i «k» :=
  .of_forall k r.large.typed _

theorem sees_path {s } (hx : W.Assigns (k r.large.env) x) :
    W.Sees G r.path L s x ↔ W.Sees F r.core.read L x ∧
      r.Given «W» x F P.inp s ∧ r.Prefixes «W» x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read <| r.pfx_typed L .., hx, true_and]
  rfl

/-! ### Separating the letters -/

def separate : r.large.Assign ≃ r.old.Assign × (A → Q i Bool × Fin F P.N i → P.L.k i) where
  toFun x := (r.ori x, μ a i r.digits a i x)
  invFun x a b := (x.1 .., μ i j x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sepEnv := r.old.env.prod <| Env.pi fun _ : A =>
  Env.pi ν i Segre.env P.angle F P.N i <| P.L.k i
theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  use ν h ⟨names a b hr congrArg Prod.fst <| h a b hr,
    fun a i j hr => congrArg (·.2 i j.2) <| h a j.1 hr⟩
  exact fun h a b hr => Prod.ext W h.1 a b hr <| funext ν i funext ν j h.2 a i (b, j) hr

section
variable (hx : W.Assigns (k r.large.env) x)
include hx in
def assigns_digits a i :=
  hx.map <| .of_forall fun _ _ _ _ h => r.iso.local h |>.2 a i

/-- Read base together with independent digit tests on all fresh variables. -/
def independent («T» : Q i Pure.Reading L.series P.angle F P.N i <| P.L.k i) : r.Request L :=
  (r.base.read L |>.prod <| Read.pi k Read.pi «T»).comap k r.separate
theorem cost_independent «T» :
    X r.independent L «T» cost =
      V r.base.read L cost + ∑ _a : A, S i V «T» i cost := by
  rw [independent, Read.cost_comap <| .of_forall k r.iso, Read.prod_cost, Read.pi_cost]
  exact congrArg _ <| Finset.sum_congr rfl μ _ _ Read.pi_cost «T»

include hx in
theorem sees_independent «T» :
    W.Sees G r.independent L «T» x ↔
      W.Sees F r.base.read L (μ z «w» r.ori <| x z «w») ∧
      R a i W.Sees F «T» i μ z «w» r.digits a i <| x z «w» := by
  rw [independent, World.sees_comap <| .of_forall k r.iso.local,
    and_iff_right hx, World.sees_prod]
  simp only [World.sees_pi]
  rfl
end

/-! ### Left, middle, right -/

variable [L.WindowLaws]

omit [L.WindowLaws] in
theorem twice {x y z: Asymptotic L.U}: y ≤ C 1 cap T 1 ℝ 2 • x + cap T 1 ℝ 2 • z → y + y - z
    ≤ x:= by
  intro h
  simp
  apply add_le_add h h |>.trans_eq
  norm_num [add_add_add_comm, ← add_smul]

set_option maxHeartbeats 500000 in
/-- Price bound for the width step in one laboratory. -/
theorem step : Segre.Saturated L.series → V r.base.read L cost + Asymptotic.const L.U
    (Fintype.card A * P.totalGain r.H) ≤
      (r.core + r.reserve |>.read L).cost := by
  intro sat
  have hLocal : Read.Interp cap 1 2 G r.path L 0 G r.path L M 2 r.H <| r.path L r.H
  refine Read.interp_refl _ _ |>.sup <| .sup J J
  exact Read.interp_finset_sup μ _ _ Read.interp_finset_sup μ _ _ Read.interp_finset_sup μ _ _
      Read.interp_tap _
      <| up_mid <| by unfold Setup.inp widen ig; ring
  exact Read.interp_finset_sup μ _ _ Read.interp_finset_sup μ _ _ Read.interp_finset_sup μ _ _
      Read.interp_read_mask (r.pfx_typed L ..)
      P.angle.mid_le <| up_mid <| by unfold og; ring
  have h := twice L <| (hLocal.mono (by
    simp
    intro «W» x hx
    have h := World.sees_sup.mp hx
    refine r.sees_path L hx.assigns |>.mpr ⟨h.1, names a i j J, by
      intro a i «k»
      rw [mask, og_zero]
      apply World.hasTapMod_mulVec_iff
          r.unit |>.mp (ν a r.large.sees_taps.mp h.2 |>.2 ..) a |>.send k P.L.clip
            .. |>.toAddMonoidHom
      intro _ _
      rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
      rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
      exact k.isLt.trans_le <| Nat.sub_le ..⟩
    rw [Setup.inp, ig_zero, widen_zero, up_zero]
    exact hx.assigns.zero.map μ _ x r.digits a i x j : r.path L 0 ≤ (r.core
        + r.reserve).read L) (by
    intro «W» x hx
    have hxa := hx.assigns
    obtain ⟨hb, ht⟩ := r.sees_independent L hxa _ |>.mp hx
    obtain ⟨h, hp⟩ := of_bump hxa
      μ a i (Pure.sees_digits <| r.assigns_digits L hxa ..).mp <| ht ..
    exact r.sees_path L hxa |>.mpr ⟨h.core_iff.mpr hb, h.given, hp⟩ : r.path L M 2 r.H ≤
      r.independent L (Pure.digits L.series _ _ _ <| P.bump r.H ·)) <| (by
    intro «W» x hx
    have hxa := hx.assigns
    obtain ⟨hc, hd, hp⟩ := r.sees_path L hxa |>.mp hx
    have h : r.Loaded .. := .«mk» hxa le_rfl hd
    refine r.sees_independent L hxa _ |>.mpr mk F h.core_iff.mp hc μ a i (Pure.sees_pair
        <| r.assigns_digits L hxa ..).mpr
        ⟨ν j J, ν «k» h.prefix_iff .. |>.mp <| hp ..⟩
    apply hd .. |>.cool
    simp
    exact le_widen _ <| ig_nonneg r.nonneg .. : r.independent L
        (k Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H)).cost
    ⟨by norm_num, by norm_num⟩
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at h
  refine le_trans G add_le_add le_rfl J h
  rw [show Fintype.card A * P.totalGain r.H
      = ∑ _a: A,S i gain P.angle F P.N i r.H w Real.log Nat.card F P.L.k i by simp
      [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum μ _ _ Finset.sum_le_sum μ i _ J
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle F P.N i F P.L.k i sat r.nonneg
  exact sub_le_sub G add_le_add hp hp (Pure.cost_digits _ _ _ _
     ν j cap_nonneg _ r.nonneg ..).le
