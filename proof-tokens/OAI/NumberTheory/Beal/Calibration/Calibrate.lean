-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.TreeSelect
import OAI.NumberTheory.Beal.Calibration.Sweep
import OAI.NumberTheory.Beal.Width.Result
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.Degree.Segre
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.PolarAux
open ProbeCalculus Cone Spectral Matrix NumberField Real Module
variable {K} [Field K] [NumberField K] {s : Input K}
  {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«X»} {A : Env «X»}

structure Row (s : Input K) (A : Env «X») where
  c : Cut
  sig : «X» → Letter s.m → 𝓞 K
  typed : A.Typed c.I sig
  d : ℝ
  U : ℝ
  t : ℝ
  H : ℝ
  «T» : Trans s
  m : ℕ
  «M» : ℕ
  ht : Z t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : «M» ≠ 0
  hm : m * T.N ∣ «M»

namespace Row
variable (r : Row s A)
section
def ans (a : Act K s.m) (x : «X»)  := a.mat *ᵥ r.sig x
def fwd := Act.pure s r.U r.t
def bwd := Act.neg s r.U r.t r.T

section
variable [Finite «X»] [Nonempty «X»]
variable (a : Act K s.m)
def taps (h : Letter s.m → ℝ) (m : ℕ) : Read L k A :=
  Finset.univ.sup ν i Read.tapMod r.c F h i m (r.ans a · i)
def path : Read L k A := r.taps a (r.d + a.h ·) 0
def endpt (m : ℕ) : Read L k A := r.path a ⊔ r.taps a (k r.H) m
end

def price (a : Act K s.m) (m : ℕ)  :=
  S i r.c.J.mass * M C r.H B r.d F a.h i (finrank ℚ K * log m)
end

lemma trans_eq x i :
    r.ans r.bwd x w .inl .inr i =
      r.T.N * r.ans r.fwd x w .inl .inr i +
        S j r.T.A i j * r.ans r.fwd x w .inl .inl j := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma z_eq x i : r.ans r.fwd x F .inr i = r.ans r.bwd x F .inr i := rfl

/-- Cipher rows forward, transverse rows backward. -/
def hybrid (x : «X») (i : Letter s.m)  :=
  match i with
  | .inl <| .inr _ => r.ans r.bwd x i
  | _ => r.ans r.fwd x i

lemma fwd_unit : IsUnit r.fwd.mat := Act.pure_unit ..
lemma bwd_unit : IsUnit r.bwd.mat := Act.neg_unit ..
lemma typed_ans a i : A.Typed r.c.I (r.ans a · i) :=
  r.typed.post ν v (a.mat *ᵥ v) i
lemma typed_hybrid i : A.Typed r.c.I (r.hybrid · i) := by
  rcases i with ((i | i) | i) <;> exact r.typed_ans ..

def mult : Letter s.m → ℕ
  | .inl <| .inr _ => r.T.N
  | _ => 1

lemma bwd_h i : r.bwd.h i = -r.fwd.h i := Act.neg_h ..
lemma fwd_h i : r.fwd.h i ∈ Set.Icc 0 r.U := Act.pure_h_mem _ r.ht r.hU _

section
open World
variable {«W» : World L} {x : W.Val (k «X»)}
/-- The key transverse residue/tap supply. -/
lemma has_trans i {t m } (hy : W.HasTapMod r.c t m
      μ «k» «w» r.ans r.fwd G x «k» «w» <| .inl <| .inr i)
    (hc : Q j W.HasTapMod r.c t 0
      μ «k» «w» r.ans r.fwd G x «k» «w» <| .inl <| .inl j) :
    W.HasTapMod r.c t M m r.T.N μ «k» «w» r.ans r.bwd G x «k» «w» <| .inl <| .inr i := by
  simp only [r.trans_eq]
  exact hy.natCast_mul _ |>.add
    <| hasTapMod_pointwise_sum μ j _ V V hc j dvd F dvd_zero _ mul_left _

lemma basis_change {a } (ha : IsUnit a.mat) {t m }
    (h : Q i W.HasTapMod r.c t m μ «k» «w» r.ans a G x «k» «w» i) b i :
    W.HasTapMod r.c t m μ «k» «w» r.ans b G x «k» «w» i :=
  hasTapMod_mulVec b.mat (hasTapMod_mulVec_iff ha |>.mp h) i

/-- Hybrid recoverability at any exact depth. -/
lemma recover {t } (h : Q i W.HasTapMod r.c t 0 μ «k» «w» r.hybrid G x «k» «w» i)
    a i : W.HasTapMod r.c t 0 μ «k» «w» r.ans a G x «k» «w» i := by
  apply r.basis_change r.fwd_unit ..
  rintro ((j | j) | j)
  exact h <| .inl <| .inl j
  have hj := h <| .inl <| .inr j
  simp only [hybrid, r.trans_eq] at hj
  apply HasTapMod.of_mul (a := r.T.N) _ <| by exact_mod_cast r.T.pos.ne'
  exact (hj.sub <| hasTapMod_pointwise_sum (s := Finset.univ)
    μ «k» _ V h w .inl .inl «k» mul_left <| r.T.A j «k»).congr
        <| .of_forall k funext k add_sub_cancel_right ..
  exact h <| .inr j
end

variable [Finite «X»] [Nonempty «X»]
open World
/-- The three interpolated supplies for one letter. -/
def bundle (i : Letter s.m) (d y z : ℝ) : Read L k A :=
  Read.tapMod r.c d 0 (r.hybrid · i) ⊔
    Read.tapMod r.c y r.m (r.ans r.bwd · i) ⊔
    Read.tapMod r.c z M r.m F r.mult i (r.ans r.bwd · i)

variable [Fact (¬ CountableInterFilter u.toFilter)] {«W» : World L} {x}
section
variable (ha : W.Assigns (k A) x)
include ha
lemma sees_bundle {i d y z } :
    W.Sees (r.bundle i d y z) x ↔
      W.HasTapMod r.c d 0 (μ «k» «w» r.hybrid G x «k» «w» i) ∧
      W.HasTapMod r.c y r.m (μ «k» «w» r.ans r.bwd G x «k» «w» i) ∧
      W.HasTapMod r.c z M r.m F r.mult i μ «k» «w» r.ans r.bwd G x «k» «w» i := by
  simp  [bundle, sees_sup, sees_tapMod <| r.typed_hybrid _, sees_tapMod <| r.typed_ans ..,
    ha, true_and, and_assoc]

lemma sees_taps {a t m } :
    W.Sees W r.taps a t m x ↔
      Q i W.HasTapMod r.c F t i m μ «k» «w» r.ans a G x «k» «w» i := by
  simp [taps, sees_finset_sup, sees_tapMod <| r.typed_ans .., ha]
end

section
variable (i : Letter s.m)
/-- Midpoint heights for m. -/
def hi := r.d + C r.H B r.d F r.fwd.h i / 2

/-- Midpoint heights for m * mult. -/
def lo := r.d + C r.U F r.fwd.h i / 2
def mid : Read L k A := Finset.univ.sup ν i r.bundle i r.d F r.hi i <| r.lo i

omit [Fact _] in
lemma bundle_le_mid i : r.bundle i r.d F r.hi i F r.lo i ≤ r.mid (L := L) :=
  Finset.le_sup (f := ν i r.bundle ..) <| Finset.mem_univ i
lemma base_le_mid a m i :
    Read.tapMod r.c r.d m (r.ans a · i) ≤ r.mid (L := L) := by
  refine Read.le_iff.mpr names «W» x hx World.sees_tapMod_of Res r.typed_ans hx.assigns J
  exact r.recover (ν j (r.sees_bundle hx.assigns |>.mp
    <| hx.mono <| r.bundle_le_mid j).1) .. |>.dvd <| dvd_zero _

def testPrice :=
  r.c.J.mass * M C r.H r.d (finrank ℚ K * log r.M) -
  B M r.c.J.mass M C r.H B r.d F r.fwd.h i (finrank ℚ K
      * log r.m) M r.c.J.mass M C r.U F r.fwd.h i M G finrank ℚ K w log r.mult i / 2
end

/-- Row form of the polar estimate, with an interpolation witness to
permit summing over the rows. -/
theorem polar :
    ∃ «S» : Read L _,
      Read.Interp cap 1 2 G r.endpt r.fwd r.m F r.path r.bwd «S» ∧
      X r.endpt .idle r.M UB «S»
        G Asymptotic.const «u» C G r.price .idle r.M cap B G r.price r.fwd r.m M r.c.J.mass
            (C r.U r.t * 2 * finrank ℚ K * log r.T.N) 2 :=
            (by
              simp only [testPrice, Finset.sum_sub_distrib, ← Finset.sum_div,
                  Finset.sum_add_distrib,
                price, Act.idle, add_zero]
              congr
              simp [mult, fwd, Act.pure, Act.xOnly, pureH]
              ring : S i r.testPrice i =
                r.price .idle r.M -
                  B G r.price r.fwd r.m M r.c.J.mass (C r.U r.t * 2 * finrank ℚ K
                      * log r.T.N) / 2) ▸ ⟨_,(by
              refine Read.interp_finset_sup J |>.mono
                (Finset.sup_le μ i _ (by
                  intro «W» x hx
                  have ha := hx.assigns
                  rw [endpt, path, sees_sup, r.sees_taps ha, r.sees_taps ha] at hx
                  obtain ⟨hp, hm⟩ := hx
                  rw [r.sees_bundle ha]
                  have hc := (hp <| .inl <| .inl ·)
                  have hz := r.basis_change r.fwd_unit hm r.bwd i
                  refine receipt J hz J
                  rcases i with ((i | i) | i)
                  exact hp _
                  simpa  [hybrid] using
                    r.has_trans i F hp _ ν j hc j |>.mono <| add_le_add le_rfl r.hU
                  exact hp _
                  rcases i with ((i | i) | i)
                  simpa [mult] using hz.mono r.hH
                  exact r.has_trans i (hm _ |>.mono r.hH) hc
                  simpa [mult] using hz.mono r.hH : r.bundle (L := L) i B r.d F r.fwd.h i r.H
                      B r.d r.U
                      ≤ r.endpt r.fwd r.m))
                (Finset.sup_le μ i _ (by
                  intro «W» x hx
                  have ha := hx.assigns
                  rw [path, r.sees_taps ha] at hx
                  rw [r.sees_bundle ha]
                  refine receipt J w V hx _ dvd dvd_zero _ hx _ |>.dvd <| dvd_zero _
                  rcases i with ((i | i) | i)
                  refine r.basis_change r.bwd_unit (ν j hx j |>.mono J) ..
                  rw [r.bwd_h, r.bwd_h]
                  exact add_le_add le_rfl <| neg_le_neg (r.fwd_h j).2
                  exact hx _
                  simp [hybrid,r.z_eq,hx]: r.bundle (L:= L) i B r.d F r.bwd.h i B r.d F r.bwd.h i
                      B r.d F r.bwd.h i ≤ r.path r.bwd)) le_rfl
              intro i _
              exact ((Read.interp_tapMod F r.typed_hybrid _ <| by rw [r.bwd_h]; ring).sup
                <| Read.interp_tapMod Res r.typed_ans <| by rw [r.bwd_h, hi]; ring).sup
                <| Read.interp_tapMod Res r.typed_ans <| by rw [r.bwd_h, lo]; ring : Read.Interp
                    cap 1 2 G r.endpt r.fwd r.m F r.path r.bwd r.mid (L := L)), by
              refine ((by
                rw [map_sum]
                exact (Read.ub_finset_sup fun i _ => by
                  obtain ⟨hlo, hmid, hhi⟩ : r.d ≤ r.lo i ∧ r.lo i ≤ r.hi i ∧ r.hi i ≤ r.H := by
                    have := r.fwd_h i
                    have := r.hH
                    grind [hi, lo]
                  have hd : r.m * r.mult i ∣ r.M := mul_dvd_mul_left _ (by
                    rcases i with ((i | i) | i) <;> simp [mult]) |>.trans r.hm
                  have hd' : r.m ∣ r.M := dvd_mul_right .. |>.trans hd
                  have t := r.typed_ans r.bwd i
                  -- Raise from the recovered baseline in three intervals, using
                  -- precision m*mult, m, and finally no side precision.
                  have raise := Read.tapMod_grow (L := L) t hhi r.hM |>.trans
                    (Read.tapMod_upgrade t hmid r.hM hd' |>.trans
                        (Read.tapMod_upgrade t hlo r.hM hd |>.sup_right _))
                  refine raise.mono le_rfl J |>.weaken J
                  · have hmid := r.bundle_le_mid (L := L) i
                    rw [bundle, sup_le_iff, sup_le_iff] at hmid
                    exact sup_le G sup_le W r.base_le_mid _ _ _ hmid.2 hmid.1.2
                  have hn : T r.m ℝ * r.mult i ≠ 0 :=
                      by exact_mod_cast ne_zero_of_dvd_ne_zero r.hM hd
                  rw [← map_add, ← map_add, Asymptotic.const_le,
                    Nat.cast_mul, Real.log_mul F left_ne_zero_of_mul hn F right_ne_zero_of_mul hn]
                  apply le_of_eq
                  unfold lo hi testPrice
                  ring).mono le_rfl
                  <| Finset.sup_le μ _ _ le_rfl : r.taps .. |>.UB
                  ..).sup_left _).mono G sup_le_sup le_rfl J <| sup_le J le_rfl
              intro «W» x hx
              have ha := hx.assigns
              rw [r.sees_taps ha] at hx ⊢
              exact r.basis_change r.bwd_unit hx _
              simpa [path, taps, Act.idle] using
                r.base_le_mid _ _⟩
end Row
end OAI.NumberTheory.Beal.Calibration.PolarAux

namespace OAI.NumberTheory.Beal.Calibration
section
open ProbeCalculus Cone WindowPrice Spectral PolarAux
  Real Module OAI.NumberTheory.Transcendence.Arith
variable {K} [Field K] [NumberField K]
  {v : FinPlace K} {κ}
/-- Aggregating interpolations with upgrade allowances. -/
lemma aggregate {ι } {«u» : Ultrafilter ι} {L «X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
    {«J» : Type} [Fintype «J»] {«P» «Q» «R» : «J» → Read ..} {f : «J» → ℝ}
    (h : Q j E «S» Read.Interp cap 1 2 F «P» j F «Q» j «S» ∧
      V «R» j UB «S» G Asymptotic.const «u» F f j)
    («B» : Read L k A) :
    («B» ⊔ Finset.univ.sup «R»).cost ≤
      T cap 1 2 ℝ • («B» ⊔ Finset.univ.sup «P»).cost + T cap 1 2 ℝ •
          («B» ⊔ Finset.univ.sup «Q»).cost +
      Asymptotic.const «u» (S j f j) := by
  choose «S» hI hU using h
  rw [map_sum]
  apply (Read.ub_finset_sup μ j _ hU j).sup_left «B» |>.cost.trans
  apply add_le_add _ le_rfl
  have hm := (Read.interp_refl _ «B» |>.sup <| Read.interp_finset_sup (d := Finset.univ)
    μ j _ hI j).cost <| by norm_num
  rwa [show T 1 ℝ - 1 / 2 = 1 / 2 by norm_num] at hm

/-- Renormalizing the aggregate inequality. -/
lemma normalize {x y z p q d b: ℝ}: OVal d → x ≤ 1 / 2 * y + 1 / 2 * z
    + C M d p cap B M d q M d b 2 → 2 * C cap x d p + b ≤ y / d - q + z / d :=
  by
  intro hd h
  field_simp
  linarith

lemma polar_lab s (L : ScaledModel v κ) [L.WindowLaws] : Polar s L.testPrice := by
  intro q hq A _ _ «S» U t «T» m «M» H ht hU hH hM hm
  let r j : Row .. := {
    c := S.P.angle.cut
    sig := S.primed j
    typed := S.P.typed _
    d := S.d j.1
    U, t, «T», m, «M», H, ht, hU, hM, hm
    hH := hH j.1
  }
  have path a : (S.taps a).read L = Finset.univ.sup ν j r j |>.path a
  simp only [S.taps_eq, Test.read_sum, State.ask, Test.read_tap]
  rfl
  have endpt a n : (S.oldMarks + S.taps a + S.reserve a n H).read L =
      S.oldMarks.read L ⊔ Finset.univ.sup ν j r j |>.endpt a n
  simp only [Test.read_add, path, S.reserve_eq, Test.read_sum, State.ask, Test.read_tap]
  rw [sup_assoc, ← Finset.sup_sup]
  rfl
  have price a n : S.denom * S.resCost a n H = S j V r j price a n
  simp only [S.denom_mul_resCost, Row.price, r, Angle.cut_J, Angle.mass_mid]
  apply normalize <| S.denom_pos <| NeZero.pos _
  rw [price, price, ← S.sum_j_const, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← S.P.angle.mass_mid]
  apply Asymptotic.const_le («u» := L.U).mp
  rw [map_add, map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice, endpt, endpt, Test.read_add, path]
  exact aggregate (r · |>.polar) _

end

/-- Combine the archimedean moves, width, sweep, polar and taper estimates by selection. -/
theorem calibrate {K } [Field K] [NumberField K] [IsGalois ℚ K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    s («P» : WindowPrice.System K) : Calibrated s P.C := by
  have  := Degree.segreTheory
  exact Tree.calibration_of_selection W Tree.selection s G Width.of_saturated «P» F
      Segre.saturated «P» Res sweepUpper
    (by
      intro q hq A _ _ «S» U t «T» m «M» H ht hU hH hM hm
      apply P.C_transfer.le G .add G .const_mul 2 G .sub G .div_const F .cost _ _ F .const _ F
          .const _ <| .add G .sub G .div_const F .cost _ _ F .const _ <| .div_const F .cost _ _
      exact (polar_lab s · «S» U t «T» m «M» H ht hU hH hM hm)) <| taper ..
