import OAI.NumberTheory.Beal.JetBounds.Aligned
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
section
open NumberField
variable {ι } {«u» : Ultrafilter ι} {L : «u».Series}
  {«p»} {«K» : Type} [Field «K»]
  {I t}
section
variable {«X» Y : ι → Type} [AddCommGroup.Each «X»] [Finite.Each «X»]
  [AddCommGroup.Each Y] [Finite.Each Y]
theorem _root_.Ultrafilter.Series.BProbe.exists_descend {«P» } (hp : P.Ceil t)
    f (hf : Q i Function.Surjective <| f i)
    (d : Q i «X» i →+ «X» i) : P.pull d = ⊥ → (Q i Q x f i x = 0 → E z d i z = x) → ∃ «Q» :
        L.BProbe I Y, Q.pull f = «P» ∧ Q.Ceil t :=
  by
  intro kill hk
  have hF := P.floor.tap_le_push hf
  have he := P.floor.pull_push_of_kernel f hf <| by
    intro «W» x hx hz
    let := J w Function.invFun d
    exact Ultrafilter.Series.BProbe.has_pull.mp (by
        simpa [kill] using hx.tap_map this : W.Has _ μ i «w» this
        ..) |>.2 |>.congr F Filter.Eventually.of_forall ν i funext ν «w» Function.invFun_eq <| by
            tauto
  have := hF.cap_pull_of_surjective f _ hf
  rw [Cone.Sector.Probe.cap_zero, Cone.Sector.Probe.cap_zero, he] at this
  let mk r hr := P.bd
  use receipt _ hF mk r this.symm.trans_le hr, he.raw_injective,
      Cone.Sector.Probe.le_iff.mpr names «W» y
      hy J
  exact Ultrafilter.Series.World.has_push hf
      |>.mpr receipt _ (hy.post_tapSeq J w Function.surjInv hf
      |>.mono hp) funext k funext k Function.surjInv_eq ..
end

section
/-- Multiplication by a global integer on residue alphabets. -/
def _root_.NumberField.RingOfIntegers.mulBy (a : 𝓞 «K») {n } : ι → n.ModO «K» →+ Nat.ModO «K» n :=
    k .mulLeft F n.modO a

variable [NumberField «K»]
section
variable {b} {«P» : Nat.Primes.Prism «p» «K»} {«T» : L.Frame «P» b}
theorem _root_.Ultrafilter.Series.Frame.lit_mulBy (A : L.BProbe I T.X) a :
    V A.pull T.lit pull a.mulBy = X T.C.star F P.of a A pull T.lit := T.lit_star .. |>.symm
end

theorem _root_.Jets.down_mulBy {m n } [NeZero m] [NeZero n] (hd : m ∣ n)
    («Q» : L.BProbe I _) (a : 𝓞 «K») :
    V Q.pull hd.jetsDown pull a.mulBy = V Q.pull a.mulBy pull hd.jetsDown := by
  rw [Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_pull]
  refine Ultrafilter.Series.BProbe.pull_congr _ <| Filter.Eventually.of_forall μ i x J
  simp [NumberField.RingOfIntegers.mulBy, Dvd.dvd.jetsDown]
end

section
variable {«X» Y : ι → Type} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [Nonempty.Each Y]
  (g : Q i Y i → «X» i)

/-- Paying above a tap floor is equivalent to paying for the cooled probe. -/
theorem _root_.Ultrafilter.Series.BProbe.raise_cool («P» : L.BProbe I «X») : Z t → V V P.cool t
    read g raise t =
      t.coneUp.readTap J k id ⊔ P.read g := by
  intro ht
  apply Ultrafilter.Series.Read.ext
  intro «W» y hy
  have := Ultrafilter.Series.World.assigns_atom.mp hy |>.1
  simp only [Ultrafilter.Series.BProbe.read]
  rw [Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
      Beal.etype.worldSees_read,
    ht.sees_raise, Beal.etype.worldSees_read, Ultrafilter.Series.World.assigns_atom,
        Ultrafilter.Series.World.shift_typed,
     Ultrafilter.Series.World.shift_at,  ht.raw_cool «P», Ultrafilter.Series.World.has_sup,
    Ultrafilter.Series.World.has_shift, Ultrafilter.Series.World.has_tap,
        Ultrafilter.Series.World.shift_at, zero_sub, neg_neg]
  use by tauto, ν h ⟨mk this h.1.2, h.2.2, this.map g, h.1.2.map g⟩
end
end

open NumberField
section
section
variable {«p»}
/-! ## Rectangles -/

variable {κ D «B» t «u» H}
  {b : Nat.Primes.Budget «p»} {g : b.Strip}

/-- Energy requirement for height H on an absolute band. -/
def _root_.Real.need κ («B» : Band) H := κ⁻¹ * B.hi * H

/-- Chart for taking rectangles in a simple absolute band. -/
structure _root_.Nat.Primes.Budget.Chart (b : p.Budget) (κ : ℝ) («B» : Band) (H : ℝ)  where
  pos : OVal κ
  short : B.hi ≤ p.val * B.lo
  height : Z H
  room : κ.need «B» H ≤ b.energy

section
variable («C» : b.Chart κ «B» H)
def _root_.Nat.Primes.Budget.Chart.rel (D : Band)  := D.scale _ <| inv_pos.mpr C.pos
theorem _root_.Nat.Primes.Budget.Chart.mem {r } : r ∈ C.rel D ↔ κ * r ∈ D := by
    rw [Nat.Primes.Budget.Chart.rel, Band.mem_scale, div_inv_eq_mul, mul_comm]
theorem _root_.Nat.Primes.Budget.Chart.rel_mono : Monotone C.rel := fun _ _ h _ hr => C.mem.mpr w h
    C.mem.mp hr

@[simp] theorem _root_.Nat.Primes.Budget.Chart.len : V C.rel D len = D.len := Band.len_scale ..
def _root_.Nat.Primes.Budget.Chart.rect D t   := b.stripRect F C.rel D t
variable (hd : D ≤ «B») (ht : Z t) (ht' : t ≤ H)
def _root_.Nat.Primes.Budget.Chart.flat : C.rect D t |>.Flat F C.rel D t :=
  ht.rect_flat <| mul_le_mul w Band.le_iff.mp C.rel_mono hd ht' ht V C.rel «B» hi_pos.le R C.room

theorem _root_.Nat.Primes.Budget.Chart.full : C.rect «B» H |>.Simple := by
  apply C.flat le_rfl C.height le_rfl |>.onBand |>.simple
  rw [Nat.Primes.Budget.Chart.rel, Band.lo_scale, mul_left_comm _]
  exact C.short.mul_le_mul_of_nonneg_left F inv_pos.mpr C.pos
theorem _root_.Nat.Primes.Budget.Chart.mono {D' } : D ≤ D' → Z t → t ≤ «u» → C.rect
    D t ≤ C.rect D' «u» := names h ht hle let .intro ho hc := ht.le_rect.mp eK le_refl
  V LE.le.le_rect F ht.trans hle mpr mk (by have := C.rel_mono h; tauto) μ r hr hc r hr R hle

theorem _root_.Nat.Primes.Budget.Chart.wants : Z t → X C.rect D t Wants κ D t := ν ht
    let .intro ho hc := ht.le_rect.mp eK le_refl
  mk hc J P hn ho F hn.mt C.mem.mp

def _root_.Nat.Primes.Budget.Chart.area_cool {d } : Z d →
    V X C.rect D t cool d area = D.len * Max.max C t d 0 :=
  by
  intro hd'
  have := C.flat hd ht ht'
  rw [← C.len]
  apply Nat.Primes.Budget.Strip.Flat.area
  use le_max_right ..
  intro r _
  rw [Nat.Primes.Budget.Strip.cool_apply _ hd']
  by_cases hr : r ∈ C.rel D
  simp [this.of_mem hr, P V C.rel D up_of_mem hr, max_comm]
  simp [this.onBand hr, P V C.rel D up_of_notMem hr, hd']
end
end

/-! ## Sweep pack -/

section
variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ} {L : v.ScaledModel κ}
  {«P» : v.resPrime.Prism «K»} {b}
  («T» : L.series.Frame «P» b)
  {«B» H} («C» : b.Chart κ «B» H) (c : Beal.Cut)
  {i t d}
def _root_.Ultrafilter.Series.Frame.sweepJet (i : Slot «K») t   :=
  T.jet c.J fee 0 F v.jetsEmb i.σ 2 G C.rect i.band t

/-- On literals. -/
def _root_.Ultrafilter.Series.Frame.sweepProbe i t := «T».sweepJet «C» c i t |>.pull T.lit

variable {s : Finset F Slot «K»}
def _root_.Jets.Sweep.cooled (s : Finset <| Slot «K») d   :=
  s.sup ν i «T».sweepJet «C» c i H |>.cool d
variable (hu : v.abv F discr «K» = 1)
  (inB : J Local i s i.band ≤ «B»)
  (apart : (s : Set F Slot «K»).Pairwise μ i j i.σ = j.σ →
  Disjoint T i.band F Set ℝ T j.band F Set ℝ)
  (hd : Z d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem _root_.Ultrafilter.Series.Frame.sweepJoint (y : v.sweepTile → 𝓞 «K») (hy : Q z
    Nat.modO _ F y z = z) :
    let tap  :=
      d.coneUp.readTap k id
    (tap ⊔ s.sup ν i «T».sweepProbe «C» c i H |>.read μ _ z Nat.modO _ <| y z).cost =
      tap.cost + L.U.asymptoticConst M M M c.J.mass 2 (∑ i ∈  s, i.band.len) C H d := by
  dsimp
  erw [← map_finset_sup T G .«mk» ⟨J F Ultrafilter.Series.BProbe.read _, cap Beal.etype.read_sup
      ..⟩ eK Ultrafilter.Series.BProbe.read_bot Res SupBotHom (g := ν i «T».sweepProbe «C» c i H)
      s, ← P Ultrafilter.Series.BProbe.raise_cool hd,
      hd.cost_raise _, (by
    simp  [Ultrafilter.Series.Frame.sweepProbe, Jets.Sweep.cooled,
        Ultrafilter.Series.BProbe.cool_finset_sup, Ultrafilter.Series.BProbe.cool_pull,
        Ultrafilter.Series.BProbe.pull_finset_sup] : (s.sup ν i
        Ultrafilter.Series.Frame.sweepProbe
      ..).cool d = (Jets.Sweep.cooled «T» «C» c s d).pull T.lit),
    T.cost_tile eK Nat.zero_le b.big y hy C.full,
    (by
      rw [Jets.Sweep.cooled, T.additive_slots F v.discr_norm.trans hu eK Nat.zero_le (by decide)
          le_rfl _ _,
          Finset.sum_mul, Finset.mul_sum]
      apply rfl.sum_congr
      intro i hi
      rw [Ultrafilter.Series.Frame.sweepJet, P P T.jet_cool hd, T.cap_two _  <| Nat.zero_le _,
        C.area_cool G inB i hi C.height le_rfl hd, max_eq_left <| sub_nonneg.mpr hd']
      exact cap P Ultrafilter.Series.BProbe.cool_le
      intro i hi j hj h eq
      exact C.flat G inB i hi C.height le_rfl |>.onBand.disjoint (C.flat G inB j hj C.height
          le_rfl).onBand F Set.disjoint_left.mpr names _ h₁ h₂ Set.disjoint_left.mp (apart hi hj h
          F v.emb_inj eq) F C.mem.mp h₁ F C.mem.mp h₂: (Jets.Sweep.cooled ..).«cap» = 2 * M
                (∑ i ∈ s,i.band.len) C H d),add_comm,Ultrafilter.Series.BProbe.scale_apply]
  grind
  exact Finset.sup_le μ i hi P Ultrafilter.Series.BProbe.cool_le R P P T.jet_le_block R P
      T.block_mono _ W C.mono G inB i hi
      C.height le_rfl

def _root_.Ultrafilter.Series.Frame.sweepPack [Profiles] («C» : b.Chart κ «B» H) c (h :
    «T».Ready)
    (hu : v.abv F discr «K» = 1) : L.SweepPack c «B» H where
  N := v.resPrime.val ^ b.n
  jet i t := Ultrafilter.Series.Frame.sweepProbe .. |>.raw
  floor _ _ _ _ _ := Ultrafilter.Series.BProbe.floor _
  ceil _ _ _ ht _ := P T.ceil_jet _ J mk C.wants ht |>.pull ht _
  stable i _ a _ _ _ := P P T.stable_jet |>.pull T.literal _
  supply {«W»} _ {t x} hx _ ht _ := by
    have : W.Typed c.I x ∧ W.At 0 x
    clear * - hx
    induction hx
    rename_i hx
    exact mk hx.typed hx.floor
    rename_i ih jh
    exact mk F ih.1.add jh.1 ih.2.add jh.2
    rename_i a ih
    constructor
    exact ih.1.map μ _ z a * z
    exact ih.2.map μ _ z a * z
    rename_i a _ _ _ _ _ _ hx hy
    use hx.untwist.1.mono a.left_le K mul hy.untwist.1.mono a.right_le
    exact hx.untwist.2.mul hy.untwist.2
    exact this.1.supply_lit this.2 <| h.feeds eK Nat.zero_le hx <|
        by simpa [Jets.freq_zero] using C.wants ht
  defect i _ _ hi hd ht ht' := by
    have sc {t} (ht : Z t) (ht' : t ≤ H) : («T».sweepProbe «C» c i t).«cap» = 2 * M i.band.len t
    rw [Ultrafilter.Series.Frame.sweepProbe, T.cap_lit C.full, Ultrafilter.Series.Frame.sweepJet,
        T.cap_two _ <| Nat.zero_le _,
      C.flat hi ht ht' |>.area, C.len]
    exact P P T.jet_le R T.F_mono _ W C.mono hi ht ht'
    rw [← Ultrafilter.Series.BProbe.scale_defect, Ultrafilter.Series.BProbe.scale_apply,
        LE.le.bProbeDefect_of_ge, sc F hd.trans ht
        ht',sc hd F ht.trans ht']
    ring
    exact LE.le.bProbePull_mono _ <| P T.jet_mono _ <| C.mono le_rfl hd ht
  joint y hy inB apart hd hd' := «T».sweepJoint «C» c hu inB apart hd hd' y hy
end

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}
end

-- Kept abstract to help kernel replay performance.

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ} {L : v.ScaledModel κ} {«W»}
  {«P» : v.resPrime.Prism «K»} {b}
  {«T» : L.series.Frame «P» b} {x y}
structure _root_.Ultrafilter.Series.Frame.Taper («T» : L.series.Frame «P» b) (a : Angle) D H N
    where
  ready : «T».Ready
  «C» : b.Chart κ D H
  low : b.energy ≤ Real.log v.resPrime.val
  dvd : v.resPrime.val ^ b.n ∣ N
  good : v.abv F discr «K» = 1

section
variable {a D H N}
  («S» : «T».Taper a D H N)
  (τ) {t «u»}
abbrev _root_.Real.taperFits (H t «u» : ℝ) := Z «u» ∧ «u» ≤ t ∧ t ≤ H
def _root_.Ultrafilter.Series.Frame.Taper.layer j t := T.jet a.mid fee 0 F v.jetsEmb τ j G S.C.rect
    D t

/-- Request height t in the first jet, u in both. -/
def _root_.Ultrafilter.Series.Frame.Taper.mixed t «u»   := S.layer τ 1 t ⊔ S.layer τ 2 «u»
theorem _root_.Ultrafilter.Series.Frame.Taper.stable t «u» : S.mixed τ t «u» |>.Stable :=
  P P T.stable_jet |>.sup P P T.stable_jet
theorem _root_.Ultrafilter.Series.Frame.Taper.mixed_le : H.taperFits t «u» → S.mixed τ t «u» ≤
    S.layer τ 2 H := ν fit sup_le (P
    T.one_le_two _ R P T.jet_mono _ W S.C.mono le_rfl F fit.1.trans fit.2.1 fit.2.2) G P
      T.jet_mono _ W S.C.mono le_rfl fit.1 F fit.2.1.trans fit.2.2

theorem _root_.Ultrafilter.Series.Frame.Taper.unit c  (hc : v.abv (τ⁻¹ c) = 1) t «u» :
    T.C.star F P.of c W S.mixed τ t «u» = S.mixed τ t «u» := by
  have : ‖P.ev fee 0 Res FinPlace.jetsEmb F P.of c‖ = 1
  simpa  [P.ev_of] using FinPlace.emb_norm .. R hc
  have aux j (hj : j ≤ 2) g : T.C.star F P.of c (T.jet a.mid fee 0 F v.jetsEmb τ j g) = T.jet ..
  apply LE.le.eq_of_cap_le <| T.C.star_le P P T.stable_jet _
  apply le_trans _ <| T.le_cap_star_jet _ eK Nat.zero_le hj p norm_ne_zero_iff.mp
      by positivity g
  simp [T.cap_jet (s := fee 0 F v.jetsEmb τ) _ eK Nat.zero_le hj, Nat.Primes.Prism.w, this]
  simp [Ultrafilter.Series.Frame.Taper.mixed, Ultrafilter.Series.Frame.Taper.layer,
      Ultrafilter.Coeff.star_sup, aux]

/-! ## Literal probes -/

variable [NeZero N]
def _root_.Ultrafilter.Series.Frame.Taper.probe t «u» := S.mixed τ t «u» |>.pull T.lit |>.pull <|
    Dvd.dvd.jetsDown S.dvd

/-! ## Gate supply -/

theorem _root_.Ultrafilter.Series.Frame.Taper.supply [Profiles] {l r } c
    (hx : L.RealizesProfile «W» a.left.cutFull G V a.leaf D up 0 l <| τ⁻¹ • x)
    (hy : L.RealizesProfile «W» a.right.cutFull G V a.leaf D up 0 r <| τ⁻¹ • y)
    (fit : H.taperFits t «u») (hl : Z l) (hr : Z r)
    (gate : t ≤ C 1 a.η/2 * B l r ∧ «u» ≤ C 1 a.η/2 * Min.min l r ∨
      T v.resPrime.val F 𝓞 «K» ∣ c ∧ «u» ≤ C 1 a.η/2 * B l r) :
    W.SuppliesAtCut a.cut W S.probe τ t «u» μ i «w» N.modO G (c • M x y) i «w» := by
  have ht := V V hx.untwist.1.mono a.left_le mul F hy.untwist.1.mono a.right_le map μ _ z c*z
  have := hx.untwist.2.mul hy.untwist.2 |>.map μ _ z c*z
  refine Ultrafilter.Series.World.supplies_pull.mpr
    mk w Ultrafilter.Series.World.supplies_bot.mpr Ultrafilter.Series.World.has_tap.mpr ⟨ht.map _,
        this.map _⟩ J
  simp
  refine Ultrafilter.Series.World.Known.supply_lit  ht this J
  have hw s (hs ) :
      X S.C.rect D s Wants G v.jetsFreq κ 0 D s
  rw [Jets.freq_zero]
  exact S.C.wants hs
  have one s (hs : Z s) (ht : s ≤ C 1 a.η / 2 * B l r) : W.SuppliesAtCut a.cut W S.layer τ 1 s <|
      T.push «W» <| x * y
  simp [Ultrafilter.Series.Frame.Taper.layer]
  have := b.shifts.zero_le
  apply T.gate_one this _ G S.ready.leaf this hx <| S.ready.leaf this hy
  exact X hw s hs gate ht eK hl.lit_leaf eK hr.lit_leaf
  rcases gate with gate | gate
  apply NumberField.RingOfIntegers.supply_smul  (c := a.cut)   W S.stable τ t «u» ..
  exact Ultrafilter.Series.World.supplies_sup.mpr
    ⟨one t F fit.1.trans fit.2.1 gate.1,
     S.ready.mul_two eK Nat.zero_le hx hy hl hr G hw «u» fit.1 gate.2⟩
  have : W.SuppliesAtCut a.cut G T.C.star F P.of c W S.mixed τ t «u» <| T.push «W» <| x*y
  refine one «u» fit.1 gate.2 |>.mono J
  exact T.C.star_anti W S.stable τ t «u» (by
    simpa using gate.1.map_dvd P.of) K trans by
      rw [T.C.star_congr <| T.C.kill_down (S.mixed_le τ fit R P P T.jet_le) <| T.kill_p_sub_xi _ <|
          by
        rw [Jets.threshold_zero]
        exact μ _ hr S.C.rect .. |>.low hr |>.trans S.low]
      apply X T.C.star_anti W S.stable τ _ _ F P.eta_dvd_xi fee 0 Res FinPlace.jetsEmb trans
      rw [Ultrafilter.Series.Frame.Taper.mixed, Ultrafilter.Series.Frame.Taper.layer,
          Ultrafilter.Series.Frame.Taper.layer, Ultrafilter.Coeff.star_sup,
              T.kill_one _ eK Nat.zero_le, bot_sup_eq]
      exact le_of_eq Res T.cancel
  erw [Ultrafilter.Series.Frame.push_smul]
  exact this.image.congr F V T.compatible c mono μ i hi funext ν «w» congrArg (· * T.push
      «W» (x*y)
      ..) hi

/-! ## Joint capacities -/

def _root_.Ultrafilter.Series.Frame.Taper.pack [Profiles] («S» : «T».Taper a D H N) : L.TaperPack a
    D H N where
  jet τ t «u» := S.probe .. |>.raw
  floor _ _ _ _ _ _ := Ultrafilter.Series.BProbe.floor _
  ceil τ _ _ hu h _ :=
    X (X P T.ceil_jet _ J mk S.C.wants F hu.trans h sup G P T.ceil_jet _ μ r hr J mk S.C.wants hu r
        hr R h).pull F hu.trans h _ pull F hu.trans h _
  stable τ t «u» c _ _ _ :=
    S.stable τ t «u» |>.pull T.literal |>.pull _ _
  unit τ t «u» c hc _ _ _ := by
    refine congrArg Ultrafilter.Series.BProbe.raw <| show (S.probe ..).pull c.mulBy = S.probe ..
        from J
    rw [Ultrafilter.Series.Frame.Taper.probe, Jets.down_mulBy, Ultrafilter.Series.Frame.lit_mulBy,
        S.unit τ c hc]
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate := S.supply τ c hx hy (by tauto) hl hr gate
  joint hne t «u» _ fit hd := by
    rw [← hne.raw_finset_sup, Cone.Sector.Probe.defect, ← Ultrafilter.Series.BProbe.shift_cool,
        Cone.Sector.Probe.len_shift, add_sub_cancel_right, ←
        Ultrafilter.Series.BProbe.scale_cap, Ultrafilter.Series.BProbe.scale_apply, Angle.mass_mid,
            mul_assoc]
    congr
    unfold Ultrafilter.Series.Frame.Taper.probe
    rw [← Ultrafilter.Series.BProbe.pull_finset_sup, ← Ultrafilter.Series.BProbe.pull_finset_sup,
        Ultrafilter.Series.BProbe.cool_pull, Ultrafilter.Series.BProbe.cap_pull S.dvd.jetsDown _ F
        Filter.Eventually.of_forall k S.dvd.surj_reduce,
      Ultrafilter.Series.BProbe.cool_pull, Ultrafilter.Series.BProbe.cool_finset_sup, T.cap_lit
          S.C.full,
      T.additive_slots F v.discr_norm.trans S.good eK Nat.zero_le (by decide) le_rfl _ _,
      Finset.mul_sum]
    exact rfl.sum_congr μ τ h by
      let := fit τ h
      rw [Ultrafilter.Series.Frame.Taper.mixed, Ultrafilter.Series.BProbe.cool_sup,
          Ultrafilter.Series.Frame.Taper.layer, Ultrafilter.Series.Frame.Taper.layer, P P
          T.jet_cool hd, P P T.jet_cool hd,
        T.cap_mixed _  <| Nat.zero_le _,
        S.C.area_cool le_rfl F this.1.trans this.2.1 this.2.2 hd,
        S.C.area_cool le_rfl this.1 F this.2.1.trans this.2.2 hd, mul_add]
      intro r
      exact le_rfl.max_le_max G sub_le_sub_right (S.C.mono le_rfl this.1 this.2.1 r) _
    exact μ τ h P Ultrafilter.Series.BProbe.cool_le R S.mixed_le τ G fit τ h
    exact cap cap μ h eq False.elim w h v.emb_inj eq
    exact Finset.sup_le μ τ h P Ultrafilter.Series.BProbe.cool_le R S.mixed_le τ G fit τ h R P P
        T.jet_le
    assumption
end

