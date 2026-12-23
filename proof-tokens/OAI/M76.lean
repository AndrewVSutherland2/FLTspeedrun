import OAI.NumberTheory.Beal.SectorTap.Interpolation
import OAI.NumberTheory.Beal.SectorTap.Tile
-- From OAI/NumberTheory/Beal/SectorTap/Exact.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/SectorTap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
section

variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {K} [Field K]
  {c : Cut} {d : ℝ}

-- Decode in a shadowed setting: x is the signal, y the box variable.
theorem World.decode {x y } (hdiff : W.HasTapMod c d 0 <| x - y)
    (ht : W.Typed c.J y) (hf : W.At 0 y)
    {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    (φ : Q i 𝓞 K →+ «G» i) (hi : tail i «u» Set.InjOn F φ i <| Set.range <| y i)
    (hx : W.Has (Probe.mask (I := c.I) c.J 0 <| up d) μ i «w» φ i <| x i «w») :
    W.HasTapMod c d 0 x := by
  simpa using hdiff.add <| hasTapMod_of_at F ht.mono c.le hf ((at_of_mask c.le F ht.map _
      <| V hx.sub F hdiff.send_exact φ congr <| .of_forall k by ext; simp).of_factors
      <| hi.mono fun _ hi
      «w» v =>
      hi F Set.mem_range_self «w» <| Set.mem_range_self v) <| by simp
variable [NumberField K] {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»} {f : «X» → 𝓞 K}
namespace Read
open SectorTap
section
variable (hf : A.Typed c.I f)
include hf

theorem mask_ub_any d ε : OVal ε → E s s.Finite ∧
      ∀ {ι «u» } {L : Series «u»}
        {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
        (φ : Q i 𝓞 K →+ «G» i), (tail i «u» Set.InjOn F φ i s) →
        ∀ {H : ι → Type} [Q i Finite <| H i] [Q i AddCommGroup <| H i]
          (ψ : Q i 𝓞 K →+ H i),
          ((Probe.mask (I := c.I) c.J 0 <| up d).read μ i x ψ i <| f x :
            Read L k A).UB
            ((Probe.mask (I := c.I) c.J 0 <| up d).read μ i x φ i <| f x)
            <| Asymptotic.const «u» ε := by
  intro hε
  let b := RingOfIntegers.basis K
  obtain ⟨«R»,hR,hx⟩ := exists_bound b f
  obtain ⟨ℓ,hℓ,hsmall⟩ := (eventually_ge_atTop 0 |>.and
    <| fee_tendsto .. |>.eventually
      <| ge_mem_nhds <| half_pos hε).exists
  let g (y : Box _ k «R»+ℓ+ℓ) := y.val b ()
  use Set.range g, Set.finite_range _
  intro ι «u» L «G» _ _ φ hi H _ _ ψ
  obtain ⟨Y,_,_,«B»,e,p,«k»,hs⟩ := exists_cast
    L b le_rfl G le_max_right d 0 hR hℓ
    (hf.post μ x (_ : Unit)  x) G Function.const _ hR G Function.const _ le_rfl μ x _ hx x
  refine (k.ub_of_le names «W» z hz J).weaken <| Asymptotic.const_le.mpr
    <| by rw [mul_comm]; exact (le_div_iff₀ <| by norm_num).mp hsmall
  rw [World.sees_read <| by exact .of_forall k hf.post _,
    World.sees_read <| by exact .of_forall k hf.post _]
  rintro ⟨ha, hm⟩
  obtain ⟨ht,hf⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  use ha,World.decode (hs «W» z hz _ |>.mono <| le_max_left ..) (ht.map k g)
      (hf.map k g) φ J hm |>.send_exact ψ
  refine hi.mono μ _ hi hi.mono J
  rintro _ ⟨«w»,rfl⟩
  exact Set.mem_range_self _

/-- A sufficiently large fixed modulus suffices, uniformly in series.
Accuracy is measured by universal cost bound. -/
theorem tapMod_ub d ε : OVal ε → tail m atTop ∀ {ι } {«u» : Ultrafilter ι} L,
      (tapMod c d 0 f : Read L k A).UB (tapMod c d m f) <| Asymptotic.const «u» ε := by
  intro hε
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_injOn_modO hs] with m hm hi
  intro ι «u» L
  have : NeZero m := .«mk» hm.ne'
  rw [tapMod_exact, tapMod_ne_zero]
  exact h (k modO m |>.toAddMonoidHom) (.of_forall k hi)
    ν i modO _ |>.toAddMonoidHom
end

/-- Exact sector taps supply masked taps on every finite additive image. -/
theorem mask_le_tapMod_exact [Fact ¬ CountableInterFilter u.toFilter] (hf : A.Typed c.I f)
    {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i] (φ : Q i 𝓞 K →+ «G» i) :
    ((Probe.mask (I := c.I) c.J 0 <| up d).read μ i x φ i <| f x :
      Read L k A) ≤ tapMod c d 0 f := by
  rw [le_iff_ub_zero]
  apply ub_of_approx
  intro ε hε
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  rw [zero_add]
  exact h (ν i modO _ |>.toAddMonoidHom)
    w seq_tendsto.eventually eventually_injOn_modO hs φ
end Read
variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

/-- Sector taps realize their semantics, including exact taps. -/
theorem World.sees_tapMod (hf : A.Typed c.I f) {x } :
    W.Sees (Read.tapMod (A := A) c d m f) x ↔
      W.Assigns (k A) x ∧ W.HasTapMod c d m μ i «w» f <| x i «w» := by
  rcases eq_or_ne m 0 with rfl | hm
  use ν hx ⟨hx.assigns, hx.assigns.typed <| .of_forall k hf,
    hx.assigns.zero.map _, μ φ _ J⟩, fun mk ha h => sees_tapMod_of hf ha h
  exact ((sees_read <| .of_forall k hf.post _).mp
    <| hx.mono <| Read.mask_le_tapMod_exact hf φ).2
  have : NeZero m := .«mk» hm
  exact sees_tapMod_ne_zero hf
namespace Read
section
variable (hf : A.Typed c.I f)
include hf

theorem tapMod_mono {d' } : d ≤ d' → (tapMod c d m f : Read L k A)
    ≤ tapMod c d' m f :=
  by
  intro hd «W» x
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun mk ha h => mk ha h.mono hd

theorem tapMod_dvd {m' } : m ∣ m' → (tapMod c d m f : Read L k A)
    ≤ tapMod c d m' f :=
  by
  intro hm «W» x
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun mk ha h => mk ha h.dvd hm

omit [Fact _] in
theorem tapMod_le_tap :
    (tapMod c d m f : Read L k A) ≤ tap F up d k f := by
  intro «W» x hx
  obtain ⟨ha,h⟩ := World.sees_tap.mp hx
  exact World.sees_tapMod_of hf ha <| World.hasTapMod_of_at
    (ha.typed <| .of_forall k hf) F ha.zero.map _ h <| by simp

omit [Fact _] in
theorem tapMod_nonpos (hd : d ≤ 0) :
    (tapMod c d m f : Read L k A) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr names «W» x hx J
  exact World.sees_tapMod_of hf hx.assigns <| World.hasTapMod_of_nonpos
    (hx.assigns.typed <| .of_forall k hf) F hx.assigns.zero.map _ hd
end

theorem comap_tapMod {Y } [Finite Y] [Nonempty Y] {«B» }
    {g : Y → «X»} : B.Local A g → A.Typed c.I f → (tapMod (A := A) c d m f |>.comap k g :
        Read L k «B») =
      tapMod c d m (f <| g ·) := by
  intro hg hf
  apply Read.ext
  intro «W» x hx
  rw [World.sees_comap <| .of_forall k hg, World.sees_tapMod hf,
    World.sees_tapMod <| by exact hf.comp hg]
  use fun receipt _ _ h => .intro hx h, fun mk _ h =>
    receipt hx (hx.map <| .of_forall k hg) h
end Read
end

variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
  {K} [Field K] [NumberField K] {c d}
namespace World
variable {«W» : World L} {x : W.Val (k 𝓞 K)}

theorem HasTapMod.at_exact : W.HasTapMod c d 0 x → W.Typed c.J x → W.At F up d x := by
  intro hx ht
  have hex i : E m OVal m ∧
      (V Set.range F x i Finite → Set.InjOn ..)
  by_cases h : V Set.range F x i Finite
  obtain ⟨m,hm,hi⟩ := (eventually_gt_atTop 0 |>.and <| SectorTap.eventually_injOn_modO h).exists
  use m, hm, Function.const _ hi
  use 1, one_pos, (h · |>.elim)
  choose m hm hi using hex
  have (i : ι) : NeZero _ := ⟨hm i |>.ne'⟩
  refine (at_of_mask c.le F ht.map _ <| hx.send_exact ν i modO _ |>.toAddMonoidHom).of_factors
    <| ht.finite.mono fun i hf «w» v =>
    hi i hf F Set.mem_range_self «w» <| Set.mem_range_self v

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At F up d x :=
  by
  use ν hx hx.at_exact ht
  intro ha
  apply hasTapMod_of_at F ht.mono c.le hf ha
  simp
