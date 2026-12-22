-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Basic

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {t : ℝ}
section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I J : Sector} {f : ∀ i, X i → Y i}
variable (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I)
include hf hle
theorem read_shift_focus (P : Probe L J Y) a b (h : ∀ r ∈ I, temp r (b+a) ≤ 0) :
    (((P.focus I b).shift a).read f : Read L A) = ((P.shift a).focus I 0).read f := by
  rw [Probe.shift_focus _ _ _ hle]
  apply Read.ext
  intro W x hx
  rw [World.sees_read hf, World.sees_read hf]
  have h0 := hx.zero.map f
  have h1 := World.At.cool_on h0 (hx.typed hf) (b := b+a) <| by simpa using h
  use fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h0⟩, fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h1⟩

theorem interp_read_focus_shift (P : Probe L J Y) {a b c } (h : c = (1 - t) • a + t • b) :
    Interp t (((P.shift a).focus I 0).read f : Read L A)
      (((P.shift b).focus I 0).read f) <| ((P.shift c).focus I 0).read f := by
  let g r := max (temp r a) <| max (temp r b) <| temp r c
  obtain ⟨M,hM⟩ := ((isCompact_Icc).image (by fun_prop : Continuous g)).bddAbove
  have hm r (hr : r ∈ I)  := by
    simpa [g] using hM <| Set.mem_image_of_mem g hr
  have k := interp_read_shift hf (P.focus I <| up <| -M) h
  rw [read_shift_focus hf hle, read_shift_focus hf hle, read_shift_focus hf hle] at k
  all_goals
    simp_all 

theorem interp_read_mask {a b c } (h : c = (1 - t) • a + t • b) :
    Interp t ((Probe.mask (I := I) J 0 a).read f : Read L A)
      ((Probe.mask (I := I) J 0 b).read f) <| (Probe.mask (I := I) J 0 c).read f := by
  simpa [Probe.mask, Probe.shift_tap] using interp_read_focus_shift  hf hle (Probe.tap 0) h
end

variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] {A : Env X} {c : Cut} {f : X → 𝓞 K}
theorem interp_tapMod (hf : A.Typed c.I f) {d₀ d₁ d } {m } (h : d = (1-t) * d₀ + t * d₁) :
    Interp t (tapMod c d₀ m f : Read L fun _ => A) (tapMod c d₁ m f) <| tapMod c d m f := by
  have hd : up d = (1-t) • up d₀ + t • up d₁
  rw [h, up_add, up_mul, up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  apply interp_read_mask _ c.le hd
  exact .of_forall fun _ => hf.post _
  have : NeZero m := .mk hm
  rw [tapMod_ne_zero, tapMod_ne_zero, tapMod_ne_zero]
  apply interp_read_mask _ c.le hd
  exact .of_forall fun _ => hf.post _
end OAI.NumberTheory.Beal.ProbeCalculus.Read
