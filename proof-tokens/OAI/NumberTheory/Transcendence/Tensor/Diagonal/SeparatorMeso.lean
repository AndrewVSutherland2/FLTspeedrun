-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-! # Bit costs of reading and testing separator labels

Carry the length bound along with each encoded value. This lets the ordinary
DSL infer the total cost of a test directly from its constituents.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
structure Source σ where
  scale : Scale
  inputs : Signals σ

variable {σ α β I : Type}
abbrev Query (S : Source σ) := Test S.scale.mesoWidth S.inputs
structure Access (S : Source σ) n (c : Codec α) x  where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x

structure Amount (S : Source σ) n (x : σ → ℕ)  where
  bound : ∀ s, x s ≤ 2 ^ n
  digits : NDigits S.scale.mesoWidth S.inputs n x

variable {S : Source σ} {n m l : ℕ} {P : σ → Prop}
variable {c : Codec α} {d : Codec β}
namespace Access
variable {x y : σ → α}
theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x := ⟨h.len.trans le, h.easy.mono le⟩
theorem prod {z } (h : Access S n c x) (g : Access S m d z) :
    Access S (n+m) (c.prod d) fun s => (x s, z s) :=
  by
  constructor
  simp; exact Nat.add_le_add h.len g.len
  exact (h.easy.mono <| by omega).prod <| g.easy.mono <| by omega

theorem fst {z } (h : Access S n (c.prod d) z) : Access S n c fun s => (z s).1 :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩
theorem snd {z } (h : Access S n (c.prod d) z) : Access S n d fun s => (z s).2 :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩
theorem get [Finite I] {z } (h : Access S n (Codec.pi fun _  => c) z) (i : I) :
    Access S n c fun s => z s i := by
  use le_trans ?_ h.len, h.easy.apply i
  exact Nat.card_le_card_of_injective (fun j => .mk i j) fun _ _ he => congrArg (fun z => z.2) he

theorem eq (h : Access S n c x) (g : Access S m c y) : Query S (n*(n+m+2)) fun s => x s = y s :=
  (h.easy.eq g.easy).mono <| Nat.mul_le_mul_right _ h.len
theorem eq_const (h : Access S n c x) a : Query S (n*(n+2)) fun s => x s = a :=
  (h.easy.eq_const a).mono <| Nat.mul_le_mul_right _ h.len
theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (n+m+l+1) c fun s => if P s then x s else y s :=
  ⟨g.len.trans <| by omega, Codec.Easy.ite h g.easy f.easy⟩

theorem val {k} {x } (h : Access S n (Codec.fin k) x) :
    Amount S n fun s => (x s).val := by
  have len := h.len
  rw [Codec.len_fin, Nat.clog_le_iff_le_pow <| by decide] at len
  use fun s => (x s).isLt.le.trans len, h.easy.fin_val
end Access

namespace Amount
variable {x y : σ → ℕ}
theorem tiny k (hk : k ≤ 2 := by decide) : Amount S 1 fun _ => k :=
  by
  constructor
  intro 
  simpa
  exact .const _
theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans <| Nat.pow_le_pow_right (by decide) le, h.digits.mono le⟩
theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (n+m+l+1) fun s => if P s then x s else y s := by
  constructor
  intro s
  split
  exact (g.mono <| by omega).bound s
  exact (f.mono <| by omega).bound s
  apply (Digits.ite h g.digits.cast f.digits.cast).congr
  simp 

theorem scale (h : Amount S n x) {k } (hk : k ≤ 2 ^ m) :
    Amount S ((m+n+2)*(0+n+3*(m+n+2))) fun s => k * x s := by
  have bd s : k * x s ≤ 2 ^ (m+n)
  simpa  [pow_add] using Nat.mul_le_mul hk <| h.bound s
  use fun s => (bd s).trans <| Nat.pow_le_pow_right (by decide)
    <| le_trans (by omega) <| Nat.le_mul_of_pos_right _ <| by omega, (NDigits.const  k).mul h.digits
      _ bd

theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S ((n+m+1+2)*(n+m+2)) fun s => x s + y s := by
  have bd s : x s + y s ≤ 2 ^ (n+m+1)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add ((h.mono <| by omega).bound s) <| (g.mono <| by omega).bound s
  use fun s => (bd s).trans <| Nat.pow_le_pow_right (by decide)
    <| le_trans (by omega) <| Nat.le_mul_of_pos_right _ <| by omega, h.digits.add g.digits _ bd

theorem lt (h : Amount S n x) (g : Amount S m y) : Query S ((n+m+3)*(n+m+3)) fun s => x s < y s :=
  h.digits.lt g.digits _ (h.mono <| by omega).bound (g.mono <| by omega).bound
theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S ((n+m+3)*(n+m+3)+1) fun s => x s ≤ y s :=
  h.digits.le g.digits _ (h.mono <| by omega).bound (g.mono <| by omega).bound

theorem eq (h : Amount S n x) (g : Amount S m y) : Query S ((n+m+2)*(n+m+2)) fun s => x s = y s :=
  h.digits.eq g.digits _ (h.mono <| by omega).bound (g.mono <| by omega).bound
end Amount
end Graded

/-!
## The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
abbrev port := Codec.fin 4
structure Info S n {α } c (e : σ → Env α)  where
  self : Access S n c fun s => (e s).self
  nbr i : Access S n c fun s => ((e s).nbr i).1
  side i : Access S n port fun s => ((e s).nbr i).2

set_option exponentiation.threshold 6000
abbrev cost (s : Scale) n := s.B <| 10^(24+n)
local notation "C" => cost S.scale
/-- Codec for sum labels. -/
abbrev label M := (Codec.fin M).prod port
abbrev sumRow M : Codec (Round.sums M).alphabet :=
  let total := Codec.fin _
  (label M).prod <| total.prod total

abbrev header M : Codec <| Round.Header M :=
  (Codec.fin M).prod <| (Codec.fin _).prod <| (Codec.fin _).prod
    <| Codec.pi fun _  => Codec.fin M

abbrev round M : Codec <| Round.Label M :=
  (header M).prod <| Codec.pi fun _  => sumRow M
abbrev roundInput M := (Codec.fin M).prod <| (Codec.fin M).prod <| round M
abbrev alphabet M t : Codec <| Label M t :=
  (Codec.pi fun _  => Codec.fin M).prod
    <| Codec.pi fun _  => round M

abbrev input M t := (Codec.fin M).prod <| alphabet M t
theorem recognize {s } (room : 4*M+1 ≤ 2 ^ cost s 0) (time : t+1 ≤ cost s 0) :
    (alphabet M t).Fast s.mesoWidth <| cost s 8 := by
  have fin m (hk : m ≤ 2 ^ cost s 0) : (Codec.fin m).Fast s.mesoWidth <| cost s 1
  apply (Codec.fast_fin m).mono
  diag_bound s [(Nat.clog_le_iff_le_pow <| by decide).mpr hk]
  have name := fin M <| by omega
  have tot := fin (M*4+1) <| by omega
  apply ((Codec.Fast.pi fun _  => name).prod <| Codec.Fast.pi fun _  => (name.prod <| (fin _ <| by
    omega).prod
    <| (fin _ room).prod <| Codec.Fast.pi fun _  => name).prod <| Codec.Fast.pi fun _  => (name.prod
      Codec.fast_port).prod <| tot.prod tot).mono
  simp
  diag_bound s [time, Nat.le_of_lt time]

abbrev addPair n := (n+n+1+2)*(n+n+2)
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n <| x i) :
    Amount S (addPair <| addPair n) fun s => ∑ i, x i s := by
  simp  [Fin.sum_univ_four]
  simpa [add_assoc <| x .. + x ..] using ((h 0).add <| h 1).add <| (h 2).add <| h 3

/-! ## Tree checks  -/

theorem port_const (i : Port) : Access S 2 port fun _ => i := ⟨Codec.len_port.le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S (C 14) (label M) e)
    {r : σ → Bool} (hr : Query S (C 14) (fun s => r s = true)) :
    Query S (C 23) (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Diagonal.Test.all (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Diagonal.Test.all (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S (C 18) (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine (chosen.mono (by simp only [Nat.card_fin]; diag_bound S.scale)).congr ?_
    exact fun s => ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Diagonal.Test.all (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S (C 15) (fun s => r s = false) :=
    (hr.not.mono (by diag_bound S.scale)).congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by
    simp only [Port, Nat.card_fin]; diag_bound S.scale)

theorem sumTest {e } (h : Info S (C 14) (sumRow M) e)
    {r : σ → Bool} (hr : Query S (C 14) fun s => r s = true) {w} (hw : Amount S (C 24) w) :
    Query S (C 28) fun s => (Round.sums M).test (e s) (r s) <| w s := by
  have read i : Amount S (C 18) fun s => Parent.read (e s) i
  have p := (h.nbr i).fst
  apply (Amount.ite ((p.fst.val.eq <| .tiny 0).not.and <| (h.side i).eq p.snd) (h.nbr i).snd.fst.val
    <| .tiny 0).mono
  diag_bound S.scale
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  apply (((parentTest ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩ hr).and <| subtree.val.eq <|
    hw.add <| add4 read).and <| (hr.imp <| total.val.eq subtree.val).and <| Diagonal.Test.all fun i
      => total.eq (h.nbr i).snd.snd).mono
  simp; diag_bound S.scale

theorem mask {α } {c } {e : σ → Env (Fin M × α)}
    (h : Info S (C 12) ((Codec.fin M).prod c) e) : Info S (C 14) c fun s => Block.mask <| e s := by
  have next i : Access S (C 14) .. :=
    (Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod <| h.side i)
      <| h.self.snd.prod <| port_const i).mono <| by diag_bound S.scale
  use h.self.snd.mono <| by diag_bound S.scale, fun i => (next i).fst, fun i => (next i).snd

/-! ## Header stats and checks  -/

theorem load {a} (h : Access S (C 12) (header M) a) (room : 1024*Q ≤ 2 ^ C 0) :
    Amount S (C 14) fun s => Round.loadOf Q <| a s :=
  by
  apply ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ C 0)).add h.snd.fst.val).mono
  diag_bound S.scale

theorem counts {i j a b} (hi : Access S (C 12) (Codec.fin M) i)
    (ha : Access S (C 12) (header M) a) (hj : Access S (C 12) (Codec.fin M) j)
    (hb : Access S (C 12) (header M) b) (room : 1024*Q ≤ 2 ^ C 0) s :
    Query S (C 19) fun u => Round.counts Q (i u) (a u) (j u) (b u) s := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  exact Diagonal.Test.const True
  apply (hj.val.lt (target.get k).val).mono
  diag_bound S.scale
  apply (hj.eq <| target.get k).mono
  diag_bound S.scale
  have la := load ha room
  have lb := load hb room
  apply ((hj.eq <| target.get k).and <| ((la.lt lb).or <| (lb.eq la).and <| hj.val.lt hi.val).and <|
    hb.fst.eq hj).mono
  diag_bound S.scale

theorem weight {e} (h : Info S (C 12) ((Codec.fin M).prod <| header M) e)
    (room : 1024*Q ≤ 2 ^ C 0) s :
    Amount S (C 24) fun u => Round.weight Q (e u) s := by
  classical
  cases s with
  | none => apply (Amount.tiny 1).mono
            diag_bound S.scale
  | some s =>
    have i := h.self.fst
    have j t := (h.nbr t).fst
    have chosen t := (i.eq <| j t).not.and <| counts i h.self.snd (j t) (h.nbr t).snd room s
    apply (add4 fun t => Amount.ite (chosen t) (.tiny 1) <| .tiny 0).mono
    diag_bound S.scale

theorem hit {i x d below mass} (hi : Access S (C 12) (Codec.fin M) i)
    k (hd : Amount S (C 12) d) (hx : Access S (C 12) (Codec.fin M) x)
    (hb : Amount S (C 12) below) (hm : Amount S (C 12) mass) :
    Query S (C 18) fun u => Hit (i u) k (d u) (x u) (below u) <| mass u := by
  have room : 1024 ≤ 2 ^ C 0
  diag_bound S.scale
  have idx := hd.scale <| k.isLt.le.trans room
  have dz := hd.eq <| .tiny 0
  apply ((dz.imp <| hx.eq hi).and <| dz.not.imp <| ((hb.scale room).le idx).and <| idx.lt <| (hb.add
    hm).scale room).mono
  diag_bound S.scale

theorem check {i a} (hi : Access S (C 12) (Codec.fin M) i) (ha : Access S (C 12) (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S (C 12) fun u => z u s)
    (room : 1024*Q ≤ 2 ^ C 0) : Query S (C 24) fun u => Round.Check Q (i u) (a u) <| z u := by
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have ok k := (load ha room).lt <| (hz <| some <| Round.eligible k).scale room
  apply ((ha.snd.fst.val.eq <| hz none).and <| (deg.eq <| hz _).and <| (Diagonal.Test.all fun k =>
    hit hi k deg (target.get k) (hz _) <| hz _).and <| ((Diagonal.Test.all fun k => (ok k).not).and
      <| x.eq hi).or <| Diagonal.Test.ex fun k => (ok k).and <| (x.eq <| target.get k).and
    <| Diagonal.Test.all fun l => (ok l).imp <| Diagonal.Test.const (k:=0) _).mono
  simp; diag_bound S.scale

theorem roundTest {e} (h : Info S (C 11) (roundInput M) e) (room : 1024*Q ≤ 2 ^ C 0) :
    Query S (C 31) fun u => Round.Test Q <| e u := by
  have heads : Info S (C 12) _
      fun u => (e u).map fun r => (r.2.1, r.2.2.1) :=
    ⟨(h.self.snd.fst.prod h.self.snd.snd.fst).mono <| by diag_bound S.scale,
      fun t => by
    apply ((h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst).mono
    diag_bound S.scale,
      fun t => by
    apply (h.side t).mono
    diag_bound S.scale⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows s : Info S (C 12) _
      fun u => (e u).map fun r => (r.2.1, r.2.2.2 s) :=
    ⟨(h.self.snd.fst.prod <| h.self.snd.snd.snd.get s).mono <| by diag_bound S.scale,
      fun t => by
    apply ((h.nbr t).snd.fst.prod <| (h.nbr t).snd.snd.snd.get s).mono
    diag_bound S.scale,
      fun t => by
    apply (h.side t).mono
    diag_bound S.scale⟩
  apply ((Diagonal.Test.all fun t =>
    ((heads.nbr t).fst.eq i).imp <| a.eq (heads.nbr t).snd).and <| (Diagonal.Test.all fun s =>
      sumTest (mask <| rows s) (((h.self.fst.eq h.self.snd.fst).mono <| by diag_bound S.scale).congr
        <| by simp : Query S _ fun u => decide ((e u).self.1 = (e u).self.2.1) = true) <| weight
          heads room s).and <| check i a
    
    (fun s => (rows s).self.snd.snd.snd.val) room).mono
  simp; diag_bound S.scale

/-! ## Iteration  -/

theorem test {e} (h : Info S (C 9) (input M t) e) (room : 1024*Q ≤ 2 ^ C 0) (time : t ≤ C 0) :
    Query S (C 34) fun u => Separator.Test Q <| e u := by
  have rd i : Info S (C 11) _
      fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i) :=
    ⟨(h.self.fst.prod <| (h.self.snd.fst.get i.castSucc).prod <| h.self.snd.snd.get i).mono
      <| by diag_bound S.scale,
      fun j => by
    apply ((h.nbr j).fst.prod
        <| ((h.nbr j).snd.fst.get i.castSucc).prod <| (h.nbr j).snd.snd.get i).mono
    diag_bound S.scale,
      fun j => by
    apply (h.side j).mono
    diag_bound S.scale⟩
  have p := h.self.snd.fst
  apply (((p.get 0).eq h.self.fst).and <| Diagonal.Test.all
    fun i => (roundTest (rd i) room).and
      <| (p.get i.succ).eq (h.self.snd.snd.get i).fst.fst).mono
  simp; diag_bound S.scale [time]

/-!
## Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

theorem meso s : Nonempty <| MesoScheme s := by
  let M := s.mesoNames
  let t := 4096 * (10^905 * s.T)
  have room : 4*M+1 ≤ 2 ^ cost s 0
  diag_bound s
  have time : t+1 ≤ cost s 0
  diag_bound s
  have abc := recognize room time
  refine .intro ⟨scheme M _ _ (by diag_bound s) (by diag_bound s) (by diag_bound s : 1025 ^ t *
    ((s.B <| 10^902) * 4 + 1) ≤ s.mesoSize), _, abc.mono <| by diag_bound s, ?_, ?_⟩
  exact (Codec.Easy.id <| alphabet ..).fst.apply _
  let src := (input M t).env.src
  have easy : (input ..).env.Easy s.mesoWidth src (cost s 9) id := .id _
  have len := (((Codec.fast_fin M).prod abc).mono (k' := cost s 9) <| by diag_bound
        s [(Nat.clog_le_iff_le_pow <| by decide).mpr <| show M ≤ 2 ^ cost s 0 by omega]).len_le
  apply (test (⟨.mk len easy.self, fun i => ⟨len, (easy.nbr i).fst⟩, fun i =>
    ⟨Codec.len_port.le.trans <| by diag_bound s, (easy.nbr i).snd⟩⟩ : Info ⟨s, src⟩ ..) (by
      diag_bound s) <| Nat.le_of_lt time).mono
  diag_bound s
end Separator.Fast

theorem HasMeso.assemblyStep : HasMeso := .mk Separator.Fast.meso
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
