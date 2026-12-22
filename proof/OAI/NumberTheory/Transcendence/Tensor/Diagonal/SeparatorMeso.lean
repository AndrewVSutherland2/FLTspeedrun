module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec

import Mathlib.Algebra.BigOperators.Fin
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction

/-! # Bit costs of reading and testing separator labels

Carry the length bound along with each encoded value. This lets the ordinary
DSL infer the total cost of a test directly from its constituents.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

structure Source (σ : Type) where
  scale : Scale
  inputs : Signals σ

variable {σ α β I : Type}

abbrev Query (S : Source σ) := Test S.scale.mesoWidth S.inputs

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ n
  digits : NDigits S.scale.mesoWidth S.inputs n x

variable {S : Source σ} {n m l : ℕ} {P : σ → Prop}
variable {c : Codec α} {d : Codec β}

private theorem branch_cost (n m l : ℕ) : m ≤ n+m+l+1 :=
  Nat.le_succ_of_le ((Nat.le_add_left m n).trans (Nat.le_add_right ..))

namespace Access
variable {x y : σ → α}

theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x := ⟨h.len.trans le, h.easy.mono le⟩

theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (n+m) (c.prod d) (fun s => (x s, z s)) :=
  ⟨by rw [Codec.len_prod]; exact Nat.add_le_add h.len g.len,
    (h.easy.mono (Nat.le_add_right n m)).prod (g.easy.mono (Nat.le_add_left m n))⟩

theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) : Access S n c (fun s => (z s).1) :=
  ⟨(Nat.le_add_right ..).trans (Codec.len_prod.ge.trans h.len), h.easy.fst⟩

theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) : Access S n d (fun s => (z s).2) :=
  ⟨(Nat.le_add_left ..).trans (Codec.len_prod.ge.trans h.len), h.easy.snd⟩

theorem get [Finite I] {z : σ → I → α} (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)

theorem eq (h : Access S n c x) (g : Access S m c y) : Query S (n*(n+m+2)) (fun s => x s = y s) :=
  (h.easy.eq g.easy).mono (Nat.mul_le_mul_right _ h.len)

theorem eq_const (h : Access S n c x) (a : α) : Query S (n*(n+2)) (fun s => x s = a) :=
  (h.easy.eq_const a).mono (Nat.mul_le_mul_right _ h.len)

theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (n+m+l+1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (branch_cost ..), Codec.Easy.ite h g.easy f.easy⟩

theorem val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) := by
  have len := h.len
  rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
  exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩

end Access

namespace Amount
variable {x y : σ → ℕ}

theorem tiny (k : ℕ) (hk : k ≤ 2 := by decide) : Amount S 1 (fun _ => k) :=
  ⟨fun _ => by simpa, .const _⟩

theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) le), h.digits.mono le⟩

theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (n+m+l+1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (branch_cost ..)).bound s
    · exact (f.mono (Nat.le_succ_of_le (Nat.le_add_left ..))).bound s
  · unfold NDigits
    exact (Digits.ite h g.digits.cast f.digits.cast).congr
      (fun s => (Nat.cast_ite (P s) (x s) (y s)).symm)

theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ m) :
    Amount S ((m+n+2)*(0+n+3*(m+n+2))) (fun s => k * x s) := by
  have bd (s) : k * x s ≤ 2 ^ (m+n) := by simpa only [pow_add] using Nat.mul_le_mul hk (h.bound s)
  have pos : 0 < 0+n+3*(m+n+2) :=
    Nat.add_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right (m+n) 2).trans (Nat.le_mul_of_pos_right _ pos))),
    (NDigits.const (k := 0) k).mul h.digits _ bd⟩

theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S ((n+m+1+2)*(n+m+2)) (fun s => x s + y s) := by
  have bd (s) : x s + y s ≤ 2 ^ (n+m+1) := by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add ((h.mono (Nat.le_add_right ..)).bound s)
      ((g.mono (Nat.le_add_left ..)).bound s)
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right (n+m+1) 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))),
    h.digits.add g.digits _ bd⟩

theorem lt (h : Amount S n x) (g : Amount S m y) : Query S ((n+m+3)*(n+m+3)) (fun s => x s < y s) :=
  h.digits.lt g.digits (n+m)
    (h.mono (Nat.le_add_right ..)).bound (g.mono (Nat.le_add_left ..)).bound

theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S ((n+m+3)*(n+m+3)+1) (fun s => x s ≤ y s) :=
  h.digits.le g.digits (n+m)
    (h.mono (Nat.le_add_right ..)).bound (g.mono (Nat.le_add_left ..)).bound

theorem eq (h : Amount S n x) (g : Amount S m y) : Query S ((n+m+2)*(n+m+2)) (fun s => x s = y s) :=
  h.digits.eq g.digits (n+m)
    (h.mono (Nat.le_add_right ..)).bound (g.mono (Nat.le_add_left ..)).bound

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

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

set_option exponentiation.threshold 6000

abbrev cost (s : Scale) (n : ℕ) := s.B (10^(24+n))
local notation "C" => cost S.scale

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) := (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

theorem recognize {s : Scale} (room : 4*M+1 ≤ 2 ^ cost s 0) (time : t+1 ≤ cost s 0) :
    (alphabet M t).Fast s.mesoWidth (cost s 8) := by
  have fin (m : ℕ) (hk : m ≤ 2 ^ cost s 0) : (Codec.fin m).Fast s.mesoWidth (cost s 1) := by
    exact (Codec.fast_fin m).mono (by diag_bound s [((Nat.clog_le_iff_le_pow (by decide)).mpr hk)])
  have room' := (Nat.succ_le_succ (Nat.le_mul_of_pos_left M (by decide : 0 < 4))).trans room
  have name := fin M (Nat.le_of_lt room')
  have tot := fin (M*4+1) (by rwa [Nat.mul_comm])
  have rows := (name.prod Codec.fast_port).prod (tot.prod tot)
  have head := name.prod ((fin (M+1) room').prod
    ((fin (4*M+1) room).prod (Codec.Fast.pi (fun _ : Trial => name))))
  have one := head.prod (Codec.Fast.pi (fun _ : Round.Stat => rows))
  have a := Codec.Fast.pi (fun _ : Fin (t+1) => name)
  have b := Codec.Fast.pi (fun _ : Fin t => one)
  exact (a.prod b).mono (by
    simp only [Trial, Round.stat_card, Nat.card_fin]
    diag_bound s [time, Nat.le_of_lt time])

abbrev addPair (n : ℕ) := (n+n+1+2)*(n+n+2)

theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (addPair (addPair n)) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  simpa [add_assoc (x 0 _ + x 1 _)] using ((h 0).add (h 1)).add ((h 2).add (h 3))

/-! ## Tree checks  -/

theorem port_const (i : Port) : Access S 2 port (fun _ => i) := ⟨Codec.len_port.le, .const _⟩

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

theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S (C 14) (sumRow M) e)
    {r : σ → Bool} (hr : Query S (C 14) (fun s => r s = true)) {w} (hw : Amount S (C 24) w) :
    Query S (C 28) (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S (C 14) (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S (C 18) (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact (Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)).mono (by diag_bound S.scale)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Diagonal.Test.all (fun i => total.eq (h.nbr i).snd.snd)
  exact (((parentTest labelInfo hr).and eq).and (base.and agree)).mono (by
    simp only [Port, Nat.card_fin]; diag_bound S.scale)

theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S (C 12) ((Codec.fin M).prod c) e) : Info S (C 14) c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S (C 14) (c.prod port) (fun s => (Block.mask (e s)).nbr i) :=
    (Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))).mono (by diag_bound S.scale)
  exact ⟨h.self.snd.mono (by diag_bound S.scale), fun i => (next i).fst, fun i => (next i).snd⟩

/-! ## Header stats and checks  -/

theorem load {a} (h : Access S (C 12) (header M) a) (room : 1024*Q ≤ 2 ^ C 0) :
    Amount S (C 14) (fun s => Round.loadOf Q (a s)) :=
  let hk := (Nat.le_mul_of_pos_left Q (by decide : 0 < 1024)).trans room
  ((h.snd.snd.fst.val.scale hk).add h.snd.fst.val).mono (by diag_bound S.scale)

theorem counts {i j a b} (hi : Access S (C 12) (Codec.fin M) i)
    (ha : Access S (C 12) (header M) a) (hj : Access S (C 12) (Codec.fin M) j)
    (hb : Access S (C 12) (header M) b) (room : 1024*Q ≤ 2 ^ C 0) (s : Round.DartStat) :
    Query S (C 19) (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact Diagonal.Test.const True
  · exact (hj.val.lt (target.get k).val).mono (by diag_bound S.scale)
  · exact (hj.eq (target.get k)).mono (by diag_bound S.scale)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact ((hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))).mono (by diag_bound S.scale)

theorem weight {e} (h : Info S (C 12) ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ C 0) (s : Round.Stat) :
    Amount S (C 24) (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by diag_bound S.scale)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact (add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))).mono (by diag_bound S.scale)

theorem hit {i x d below mass} (hi : Access S (C 12) (Codec.fin M) i)
    (k : Trial) (hd : Amount S (C 12) d) (hx : Access S (C 12) (Codec.fin M) x)
    (hb : Amount S (C 12) below) (hm : Amount S (C 12) mass) :
    Query S (C 18) (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ C 0 := by diag_bound S.scale
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact ((dz.imp (hx.eq hi)).and (dz.not.imp interval)).mono (by diag_bound S.scale)

theorem check {i a} (hi : Access S (C 12) (Codec.fin M) i) (ha : Access S (C 12) (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S (C 12) (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ C 0) : Query S (C 24) (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Diagonal.Test.all fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Diagonal.Test.all (fun k => (ok k).not)).and (x.eq hi)
  have first := Diagonal.Test.ex (fun k => (ok k).and ((x.eq (target.get k)).and
    (Diagonal.Test.all (fun l => (ok l).imp (Diagonal.Test.const (k:=0) (k ≤ l))))))
  exact ((vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))).mono
    (by
    simp only [Trial, Nat.card_fin]; diag_bound S.scale)

theorem roundTest {e} (h : Info S (C 11) (roundInput M) e) (room : 1024*Q ≤ 2 ^ C 0) :
    Query S (C 31) (fun u => Round.Test Q (e u)) := by
  have heads : Info S (C 12) ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨(h.self.snd.fst.prod h.self.snd.snd.fst).mono (by diag_bound S.scale),
      fun t => ((h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst).mono (by diag_bound S.scale),
      fun t => (h.side t).mono (by diag_bound S.scale)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S (C 12) ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨(h.self.snd.fst.prod (h.self.snd.snd.snd.get s)).mono (by diag_bound S.scale),
      fun t => ((h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s)).mono (by diag_bound S.scale),
      fun t => (h.side t).mono (by diag_bound S.scale)⟩
  have agree := Diagonal.Test.all (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))

  have root : Query S (C 14) (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by diag_bound S.scale)).congr (by simp)
  have sums := Diagonal.Test.all (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact (agree.and (sums.and eqs)).mono (by
    simp only [Port, Round.stat_card, Nat.card_fin]; diag_bound S.scale)

/-! ## Iteration  -/

theorem test {e} (h : Info S (C 9) (input M t) e) (room : 1024*Q ≤ 2 ^ C 0) (time : t ≤ C 0) :
    Query S (C 34) (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S (C 11) (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨(h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i))).mono
      (by diag_bound S.scale),
      fun j => ((h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i))).mono (by
          diag_bound S.scale),
      fun j => (h.side j).mono (by diag_bound S.scale)⟩
  have p := h.self.snd.fst
  have steps := Diagonal.Test.all
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact (((p.get 0).eq h.self.fst).and steps).mono (by
    simp only [Nat.card_fin]; diag_bound S.scale [time])

/-!
## Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

theorem meso (s : Scale) : Nonempty (MesoScheme s) := by
  let M := s.mesoNames
  let Q := s.B (10^902)
  let d := (10^905) * s.T
  let t := 4096 * d
  have ha : 2*s.mesoShrink ≤ Q := by diag_bound s
  have hb : 4 * Q ≤ 2 ^ d := by diag_bound s
  have hK : 1025 ^ t * (Q * 4 + 1) ≤ s.mesoSize := by diag_bound s
  have room : 4*M+1 ≤ 2 ^ cost s 0 := by diag_bound s
  have room' : 1024*Q ≤ 2 ^ cost s 0 := by diag_bound s
  have time : t+1 ≤ cost s 0 := by diag_bound s
  have abc := recognize room time
  refine ⟨⟨scheme M _ _ ha hb hK, alphabet M t, abc.mono (by diag_bound s), ?_, ?_⟩⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy s.mesoWidth src (cost s 9) id := .id _
    have hm := (Nat.le_mul_of_pos_left M (by decide : 0 < 4)).trans (Nat.le_of_lt room)
    have h := (Nat.clog_le_iff_le_pow (by decide)).mpr hm
    have len := (((Codec.fast_fin M).prod abc).mono (k' := cost s 9) (by diag_bound s [h])).len_le
    have short : port.len ≤ cost s 9 := Codec.len_port.le.trans (by diag_bound s)
    have info : Info ⟨s, src⟩ (cost s 9) (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).mono (by diag_bound s)

end Separator.Fast

public theorem HasMeso.assemblyStep : HasMeso := ⟨Separator.Fast.meso⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
