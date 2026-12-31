import OAI.Stream
import OAI.Data.Projection00

open Lean
namespace OAI.Data

private def fixed : Array Name := #[
  `Nat, `Nat.zero, `Nat.succ, `Nat.le, `Fin, `PUnit, `PUnit.unit, `PProd, `Nat.add,
  `Nat.mul, `Nat.pow, `Or, `Or.inl, `Or.inr, `And, `And.intro, `List, `List.nil, `List.cons,
  `False, `Bool, `Bool.false, `Bool.true, `Eq, `True, `Eq.rec, `Eq.refl, `Nat.sub, `Nat.rec,
  `Nat.mod, `Iff, `List.rec, `Exists, `Subtype, `Exists.rec, `Nonempty, `Exists.intro,
  `And.rec, .str (.num `x 710) "rec", `Nat.land, `Nat.shiftRight, .num `reuse 800059,
  `Quot.ind]

private def data : ByteArray :=
  OAI.Reader.unpack 92308 62988 [Projection00]

private def name (code : Nat) : Name :=
  let n := code / 4
  match code % 4 with
  | 0 => fixed[n]!
  | 1 => .num `x n
  | 2 => .num `common n
  | _ => .str .anonymous ("fieldView" ++ toString n)

def fieldNames := (OAI.Reader.numbers (data.extract 0 5284)).map name
def fieldTerms := OAI.Reader.numbers (data.extract 5284 82360)
def fieldRules := OAI.Reader.numbers (data.extract 82360 data.size)

end OAI.Data
