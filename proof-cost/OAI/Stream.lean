import OAI.Recipes

namespace OAI.Reader

/-- The arithmetic decoder; `out` is the last result. -/
structure Coder where
  p1 : Array UInt32
  p2 : Array UInt32
  buf : ByteArray
  pos : Nat
  range : UInt32
  code : UInt32
  out : UInt32

@[inline] def Coder.bit (c : Coder) (h1 h2 m : UInt32) : Coder :=
  match c with
  | ⟨p1, p2, buf, pos, range, code, _⟩ =>
    let i1 := ((h1 + m * 0x9E3779B1) >>> 10).toNat
    let i2 := ((h2 + m * 0x85EBCA77) >>> 10).toNat
    let a := p1[i1]!
    let b := p2[i2]!
    let p := (a + b) >>> 1
    let p := if p < 40 then 40 else if p > 32728 then 32728 else p
    let bound := (range >>> 15) * p
    let zero := code < bound
    let range := if zero then bound else range - bound
    let code := if zero then code else code - bound
    let p1 := p1.set! i1 (if zero then a + ((32768 - a) >>> 4) else a - (a >>> 4))
    let p2 := p2.set! i2 (if zero then b + ((32768 - b) >>> 5) else b - (b >>> 5))
    let o : UInt32 := if zero then 0 else 1
    if range ≥ 0x1000000 then ⟨p1, p2, buf, pos, range, code, o⟩
    else
      let range := range <<< 8
      let code := (code <<< 8) ||| (buf.get! pos).toUInt32
      if range ≥ 0x1000000 then ⟨p1, p2, buf, pos + 1, range, code, o⟩
      else
        let code := (code <<< 8) ||| (buf.get! (pos + 1)).toUInt32
        ⟨p1, p2, buf, pos + 2, range <<< 8, code, o⟩

def Coder.treeGo (c : Coder) (a b : UInt32) : Nat → UInt32 → Coder
  | 0, m => { c with out := m }
  | n + 1, m =>
    let c := c.bit a b m
    let o := c.out
    Coder.treeGo c a b n (m * 2 + o)

/-- A number below `2 ^ n`. -/
def Coder.tree (c : Coder) (n : Nat) (a b : UInt32) : Coder :=
  let c := c.treeGo a b n 1
  let m := c.out
  { c with out := m - ((1 : UInt32) <<< n.toUInt32) }

/-- The value of each of the 91 characters of the data. -/
def digits : Array UInt32 := Id.run do
  let mut t := Array.replicate 128 0
  let mut k : UInt32 := 0
  for c in [35:127] do
    if c != 92 then
      t := t.set! c k
      k := k + 1
  return t

/-- The data in the text: two characters for 13 bits. -/
def bytes (size : Nat) (parts : List String) : ByteArray := Id.run do
  let digits := digits
  let mut out := ByteArray.emptyWithCapacity size
  let mut acc : UInt32 := 0
  let mut have' : UInt32 := 0
  let mut first : UInt32 := 0
  let mut odd := false
  for p in parts do
    for b in p.toUTF8 do
      if b == 10 then continue
      let v := digits[b.toNat]!
      if odd then
        acc := (acc <<< 13) ||| (first * 91 + v)
        have' := have' + 13
        out := out.push (acc >>> (have' - 8)).toUInt8
        have' := have' - 8
        if have' >= 8 then
          out := out.push (acc >>> (have' - 8)).toUInt8
          have' := have' - 8
        odd := false
      else
        first := v
        odd := true
  return out

/-- Each byte uses the same binary tree, with the preceding byte as context. -/
def unpack (size packedSize : Nat) (parts : List String) : ByteArray := Id.run do
  let buf := bytes packedSize parts
  let half : Array UInt32 := Array.replicate 4194304 16384
  let mut code : UInt32 := 0
  for i in [:5] do code := (code <<< 8) ||| (buf.get! i).toUInt32
  let mut c : Coder := ⟨half, half, buf, 5, 0xffffffff, code, 0⟩
  let mut out := ByteArray.emptyWithCapacity size
  let mut prev : UInt32 := 0
  for _ in [:size] do
    c := c.tree 8 0 (prev * 0x27D4EB2F)
    prev := c.out
    out := out.push prev.toUInt8
  return out

def numbers (data : ByteArray) : Array Nat := Id.run do
  let mut values := #[]
  let mut i := 0
  while i < data.size do
    let (n, j) := (OAI.Recipes.readNat data).run i
    values := values.push n
    i := j
  return values

end OAI.Reader
