import Std

namespace Quartet.Codec

abbrev Nibble := BitVec 4
abbrev Four := Nibble × Nibble × Nibble × Nibble

/-- Polynomial multiplication by x in GF(2)[x]/(x^4 + x + 1). -/
def timesX (v : Nibble) : Nibble :=
  (v <<< 1) ^^^ (if v.getLsbD 3 then 3 else 0)

/-- Multiply a nibble by the field element whose polynomial coefficients are k. -/
def scale (k v : Nibble) : Nibble :=
  (if k.getLsbD 0 then v else 0) ^^^
  (if k.getLsbD 1 then timesX v else 0) ^^^
  (if k.getLsbD 2 then timesX (timesX v) else 0) ^^^
  (if k.getLsbD 3 then timesX (timesX (timesX v)) else 0)

def code4 (a b c d : Nibble) : Nibble × Nibble :=
  (a ^^^ b ^^^ c ^^^ d, a ^^^ timesX b ^^^ timesX (timesX c) ^^^ timesX (timesX (timesX d)))

def bitCount (m : BitVec 6) : Nat := (List.range 6).countP m.getLsbD

def sumBits (m : BitVec 6) : BitVec 3 :=
  let b := fun n => (m.extractLsb' n 1).setWidth 3
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5

def valid (m : BitVec 6) : BitVec 1 := BitVec.ofBool (decide (sumBits m ≤ 2))

theorem valid_iff (m : BitVec 6) : valid m = 1 ↔ bitCount m ≤ 2 := by decide +revert

/-- Solve X+Y=S and ai*X+aj*Y=T using inv = 1/(ai+aj). -/
def solvePair (inv aj s t : Nibble) : Nibble × Nibble :=
  let x := scale inv (t ^^^ scale aj s)
  (x, s ^^^ x)

def fixed (a b c d p q : Nibble) (m : BitVec 6) : Four :=
  let known := fun (i : Nat) (v : Nibble) => if m.getLsbD i then 0 else v
  let sums := code4 (known 0 a) (known 1 b) (known 2 c) (known 3 d)
  let s := p ^^^ sums.1
  let t := q ^^^ sums.2
  let single := fun inv => if m.getLsbD 4 then scale inv t else s
  let xy01 := solvePair 14 2 s t
  let xy02 := solvePair 11 4 s t
  let xy03 := solvePair 2 8 s t
  let xy12 := solvePair 7 4 s t
  let xy13 := solvePair 12 8 s t
  let xy23 := solvePair 10 8 s t
  let choose := fun (i : Nat) (raw one : Nibble) (j : Nat) (jval : Nibble)
      (k : Nat) (kval : Nibble) (l : Nat) (lval : Nibble) =>
    if valid m = 0 then 0 else if m.getLsbD i then
      if m.getLsbD j then jval else if m.getLsbD k then kval else if m.getLsbD l then lval else one
    else raw
  (choose 0 a (single 1) 1 xy01.1 2 xy02.1 3 xy03.1,
   choose 1 b (single 9) 0 xy01.2 2 xy12.1 3 xy13.1,
   choose 2 c (single 13) 0 xy02.2 1 xy12.2 3 xy23.1,
   choose 3 d (single 15) 0 xy03.2 1 xy13.2 2 xy23.2)

def fix4 (a b c d p q : Nibble) (m : BitVec 6) :=
  let f := fixed a b c d p q m
  (f.1,f.2.1,f.2.2.1,f.2.2.2,valid m)

def column (v : BitVec w) (base j : Nat) : Nibble := v.extractLsb' (base + 4*j) 4

def gather (f : Nat → Nibble) : BitVec 32 := f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

def parityAt (data : BitVec 128) (j : Nat) :=
  code4 (column data 96 j) (column data 64 j) (column data 32 j) (column data 0 j)

def encode (data : BitVec 128) : BitVec 192 :=
  data ++ gather (fun j => (parityAt data j).1) ++ gather (fun j => (parityAt data j).2)

def repairAt (stripe : BitVec 192) (mask : BitVec 6) (j : Nat) : Four :=
  fixed (column stripe 160 j) (column stripe 128 j) (column stripe 96 j) (column stripe 64 j)
    (column stripe 32 j) (column stripe 0 j) mask

def repair (stripe : BitVec 192) (mask : BitVec 6) : BitVec 128 × BitVec 1 :=
  let f := repairAt stripe mask
  (gather (fun j => (f j).1) ++ gather (fun j => (f j).2.1) ++
   gather (fun j => (f j).2.2.1) ++ gather (fun j => (f j).2.2.2), valid mask)

/-- Unmarked 32-bit shards match the transmitted stripe; every bit of every marked shard is free. -/
def Survives (sent received : BitVec 192) (m : BitVec 6) : Prop :=
  ∀ i : Fin 6, m.getLsbD i.val = false →
    received.extractLsb' (32*(5-i.val)) 32 = sent.extractLsb' (32*(5-i.val)) 32

end Quartet.Codec
