import Quartet.Codec
import Photon.Checked

namespace Quartet.Codec

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem supported_masks (m : BitVec 6) (h : valid m = 1) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 12 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 20 ∨ m = 24 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 36 ∨ m = 40 ∨ m = 48 := by decide +revert

private theorem x_zero : timesX 0#4 = 0#4 := rfl

-- Cancel the contributions of known shards in either parity equation.
private theorem residual0 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (b ^^^ c ^^^ d) = a := by bv_checked

private theorem residual1 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ c ^^^ d) = b := by bv_checked

private theorem residual2 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ b ^^^ d) = c := by bv_checked

private theorem residual3 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ b ^^^ c) = d := by bv_checked

private theorem residual01 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (c ^^^ d) = a ^^^ b := by bv_checked

private theorem residual02 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (b ^^^ d) = a ^^^ c := by bv_checked

private theorem residual03 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (b ^^^ c) = a ^^^ d := by bv_checked

private theorem residual12 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ d) = b ^^^ c := by bv_checked

private theorem residual13 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ c) = b ^^^ d := by bv_checked

private theorem residual23 (a b c d : Nibble) :
    (a ^^^ b ^^^ c ^^^ d) ^^^ (a ^^^ b) = c ^^^ d := by bv_checked

-- Each two-column submatrix and each surviving single Q coefficient is invertible.
private theorem recover01 (a b : Nibble) :
    solvePair (14#4) (2#4) (a ^^^ b) (a ^^^ (timesX b)) = (a,b) := by decide +revert

private theorem recover02 (a b : Nibble) :
    solvePair (11#4) (4#4) (a ^^^ b) (a ^^^ (timesX (timesX b))) = (a,b) := by decide +revert

private theorem recover03 (a b : Nibble) :
    solvePair (2#4) (8#4) (a ^^^ b) (a ^^^ (timesX (timesX (timesX b)))) = (a,b) := by decide +revert

private theorem recover12 (a b : Nibble) :
    solvePair (7#4) (4#4) (a ^^^ b) ((timesX a) ^^^ (timesX (timesX b))) = (a,b) := by decide +revert

private theorem recover13 (a b : Nibble) :
    solvePair (12#4) (8#4) (a ^^^ b) ((timesX a) ^^^ (timesX (timesX (timesX b)))) = (a,b) := by decide +revert

private theorem recover23 (a b : Nibble) :
    solvePair (10#4) (8#4) (a ^^^ b) ((timesX (timesX a)) ^^^ (timesX (timesX (timesX b)))) = (a,b) := by decide +revert

private theorem recover0 (a : Nibble) : scale (1#4) a = a := by decide +revert

private theorem recover1 (a : Nibble) : scale (9#4) (timesX a) = a := by decide +revert

private theorem recover2 (a : Nibble) : scale (13#4) (timesX (timesX a)) = a := by decide +revert

private theorem recover3 (a : Nibble) : scale (15#4) (timesX (timesX (timesX a))) = a := by decide +revert

/-- The two parity equations determine all four polynomial symbols for each allowed mask.
    Only the unmarked symbols are constrained; marked inputs may contain arbitrary nibbles. -/
theorem column_recovery (a b c d ar br cr dr pr qr : Nibble) (m : BitVec 6)
    (ok : valid m = 1)
    (ha : m.getLsbD 0 = false → ar = a) (hb : m.getLsbD 1 = false → br = b)
    (hc : m.getLsbD 2 = false → cr = c) (hd : m.getLsbD 3 = false → dr = d)
    (hp : m.getLsbD 4 = false → pr = (code4 a b c d).1)
    (hq : m.getLsbD 5 = false → qr = (code4 a b c d).2) :
    fixed ar br cr dr pr qr m = (a,b,c,d) := by
  rcases supported_masks m ok with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst m
  all_goals simp_all [fixed, valid, sumBits, code4, x_zero,
    residual0, residual1, residual2, residual3, residual01, residual02, residual03, residual12, residual13, residual23,
    recover01, recover02, recover03, recover12, recover13, recover23, recover0, recover1, recover2, recover3]

private theorem column_of_shard {a b : BitVec w} (base j : Nat) (bound : j < 8)
    (same : a.extractLsb' base 32 = b.extractLsb' base 32) : column a base j = column b base j := by
  have h := congrArg (fun x : BitVec 32 => x.extractLsb' (4*j) 4) same
  change (a.extractLsb' base 32).extractLsb' (4*j) 4 = (b.extractLsb' base 32).extractLsb' (4*j) 4 at h
  have slice (x : BitVec w) : (x.extractLsb' base 32).extractLsb' (4*j) 4 = column x base j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have fit : 4*j+i < 32 := by omega
    simp [column, hi, fit, Nat.add_assoc]
  rwa [slice a, slice b] at h

private theorem indices (n : Nat) (h : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega

private theorem encoded_columns (d : BitVec 128) (j : Nat) (fit : j < 8) :
    let s := encode d
    column s 160 j = column d 96 j ∧ column s 128 j = column d 64 j ∧
    column s 96 j = column d 32 j ∧ column s 64 j = column d 0 j ∧
    column s 32 j = (parityAt d j).1 ∧ column s 0 j = (parityAt d j).2 := by
  rcases indices j fit with h|h|h|h|h|h|h|h <;> subst j <;>
    simp only [encode, column, gather, Nat.reduceAdd, Nat.reduceMul] <;> bv_checked

theorem correct_column (data : BitVec 128) (received : BitVec 192) (m : BitVec 6)
    (ok : valid m = 1) (intact : Survives (encode data) received m) (j : Nat) (fit : j < 8) :
    repairAt received m j =
      (column data 96 j, column data 64 j, column data 32 j, column data 0 j) := by
  have kept (i : Fin 6) (h : m.getLsbD i.val = false) :=
    column_of_shard _ j fit (intact i h)
  obtain ⟨a,b,c,d,p,q⟩ := encoded_columns data j fit
  apply column_recovery _ _ _ _ _ _ _ _ _ _ _ ok
  · intro h; exact (kept 0 h).trans a
  · intro h; exact (kept 1 h).trans b
  · intro h; exact (kept 2 h).trans c
  · intro h; exact (kept 3 h).trans d
  · intro h; exact (kept 4 h).trans p
  · intro h; exact (kept 5 h).trans q

private theorem gather_congr (f g : Nat → Nibble) (h : ∀ j, j < 8 → f j = g j) :
    gather f = gather g := by
  simp only [gather, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem assemble (d : BitVec 128) :
    gather (column d 96) ++ gather (column d 64) ++ gather (column d 32) ++ gather (column d 0) = d := by
  simp only [gather, column, Nat.reduceAdd, Nat.reduceMul]
  bv_checked

/-- All 128 payload bits recovered from any four or more intact shards, with arbitrary
    replacement values in every erased shard. This also covers erasing both parity shards. -/
theorem recover (data : BitVec 128) (received : BitVec 192) (m : BitVec 6)
    (bound : bitCount m ≤ 2) (intact : Survives (encode data) received m) :
    repair received m = (data, 1) := by
  have ok := (valid_iff m).2 bound
  have eq := correct_column data received m ok intact
  have a : gather (fun j => (repairAt received m j).1) = gather (column data 96) :=
    gather_congr _ _ (fun j h => congrArg Prod.fst (eq j h))
  have b : gather (fun j => (repairAt received m j).2.1) = gather (column data 64) :=
    gather_congr _ _ (fun j h => congrArg (fun v : Four => v.2.1) (eq j h))
  have c : gather (fun j => (repairAt received m j).2.2.1) = gather (column data 32) :=
    gather_congr _ _ (fun j h => congrArg (fun v : Four => v.2.2.1) (eq j h))
  have d : gather (fun j => (repairAt received m j).2.2.2) = gather (column data 0) :=
    gather_congr _ _ (fun j h => congrArg (fun v : Four => v.2.2.2) (eq j h))
  simp only [repair, a,b,c,d,assemble,ok]

/-- An underspecified repair produces an all-zero payload and deasserts valid. -/
theorem invalid (received : BitVec 192) (m : BitVec 6) (bad : 2 < bitCount m) :
    repair received m = (0, 0) := by
  have h : valid m ≠ 1 := fun v => (by omega : ¬bitCount m ≤ 2) ((valid_iff m).1 v)
  have zero := (by decide : ∀ v : BitVec 1, v ≠ 1 → v = 0) _ h
  have clear (a b c d p q : Nibble) : fixed a b c d p q m = (0,0,0,0) := by
    simp only [fixed, zero, ite_true, eq_self]
  simp only [repair, repairAt, clear, zero, gather]
  rfl

end Quartet.Codec
