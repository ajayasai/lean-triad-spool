import Triad.Dispersion
import Quartet.CodecRecovery
import Photon.Checked

namespace Triad.Dispersion

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Each missing node erases exactly two distinct 32-bit shards in every layout. -/
theorem erased_count (layout : BitVec 2) (present : BitVec 3) :
    Quartet.Codec.bitCount (erasures layout present) = 2 * (3 - nodeCount present) := by decide +revert

private theorem shard_number (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide +revert

private theorem group_survives (u v w x y z : BitVec 64) (a b c : Bool)
    (hu : a = true → x = u) (hv : b = true → y = v) (hw : c = true → z = w) :
    Quartet.Codec.Survives (u ++ v ++ w) (x ++ y ++ z)
      (erasedPair c ++ erasedPair b ++ erasedPair a) := by
  intro i h
  rcases shard_number i with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [erasedPair] at h; bv_checked

private theorem reassemble (s : BitVec 192) :
    s.extractLsb' 128 64 ++ s.extractLsb' 64 64 ++ s.extractLsb' 0 64 = s := by bv_checked

/-- Every unmarked shard of a de-rotated row equals its original value, for any
    returned values at missing nodes and even when fewer than two nodes respond. -/
theorem surviving_shards (l : BitVec 2) (p : BitVec 3) (s : BitVec 192) (n : Nodes)
    (ok : Agree p (scatter l s) n) :
    Quartet.Codec.Survives s (gather l p n.1 n.2.1 n.2.2).1 (erasures l p) := by
  obtain ⟨ha,hb,hc⟩ := ok
  rw [← reassemble s]
  by_cases l1 : l = 1
  · simp only [scatter, distribute, gather, restore, erasures, l1, ite_true] at *
    exact group_survives _ _ _ _ _ _ _ _ _ hb hc ha
  · by_cases l2 : l = 2
    · simp only [scatter, distribute, gather, restore, erasures, l2, ite_true] at *
      exact group_survives _ _ _ _ _ _ _ _ _ hc ha hb
    · simp only [scatter, distribute, gather, restore, erasures, l1, l2, ite_false] at *
      exact group_survives _ _ _ _ _ _ _ _ _ ha hb hc

def readback (l : BitVec 2) (p : BitVec 3) (n : Nodes) : BitVec 128 × BitVec 1 :=
  let wire := gather l p n.1 n.2.1 n.2.2
  Quartet.Codec.repair wire.1 wire.2

theorem gather_mask (l : BitVec 2) (p : BitVec 3) (n : Nodes) :
    (gather l p n.1 n.2.1 n.2.2).2 = erasures l p := by
  rfl

/-- Two or three physically intact nodes recover the full 128-bit measurement. -/
theorem repair_quorum (l : BitVec 2) (p : BitVec 3) (data : BitVec 128) (n : Nodes)
    (quorum : 2 ≤ nodeCount p) (ok : Agree p (scatter l (Quartet.Codec.encode data)) n) :
    readback l p n = (data,1) := by
  simp only [readback, gather_mask l p n]
  apply Quartet.Codec.recover
  · have := erased_count l p; omega
  · exact surviving_shards l p _ n ok

/-- Zero or one returning node yields no payload, independent of all input data. -/
theorem repair_insufficient (l : BitVec 2) (p : BitVec 3) (n : Nodes) (few : nodeCount p < 2) :
    readback l p n = (0,0) := by
  simp only [readback, gather_mask l p n]
  apply Quartet.Codec.invalid
  have := erased_count l p
  omega

theorem round_trip (l : BitVec 2) (s : BitVec 192) :
    let n := scatter l s
    gather l 7 n.1 n.2.1 n.2.2 = (s,0) := by
  rcases (by decide : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) l with rfl|rfl|rfl|rfl <;>
    exact Prod.ext (reassemble s) rfl

end Triad.Dispersion
