import Quartet.Refinement
import Quartet.Service
import Quartet.CodecRecovery

namespace Quartet

/-- Reset clears all recorder and join bits from arbitrary raw state. The independent
    combinational repair port continues to return its response on the reset edge. -/
theorem reset_edge (s : State) (i : Inputs) (rst : i.rst = 1) :
    Net.quartet_archive s i =
      (initial, ⟨0,0,0,0,0,0,(Codec.repair i.rx_stripe i.erase).1,(Codec.repair i.rx_stripe i.erase).2⟩) := by
  have core (r : Bool) : sideRun s i r = (Duplex.initial, ⟨0,0,0,0,0⟩) := by
    rw [sideRun, ←Duplex.edge_refines]
    exact Duplex.reset_edge _ _ rst
  have clear (b : Bool) := Join.clears (joinOf s b) i.rst (rewind i b) (sinkReady i b)
    (validPin (sideRun s i false).2 b) (validPin (sideRun s i true).2 b)
    (wordPin (sideRun s i false).2 b) (wordPin (sideRun s i true).2 b) (Or.inl rst)
  have j (b : Bool) : nextJoin s i b = Join.initial := (clear b).2.2.2.2
  have v (b : Bool) : (gateOf s i b).v = 0 := (clear b).1
  have w (b : Bool) : (gateOf s i b).pair = 0 := (clear b).2.2.2.1
  rw [edge_refines]
  simp only [step,core,j,v,w,show Codec.encode 0 = 0 from by decide,initial]

/-- An arbitrary supported repair transaction recovers the original 128-bit payload. -/
theorem repair_pins (s : State) (i : Inputs) (d : BitVec 128) (bound : Codec.bitCount i.erase ≤ 2)
    (survive : Codec.Survives (Codec.encode d) i.rx_stripe i.erase) :
    let p := (Net.quartet_archive s i).2
    (p.repair_data,p.repair_ok) = (d,1) := by
  rw [edge_refines]
  exact Codec.recover d _ _ bound survive

theorem unsupported_pins (s : State) (i : Inputs) (bad : 2 < Codec.bitCount i.erase) :
    let p := (Net.quartet_archive s i).2
    (p.repair_data,p.repair_ok) = (0,0) := by
  rw [edge_refines]
  exact Codec.invalid _ _ bad

/-- The transmitted stripe may be repaired on an unrelated edge or another device.
    Its recovered data equal the two original recorder words at this subscriber's index. -/
theorem archive_to_repair (prefix_ : List Inputs) (tx : Inputs) (lane : Bool) (reader : State) (rx : Inputs)
    (bound : Codec.bitCount rx.erase ≤ 2) :
    let s := (observe Net.quartet_archive initial prefix_).1
    let p := (Net.quartet_archive s tx).2
    Service.offered p lane = 1 → Codec.Survives (Service.stripe p lane) rx.rx_stripe rx.erase →
    let q := (Net.quartet_archive reader rx).2
    (q.repair_data,q.repair_ok) = (Alignment.referencePair s lane,1) := by
  rw [final_state]
  dsimp only
  let s := after initial prefix_
  intro visible kept
  have offer : Service.offered (Net.quartet_archive s tx).2 lane = (gateOf s tx lane).v := by
    rw [edge_refines]; cases lane <;> rfl
  have sent : Service.stripe (Net.quartet_archive s tx).2 lane = Codec.encode (gateOf s tx lane).pair := by
    rw [edge_refines]; cases lane <;> rfl
  have pair := (Alignment.exact_pair s tx lane (Alignment.reachable prefix_) (offer.symm.trans visible)).2.2
  apply repair_pins _ _ _ bound
  rw [← pair, ← sent]
  exact kept

/-- A receiver that retries sees the complete original paired packet again. The
    monitor reads only the actual RTL valid, ready and encoded stripe pins. -/
theorem rtl_retry_delivery (prefix_ : List Inputs) (i : Inputs) (lane : Bool) (traffic : List Inputs)
    (run : i.rst = 0) (retry : rewind i lane = 1)
    (ordinary : ∀ x ∈ traffic, x.rst = 0 ∧ rewind x lane = 0)
    (enough : 132 ≤ Service.credits lane traffic) :
    let s := (observe Net.quartet_archive initial prefix_).1
    (∀ r, Service.resident s lane r) →
    (Service.transfers Net.quartet_archive s lane (i::traffic)).take 130 =
      Service.packet (Service.image s lane false) (Service.image s lane true) := by
  rw [final_state, machine_refines]
  dsimp only
  intro live
  exact Service.retry_delivery _ _ _ _ (Alignment.reachable prefix_) live run retry ordinary enough

end Quartet
