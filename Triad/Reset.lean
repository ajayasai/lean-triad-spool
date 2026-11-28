import Triad.Refinement
import Triad.RingProof
import Quartet.Verification

namespace Triad

/-- The stateless readback result of the presented rotated fragments. -/
def readResult (i : Inputs) := Quartet.Codec.repair (readWires i).1 (readWires i).2

/-- Both external reset and invalid physical occupancy restart the entire hierarchy in
    one edge. Every acquisition, storage and certificate output is muted on that edge. -/
theorem rtl_reset_or_recover (s : State) (i : Inputs) (bad : i.rst = 1 ∨ 4 < s.ring.count) :
    Net.triad_spool s i = (initial, ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,(readResult i).2,(readResult i).1⟩) := by
  let a := (coreRun s i false).2.v1
  let b := (coreRun s i true).2.v1
  obtain ⟨f,v,_,_,_,put,rn⟩ := Ring.clears s.ring i.rst (headVote s) i.commit_ready a b bad
  change (gate s i).flush = 1 at f
  change (gate s i).cv = 0 at v
  change push s i = 0 at put
  change Ring.next s.ring (gate s i) a b = Ring.initial at rn
  have core (side : Bool) : coreRun s i side = (Quartet.initial, ⟨0,0,0,0,0,0,
      (Quartet.Codec.repair (coreIn s i side).rx_stripe (coreIn s i side).erase).1,
      (Quartet.Codec.repair (coreIn s i side).rx_stripe (coreIn s i side).erase).2⟩) := by
    rw [coreRun, ← Quartet.edge_refines]; exact Quartet.reset_edge _ _ f
  have rclear (k : BitVec 2) : (routeAt s i k).clear = 1 := by simp [routeAt,route,f]
  have rload (k : BitVec 2) : (routeAt s i k).load = 0 := by simp [routeAt,route,put]
  have offer (k : BitVec 2) : (routeAt s i k).offer = 0 := by simp [routeAt,route,f]
  have row (k : BitVec 2) : updateRow s i k = Row.initial := by simp [updateRow,Row.next,rload,rclear]
  have nodes (n : Fin 3) : nodeAt s i n = (0,0,0) := by simp [nodeAt,nodeView,Four.get_tab,offer]
  have c : certificate s i = (0,0,0,0,0) := by simp [certificate,certView,v]
  change Ring.next s.ring (gate s i) (coreRun s i false).2.v1 (coreRun s i true).2.v1 = _ at rn
  simp only [core] at rn
  rw [edge_refines]
  simp only [step, rn,core,nodes,c,v, show updateRow s i = (fun _ => Row.initial) from funext row,initial]
  rfl

end Triad
