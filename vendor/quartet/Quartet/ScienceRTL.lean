import Quartet.ScienceMonitor
import Quartet.Refinement
import Quartet.Isolation

namespace Quartet.Science

/-- Public receiver reproduces the exact sequence of encoded 192-bit trailers from the
    ordinal journal. Reset and retry clear the receiver's unfinished word count. -/
theorem rtl_trailer_journal (traffic : List Inputs) (lane : Bool) :
    watch lane 0 (samplePins Net.quartet_archive initial traffic) =
      ((joinOf (after initial traffic) lane).pos.toNat, (completed initial lane traffic).map trailerValue) := by
  rw [machine_refines]
  have zero : (joinOf initial lane).pos.toNat = 0 := by cases lane <;> rfl
  simpa only [zero] using watched_history initial traffic lane Alignment.initial_ok

/-- Every raw RTL sample and ready observation contributes to exactly the specified
    pair and lag in the four active plane memories after an arbitrary finite trace. -/
theorem rtl_active_bins (traffic : List Inputs) (right : Bool) (k j : Nat) (lag : k < 8) (pair : j < 16) :
    let side := sourceOf (observe Net.quartet_archive initial traffic).1 right
    let logs := (samplePins Net.quartet_archive initial traffic).foldl (sampleEdge right) ([],[])
    Photon.Science.represents (Photon.readBin (Photon.bank side.a side.a.wr_q) (16*k+j))
      (Photon.Science.pairCount k j side.a.pairs_q side.a.lags_q logs.1) ∧
    Photon.Science.represents (Photon.readBin (Photon.bank side.b side.b.wr_q) (16*k+j))
      (Photon.Science.pairCount k j side.b.pairs_q side.b.lags_q logs.2) := by
  rw [final_state, machine_refines]
  exact all_active_bins traffic right k j lag pair

/-- Changing the other subscriber's retry or ready command does not disturb any bit
    of this receiver's next join register, public valid or 192-bit stripe on this edge. -/
theorem rtl_receiver_isolation (s : State) (a b : Inputs) (lane : Bool) (reset : a.rst = b.rst)
    (ready : sinkReady a lane = sinkReady b lane) (retry : rewind a lane = rewind b lane) :
    let ra := Net.quartet_archive s a
    let rb := Net.quartet_archive s b
    joinOf ra.1 lane = joinOf rb.1 lane ∧ offered ra.2 lane = offered rb.2 lane ∧
      stripe ra.2 lane = stripe rb.2 lane := by
  rw [machine_refines]
  obtain ⟨j,g⟩ := reader_isolation s a b lane reset ready retry
  refine ⟨j,?_,?_⟩
  · change (if lane then (gateOf s a true).v else (gateOf s a false).v) = _
    cases lane <;> exact congrArg Join.Gate.v g
  · cases lane <;> exact congrArg (fun (x : Join.Gate) => Codec.encode x.pair) g

end Quartet.Science
