import Quartet.Spec
import Duplex.Delivery

namespace Quartet

/-- Arbitrary capture traffic and the other subscriber's combined ready/retry command
    leave the selected reader's entire next join register and current presentation unchanged. -/
theorem reader_isolation (s : State) (a b : Inputs) (lane : Bool) (reset : a.rst = b.rst)
    (ready : sinkReady a lane = sinkReady b lane) (retry : rewind a lane = rewind b lane) :
    joinOf (step s a).1 lane = joinOf (step s b).1 lane ∧ gateOf s a lane = gateOf s b lane := by
  have same : gateOf s a lane = gateOf s b lane := by simp only [gateOf, reset, ready, retry]
  have read (r : Bool) : validPin (sideRun s a r).2 lane = validPin (sideRun s b r).2 lane ∧
      wordPin (sideRun s a r).2 lane = wordPin (sideRun s b r).2 lane := by
    let d := sourceOf s r
    let ca := Duplex.command d (sideInput s a r)
    let cb := Duplex.command d (sideInput s b r)
    have readyA : Duplex.Ctrl.readyIn ca lane = (if r then (gateOf s a lane).rr else (gateOf s a lane).rl) := by cases lane <;> rfl
    have readyB : Duplex.Ctrl.readyIn cb lane = (if r then (gateOf s b lane).rr else (gateOf s b lane).rl) := by cases lane <;> rfl
    have retryA : Duplex.Ctrl.retryIn ca lane = (gateOf s a lane).flush := by cases lane <;> rfl
    have retryB : Duplex.Ctrl.retryIn cb lane = (gateOf s b lane).flush := by cases lane <;> rfl
    have v := (Duplex.Ctrl.reader_isolation (Duplex.controlOf d) ca cb lane reset
      (by rw [readyA, readyB, same]) (by rw [retryA, retryB, same])).1
    change Duplex.Ctrl.valid (Duplex.outcome d (sideInput s a r)) lane =
      Duplex.Ctrl.valid (Duplex.outcome d (sideInput s b r)) lane at v
    constructor
    · cases lane <;> exact v
    · unfold wordPin sideRun
      rw [Duplex.pin_word, Duplex.pin_word, v]
  refine ⟨?_,same⟩
  rw [join_edge, join_edge]
  simp only [nextJoin, same, (read false).1, (read true).1, (read false).2, (read true).2]

end Quartet
