import Quartet.Join
import Quartet.Extracted
import Photon.Checked

namespace Quartet.Join

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every ready, valid, transfer and payload pin of the elaborated combinational gate. -/
theorem gate_refines (s : State) (rst retry t : BitVec 1) :
    Net.qa_gate rst retry t s.pos s.hl s.hr s.dl s.dr = (gate s rst retry t).ports := by
  simp only [Net.qa_gate, gate, admission, active, Gate.ports, Prod.mk.injEq]
  bv_checked

/-- The complete D-input function, even for impossible combinations of gate signals. -/
theorem latch_refines (s : State) (g : Gate) (vl vr : BitVec 1) (wl wr : BitVec 64) :
    Net.qa_latch s.pos s.hl s.hr s.dl s.dr g.rl g.rr g.send g.flush vl vr wl wr =
      (next s g vl vr wl wr).ports := by
  simp only [Net.qa_latch, next, State.ports, writeSide, captures, Prod.mk.injEq]
  bv_checked

end Quartet.Join
