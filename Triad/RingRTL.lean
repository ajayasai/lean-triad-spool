import Triad.Ring
import Triad.Cells
import Photon.Checked

namespace Triad.Ring

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem admit_refines (s : State) (rst hq cr : BitVec 1) :
    Net.ts_admit rst s.head s.count s.turn hq cr = (gate s rst hq cr).ports := by
  simp only [Net.ts_admit, gate, Gate.ports, Prod.mk.injEq]
  bv_checked

theorem advance_refines (s : State) (g : Gate) (va vb : BitVec 1) :
    Net.ts_advance s.head s.count s.tag s.layout s.turn s.pa s.pb g.flush g.pop g.ca g.cb va vb =
      (next s g va vb).ports (put g va vb) := by
  by_cases clear : g.flush = 1 <;>
    simp only [Net.ts_advance, next, put, State.ports, initial, bumpLayout, bumpPosition,
      clear, ite_true, ite_false, Prod.mk.injEq] <;> bv_checked

end Triad.Ring
