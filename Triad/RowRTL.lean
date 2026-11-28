import Triad.Row
import Triad.Cells
import Photon.Checked

namespace Triad.Row

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every row D-input of the actual Yosys module. -/
theorem row_refines (s : State) (i r : BitVec 3) (c l : BitVec 1) (p : Payload) :
    Net.ts_row s.payload.tag s.payload.src s.payload.pos s.payload.layout s.payload.stripe
      s.issued s.acked i r c l p.tag p.src p.pos p.layout p.stripe =
    (next s i r c l p).ports := by
  by_cases load : l = 1 <;> by_cases clear : c = 1 <;>
    simp only [Net.ts_row, next, load, clear, fresh, initial, zero, State.ports,
      ite_true, ite_false, Prod.mk.injEq] <;> bv_checked

/-- The actual retirement vote depends on at least two distinct receipts. -/
theorem quorum_refines (a : BitVec 3) : Net.ts_quorum a = quorum a := by
  simp only [Net.ts_quorum, quorum]
  bv_checked

end Triad.Row
