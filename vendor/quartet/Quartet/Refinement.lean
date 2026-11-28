import Quartet.Wiring
import Quartet.JoinRTL
import Quartet.CodecRTL
import Duplex.Refinement

namespace Quartet

theorem gate_function : Net.qa_gate = gatePorts Join.gate := by
  funext rst retry t p hl hr dl dr
  exact Join.gate_refines ⟨p,hl,hr,dl,dr⟩ rst retry t

theorem latch_function : Net.qa_latch = latchPorts latchLaw := by
  funext p hl hr dl dr rl rr send flush vl vr wl wr
  exact Join.latch_refines ⟨p,hl,hr,dl,dr⟩ ⟨rl,rr,0,0,send,flush⟩ vl vr wl wr

theorem edge_refines (s : State) (i : Inputs) : Net.quartet_archive s i = step s i := by
  simpa only [Net.quartet_archive, Duplex.machine_refines, gate_function, latch_function,
    Codec.encode_refines, Codec.repair_refines] using wiring_refines s i

theorem machine_refines : Net.quartet_archive = step := by funext; apply edge_refines

def observe (edge : State → Inputs → State × Pins) (s : State) : List Inputs → State × List Pins
  | [] => (s,[])
  | i :: tail =>
    let (n,p) := edge s i
    let (last,more) := observe edge n tail
    (last,p :: more)

/-- Every output pin before every edge, plus every register bit after any finite input history. -/
theorem trace_refines (s : State) (traffic : List Inputs) :
    observe Net.quartet_archive s traffic = observe step s traffic := by rw [machine_refines]

theorem final_state (s : State) (traffic : List Inputs) :
    (observe Net.quartet_archive s traffic).1 = after s traffic := by
  rw [trace_refines]
  induction traffic generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

end Quartet
