import Quartet.Refinement
import Triad.Extracted
import Triad.Spec
import Triad.RowRTL
import Triad.RingRTL
import Triad.DispersionRTL
import Triad.RoutingRTL

namespace Triad

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def admitPorts (rst head count turn hq cr) := (Ring.gate ⟨head,count,0,0,turn,0,0⟩ rst hq cr).ports
private theorem admit_eq : Net.ts_admit = admitPorts := by
  funext rst head count turn hq cr
  exact Ring.admit_refines ⟨head,count,0,0,turn,0,0⟩ rst hq cr

private def advancePorts (head count tag layout turn pa pb flush pop ca cb va vb) :=
  let g : Ring.Gate := ⟨flush,0,pop,ca,cb,0⟩
  (Ring.next ⟨head,count,tag,layout,turn,pa,pb⟩ g va vb).ports (Ring.put g va vb)
private theorem advance_eq : Net.ts_advance = advancePorts := by
  funext h c t l u a b f p ca cb va vb
  exact Ring.advance_refines ⟨h,c,t,l,u,a,b⟩ ⟨f,0,p,ca,cb,0⟩ va vb

private def rowPorts (tag src pos layout stripe issued acked i r c l it isrc ip il iw) :=
  (Row.next ⟨⟨tag,src,pos,layout,stripe⟩,issued,acked⟩ i r c l ⟨it,isrc,ip,il,iw⟩).ports
private theorem row_eq : Net.ts_row = rowPorts := by
  funext t s p l w i a e r c ld nt ns np nl nw
  exact Row.row_refines ⟨⟨t,s,p,l,w⟩,i,a⟩ e r c ld ⟨nt,ns,np,nl,nw⟩

/-- All storage and instrument D inputs and all 793 public old-state output bits. -/
theorem edge_refines (s : State) (i : Inputs) : Net.triad_spool s i = step s i := by
  simp only [Net.triad_spool,Quartet.machine_refines, funext Row.quorum_refines,row_eq,admit_eq,advance_eq,
    Dispersion.scatter_refines,Dispersion.gather_refines,route_refines,node_refines,cert_refines,pick_refines]
  rfl

theorem machine_refines : Net.triad_spool = step := by funext; apply edge_refines

def observe (edge : State → Inputs → State × Pins) (s : State) : List Inputs → State × List Pins
  | [] => (s,[])
  | i::rest =>
    let out := edge s i
    let tail := observe edge out.1 rest
    (tail.1,out.2::tail.2)

theorem trace_refines (s : State) (xs : List Inputs) : observe Net.triad_spool s xs = observe step s xs := by
  rw [machine_refines]

theorem final_state (s : State) (xs : List Inputs) : (observe Net.triad_spool s xs).1 = after s xs := by
  rw [trace_refines]
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

end Triad
