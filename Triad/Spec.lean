import Triad.Routing
import Quartet.Spec

namespace Triad

def coreOf (s : State) (side : Bool) := if side then s.b else s.a
def headVote (s : State) := (Four.tab (fun k => Row.quorum (s.rows.get k).acked)).get s.ring.head
def gate (s : State) (i : Inputs) := Ring.gate s.ring i.rst (headVote s) i.commit_ready
def readWires (i : Inputs) := Dispersion.gather i.rd_layout i.rd_present
  (i.rd_nodes.extractLsb' 0 64) (i.rd_nodes.extractLsb' 64 64) (i.rd_nodes.extractLsb' 128 64)

def capture (v : BitVec 140) (base : Nat) : Quartet.Capture :=
  ⟨v.extractLsb' (base+69) 1,
   v.extractLsb' (base+68) 1,
   v.extractLsb' (base+67) 1,
   v.extractLsb' (base+66) 1,
   v.extractLsb' (base+62) 4,
   v.extractLsb' (base+58) 4,
   v.extractLsb' (base+42) 16,
   v.extractLsb' (base+34) 8,
   v.extractLsb' (base+33) 1,
   v.extractLsb' (base+32) 1,
   v.extractLsb' (base+28) 4,
   v.extractLsb' (base+24) 4,
   v.extractLsb' (base+8) 16,
   v.extractLsb' (base+0) 8⟩

def coreIn (s : State) (i : Inputs) (side : Bool) : Quartet.Inputs :=
  let c := if side then i.cap_b else i.cap_a
  let n := if side then 1 else 0
  let g := gate s i
  let rd := readWires i
  ⟨g.flush,capture c 70,capture c 0,i.live_ready.extractLsb' n 1,if side then g.cb else g.ca,
    i.live_retry.extractLsb' n 1,0,if side then 0 else rd.1,if side then 0 else rd.2⟩
def coreRun (s : State) (i : Inputs) (side : Bool) := Quartet.step (coreOf s side) (coreIn s i side)
def push (s : State) (i : Inputs) := Ring.put (gate s i) (coreRun s i false).2.v1 (coreRun s i true).2.v1
def incoming (s : State) (i : Inputs) : Row.Payload :=
  ⟨s.ring.tag,s.ring.turn,if s.ring.turn=1 then s.ring.pb else s.ring.pa,s.ring.layout,
   if s.ring.turn=1 then (coreRun s i true).2.stripe1 else (coreRun s i false).2.stripe1⟩

def routeAt (s : State) (i : Inputs) (k : BitVec 2) :=
  let r := s.rows.get k
  let g := gate s i
  route k s.ring.head s.ring.count (Row.quorum r.acked) r.issued r.payload.tag g.flush g.pop g.tail
    (push s i) i.pick i.take i.ack i.ack_slot i.ack_tag

def fragment (p : Row.Payload) (n : Fin 3) :=
  let f := Dispersion.scatter p.layout p.stripe
  if n.val=0 then f.1 else if n.val=1 then f.2.1 else f.2.2

def nodeAt (s : State) (i : Inputs) (n : Fin 3) :=
  nodeView (i.pick.extractLsb' (2*n.val) 2)
    (Four.tab fun k => (routeAt s i k).offer.extractLsb' n.val 1)
    (Four.tab fun k => (s.rows.get k).payload.tag)
    (Four.tab fun k => fragment (s.rows.get k).payload n)

def certificate (s : State) (i : Inputs) := certView s.ring.head (gate s i).cv (Four.tab fun k => metadata (s.rows.get k))

def updateRow (s : State) (i : Inputs) (k : BitVec 2) :=
  let r := routeAt s i k
  Row.next (s.rows.get k) r.issue r.receipt r.clear r.load (incoming s i)

def step (s : State) (i : Inputs) : State × Pins :=
  let a := coreRun s i false
  let b := coreRun s i true
  let g := gate s i
  let n0 := nodeAt s i 0
  let n1 := nodeAt s i 1
  let n2 := nodeAt s i 2
  let c := certificate s i
  (⟨a.1,b.1,Ring.next s.ring g a.2.v1 b.2.v1,Four.tab (updateRow s i)⟩,
   ⟨a.2.l_ready ++ a.2.r_ready ++ b.2.l_ready ++ b.2.r_ready,b.2.v0 ++ a.2.v0,a.2.stripe0,b.2.stripe0,
    n2.1 ++ n1.1 ++ n0.1,n2.2.1 ++ n1.2.1 ++ n0.2.1,n2.2.2 ++ n1.2.2 ++ n0.2.2,
    g.cv,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,a.2.repair_ok,a.2.repair_data⟩)

def after (s : State) : List Inputs → State
  | [] => s
  | i::rest => after (step s i).1 rest

theorem row_edge (s : State) (i : Inputs) (k : BitVec 2) :
    (step s i).1.rows.get k = Row.next (s.rows.get k) (routeAt s i k).issue (routeAt s i k).receipt
      (routeAt s i k).clear (routeAt s i k).load (incoming s i) := Four.get_tab _ _

theorem ring_edge (s : State) (i : Inputs) :
    (step s i).1.ring = Ring.next s.ring (gate s i) (coreRun s i false).2.v1 (coreRun s i true).2.v1 := rfl

theorem core_edge (s : State) (i : Inputs) (side : Bool) : coreOf (step s i).1 side = (coreRun s i side).1 := by
  cases side <;> rfl

end Triad
