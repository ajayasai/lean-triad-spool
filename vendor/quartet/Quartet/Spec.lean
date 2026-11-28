import Quartet.Types
import Quartet.Codec
import Duplex.Spec

namespace Quartet

def joinOf (s : State) (lane : Bool) := if lane then s.j1 else s.j0
def sinkReady (i : Inputs) (lane : Bool) := if lane then i.t1 else i.t0
def rewind (i : Inputs) (lane : Bool) := if lane then i.retry1 else i.retry0
def gateOf (s : State) (i : Inputs) (lane : Bool) :=
  Join.gate (joinOf s lane) i.rst (rewind i lane) (sinkReady i lane)

def sourceOf (s : State) (right : Bool) := if right then s.right else s.left
def sideInput (s : State) (i : Inputs) (right : Bool) : Duplex.Inputs :=
  let c := if right then i.right else i.left
  let g0 := gateOf s i false
  let g1 := gateOf s i true
  ⟨i.rst,c.in_valid,c.cut,c.a_v0,c.a_v1,c.a_m0,c.a_m1,c.a_pairs,c.a_lags,c.b_v0,c.b_v1,c.b_m0,c.b_m1,c.b_pairs,c.b_lags,if right then g0.rr else g0.rl,
   if right then g1.rr else g1.rl,g0.flush,g1.flush⟩

def sideRun (s : State) (i : Inputs) (right : Bool) := Duplex.step (sourceOf s right) (sideInput s i right)
def validPin (p : Duplex.Pins) (lane : Bool) := if lane then p.v1 else p.v0
def wordPin (p : Duplex.Pins) (lane : Bool) := if lane then p.w1 else p.w0

def nextJoin (s : State) (i : Inputs) (lane : Bool) :=
  let l := (sideRun s i false).2
  let r := (sideRun s i true).2
  Join.next (joinOf s lane) (gateOf s i lane) (validPin l lane) (validPin r lane) (wordPin l lane) (wordPin r lane)

/-- Both joins sample the old recorder pins and the two recorders sample the old join credits. -/
def step (s : State) (i : Inputs) : State × Pins :=
  let l := sideRun s i false
  let r := sideRun s i true
  let g0 := gateOf s i false
  let g1 := gateOf s i true
  let repaired := Codec.repair i.rx_stripe i.erase
  (⟨l.1,r.1,nextJoin s i false,nextJoin s i true⟩,
   ⟨l.2.in_ready,r.2.in_ready,g0.v,g1.v,Codec.encode g0.pair,Codec.encode g1.pair,repaired.1,repaired.2⟩)

def after (s : State) : List Inputs → State
  | [] => s
  | i :: rest => after (step s i).1 rest

theorem join_edge (s : State) (i : Inputs) (lane : Bool) : joinOf (step s i).1 lane = nextJoin s i lane := by
  cases lane <;> rfl

theorem side_edge (s : State) (i : Inputs) (right : Bool) : sourceOf (step s i).1 right = (sideRun s i right).1 := by
  cases right <;> rfl

end Quartet
