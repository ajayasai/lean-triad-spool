import Std

namespace Triad.Row

structure Payload where
  tag : BitVec 16
  src : BitVec 1
  pos : BitVec 8
  layout : BitVec 2
  stripe : BitVec 192
  deriving DecidableEq

def zero : Payload := ⟨0, 0, 0, 0, 0⟩

structure State where
  payload : Payload
  issued : BitVec 3
  acked : BitVec 3
  deriving DecidableEq

def fresh (p : Payload) : State := ⟨p, 0, 0⟩
def initial := fresh zero

/-- Each of the three alternatives identifies two distinct nodes with receipts. -/
def quorum (a : BitVec 3) : BitVec 1 :=
  if a &&& 3 = 3 ∨ a &&& 5 = 5 ∨ a &&& 6 = 6 then 1 else 0

/-- A replacement starts a new row on its very first edge. A same-edge issue
    cannot authorize an acknowledgement until a later edge. -/
def next (s : State) (issue receipt : BitVec 3) (clear load : BitVec 1) (p : Payload) : State :=
  if load = 1 then fresh p else if clear = 1 then initial else
    ⟨s.payload, s.issued ||| issue, s.acked ||| (receipt &&& s.issued)⟩

def State.ports (n : State) :=
  (n.payload.tag, n.payload.src, n.payload.pos, n.payload.layout, n.payload.stripe,
   n.issued, n.acked)

end Triad.Row
