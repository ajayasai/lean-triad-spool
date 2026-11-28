import Std

namespace Triad.Ring

@[ext] structure State where
  head : BitVec 2
  count : BitVec 3
  tag : BitVec 16
  layout : BitVec 2
  turn : BitVec 1
  pa : BitVec 8
  pb : BitVec 8
  deriving Repr, DecidableEq

structure Gate where
  flush : BitVec 1
  cv : BitVec 1
  pop : BitVec 1
  ca : BitVec 1
  cb : BitVec 1
  tail : BitVec 2
  deriving Repr, DecidableEq

def initial : State := ⟨0,0,0,0,0,0,0⟩

def active (s : State) (k : BitVec 2) : Prop := s.count ≤ 4 ∧ (k - s.head).setWidth 3 < s.count
instance (s : State) (k : BitVec 2) : Decidable (active s k) := by unfold active; infer_instance

def gate (s : State) (rst hq cr : BitVec 1) : Gate :=
  let bad := rst == 1 || decide (s.count > 4)
  let valid := !bad && s.count != 0 && hq == 1
  let retire := valid && cr == 1
  let permit := !bad && (decide (s.count < 4) || retire)
  ⟨BitVec.ofBool bad, BitVec.ofBool valid, BitVec.ofBool retire,
   BitVec.ofBool (permit && s.turn == 0), BitVec.ofBool (permit && s.turn == 1),
   s.head + s.count.setWidth 2⟩

def put (g : Gate) (va vb : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (g.flush == 0 && ((g.ca == 1 && va == 1) || (g.cb == 1 && vb == 1)))

def bumpPosition (x : BitVec 8) : BitVec 8 := if x ≥ 129 then 0 else x+1

def bumpLayout (x : BitVec 2) : BitVec 2 := if x ≥ 2 then 0 else x+1

def next (s : State) (g : Gate) (va vb : BitVec 1) : State :=
  let push := put g va vb
  if g.flush = 1 then initial else
    ⟨if g.pop = 1 then s.head + 1 else s.head,
     s.count + push.setWidth 3 - g.pop.setWidth 3,
     if push = 1 then s.tag + 1 else s.tag,
     if push = 1 then bumpLayout s.layout else s.layout,
     if g.ca = 1 ∨ g.cb = 1 then ~~~s.turn else s.turn,
     if g.ca = 1 ∧ va = 1 then bumpPosition s.pa else s.pa,
     if g.cb = 1 ∧ vb = 1 then bumpPosition s.pb else s.pb⟩

def Gate.ports (g : Gate) := (g.flush,g.cv,g.pop,g.ca,g.cb,g.tail)
def State.ports (s : State) (push : BitVec 1) := (push,s.head,s.count,s.tag,s.layout,s.turn,s.pa,s.pb)

end Triad.Ring
