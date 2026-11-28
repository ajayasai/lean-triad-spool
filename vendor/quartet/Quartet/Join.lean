import Std

namespace Quartet.Join

@[ext] structure State where
  pos : BitVec 8
  hl : BitVec 1
  hr : BitVec 1
  dl : BitVec 64
  dr : BitVec 64
  deriving Repr, DecidableEq

structure Gate where
  rl : BitVec 1
  rr : BitVec 1
  v : BitVec 1
  pair : BitVec 128
  send : BitVec 1
  flush : BitVec 1
  deriving Repr, DecidableEq

def initial : State := ⟨0,0,0,0,0⟩

def active (s : State) (rst retry : BitVec 1) : Bool :=
  rst == 0 && retry == 0 && decide (s.pos ≤ 129)

def admission (pos : BitVec 8) (held : BitVec 1) (run fire : Bool) : BitVec 1 :=
  BitVec.ofBool (run && (if pos = 129 then fire else held == 0 || (fire && decide (pos < 128))))

def gate (s : State) (rst retry t : BitVec 1) : Gate :=
  let run := active s rst retry
  let offer := run && s.hl == 1 && s.hr == 1
  let fire := offer && t == 1
  ⟨admission s.pos s.hl run fire, admission s.pos s.hr run fire,
   BitVec.ofBool offer, if offer then s.dl ++ s.dr else 0, BitVec.ofBool fire, BitVec.ofBool (!run)⟩

/-- A trailer is copied while the corresponding source still owns that word. -/
def captures (pos : BitVec 8) (held ready fire valid : BitVec 1) : Bool :=
  valid == 1 && (if pos = 129 then held == 0 && fire == 0 else ready == 1)

def writeSide (pos : BitVec 8) (held : BitVec 1) (old : BitVec 64)
    (ready fire valid : BitVec 1) (incoming : BitVec 64) : BitVec 1 × BitVec 64 :=
  let take := captures pos held ready fire valid
  (if take then 1 else if fire = 1 then 0 else held,
   if take then incoming else if fire = 1 then 0 else old)

def next (s : State) (g : Gate) (vl vr : BitVec 1) (wl wr : BitVec 64) : State :=
  let l := writeSide s.pos s.hl s.dl g.rl g.send vl wl
  let r := writeSide s.pos s.hr s.dr g.rr g.send vr wr
  let pos := if g.send = 1 then (if s.pos = 129 then 0 else s.pos + 1) else s.pos
  ⟨if g.flush = 1 then 0 else pos, if g.flush = 1 then 0 else l.1,
   if g.flush = 1 then 0 else r.1, if g.flush = 1 then 0 else l.2,
   if g.flush = 1 then 0 else r.2⟩

def State.ports (s : State) := (s.pos, s.hl, s.hr, s.dl, s.dr)
def Gate.ports (g : Gate) := (g.rl, g.rr, g.v, g.pair, g.send, g.flush)

/-- The next source holding position is one ahead of an ordinary prefetched word. -/
def sourcePos (pos : BitVec 8) (held : BitVec 1) : BitVec 8 :=
  if pos < 129 ∧ held = 1 then pos+1 else pos

end Quartet.Join
