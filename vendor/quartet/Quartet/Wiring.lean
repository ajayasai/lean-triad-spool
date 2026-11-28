import Quartet.Spec
import Quartet.Extracted

namespace Quartet

def gatePorts (f : Join.State → BitVec 1 → BitVec 1 → BitVec 1 → Join.Gate)
    (rst retry t pos hl hr dl dr) := (f ⟨pos,hl,hr,dl,dr⟩ rst retry t).ports

abbrev Latch := Join.State → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 →
  BitVec 1 → BitVec 1 → BitVec 64 → BitVec 64 → Join.State

def latchPorts (f : Latch) (pos hl hr dl dr rl rr send flush vl vr wl wr) :=
  (f ⟨pos,hl,hr,dl,dr⟩ rl rr send flush vl vr wl wr).ports

def latchLaw : Latch := fun s rl rr send flush vl vr wl wr =>
  Join.next s ⟨rl,rr,0,0,send,flush⟩ vl vr wl wr

/-- Check the wiring independently of what any one submodule does with its arguments. -/
theorem binding_refines (record : Duplex.State → Duplex.Inputs → Duplex.State × Duplex.Pins)
    (gate : Join.State → BitVec 1 → BitVec 1 → BitVec 1 → Join.Gate) (latch : Latch)
    (encode : BitVec 128 → BitVec 192) (repair : BitVec 192 → BitVec 6 → BitVec 128 × BitVec 1)
    (s : State) (i : Inputs) :
    Net.link_quartet_archive record (gatePorts gate) (latchPorts latch) encode repair s i =
    let g (lane : Bool) := gate (joinOf s lane) i.rst (rewind i lane) (sinkReady i lane)
    let run (rhs : Bool) := record (sourceOf s rhs)
      {sideInput s i rhs with t0 := if rhs then (g false).rr else (g false).rl,
                              t1 := if rhs then (g true).rr else (g true).rl,
                              retry0 := (g false).flush, retry1 := (g true).flush}
    let l := run false
    let r := run true
    let n (lane : Bool) := latch (joinOf s lane) (g lane).rl (g lane).rr (g lane).send (g lane).flush
      (validPin l.2 lane) (validPin r.2 lane) (wordPin l.2 lane) (wordPin r.2 lane)
    let fixed := repair i.rx_stripe i.erase
    (⟨l.1,r.1,n false,n true⟩,
     ⟨l.2.in_ready,r.2.in_ready,(g false).v,(g true).v,encode (g false).pair,encode (g true).pair,fixed.1,fixed.2⟩) := by rfl

theorem wiring_refines (s : State) (i : Inputs) :
    Net.link_quartet_archive Duplex.step (gatePorts Join.gate) (latchPorts latchLaw)
      Codec.encode Codec.repair s i = step s i :=
  binding_refines Duplex.step Join.gate latchLaw Codec.encode Codec.repair s i

end Quartet
