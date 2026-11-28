import Triad.Spec
import Triad.RingProof
import Quartet.Alignment
import Quartet.ScienceSamples

namespace Triad

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def position (s : Ring.State) (side : Bool) := if side then s.pb else s.pa
def selected (s : State) : Bool := if s.ring.turn = 1 then true else false
def scienceWord (s : State) := Quartet.Alignment.referencePair (coreOf s (selected s)) true

structure Acquired (s : State) : Prop where
  alignment : ∀ side, Quartet.Alignment.Invariant (coreOf s side)
  cursor : ∀ side, position s.ring side = (coreOf s side).j1.pos

private theorem next_position (r : Ring.State) (g : Ring.Gate) (va vb : BitVec 1) (b : Bool) :
    position (Ring.next r g va vb) b =
      if g.flush=1 then 0 else if (if b then g.cb else g.ca)=1 ∧ (if b then vb else va)=1 then
        Ring.bumpPosition (position r b) else position r b := by
  by_cases h : g.flush=1 <;> simp only [Ring.next,h,ite_true,ite_false] <;> cases b <;> rfl

private theorem join_motion (j : Quartet.Join.State) (f t : BitVec 1)
    (vl vr : BitVec 1) (wl wr : BitVec 64) (bound : j.pos ≤ 129) :
    let gate := Quartet.Join.gate j f 0 t
    (Quartet.Join.next j gate vl vr wl wr).pos =
      if f=1 then 0 else if t=1 ∧ gate.v=1 then Ring.bumpPosition j.pos else j.pos := by
  simp only [Quartet.Join.gate,Quartet.Join.next,Quartet.Join.active,Ring.bumpPosition]
  bv_checked

theorem acquired_next (s : State) (i : Inputs) (ok : Acquired s) : Acquired (step s i).1 := by
  refine ⟨fun b => ?_,fun b => ?_⟩
  · rw [core_edge]
    exact Quartet.Alignment.advance _ _ (ok.alignment b)
  · rw [ring_edge,core_edge,next_position]
    let x := coreOf s b
    let u := coreIn s i b
    let a := (Quartet.sideRun x u false).2
    let z := (Quartet.sideRun x u true).2
    have m := join_motion x.j1 u.rst u.t1 a.v1 z.v1 a.w1 z.w1 ((ok.alignment b).bound true)
    have je : (coreRun s i b).1.j1.pos =
        (Quartet.Join.next x.j1 (Quartet.Join.gate x.j1 u.rst 0 u.t1) a.v1 z.v1 a.w1 z.w1).pos := rfl
    rw [je,m,ok.cursor b]
    cases b <;> rfl

theorem acquired_initial : Acquired initial := by
  refine ⟨?_,?_⟩
  · intro b; cases b <;> exact Quartet.Alignment.initial_ok
  · intro b; cases b <;> rfl

theorem acquired_after (s : State) (xs : List Inputs) (ok : Acquired s) : Acquired (after s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons i rest ih => exact ih _ (acquired_next s i ok)

theorem acquired (xs : List Inputs) : Acquired (after initial xs) := acquired_after initial xs acquired_initial

/-- A spool admission is the selected source's actual archival transfer. Its 128
    systematic bits are the two oldest recorder words at the exact source position. -/
theorem admitted_science (s : State) (i : Inputs) (ok : Acquired s) (p : push s i = 1) :
    (incoming s i).pos = (coreOf s (selected s)).j1.pos ∧
    (incoming s i).stripe = Quartet.Codec.encode (scienceWord s) := by
  have law := Ring.admission s.ring i.rst (headVote s) i.commit_ready (coreRun s i false).2.v1 (coreRun s i true).2.v1
  have vis : (coreRun s i (selected s)).2.v1 = 1 := by
    rcases law.1.mp p with ha|hb
    · have side := law.2.2.1 ha.1
      simpa [selected,side] using ha.2
    · have side := law.2.2.2 hb.1
      simpa [selected,side] using hb.2
  let b := selected s
  let x := coreOf s b
  let u := coreIn s i b
  have v : (Quartet.gateOf x u true).v = 1 := vis
  have pair := (Quartet.Alignment.exact_pair x u true (ok.alignment b) v).2.2
  have correct : (coreRun s i b).2.stripe1 = Quartet.Codec.encode (scienceWord s) := congrArg Quartet.Codec.encode pair
  have pos := ok.cursor b
  have pickPos : (incoming s i).pos = position s.ring b := by
    by_cases h : s.ring.turn=1 <;> simp [incoming,position,b,selected,h]
  have pickStripe : (incoming s i).stripe = (coreRun s i b).2.stripe1 := by
    by_cases h : s.ring.turn=1 <;> simp only [incoming,b,selected,h,ite_true,ite_false]
  exact ⟨pickPos.trans pos,pickStripe.trans correct⟩

def projection (s : State) (b : Bool) : List Inputs → List Quartet.Inputs
  | [] => []
  | i::xs => coreIn s i b :: projection (step s i).1 b xs

theorem projected (s : State) (b : Bool) (xs : List Inputs) :
    Quartet.after (coreOf s b) (projection s b xs) = coreOf (after s xs) b := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [projection, Quartet.after, after]
    rw [← ih (step s i).1, core_edge]; rfl

/-- All eight planes' bins as counts of their two successive detector ticks. The
    projected input includes the exact backpressure, retry and capture pins wired to the engine. -/
theorem every_bin (xs : List Inputs) (b side : Bool) (lag pair : Nat) (hl : lag<8) (hp : pair<16) :
    let traffic := projection initial b xs
    let d := Quartet.sourceOf (coreOf (after initial xs) b) side
    let logs := (Quartet.Science.samplePins Quartet.step Quartet.initial traffic).foldl (Quartet.Science.sampleEdge side) ([],[])
    Photon.Science.represents (Photon.readBin (Photon.bank d.a d.a.wr_q) (16*lag+pair))
      (Photon.Science.pairCount lag pair d.a.pairs_q d.a.lags_q logs.1) ∧
    Photon.Science.represents (Photon.readBin (Photon.bank d.b d.b.wr_q) (16*lag+pair))
      (Photon.Science.pairCount lag pair d.b.pairs_q d.b.lags_q logs.2) := by
  have base : coreOf initial b = Quartet.initial := by cases b <;> rfl
  have h := projected initial b xs
  rw [base] at h
  rw [←h]
  exact Quartet.Science.all_active_bins (projection initial b xs) side lag pair hl hp

end Triad
