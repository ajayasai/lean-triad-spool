import Quartet.Science
import Quartet.ScienceSamples

namespace Quartet.Science

def offered (p : Pins) (lane : Bool) := if lane then p.v1 else p.v0
def stripe (p : Pins) (lane : Bool) := if lane then p.stripe1 else p.stripe0

/-- Receiver with an ordinary unbounded counter. Its only observations are public pins. -/
def watchEdge (lane : Bool) (index : Nat) (e : Inputs × Pins) : Nat × List (BitVec 192) :=
  let (i,p) := e
  if i.rst = 1 ∨ rewind i lane = 1 then (0,[])
  else if offered p lane = 1 ∧ sinkReady i lane = 1 then
    if index = 129 then (0,[stripe p lane]) else (index+1,[])
  else (index,[])

def watch (lane : Bool) (index : Nat) : List (Inputs × Pins) → Nat × List (BitVec 192)
  | [] => (index,[])
  | e :: tail =>
    let (next, trailer) := watchEdge lane index e
    let (finalIndex, more) := watch lane next tail
    (finalIndex,trailer ++ more)

def trailerValue (p : Duplex.Store.Image × Duplex.Store.Image) :=
  Codec.encode (Duplex.Store.read p.1 129 ++ Duplex.Store.read p.2 129)

theorem watched_edge (s : State) (i : Inputs) (lane : Bool) (ok : Alignment.Invariant s) :
    watchEdge lane (joinOf s lane).pos.toNat (i,(step s i).2) =
    ((joinOf (step s i).1 lane).pos.toNat, (committed s i lane).map trailerValue) := by
  let j := joinOf s lane
  let g := gateOf s i lane
  have bounded : j.pos ≤ 129 := ok.bound lane
  have gateLaw := Join.public_gate j i.rst (rewind i lane) (sinkReady i lane)
  have fl : g.flush = 1 ↔ i.rst = 1 ∨ rewind i lane = 1 := by
    constructor
    · intro h
      rcases gateLaw.1.mp h with a|b|c
      · exact Or.inl a
      · exact Or.inr b
      · exact False.elim ((by decide : ∀ k : BitVec 8, k ≤ 129 → ¬ k > 129) _ bounded c)
    · intro h
      exact gateLaw.1.mpr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have pinV : offered (step s i).2 lane = g.v := by cases lane <;> rfl
  have pinD : stripe (step s i).2 lane = Codec.encode g.pair := by cases lane <;> rfl
  have wire : (offered (step s i).2 lane = 1 ∧ sinkReady i lane = 1) ↔ g.send = 1 := by
    rw [pinV]
    exact gateLaw.2.2.1.symm
  have motion := Join.public_position j i.rst (rewind i lane) (sinkReady i lane)
    (validPin (sideRun s i false).2 lane) (validPin (sideRun s i true).2 lane)
    (wordPin (sideRun s i false).2 lane) (wordPin (sideRun s i true).2 lane)
  change (nextJoin s i lane).pos = (if g.flush = 1 ∨ (g.send = 1 ∧ j.pos = 129) then 0 else
    if g.send = 1 then j.pos+1 else j.pos) at motion
  rw [join_edge, motion]
  unfold watchEdge committed
  change (if i.rst = 1 ∨ rewind i lane = 1 then _ else
    if offered (step s i).2 lane = 1 ∧ sinkReady i lane = 1 then
      if j.pos.toNat = 129 then _ else _ else _) = (_, List.map trailerValue (if g.send = 1 ∧ j.pos = 129 then _ else _))
  by_cases reset : i.rst = 1 ∨ rewind i lane = 1
  · have flush := fl.mpr reset
    have noFire : g.send ≠ 1 := by
      intro h
      have muted := (gateLaw.2.1.mp (gateLaw.2.2.1.mp h).1).1
      change g.flush = 0 at muted
      rw [flush] at muted; contradiction
    rw [ite_eq_left reset, ite_eq_left (Or.inl flush), ite_eq_right (fun h => noFire h.1)]
    rfl
  · have nf : g.flush ≠ 1 := fun h => reset (fl.mp h)
    rw [ite_eq_right reset]
    by_cases fire : g.send = 1
    · rw [ite_eq_left (wire.mpr fire)]
      by_cases last : j.pos = 129
      · have both := And.intro fire last
        have exactD := (Alignment.exact_pair s i lane ok (gateLaw.2.2.1.mp fire).1).2.2
        change g.pair = Duplex.Store.read (Alignment.front s.left lane) j.pos ++
          Duplex.Store.read (Alignment.front s.right lane) j.pos at exactD
        rw [ite_eq_left both, ite_eq_left (Or.inr both), last, pinD, exactD, last]
        rfl
      · have inc : (j.pos+1).toNat = j.pos.toNat+1 :=
          (by decide : ∀ p : BitVec 8, p ≤ 129 → p ≠ 129 → (p+1).toNat = p.toNat+1) _ bounded last
        have k : j.pos.toNat ≠ 129 :=
          (by decide : ∀ p : BitVec 8, p ≠ 129 → p.toNat ≠ 129) _ last
        have noEnd := fun (h : g.send = 1 ∧ j.pos = 129) => last h.2
        rw [ite_eq_right k, ite_eq_right noEnd, ite_eq_right (fun h => h.elim nf noEnd), ite_eq_left fire, inc]
        rfl
    · have noEnd := fun (h : g.send = 1 ∧ j.pos = 129) => fire h.1
      rw [ite_eq_right (fun h => fire (wire.mp h)), ite_eq_right noEnd,
        ite_eq_right (fun h => h.elim nf noEnd), ite_eq_right fire]
      rfl

theorem watched_history (s : State) (traffic : List Inputs) (lane : Bool) (ok : Alignment.Invariant s) :
    watch lane (joinOf s lane).pos.toNat (samplePins step s traffic) =
      ((joinOf (after s traffic) lane).pos.toNat, (completed s lane traffic).map trailerValue) := by
  induction traffic generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [samplePins, watch, watched_edge s i lane ok, after, completed, List.map_append,
      ih (step s i).1 (Alignment.advance s i ok)]

end Quartet.Science
