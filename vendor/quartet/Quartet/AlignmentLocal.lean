import Quartet.Join
import Photon.Checked

namespace Quartet.Alignment

abbrev held (s : Join.State) (right : Bool) := if right then s.hr else s.hl
abbrev data (s : Join.State) (right : Bool) := if right then s.dr else s.dl
abbrev ready (g : Join.Gate) (right : Bool) := if right then g.rr else g.rl

def indexAfter (pos : BitVec 8) (g : Join.Gate) :=
  if g.flush = 1 then 0 else if g.send = 1 then (if pos = 129 then 0 else pos + 1) else pos

def heldAfter (g : Join.Gate) (cap : Bool) (h : BitVec 1) :=
  if g.flush = 1 then 0 else if cap then 1 else if g.send = 1 then 0 else h

theorem local_index (j : Join.State) (g : Join.Gate) (vl vr : BitVec 1) (wl wr : BitVec 64) :
    (Join.next j g vl vr wl wr).pos = indexAfter j.pos g := by
  by_cases f : g.flush = 1 <;> simp only [Join.next, indexAfter, f, ite_true, ite_false, Join.initial]

theorem local_slot (j : Join.State) (g : Join.Gate) (vl vr : BitVec 1) (wl wr : BitVec 64) (right : Bool) :
    let h := held j right
    let cap := Join.captures j.pos h (ready g right) g.send (if right then vr else vl)
    let n := Join.next j g vl vr wl wr
    held n right = heldAfter g cap h ∧
    data n right = (if g.flush = 1 then 0 else if cap then (if right then wr else wl) else
      if g.send = 1 then 0 else data j right) := by
  dsimp only
  by_cases f : g.flush = 1
  · cases right <;> simp only [Join.next, f, ite_true, Join.initial, heldAfter, held, data,
      Bool.false_eq_true, ite_false, eq_self, and_self]
  · cases right
    · by_cases c : Join.captures j.pos j.hl g.rl g.send vl = true <;> by_cases fire : g.send = 1 <;>
        simp only [held, data, ready, Bool.false_eq_true, ite_false, Join.next, f, heldAfter,
          Join.writeSide, c, fire, ite_true, eq_self, and_self]
    · by_cases c : Join.captures j.pos j.hr g.rr g.send vr = true <;> by_cases fire : g.send = 1 <;>
        simp only [held, data, ready, Bool.false_eq_true, ite_false, Join.next, f, heldAfter,
          Join.writeSide, c, fire, ite_true, eq_self, and_self]

set_option maxHeartbeats 6000000

/-- One abstract source obeying the replay cursor contract stays aligned with the local
    elastic join. A source trailer is acknowledged precisely on the public trailer. -/
theorem flow (j : Join.State) (retry t : BitVec 1) (right : Bool) (hot valid pop : BitVec 1)
    (p pn : BitVec 8)
    (bound : j.pos ≤ 129) (cursor : p = Join.sourcePos j.pos (held j right))
    (bufferOwned : held j right = 1 → hot = 1)
    (offer : valid = 1 ↔ hot = 1 ∧ (Join.gate j 0 retry t).flush = 0)
    (release : pop = 1 ↔ valid = 1 ∧ ready (Join.gate j 0 retry t) right = 1 ∧ p = 129)
    (movement : pn = if (Join.gate j 0 retry t).flush = 1 ∨ pop = 1 then 0
      else if valid = 1 ∧ ready (Join.gate j 0 retry t) right = 1 then p+1 else p) :
    let g := Join.gate j 0 retry t
    let h := held j right
    let cap := Join.captures j.pos h (ready g right) g.send valid
    let nh := heldAfter g cap h
    let np := indexAfter j.pos g
    np ≤ 129 ∧ pn = Join.sourcePos np nh ∧
    (pop = 1 ↔ g.send = 1 ∧ j.pos = 129) ∧
    (nh = 1 → g.flush ≠ 1 ∧ hot = 1 ∧ pop ≠ 1 ∧
      ((cap = true → np = p) ∧ (cap = false → h = 1 ∧ np = j.pos ∧ g.send ≠ 1))) := by
  cases right <;>
    simp only [held, ready, Join.gate, Join.admission, Join.active, Join.captures, Join.sourcePos,
      indexAfter, heldAfter, Bool.false_eq_true, ite_false, ite_true] at * <;> bv_checked

end Quartet.Alignment
