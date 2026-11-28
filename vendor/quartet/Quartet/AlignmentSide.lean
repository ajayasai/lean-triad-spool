import Quartet.AlignmentLocal
import Duplex.Delivery

namespace Quartet.Alignment

def corePos (s : Duplex.State) (lane : Bool) := Duplex.Ctrl.pos (Duplex.controlOf s) lane

def hot (s : Duplex.State) (lane : Bool) :=
  Duplex.Ctrl.occupied (Duplex.Ctrl.pending (Duplex.controlOf s) lane) (Duplex.Ctrl.rd (Duplex.controlOf s) lane)

def front (s : Duplex.State) (lane : Bool) := Duplex.slot s (Duplex.Ctrl.rd (Duplex.controlOf s) lane)

/-- The upstream cursor points past an ordinary prefetched word, but stays on its own
    trailer until both sides are jointly accepted. Held data denotes the immutable head. -/
structure Side (j : Join.State) (d : Duplex.State) (lane right : Bool) : Prop where
  legal : Duplex.Ctrl.legal (Duplex.controlOf d)
  cursor : corePos d lane = Join.sourcePos j.pos (held j right)
  buffered : held j right = 1 →
    hot d lane = 1 ∧ data j right = Duplex.Store.read (front d lane) j.pos

theorem side_initial (lane right : Bool) : Side Join.initial Duplex.initial lane right := by
  refine ⟨Duplex.Ctrl.initial_legal, ?_, ?_⟩
  · cases lane <;> cases right <;> rfl
  · cases right <;> intro h <;> contradiction

/-- Compose the real upstream FIFO cursor and slot-stability theorems with either
    physical join port. The other upstream valid/data can be arbitrary and independent. -/
theorem side_step (j : Join.State) (d : Duplex.State) (u : Duplex.Inputs) (lane right : Bool)
    (retry t vl vr : BitVec 1) (wl wr : BitVec 64) (bound : j.pos ≤ 129) (inv : Side j d lane right)
    (run : u.rst = 0)
    (ireset : Duplex.Ctrl.retryIn (Duplex.command d u) lane = (Join.gate j 0 retry t).flush)
    (iready : Duplex.Ctrl.readyIn (Duplex.command d u) lane = ready (Join.gate j 0 retry t) right)
    (vwire : (if right then vr else vl) = Duplex.Ctrl.valid (Duplex.outcome d u) lane)
    (dwire : (if right then wr else wl) = Duplex.Delivery.destinationWord (Duplex.step d u).2 lane) :
    let g := Join.gate j 0 retry t
    let n := Join.next j g vl vr wl wr
    (Duplex.Ctrl.retire (Duplex.outcome d u) lane = 1 ↔ g.send = 1 ∧ j.pos = 129) ∧
    n.pos ≤ 129 ∧ Side n (Duplex.step d u).1 lane right := by
  let g := Join.gate j 0 retry t
  let n := Join.next j g vl vr wl wr
  let next := (Duplex.step d u).1
  let c := Duplex.controlOf d
  let o := Duplex.outcome d u
  let valid := (if right then vr else vl)
  let incoming := (if right then wr else wl)
  let pop := Duplex.Ctrl.retire o lane
  let cap := Join.captures j.pos (held j right) (ready g right) g.send valid
  obtain ⟨available, retires, _, move, _⟩ := Duplex.Ctrl.reader_motion c (Duplex.command d u) lane inv.legal run
  change Duplex.Ctrl.valid o lane = 1 ↔ hot d lane = 1 ∧ _ at available
  rw [← vwire, ireset] at available
  change pop = 1 ↔ Duplex.Ctrl.valid o lane = 1 ∧ _ ∧ corePos d lane = 129 at retires
  rw [← vwire, iready] at retires
  change corePos next lane = if Duplex.Ctrl.retryIn (Duplex.command d u) lane = 1 ∨ pop = 1 then 0
    else if Duplex.Ctrl.valid o lane = 1 ∧ Duplex.Ctrl.readyIn (Duplex.command d u) lane = 1 then corePos d lane+1
    else corePos d lane at move
  rw [← vwire, iready, ireset] at move
  obtain ⟨within, cursor, release, retain⟩ := flow j retry t right (hot d lane) valid pop _ _
    bound inv.cursor (fun h => (inv.buffered h).1) available retires move
  obtain ⟨nh, nd⟩ := local_slot j g vl vr wl wr right
  have np := local_index j g vl vr wl wr
  change n.pos = indexAfter j.pos g at np
  change held n right = heldAfter g cap (held j right) at nh
  change data n right = (if g.flush = 1 then 0 else if cap then incoming else
      if g.send = 1 then 0 else data j right) at nd
  refine ⟨release, np ▸ within, Duplex.Ctrl.legal_next c (Duplex.command d u) inv.legal, ?_, ?_⟩
  · change corePos next lane = Join.sourcePos n.pos (held n right)
    rw [np, nh]; exact cursor
  · intro holding
    change held n right = 1 at holding
    rw [nh] at holding
    obtain ⟨noFlush, live, stays, onCapture, onHold⟩ := retain holding
    have immutable : front next lane = front d lane := Duplex.front_holds d u lane inv.legal run live stays
    have liveNext : hot next lane = 1 := Duplex.Ctrl.live_after c (Duplex.command d u) lane inv.legal run live stays
    refine ⟨liveNext, ?_⟩
    change data n right = Duplex.Store.read (front next lane) n.pos
    rw [immutable, np, nd, ite_eq_right noFlush]
    by_cases capNow : cap = true
    · rw [ite_eq_left capNow, onCapture capNow]
      have real : valid = 1 := by
        change Join.captures _ _ _ _ valid = true at capNow
        simp only [Join.captures, Bool.and_eq_true, beq_iff_eq] at capNow
        exact capNow.1
      have value := Duplex.pin_word d u lane
      change Duplex.Delivery.destinationWord (Duplex.step d u).2 lane =
        (if Duplex.Ctrl.valid o lane = 1 then Duplex.Store.read (front d lane) (corePos d lane) else 0) at value
      rw [← vwire] at value
      exact dwire.trans (value.trans (ite_eq_left real))
    · obtain ⟨oldHeld, oldPos, didNotSend⟩ := onHold (Bool.eq_false_iff.mpr capNow)
      rw [ite_eq_right capNow, ite_eq_right didNotSend, oldPos]
      exact (inv.buffered oldHeld).2

end Quartet.Alignment
