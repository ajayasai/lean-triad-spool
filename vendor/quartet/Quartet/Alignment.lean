import Quartet.AlignmentSide
import Quartet.Spec
import Quartet.JoinProof
import Duplex.Refinement

namespace Quartet.Alignment

structure Invariant (s : State) : Prop where
  bound : ∀ lane, (joinOf s lane).pos ≤ 129
  side : ∀ lane right, Side (joinOf s lane) (sourceOf s right) lane right

theorem initial_ok : Invariant initial := by
  refine ⟨?_, ?_⟩
  · intro lane; cases lane <;> decide
  · intro lane right; cases lane <;> cases right <;> exact side_initial _ _

private theorem connected (s : State) (i : Inputs) (lane right : Bool) (ok : Invariant s) (run : i.rst = 0) :
    (Duplex.Ctrl.retire (Duplex.outcome (sourceOf s right) (sideInput s i right)) lane = 1 ↔
      (gateOf s i lane).send = 1 ∧ (joinOf s lane).pos = 129) ∧
    (nextJoin s i lane).pos ≤ 129 ∧
    Side (nextJoin s i lane) (sideRun s i right).1 lane right := by
  let j := joinOf s lane
  let l := (sideRun s i false).2
  let r := (sideRun s i true).2
  let d := sourceOf s right
  let u := sideInput s i right
  have gateEq : Join.gate j 0 (rewind i lane) (sinkReady i lane) = gateOf s i lane := by
    simp only [gateOf, run, j]
  have rs : Duplex.Ctrl.retryIn (Duplex.command d u) lane = (gateOf s i lane).flush := by cases lane <;> rfl
  have rd : Duplex.Ctrl.readyIn (Duplex.command d u) lane = ready (gateOf s i lane) right := by cases lane <;> rfl
  have v : (if right then validPin r lane else validPin l lane) = Duplex.Ctrl.valid (Duplex.outcome d u) lane := by
    cases right <;> cases lane <;> rfl
  have w : (if right then wordPin r lane else wordPin l lane) = Duplex.Delivery.destinationWord (Duplex.step d u).2 lane := by
    cases right <;> cases lane <;> rfl
  have law := side_step j d u lane right (rewind i lane) (sinkReady i lane)
    (validPin l lane) (validPin r lane) (wordPin l lane) (wordPin r lane)
    (ok.bound lane) (ok.side lane right) run (gateEq ▸ rs) (gateEq ▸ rd) v w
  dsimp only at law
  rw [gateEq] at law
  exact law

/-- Release of the complete packet in either underlying recorder is exactly the
    subscriber's public transfer at word 129. No speculative prefetch retires a frame. -/
theorem joint_retirement (s : State) (i : Inputs) (lane right : Bool) (ok : Invariant s) (run : i.rst = 0) :
    Duplex.Ctrl.retire (Duplex.outcome (sourceOf s right) (sideInput s i right)) lane = 1 ↔
    (gateOf s i lane).send = 1 ∧ (joinOf s lane).pos = 129 := (connected s i lane right ok run).1

theorem advance (s : State) (i : Inputs) (ok : Invariant s) : Invariant (step s i).1 := by
  refine ⟨?_,?_⟩
  · intro lane
    rw [join_edge]
    exact Join.legal_after_edge _ _ _ _ _ _ _ _
  · intro lane right
    rw [join_edge, side_edge]
    by_cases reset : i.rst = 1
    · have src : sideRun s i right = (Duplex.initial, ⟨0,0,0,0,0⟩) := by
        rw [sideRun, ← Duplex.edge_refines]
        exact Duplex.reset_edge _ _ reset
      have flushed : nextJoin s i lane = Join.initial :=
        (Join.clears (joinOf s lane) i.rst (rewind i lane) (sinkReady i lane) _ _ _ _ (Or.inl reset)).2.2.2.2
      rw [src,flushed]; exact side_initial lane right
    · exact (connected s i lane right ok ((by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ reset)).2.2

theorem after_ok (s : State) (traffic : List Inputs) (ok : Invariant s) : Invariant (after s traffic) := by
  induction traffic generalizing s with
  | nil => exact ok
  | cons i rest ih => exact ih _ (advance s i ok)

theorem reachable (traffic : List Inputs) : Invariant (after initial traffic) := after_ok initial traffic initial_ok

/-- One complete word of each original oldest packet at the very same public index. -/
def referencePair (s : State) (lane : Bool) :=
  Duplex.Store.read (front s.left lane) (joinOf s lane).pos ++
  Duplex.Store.read (front s.right lane) (joinOf s lane).pos

theorem exact_pair (s : State) (i : Inputs) (lane : Bool) (ok : Invariant s)
    (offered : (gateOf s i lane).v = 1) :
    hot s.left lane = 1 ∧ hot s.right lane = 1 ∧ (gateOf s i lane).pair = referencePair s lane := by
  obtain ⟨_, full, _, packed⟩ := Join.public_gate (joinOf s lane) i.rst (rewind i lane) (sinkReady i lane)
  obtain ⟨_, lhs,rhs⟩ := full.mp offered
  obtain ⟨lh,ld⟩ := (ok.side lane false).buffered lhs
  obtain ⟨rh,rd⟩ := (ok.side lane true).buffered rhs
  refine ⟨lh,rh,?_⟩
  change (gateOf s i lane).pair = (if (gateOf s i lane).v = 1 then _ else _) at packed
  rw [packed, ite_eq_left offered]
  change (joinOf s lane).dl = _ at ld
  change (joinOf s lane).dr = _ at rd
  rw [ld,rd]
  rfl

end Quartet.Alignment
