import Quartet.Refinement
import Quartet.Service
import Quartet.Isolation

namespace Quartet.Flow

private theorem pins (s : State) (i : Inputs) (lane : Bool) :
    Service.offered (step s i).2 lane = (gateOf s i lane).v ∧
    Service.stripe (step s i).2 lane = Codec.encode (gateOf s i lane).pair := by
  cases lane <;> exact ⟨rfl, rfl⟩

/-- An offered stripe stays valid with every encoded bit unchanged on the next
    presentation when the subscriber stalls. The next ready bit is unrestricted. -/
theorem rtl_stalled_stripe (s : State) (a b : Inputs) (lane : Bool)
    (runA : a.rst = 0) (runB : b.rst = 0)
    (retryA : rewind a lane = 0) (retryB : rewind b lane = 0)
    (stall : sinkReady a lane = 0)
    (visible : Service.offered (Net.quartet_archive s a).2 lane = 1) :
    let n := (Net.quartet_archive s a).1
    Service.offered (Net.quartet_archive n b).2 lane = 1 ∧
    Service.stripe (Net.quartet_archive n b).2 lane = Service.stripe (Net.quartet_archive s a).2 lane := by
  simp only [edge_refines] at visible ⊢
  rw [(pins s a lane).1] at visible
  simp only [gateOf, runA, retryA] at visible
  have held : joinOf (step s a).1 lane = joinOf s lane := by
    rw [join_edge]
    simp only [nextJoin, gateOf, runA, retryA]
    exact Join.stall_holds _ _ _ _ _ _ visible stall
  rw [(pins _ b lane).1, (pins _ b lane).2, (pins s a lane).2]
  simp only [gateOf, held, runA, runB, retryA, retryB]
  exact ⟨visible, rfl⟩

/-- For fixed old registers, even the selected ready bit can change without
    affecting this cycle's encoded stripe or valid. If ready also agrees, the
    selected next position agrees for arbitrary values of all remaining inputs. -/
theorem rtl_pin_dependencies (s : State) (a b : Inputs) (lane : Bool)
    (reset : a.rst = b.rst) (retry : rewind a lane = rewind b lane) :
    Service.offered (Net.quartet_archive s a).2 lane = Service.offered (Net.quartet_archive s b).2 lane ∧
    Service.stripe (Net.quartet_archive s a).2 lane = Service.stripe (Net.quartet_archive s b).2 lane ∧
    (sinkReady a lane = sinkReady b lane →
      (joinOf (Net.quartet_archive s a).1 lane).pos = (joinOf (Net.quartet_archive s b).1 lane).pos) := by
  simp only [edge_refines, (pins s a lane).1, (pins s b lane).1, (pins s a lane).2, (pins s b lane).2,
    gateOf, reset, retry]
  exact ⟨rfl, rfl, fun ready => congrArg Join.State.pos (reader_isolation s a b lane reset ready retry).1⟩

/-- Starting at a resident pair's header after any input history, the first
    130 actual public transfers are its exact packet within 132 ready credits.
    Stalls and the other subscriber's commands are unrestricted. -/
theorem rtl_fresh_delivery (history traffic : List Inputs) (lane : Bool)
    (ordinary : ∀ i ∈ traffic, i.rst = 0 ∧ rewind i lane = 0)
    (enough : 132 ≤ Service.credits lane traffic) :
    let s := (observe Net.quartet_archive initial history).1
    (joinOf s lane).pos = 0 → (∀ r, Service.resident s lane r) →
    (Service.transfers Net.quartet_archive s lane traffic).take 130 =
      Service.packet (Service.image s lane false) (Service.image s lane true) := by
  rw [final_state, machine_refines]
  dsimp only
  intro header live
  let s := after initial history
  change (joinOf s lane).pos = 0 at header
  have budget : Join.remaining (joinOf s lane) ≤ Service.credits lane traffic := by
    apply Nat.le_trans _ enough
    unfold Join.remaining
    rw [header]
    split <;> split <;> decide
  simpa [header] using Service.delivered s lane traffic (Alignment.reachable history) live ordinary budget

end Quartet.Flow
