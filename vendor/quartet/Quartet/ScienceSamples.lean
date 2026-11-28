import Quartet.Spec
import Duplex.SampleHistory

namespace Quartet.Science

/-- Only capture samples and the public ready bit enter the chronological science log. -/
def sampleEdge (right : Bool) (prior : Duplex.SampleHistory.Histories) (edge : Inputs × Pins) :=
  let (i,p) := edge
  let c := if right then i.right else i.left
  let bus : Duplex.Inputs := ⟨i.rst,c.in_valid,c.cut,c.a_v0,c.a_v1,c.a_m0,c.a_m1,c.a_pairs,c.a_lags,
    c.b_v0,c.b_v1,c.b_m0,c.b_m1,c.b_pairs,c.b_lags,0,0,0,0⟩
  Duplex.SampleHistory.record prior (bus, ⟨if right then p.r_ready else p.l_ready,0,0,0,0⟩)

def samplePins (edge : State → Inputs → State × Pins) (s : State) : List Inputs → List (Inputs × Pins)
  | [] => []
  | i :: tail => (i,(edge s i).2) :: samplePins edge (edge s i).1 tail

theorem samples_follow (s : State) (prior : Duplex.SampleHistory.Histories) (traffic : List Inputs) (right : Bool)
    (ok : Duplex.Phase.Invariant (sourceOf s right) prior.1 prior.2) :
    let h := (samplePins step s traffic).foldl (sampleEdge right) prior
    Duplex.Phase.Invariant (sourceOf (after s traffic) right) h.1 h.2 := by
  induction traffic generalizing s prior with
  | nil => exact ok
  | cons i tail ih =>
    let d := sourceOf s right
    let u := sideInput s i right
    have one := Duplex.SampleHistory.trace d prior [u] ok
    change Duplex.Phase.Invariant (Duplex.step d u).1
      (Duplex.SampleHistory.record prior (u,(Duplex.step d u).2)).1
      (Duplex.SampleHistory.record prior (u,(Duplex.step d u).2)).2 at one
    have same : sampleEdge right prior (i, (step s i).2) =
        Duplex.SampleHistory.record prior (u, (Duplex.step d u).2) := by cases right <;> rfl
    simp only [samplePins, after, List.foldl_cons, same]
    apply ih
    rw [side_edge]; exact one

/-- All four planes (two per recorder) count their own physically accepted ticks even
    when the independently timed recorder accepts a different acquisition history. -/
theorem all_active_bins (traffic : List Inputs) (right : Bool) (k j : Nat) (lag : k < 8) (pair : j < 16) :
    let side := sourceOf (after initial traffic) right
    let logs := (samplePins step initial traffic).foldl (sampleEdge right) ([],[])
    Photon.Science.represents (Photon.readBin (Photon.bank side.a side.a.wr_q) (16*k+j))
      (Photon.Science.pairCount k j side.a.pairs_q side.a.lags_q logs.1) ∧
    Photon.Science.represents (Photon.readBin (Photon.bank side.b side.b.wr_q) (16*k+j))
      (Photon.Science.pairCount k j side.b.pairs_q side.b.lags_q logs.2) := by
  have base : sourceOf initial right = Duplex.initial := by cases right <;> rfl
  have init : Duplex.Phase.Invariant (sourceOf initial right) [] [] := by rw [base]; exact Duplex.Phase.initial_ok
  have science := samples_follow initial ([],[]) traffic right init
  exact ⟨science.countsA.bins k j lag pair, science.countsB.bins k j lag pair⟩

end Quartet.Science
