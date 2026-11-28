import Quartet.Alignment
import Duplex.ScienceDelivery

namespace Quartet.Science

/-- The actual ready and retry commands seen by the selected recorder depend on the joins. -/
def project (s : State) : List Inputs → Bool → List Duplex.Inputs
  | [], _ => []
  | i :: rest, right => sideInput s i right :: project (step s i).1 rest right

theorem projected_after (s : State) (traffic : List Inputs) (right : Bool) :
    Duplex.after (sourceOf s right) (project s traffic right) = sourceOf (after s traffic) right := by
  induction traffic generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [after, project, Duplex.after]
    rw [← ih (step s i).1, side_edge]; rfl

/-- Each journal entry captures the full 8,320-bit image from both recorders on a public trailer. -/
def committed (s : State) (i : Inputs) (lane : Bool) :=
  if (gateOf s i lane).send = 1 ∧ (joinOf s lane).pos = 129 then
    [(Alignment.front s.left lane, Alignment.front s.right lane)] else []

def completed (s : State) (lane : Bool) : List Inputs → List (Duplex.Store.Image × Duplex.Store.Image)
  | [] => []
  | i :: rest => committed s i lane ++ completed (step s i).1 lane rest

def half (right : Bool) (p : Duplex.Store.Image × Duplex.Store.Image) := if right then p.2 else p.1

theorem retired_edge (s : State) (i : Inputs) (lane right : Bool) (ok : Alignment.Invariant s) (run : i.rst=0) :
    Duplex.retired (sourceOf s right) (sideInput s i right) lane = (committed s i lane).map (half right) := by
  have h := Alignment.joint_retirement s i lane right ok run
  unfold Duplex.retired Duplex.Ctrl.marks
  by_cases fire : (gateOf s i lane).send = 1 ∧ (joinOf s lane).pos = 129
  · rw [ite_eq_left (h.mpr fire), committed, ite_eq_left fire]
    cases right <;> rfl
  · simp only [ite_eq_right (fun x => fire (h.mp x)), committed, ite_eq_right fire, List.map_nil]

theorem retired_history (s : State) (lane right : Bool) (traffic : List Inputs) (ok : Alignment.Invariant s)
    (active : ∀ i ∈ traffic, i.rst=0) :
    (Duplex.ScienceDelivery.record (sourceOf s right) lane (project s traffic right)).1 =
      (completed s lane traffic).map (half right) := by
  induction traffic generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [project, Duplex.ScienceDelivery.record, completed, List.map_append]
    rw [retired_edge s i lane right ok (active i (by simp))]
    have tail := ih (step s i).1 (Alignment.advance s i ok) (fun j hj => active j (List.mem_cons_of_mem _ hj))
    rw [side_edge] at tail
    exact congrArg (fun t => (committed s i lane).map (half right) ++ t) tail

private theorem projected_run (s : State) (traffic : List Inputs) (right : Bool)
    (h : ∀ i ∈ traffic, i.rst=0) : ∀ u ∈ project s traffic right, u.rst=0 := by
  induction traffic generalizing s with
  | nil => simp [project]
  | cons i rest ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|tail
    · exact h i (by simp)
    · exact ih (step s i).1 (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ tail

/-- For each subscriber the two component sequences of its one public completion journal
    are exactly the independently sealed scientific image sequences in order, after retaining
    what is still pending. Resets are permitted in the prefix; retries and arbitrary source
    skew are permitted throughout the observed interval. -/
theorem sealed_to_joined (prefix_ traffic : List Inputs) (lane right : Bool)
    (active : ∀ i ∈ traffic, i.rst = 0) :
    let s := after initial prefix_
    let sideTraffic := project s traffic right
    (completed s lane traffic).map (half right) ++
      Duplex.ScienceDelivery.outstanding (sourceOf (after s traffic) right) lane =
      Duplex.ScienceDelivery.outstanding (sourceOf s right) lane ++
      (Duplex.ScienceDelivery.record (sourceOf s right) lane sideTraffic).2 := by
  let s := after initial prefix_
  have start : Duplex.after Duplex.initial (project initial prefix_ right) = sourceOf s right := by
    have h := projected_after initial prefix_ right
    have base : sourceOf initial right = Duplex.initial := by cases right <;> rfl
    rwa [base] at h
  have history := Duplex.ScienceDelivery.sealed_to_subscriber (project initial prefix_ right) (project s traffic right)
    lane (projected_run s traffic right active)
  dsimp only at history
  rw [start, projected_after, retired_history s lane right traffic (Alignment.reachable prefix_) active] at history
  exact history

end Quartet.Science
