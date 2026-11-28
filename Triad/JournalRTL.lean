import Triad.Journal
import Triad.Refinement

namespace Triad.Journal

def sideInput (s : State) (i : Inputs) (right : Bool) : List Row.Payload :=
  let cmd := coreIn s i right
  let actual := (Quartet.Net.quartet_archive (coreOf s right) cmd).2
  let source := BitVec.ofBool right
  let pos := if right then s.ring.pb else s.ring.pa
  if cmd.t1 = 1 ∧ actual.v1 = 1 then [⟨s.ring.tag,source,pos,s.ring.layout,actual.stripe1⟩] else []

/-- Log the actual archive receiver wires inside the two instantiated engines, including
    all 192 transferred bits. Only a ready/valid transfer creates an admission entry. -/
def sourceTrace (edge : State → Inputs → State × Pins) (s : State) : List Inputs → List Row.Payload
  | [] => []
  | i :: tail => (sideInput s i false ++ sideInput s i true) ++ sourceTrace edge (edge s i).1 tail

/-- A consumer needs only the public input and output pins to compute this log. -/
def readCertificates : List Inputs → List Pins → List Meta
  | i :: tail, p :: more => received p i ++ readCertificates tail more
  | _, _ => []

private theorem actual_admission (s : State) (i : Inputs) :
    admitted s i = sideInput s i false ++ sideInput s i true := by
  let g := gate s i
  have law := Ring.admission s.ring i.rst (headVote s) i.commit_ready (va s i) (vb s i)
  unfold sideInput
  simp only [Quartet.edge_refines]
  change (if g.ca = 1 ∧ va s i = 1 ∨ g.cb = 1 ∧ vb s i = 1 then [incoming s i] else []) =
    (if g.ca = 1 ∧ va s i = 1 then [⟨s.ring.tag,0,s.ring.pa,s.ring.layout,(coreRun s i false).2.stripe1⟩] else []) ++
    (if g.cb = 1 ∧ vb s i = 1 then [⟨s.ring.tag,1,s.ring.pb,s.ring.layout,(coreRun s i true).2.stripe1⟩] else [])
  by_cases a : g.ca = 1 ∧ va s i = 1
  · have b : ¬(g.cb = 1 ∧ vb s i = 1) := fun h => law.2.1 ⟨a.1,h.1⟩
    have side : s.ring.turn = 0 := law.2.2.1 a.1

    simp only [ite_eq_left (Or.inl a), ite_eq_left a, ite_eq_right b, List.append_nil,
      incoming, side, ite_eq_right (by decide : (0 : BitVec 1) ≠ 1)]
  · by_cases b : g.cb = 1 ∧ vb s i = 1
    · have side : s.ring.turn = 1 := law.2.2.2 b.1
      simp only [ite_eq_left (Or.inr b),ite_eq_right a,ite_eq_left b,List.nil_append,incoming,
        side,eq_self,ite_true]
    · have idle : ¬(g.ca = 1 ∧ va s i = 1 ∨ g.cb = 1 ∧ vb s i = 1) := fun h => h.elim a b
      simp only [ite_eq_right idle,ite_eq_right a,ite_eq_right b,List.nil_append]

private theorem observations (edge : State → Inputs → State × Pins) (s : State) (traffic : List Inputs) :
    let t := trace edge s traffic
    let o := observe edge s traffic
    t.final = o.1 ∧ t.certificates = readCertificates traffic o.2 ∧ t.accepted = sourceTrace edge s traffic := by
  induction traffic generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i tail ih =>
    cases e : edge s i with
    | mk n p =>
      obtain ⟨last, log, collect⟩ := ih n
      simp only [trace,observe,e,readCertificates,sourceTrace,last,log,collect,actual_admission,
        true_and,eq_self]

/-- Public certificate IDs and remaining queue IDs give the complete ordered sequence
    of original archive handshakes. Full-payload equality also holds before the metadata
    projection. Arbitrary off-head receipts and simultaneous full replacement are allowed. -/
theorem ordered_certificates (prefix_ traffic : List Inputs) (normal : ∀ i ∈ traffic, i.rst = 0) :
    let s := (observe Net.triad_spool initial prefix_).1
    let o := observe Net.triad_spool s traffic
    let src := sourceTrace Net.triad_spool s traffic
    let retired := (trace Net.triad_spool s traffic).retired
    retired ++ pending o.1 = pending s ++ src ∧
    readCertificates traffic o.2 ++ (pending o.1).map metadata = (pending s ++ src).map metadata := by
  rw [final_state, machine_refines]
  dsimp only
  let s := after initial prefix_
  have ok := reachable prefix_
  obtain ⟨order,records⟩ := conservation s traffic ok.legal normal
  obtain ⟨last,seen,src⟩ := observations step s traffic
  rw [last,src] at order
  refine ⟨order,?_⟩
  rw [←seen,records,←List.map_append,order]

/-- Hardware metadata at any reachable edge records unbounded admission counts
    reduced to the wire widths. Two simultaneously active slots always have distinct tags. -/
theorem rtl_generations (traffic : List Inputs) :
    let s := (observe Net.triad_spool initial traffic).1
    let t := tallyAfter initial ⟨0,0⟩ traffic
    Ring.labels s.ring t ∧
      (∀ k j : BitVec 2, k ≠ j → Ring.active s.ring k → Ring.active s.ring j → (cells s k).tag ≠ (cells s j).tag) := by
  rw [final_state]
  exact ⟨(reachable traffic).labels, fun k j d => live_tags_distinct traffic k j d⟩

private def ringInputs (s : State) : List Inputs → List (Ring.Input Unit)
  | [] => []
  | i :: tail => ⟨headVote s,i.commit_ready,va s i,vb s i,()⟩ :: ringInputs (step s i).1 tail

def credits (edge : State → Inputs → State × Pins) (s : State) : List Inputs → List (BitVec 1)
  | [] => []
  | i :: tail =>
    let issued := if (coreIn s i false).t1 = 1 then [0] else if (coreIn s i true).t1 = 1 then [1] else []
    issued ++ credits edge (edge s i).1 tail

private theorem credited (s : State) (i : Inputs) :
    (if (coreIn s i false).t1 = 1 then [(0 : BitVec 1)] else if (coreIn s i true).t1 = 1 then [1] else []) =
    (if (gate s i).ca = 1 ∨ (gate s i).cb = 1 then [s.ring.turn] else []) := by
  let g := gate s i
  change (if g.ca = 1 then [0] else if g.cb = 1 then [1] else []) =
    (if g.ca = 1 ∨ g.cb = 1 then [s.ring.turn] else [])
  have h := Ring.admission s.ring i.rst (headVote s) i.commit_ready (va s i) (vb s i)
  by_cases a : g.ca = 1
  · rw [ite_eq_left a,ite_eq_left (Or.inl a),h.2.2.1 a]
  · rw [ite_eq_right a]
    by_cases b : g.cb = 1
    · rw [ite_eq_left b,ite_eq_left (Or.inr b),h.2.2.2 b]
    · have idle : ¬(g.ca=1 ∨ g.cb=1) := fun x => x.elim a b
      rw [ite_eq_right b,ite_eq_right idle]

private theorem project_credits (s : State) (c : BitVec 2 → Unit) (traffic : List Inputs)
    (normal : ∀ i ∈ traffic, i.rst = 0) :
    (Ring.run s.ring c (ringInputs s traffic)).grants = credits step s traffic := by
  induction traffic generalizing s c with
  | nil => rfl
  | cons i tail ih =>
    let g := gate s i
    have same : Ring.gate s.ring 0 (headVote s) i.commit_ready = g := by
      simp only [g,gate, (normal i (by simp))]
    have subsequent := ih (step s i).1 (Ring.write c g (push s i) ()) (fun x hx => normal x (List.mem_cons_of_mem _ hx))
    simp only [ringInputs,Ring.run,credits,same,credited]
    exact congrArg (fun x => (if g.ca=1 ∨ g.cb=1 then [s.ring.turn] else []) ++ x) subsequent

/-- The credit wires actually delivered to the two acquisition engines alternate.
    This applies across any number of no-capacity stalls and invalid source offers. -/
theorem rtl_fairness (prefix_ traffic : List Inputs) (normal : ∀ i ∈ traffic, i.rst = 0) :
    let s := (observe Net.triad_spool initial prefix_).1
    let seq := credits Net.triad_spool s traffic
    seq = Ring.alternating s.ring.turn seq.length := by
  rw [final_state, machine_refines]
  let s := after initial prefix_
  have ok := reachable prefix_
  have fair := Ring.fairness s.ring (fun _ => ()) (ringInputs s traffic) ok.legal
  dsimp only at fair
  rw [project_credits s _ traffic normal] at fair
  exact fair

end Triad.Journal
