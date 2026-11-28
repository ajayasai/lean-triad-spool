import Triad.Spec
import Triad.RingLabels

namespace Triad.Journal

def cells (s : State) (k : BitVec 2) := (s.rows.get k).payload
def pending (s : State) := Ring.queue s.ring (cells s)
def headRow (s : State) := s.rows.get s.ring.head
def quorumHead (s : State) := Row.quorum (headRow s).acked
def va (s : State) (i : Inputs) := (coreRun s i false).2.v1
def vb (s : State) (i : Inputs) := (coreRun s i true).2.v1

abbrev Meta := BitVec 16 × BitVec 1 × BitVec 8 × BitVec 2

def metadata (p : Row.Payload) : Meta := (p.tag, p.src, p.pos, p.layout)
def certMeta (p : Pins) : Meta := (p.cert_tag,p.cert_src,p.cert_pos,p.cert_layout)

/-- Ingress monitor sampled at the two original archive valid/ready handshakes. -/
def admitted (s : State) (i : Inputs) : List Row.Payload :=
  if (gate s i).ca = 1 ∧ va s i = 1 ∨ (gate s i).cb = 1 ∧ vb s i = 1 then [incoming s i] else []

/-- The receiver samples the four public identification fields on the commit handshake. -/
def received (p : Pins) (i : Inputs) : List Meta :=
  if p.cv = 1 ∧ i.commit_ready = 1 then [certMeta p] else []

/-- The payload journal names the physical row whose certificate was transferred. -/
def delivered (s : State) (p : Pins) (i : Inputs) : List Row.Payload :=
  if p.cv = 1 ∧ i.commit_ready = 1 then [(headRow s).payload] else []

structure Log where
  final : State
  accepted : List Row.Payload
  retired : List Row.Payload
  certificates : List Meta

def trace (edge : State → Inputs → State × Pins) (s : State) : List Inputs → Log
  | [] => ⟨s,[],[],[]⟩
  | i :: rest =>
    let (n,p) := edge s i
    let t := trace edge n rest
    {t with accepted := admitted s i ++ t.accepted, retired := delivered s p i ++ t.retired,
            certificates := received p i ++ t.certificates}

private theorem gate_run (s : State) (i : Inputs) (rst : i.rst = 0) :
    gate s i = Ring.gate s.ring 0 (headVote s) i.commit_ready := by simp only [gate,rst]

private theorem running (s : State) (i : Inputs) (rst : i.rst = 0) (legal : s.ring.count ≤ 4) :
    (gate s i).flush ≠ 1 := by
  rw [gate_run s i rst]
  intro h
  rcases (Ring.gate_law s.ring 0 (headVote s) i.commit_ready).1.mp h with h|h
  · contradiction
  · bv_checked

private theorem guard_test (p : Prop) [Decidable p] : ((if p then 1 else 0 : BitVec 1) = 1) ↔ p := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun x => absurd x (by decide),fun x => absurd x h⟩

theorem route_controls (s : State) (i : Inputs) (k : BitVec 2) :
    ((routeAt s i k).load = 1 ↔ push s i = 1 ∧ (gate s i).tail = k) ∧
    ((routeAt s i k).clear = 1 ↔ (gate s i).flush = 1 ∨ ((gate s i).pop = 1 ∧ s.ring.head = k)) :=
  ⟨guard_test _,guard_test _⟩

theorem physical_write (s : State) (i : Inputs) (k : BitVec 2) (rst : i.rst = 0) (legal : s.ring.count ≤ 4)
    (live : Ring.active (step s i).1.ring k) :
    cells (step s i).1 k = Ring.write (cells s) (gate s i) (push s i) (incoming s i) k := by
  let r := routeAt s i k
  let g := gate s i
  obtain ⟨ld,cl⟩ := route_controls s i k
  change (r.load = 1 ↔ push s i = 1 ∧ g.tail = k) at ld
  change (r.clear = 1 ↔ g.flush = 1 ∨ (g.pop = 1 ∧ s.ring.head = k)) at cl
  change ((step s i).1.rows.get k).payload = _
  rw [row_edge]
  change (Row.next (s.rows.get k) r.issue r.receipt r.clear r.load (incoming s i)).payload =
    (if push s i = 1 ∧ k = g.tail then incoming s i else cells s k)
  by_cases load : push s i = 1 ∧ k = g.tail
  · rw [ite_eq_left load]
    simp only [Row.next, ite_eq_left (ld.mpr ⟨load.1,load.2.symm⟩), Row.fresh]
  · have keep := Ring.retained s.ring (headVote s) i.commit_ready (va s i) (vb s i) k legal
    dsimp only at keep
    rw [←gate_run s i rst] at keep
    have stay := (keep live load).2
    have nl : r.load ≠ 1 := fun h => load ⟨(ld.mp h).1,(ld.mp h).2.symm⟩
    have nc : r.clear ≠ 1 := fun h => (cl.mp h).elim (running s i rst legal)
      (fun z => stay ⟨z.1,z.2.symm⟩)
    simp only [Row.next, ite_eq_right nl, ite_eq_right nc, ite_eq_right load]
    rfl

private theorem remark {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · rw [ite_eq_left hp,ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp,ite_eq_right (fun x => hp (h.mpr x))]

private theorem accepted_mark (s : State) (i : Inputs) :
    admitted s i = Ring.marks (push s i) (incoming s i) := by
  have law := (Ring.admission s.ring i.rst (headVote s) i.commit_ready (va s i) (vb s i)).1
  change push s i = 1 ↔ _ at law
  unfold admitted Ring.marks
  exact remark law.symm _ _

private theorem retirement (s : State) (i : Inputs) :
    (step s i).2.cv = 1 ∧ i.commit_ready = 1 ↔ (gate s i).pop = 1 :=
  (Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).2.2.1.symm

private theorem retire_mark (s : State) (i : Inputs) :
    delivered s (step s i).2 i = Ring.marks (gate s i).pop ((headRow s).payload) := by
  unfold delivered Ring.marks
  exact remark (retirement s i) _ _

private theorem public_id (s : State) (i : Inputs) (v : (gate s i).cv = 1) :
    certMeta (step s i).2 = metadata (headRow s).payload := by
  let row := headRow s
  have c : certificate s i = (row.payload.tag,row.payload.src,row.payload.pos,row.payload.layout,row.acked) := by
    simp only [certificate, certView, ite_eq_left v, Four.get_tab]
    exact cert_fields row
  change ((certificate s i).1,(certificate s i).2.1,(certificate s i).2.2.1,(certificate s i).2.2.2.1) = _
  rw [c]
  rfl

private theorem public_edge (s : State) (i : Inputs) :
    received (step s i).2 i = (delivered s (step s i).2 i).map metadata := by
  by_cases h : (step s i).2.cv = 1 ∧ i.commit_ready = 1
  · simp only [received, delivered, ite_eq_left h, List.map_cons, List.map_nil, public_id s i h.1]
  · simp only [received, delivered, ite_eq_right h, List.map_nil]

theorem queue_edge (s : State) (i : Inputs) (legal : s.ring.count ≤ 4) (rst : i.rst = 0) :
    delivered s (step s i).2 i ++ pending (step s i).1 = pending s ++ admitted s i := by
  have h := Ring.fifo_edge s.ring (headVote s) i.commit_ready (va s i) (vb s i) (cells s) (incoming s i) legal
  dsimp only at h
  rw [←gate_run s i rst] at h
  rw [accepted_mark, retire_mark]
  unfold pending
  rw [Ring.queue_congr _ _ _ (physical_write s i · rst legal)]
  exact h

theorem count_after_edge (s : State) (i : Inputs) : (step s i).1.ring.count ≤ 4 :=
  Ring.count_safe s.ring i.rst (headVote s) i.commit_ready (va s i) (vb s i)

theorem conservation (s : State) (traffic : List Inputs) (legal : s.ring.count ≤ 4)
    (normal : ∀ i ∈ traffic, i.rst = 0) :
    let t := trace step s traffic
    t.retired ++ pending t.final = pending s ++ t.accepted ∧
    t.certificates = t.retired.map metadata := by
  induction traffic generalizing s with
  | nil => simp [trace]
  | cons i tail ih =>
    let n := (step s i).1
    let p := (step s i).2
    let t := trace step n tail
    obtain ⟨order,cert⟩ := ih n (count_after_edge s i) (fun x hx => normal x (List.mem_cons_of_mem _ hx))
    have edge := queue_edge s i legal (normal i (by simp))
    change (delivered s p i ++ t.retired) ++ pending t.final = pending s ++ (admitted s i ++ t.accepted) ∧
      received p i ++ t.certificates = (delivered s p i ++ t.retired).map metadata
    constructor
    · rw [List.append_assoc,show t.retired ++ pending t.final = pending n ++ t.accepted from order,
        ← List.append_assoc,show delivered s p i ++ pending n = pending s ++ admitted s i from edge,
        List.append_assoc]
    · rw [List.map_append,show received p i = (delivered s p i).map metadata from public_edge s i,cert]

structure Invariant (s : State) (t : Ring.Tally) : Prop where
  legal : s.ring.count ≤ 4
  labels : Ring.labels s.ring t
  generations : ∀ k, Ring.active s.ring k → (cells s k).tag = Ring.expectedTag s.ring k

theorem initial_ok : Invariant initial ⟨0,0⟩ := by
  refine ⟨by decide,Ring.initial_labels,?_⟩
  intro k h
  exact False.elim ((by decide : ∀ j : BitVec 2, ¬Ring.active Ring.initial j) k h)

def tallyEdge (s : State) (i : Inputs) (t : Ring.Tally) : Ring.Tally :=
  if i.rst = 1 then ⟨0,0⟩ else Ring.updateTally t (gate s i) (va s i) (vb s i)

theorem invariant_edge (s : State) (i : Inputs) (t : Ring.Tally) (before : Invariant s t) :
    Invariant (step s i).1 (tallyEdge s i t) := by
  by_cases reset : i.rst = 1
  · have law := Ring.clears s.ring i.rst (headVote s) i.commit_ready (va s i) (vb s i) (Or.inl reset)
    have eq : (step s i).1.ring = Ring.initial := law.2.2.2.2.2.2
    refine ⟨count_after_edge s i,?_,?_⟩
    · rw [eq,tallyEdge,ite_eq_left reset]; exact Ring.initial_labels
    · intro k hk
      rw [eq] at hk
      exact False.elim ((by decide : ∀ j : BitVec 2, ¬Ring.active Ring.initial j) k hk)
  · have rst := (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ reset
    have gl := gate_run s i rst
    have advance := Ring.labels_next s.ring t (headVote s) i.commit_ready (va s i) (vb s i) before.legal before.labels
    dsimp only at advance
    rw [←gl] at advance
    refine ⟨count_after_edge s i,?_,?_⟩
    · rw [tallyEdge,ite_eq_right reset]; exact advance
    · intro k live
      have motion := Ring.tag_motion s.ring (headVote s) i.commit_ready (va s i) (vb s i) k before.legal
      dsimp only at motion
      rw [←gl] at motion
      have moved := motion live
      change Ring.expectedTag (step s i).1.ring k =
        (if push s i = 1 ∧ k = (gate s i).tail then s.ring.tag else Ring.expectedTag s.ring k) at moved
      rw [physical_write s i k rst before.legal live,moved]
      by_cases load : push s i = 1 ∧ k = (gate s i).tail
      · simp only [Ring.write, ite_eq_left load]; rfl
      · simp only [Ring.write, ite_eq_right load]
        have keep := Ring.retained s.ring (headVote s) i.commit_ready (va s i) (vb s i) k before.legal
        dsimp only at keep
        rw [←gl] at keep
        exact before.generations k (keep live load).1

def tallyAfter (s : State) (t : Ring.Tally) : List Inputs → Ring.Tally
  | [] => t
  | i :: tail => tallyAfter (step s i).1 (tallyEdge s i t) tail

theorem invariant_after (s : State) (t : Ring.Tally) (traffic : List Inputs) (ok : Invariant s t) :
    Invariant (after s traffic) (tallyAfter s t traffic) := by
  induction traffic generalizing s t with
  | nil => exact ok
  | cons i tail ih => exact ih _ _ (invariant_edge s i t ok)

theorem reachable (traffic : List Inputs) :
    Invariant (after initial traffic) (tallyAfter initial ⟨0,0⟩ traffic) := invariant_after _ _ _ initial_ok

theorem live_tags_distinct (traffic : List Inputs) (k j : BitVec 2) (diff : k ≠ j) :
    let s := after initial traffic
    Ring.active s.ring k → Ring.active s.ring j → (cells s k).tag ≠ (cells s j).tag := by
  let s := after initial traffic
  have ok := reachable traffic
  dsimp only
  intro hk hj
  rw [ok.generations k hk, ok.generations j hj]
  exact Ring.distinct_tag s.ring k j hk hj diff

end Triad.Journal
