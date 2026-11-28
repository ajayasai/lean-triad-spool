import Triad.Row

namespace Triad.Row

abbrev Node := Fin 3

/-- Single-edge observations supplied to this row after address/tag qualification. -/
structure Activity where
  issue : BitVec 3
  receipt : BitVec 3

def hit (bits : BitVec 3) (n : Node) : Prop := bits.getLsbD n.val = true

def sent (n : Node) (events : List Activity) : Prop := ∃ a ∈ events, hit a.issue n

/-- Newest edge first. An arriving receipt needs an issue in the strictly older tail. -/
def witnessed (n : Node) : List Activity → Prop
  | [] => False
  | a :: older => (hit a.receipt n ∧ sent n older) ∨ witnessed n older

structure Command where
  activity : Activity
  clear : BitVec 1
  load : BitVec 1
  incoming : Payload

def applyCommand (s : State) (c : Command) : State :=
  next s c.activity.issue c.activity.receipt c.clear c.load c.incoming

/-- Independent monitor. Replacement starts a new lifetime even for the same tag. -/
structure Lifetime where
  payload : Payload
  events : List Activity

def record (h : Lifetime) (c : Command) : Lifetime :=
  if c.load = 1 then ⟨c.incoming, []⟩ else if c.clear = 1 then ⟨zero, []⟩ else
    ⟨h.payload, c.activity :: h.events⟩

structure Represents (s : State) (h : Lifetime) : Prop where
  stored : s.payload = h.payload
  issue : ∀ n, hit s.issued n ↔ sent n h.events
  receipt : ∀ n, hit s.acked n ↔ witnessed n h.events

private theorem sent_cons (n : Node) (a : Activity) (hist : List Activity) :
    sent n (a :: hist) ↔ sent n hist ∨ hit a.issue n := by
  simp [sent, or_comm]

theorem fresh_represents (p : Payload) : Represents (fresh p) ⟨p, []⟩ := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro n <;> simp [hit, fresh, sent, witnessed]

theorem ordinary (s : State) (i r : BitVec 3) (p : Payload) (n : Node) :
    let t := next s i r 0 0 p
    t.payload = s.payload ∧
      (hit t.issued n ↔ hit s.issued n ∨ hit i n) ∧
      (hit t.acked n ↔ hit s.acked n ∨ (hit r n ∧ hit s.issued n)) := by
  simp [next, hit]

theorem advance (s : State) (h : Lifetime) (c : Command) (ok : Represents s h) :
    Represents (applyCommand s c) (record h c) := by
  by_cases load : c.load = 1
  · simpa [record, applyCommand, next, load] using fresh_represents c.incoming
  by_cases clear : c.clear = 1
  · simpa only [record, applyCommand, next, ite_eq_right load, ite_eq_left clear, initial] using fresh_represents zero
  simp only [record, applyCommand, next, clear, load, ite_false]
  refine ⟨ok.stored, ?_, ?_⟩
  · intro n
    rw [sent_cons, ← ok.issue n]
    simp [hit]
  · intro n
    rw [witnessed, ← ok.issue n, ← ok.receipt n]
    simp [hit, or_comm]

/-- After arbitrary loads, clears, physical-slot reuse, duplicate and spurious
    receipts, the actual scoreboard exactly reflects the current row lifetime. -/
theorem history (s : State) (h : Lifetime) (cmds : List Command) (ok : Represents s h) :
    Represents (cmds.foldl applyCommand s) (cmds.foldl record h) := by
  induction cmds generalizing s h with
  | nil => exact ok
  | cons c rest ih => exact ih _ _ (advance _ _ _ ok)

theorem quorum_distinct (a : BitVec 3) :
    quorum a = 1 ↔ ∃ j k : Node, j ≠ k ∧ hit a j ∧ hit a k := by
  unfold hit
  decide +revert

theorem quorum_count (a : BitVec 3) :
    quorum a = 1 ↔ 2 ≤ (List.range 3).countP a.getLsbD := by decide +revert

/-- Spell out receipt and prior issue observations in the trace, with disjoint
    temporal indices even if the node also issues on the receipt edge. -/
theorem witnessed_before (n : Node) (events : List Activity) (w : witnessed n events) :
    ∃ newer middle older : List Activity, ∃ receive send : Activity,
      events = newer ++ receive :: (middle ++ send :: older) ∧
      hit send.issue n ∧ hit receive.receipt n := by
  induction events with
  | nil => exact False.elim w
  | cons a older ih =>
    rcases w with ⟨got, b, member, issued⟩ | later
    · obtain ⟨between, before, eq⟩ := List.append_of_mem member
      exact ⟨[], between, before, a, b, by simp [eq], issued, got⟩
    · obtain ⟨newer, between, before, got, sent_, eq, hi, hr⟩ := ih later
      exact ⟨a::newer,between,before,got,sent_,by simp [eq],hi,hr⟩

/-- Every retirement vote names two distinct nodes with issue-before-receipt
    evidence on the exact still-stored row since its most recent replacement. -/
theorem quorum_evidence (s : State) (h : Lifetime) (ok : Represents s h) (v : quorum s.acked = 1) :
    s.payload = h.payload ∧ ∃ j k : Node, j ≠ k ∧ witnessed j h.events ∧ witnessed k h.events := by
  obtain ⟨j,k,ne,a,b⟩ := (quorum_distinct s.acked).mp v
  exact ⟨ok.stored,j,k,ne,(ok.receipt j).mp a,(ok.receipt k).mp b⟩

/-- Any variation on the other two node inputs leaves this node's next bits unchanged. -/
theorem node_isolation (s : State) (x y : Activity) (c l : BitVec 1) (p : Payload) (n : Node)
    (sameI : hit x.issue n ↔ hit y.issue n) (sameR : hit x.receipt n ↔ hit y.receipt n) :
    let a := next s x.issue x.receipt c l p
    let b := next s y.issue y.receipt c l p
    (hit a.issued n ↔ hit b.issued n) ∧ (hit a.acked n ↔ hit b.acked n) := by
  by_cases load : l = 1 <;> by_cases clear : c = 1 <;>
    simp only [next, load, clear, ite_true, ite_false, iff_self, and_self] <;> try trivial
  simp [hit] at sameI sameR ⊢
  simp only [sameI, sameR, iff_self, and_self]

end Triad.Row
