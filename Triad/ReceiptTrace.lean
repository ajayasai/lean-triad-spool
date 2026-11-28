import Triad.RowProof
import Triad.Dispersion

namespace Triad.ReceiptTrace

/-- Physical request, write and acknowledgement wires sampled before one clock edge. -/
structure Beat where
  pick : BitVec 6
  take : BitVec 3
  ack : BitVec 3
  ackSlot : BitVec 6
  ackTag : BitVec 48
  valid : BitVec 3
  tag : BitVec 48
  data : BitVec 192

def fragment (p : Row.Payload) (n : Row.Node) : BitVec 64 :=
  let v := Dispersion.scatter p.layout p.stripe
  if n.val = 0 then v.1 else if n.val = 1 then v.2.1 else v.2.2

/-- A node selected this very slot and accepted the tagged, rotated 64-bit fragment. -/
def Wrote (k : BitVec 2) (p : Row.Payload) (n : Row.Node) (b : Beat) : Prop :=
  b.pick.extractLsb' (2*n.val) 2 = k ∧ Row.hit b.take n ∧ Row.hit b.valid n ∧
  b.tag.extractLsb' (16*n.val) 16 = p.tag ∧ b.data.extractLsb' (64*n.val) 64 = fragment p n

def Received (k : BitVec 2) (p : Row.Payload) (n : Row.Node) (b : Beat) : Prop :=
  Row.hit b.ack n ∧ b.ackSlot.extractLsb' (2*n.val) 2 = k ∧
  b.ackTag.extractLsb' (16*n.val) 16 = p.tag

/-- Newest sample first. The tail in the receipt clause consists only of earlier edges. -/
def Confirmed (k : BitVec 2) (p : Row.Payload) (n : Row.Node) : List Beat → Prop
  | [] => False
  | b :: earlier => (Received k p n b ∧ ∃ w ∈ earlier, Wrote k p n w) ∨ Confirmed k p n earlier

/-- Only the samples since the last load or clear of this physical slot are retained. -/
structure Journal where
  payload : Row.Payload
  samples : List Beat

def record (h : Journal) (p : Row.Payload) (clear load : BitVec 1) (b : Beat) : Journal :=
  if load = 1 then ⟨p, []⟩ else if clear = 1 then ⟨Row.zero, []⟩ else ⟨h.payload, b::h.samples⟩

structure Sound (k : BitVec 2) (s : Row.State) (h : Journal) : Prop where
  stored : s.payload = h.payload
  issued : ∀ n, Row.hit s.issued n → ∃ w ∈ h.samples, Wrote k h.payload n w
  confirmed : ∀ n, Row.hit s.acked n → Confirmed k h.payload n h.samples

theorem fresh (k : BitVec 2) (p : Row.Payload) : Sound k (Row.fresh p) ⟨p, []⟩ := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro n bad <;> simp [Row.fresh, Row.hit] at bad

theorem advance (k : BitVec 2) (s : Row.State) (h : Journal) (p : Row.Payload)
    (i r : BitVec 3) (clear load : BitVec 1) (b : Beat) (ok : Sound k s h)
    (writePins : ∀ n, Row.hit i n → Wrote k s.payload n b)
    (receiptPins : ∀ n, Row.hit r n → Received k s.payload n b) :
    Sound k (Row.next s i r clear load p) (record h p clear load b) := by
  by_cases load_ : load = 1
  · simpa only [Row.next, record, ite_eq_left load_] using fresh k p
  by_cases clear_ : clear = 1
  · simpa only [Row.next, record, ite_eq_right load_, ite_eq_left clear_, Row.initial] using fresh k Row.zero
  simp only [Row.next, record, ite_eq_right load_, ite_eq_right clear_]
  rw [ok.stored] at writePins receiptPins
  refine ⟨ok.stored, ?_, ?_⟩
  · intro n flag
    rcases ((Row.ordinary s i r p n).2.1.mp flag) with old | arrived
    · obtain ⟨prior,inHistory,evidence⟩ := ok.issued n old
      exact ⟨prior, List.mem_cons_of_mem _ inHistory, evidence⟩
    · exact ⟨b, List.mem_cons_self, writePins n arrived⟩
  · intro n flag
    rcases ((Row.ordinary s i r p n).2.2.mp flag) with old | ⟨arrived, wasIssued⟩
    · exact Or.inr (ok.confirmed n old)
    · exact Or.inl ⟨receiptPins n arrived, ok.issued n wasIssued⟩

theorem trace_order {k : BitVec 2} {p : Row.Payload} {n : Row.Node} {events : List Beat}
    (proof : Confirmed k p n events) :
    ∃ newer middle older : List Beat, ∃ receipt write : Beat,
      events = newer ++ receipt :: (middle ++ write :: older) ∧
      Wrote k p n write ∧ Received k p n receipt := by
  induction events with
  | nil => exact False.elim proof
  | cons event past ih =>
    rcases proof with ⟨received, other, member, wrote⟩ | prior
    · obtain ⟨between,before,eq⟩ := List.append_of_mem member
      exact ⟨[],between,before,event,other,by simp [eq],wrote,received⟩
    · obtain ⟨after_,between,before,r,w,eq,wr,rr⟩ := ih prior
      exact ⟨event :: after_,between,before,r,w,by simp [eq],wr,rr⟩

end Triad.ReceiptTrace
