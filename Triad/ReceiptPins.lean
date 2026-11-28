import Triad.ReceiptTrace
import Triad.Spec
import Triad.RingProof
import Photon.Checked

namespace Triad.ReceiptHistory

open ReceiptTrace

def busSample (i : Inputs) (p : Pins) : Beat :=
  ⟨i.pick,i.take,i.ack,i.ack_slot,i.ack_tag,p.node_valid,p.node_tag,p.node_data⟩

private theorem nodes (n : Row.Node) : n = 0 ∨ n = 1 ∨ n = 2 := by decide +revert

private theorem packedValid (f : Row.Node → BitVec 1) (n : Row.Node) :
    Row.hit (f 2 ++ f 1 ++ f 0) n ↔ f n = 1 := by
  rcases nodes n with rfl|rfl|rfl <;> simp only [Row.hit] <;> bv_checked

private theorem packedTag (f : Row.Node → BitVec 16) (n : Row.Node) :
    (f 2 ++ f 1 ++ f 0).extractLsb' (16*n.val) 16 = f n := by
  rcases nodes n with rfl|rfl|rfl <;> bv_checked

private theorem packedData (f : Row.Node → BitVec 64) (n : Row.Node) :
    (f 2 ++ f 1 ++ f 0).extractLsb' (64*n.val) 64 = f n := by
  rcases nodes n with rfl|rfl|rfl <;> bv_checked

private theorem mask (f : Nat → Prop) [∀ j, Decidable (f j)] (n : Row.Node) :
    Row.hit (bits3 (fun j => if f j then 1 else 0)) n ↔ f n.val := by
  have h := packedValid (fun t => if f t.val then 1 else 0) n
  change Row.hit (bits3 (fun j => if f j then 1 else 0)) n ↔ (if f n.val then 1#1 else 0#1) = 1 at h
  rw [h]
  split <;> simp_all

private theorem singleBit (a : BitVec 3) (n : Row.Node) :
    Row.hit a n ↔ a.extractLsb' n.val 1 = 1 := by unfold Row.hit; decide +revert

theorem issue_pins (s : State) (i : Inputs) (k : BitVec 2) (n : Row.Node)
    (sent : Row.hit (routeAt s i k).issue n) :
    Wrote k (s.rows.get k).payload n (busSample i (step s i).2) := by
  let q := routeAt s i k
  have cond : Row.hit q.offer n ∧ Row.hit i.take n ∧ i.pick.extractLsb' (2*n.val) 2 = k :=
    (mask (fun j => q.offer.getLsbD j ∧ i.take.getLsbD j ∧ i.pick.extractLsb' (2*j) 2 = k) n).mp sent
  have fi := (singleBit q.offer n).mp cond.1
  have val : nodeAt s i n = (1,(s.rows.get k).payload.tag,Triad.fragment (s.rows.get k).payload n) := by
    simp only [nodeAt,nodeView,Four.get_tab,cond.2.2]
    change (q.offer.extractLsb' n.val 1, _, _) = _
    rw [fi]
    rfl
  refine ⟨cond.2.2, cond.2.1, ?_, ?_, ?_⟩
  · exact (packedValid (fun t => (nodeAt s i t).1) n).mpr (congrArg Prod.fst val)
  · exact (packedTag (fun t => (nodeAt s i t).2.1) n).trans (congrArg (fun v => v.2.1) val)
  · exact (packedData (fun t => (nodeAt s i t).2.2) n).trans (congrArg (fun v => v.2.2) val)

/-- The observed handshake exactly identifies the routed issue to this physical slot. -/
theorem accepted_iff (s : State) (i : Inputs) (k : BitVec 2) (n : Row.Node) :
    Row.hit (routeAt s i k).issue n ↔ i.pick.extractLsb' (2*n.val) 2 = k ∧
    Row.hit i.take n ∧ Row.hit (step s i).2.node_valid n := by
  constructor
  · intro issue
    obtain ⟨sel,take,valid,_,_⟩ := issue_pins s i k n issue
    exact ⟨sel,take,valid⟩
  · rintro ⟨sel,take,valid⟩
    have high := (packedValid (fun t => (nodeAt s i t).1) n).mp valid
    change (Four.tab (fun x => (routeAt s i x).offer.extractLsb' n.val 1)).get _ = 1 at high
    rw [Four.get_tab, sel] at high
    exact (mask (fun j => (routeAt s i k).offer.getLsbD j ∧ i.take.getLsbD j ∧
      i.pick.extractLsb' (2*j) 2 = k) n).mpr ⟨(singleBit _ n).mpr high, take, sel⟩

theorem receipt_pins (s : State) (i : Inputs) (k : BitVec 2) (n : Row.Node)
    (arrived : Row.hit (routeAt s i k).receipt n) :
    Received k (s.rows.get k).payload n (busSample i (step s i).2) := by
  let r := s.rows.get k
  let g := gate s i
  let enabled := g.flush = 0 ∧ s.ring.count ≤ 4 ∧ (k-s.ring.head).setWidth 3 < s.ring.count ∧ Row.quorum r.acked = 0
  have cond := (mask (fun j => enabled ∧ i.ack.getLsbD j ∧ i.ack_slot.extractLsb' (2*j) 2 = k ∧
    i.ack_tag.extractLsb' (16*j) 16 = r.payload.tag) n).mp arrived
  exact cond.2

theorem certificate_pins (s : State) (i : Inputs) (valid : (step s i).2.cv = 1) :
    let p := (step s i).2
    let r := s.rows.get s.ring.head
    (p.cert_tag,p.cert_src,p.cert_pos,p.cert_layout) = (r.payload.tag,r.payload.src,r.payload.pos,r.payload.layout) ∧
    p.cert_nodes = r.acked ∧ Row.quorum r.acked = 1 := by
  let r := s.rows.get s.ring.head
  have v : (gate s i).cv = 1 := valid
  have h := cert_fields r
  have box : certificate s i = (r.payload.tag,r.payload.src,r.payload.pos,r.payload.layout,r.acked) := by
    simpa only [certificate,certView,v,ite_true,Four.get_tab,r] using h
  have q := ((Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).2.1.mp v).2.2
  simp only [headVote,Four.get_tab] at q
  change ((certificate s i).1,(certificate s i).2.1,(certificate s i).2.2.1,(certificate s i).2.2.2.1) = _ ∧
    (certificate s i).2.2.2.2 = r.acked ∧ Row.quorum r.acked = 1
  rw [box]
  exact ⟨rfl,rfl,q⟩

end Triad.ReceiptHistory
