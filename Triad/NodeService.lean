import Triad.ReceiptPins
import Triad.Refinement

namespace Triad.NodeService

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def selected (i : Inputs) (k : BitVec 2) (n : Row.Node) :=
  i.pick.extractLsb' (2*n.val) 2 = k ∧ Row.hit i.take n

def returned (i : Inputs) (k : BitVec 2) (tag : BitVec 16) (n : Row.Node) :=
  Row.hit i.ack n ∧ i.ack_slot.extractLsb' (2*n.val) 2 = k ∧ i.ack_tag.extractLsb' (16*n.val) 16 = tag

private theorem holding (s : Ring.State) (va vb q : BitVec 1) (legal : s.count ≤ 4) (live : s.count ≠ 0) :
    let g := Ring.gate s 0 q 0
    let next := Ring.next s g va vb
    g.flush = 0 ∧ g.pop = 0 ∧ ¬(Ring.put g va vb = 1 ∧ g.tail = s.head) ∧
      next.head = s.head ∧ next.count ≤ 4 ∧ next.count ≠ 0 := by
  simp only [Ring.gate,Ring.next,Ring.put,Ring.initial] at *
  bv_checked

private theorem record_step (r : Row.State) (p : Row.Payload) (k : BitVec 2) (count : BitVec 3)
    (tail : BitVec 2) (push : BitVec 1) (i : Inputs) (n : Row.Node) (legal : count ≤ 4) (live : count ≠ 0)
    (same : ¬(push = 1 ∧ tail = k)) :
    let g := route k k count (Row.quorum r.acked) r.issued r.payload.tag 0 0 tail push i.pick i.take i.ack i.ack_slot i.ack_tag
    let t := Row.next r g.issue g.receipt g.clear g.load p
    t.payload = r.payload ∧
    (selected i k n → Row.quorum t.acked = 1 ∨ Row.hit t.issued n) ∧
    (Row.hit r.issued n → returned i k r.payload.tag n → Row.quorum t.acked = 1 ∨ Row.hit t.acked n) ∧
    (Row.quorum r.acked = 1 → Row.quorum t.acked = 1) := by
  dsimp only
  simp only [route, ite_eq_right same, Row.next]
  rcases (by decide : ∀ j : Row.Node, j=0 ∨ j=1 ∨ j=2) n with rfl|rfl|rfl <;>
    simp only [bits3, Row.hit,selected,returned,Row.quorum] at * <;> bv_checked

private theorem advance (s : State) (i : Inputs) (k : BitVec 2) (n : Row.Node) (atHead : s.ring.head = k)
    (legal : s.ring.count ≤ 4) (live : s.ring.count ≠ 0) (run : i.rst = 0) (wait_ : i.commit_ready = 0) :
    let t := (step s i).1
    let old := s.rows.get k
    let new := t.rows.get k
    t.ring.head = k ∧ t.ring.count ≤ 4 ∧ t.ring.count ≠ 0 ∧ new.payload = old.payload ∧
    (selected i k n → Row.quorum new.acked = 1 ∨ Row.hit new.issued n) ∧
    (Row.hit old.issued n → returned i k old.payload.tag n → Row.quorum new.acked = 1 ∨ Row.hit new.acked n) ∧
    (Row.quorum old.acked = 1 → Row.quorum new.acked = 1) := by
  subst k
  let g := gate s i
  let va := (coreRun s i false).2.v1
  let vb := (coreRun s i true).2.v1
  have hold := holding s.ring va vb (headVote s) legal live
  have gateEq : Ring.gate s.ring 0 (headVote s) 0 = g := by simp only [g,gate,run,wait_]
  dsimp only at hold
  rw [gateEq] at hold
  obtain ⟨flush,pop,same,head,cap,nonempty⟩ := hold
  refine ⟨head,cap,nonempty,?_⟩
  rw [row_edge]
  let k := s.ring.head
  let r := s.rows.get k
  let route_ := route k k s.ring.count (Row.quorum r.acked) r.issued r.payload.tag
      0 0 g.tail (push s i) i.pick i.take i.ack i.ack_slot i.ack_tag
  have routeEq : routeAt s i k = route_ := by
    change route k k _ _ _ _ g.flush g.pop _ _ _ _ _ _ _ = _
    rw [flush,pop]
  rw [routeEq]
  exact record_step r _ k s.ring.count _ _ i n legal live same

/-- Two distinct cooperating nodes suffice in two edges for a nonempty legal head:
    first select and accept any still-unissued writes, then return the tag and slot.
    The head may already have a quorum. A third node can act freely. -/
theorem rtl_two_edge_quorum (s : State) (a b c : Inputs) (j n : Row.Node) (distinct : j ≠ n)
    (legal : s.ring.count ≤ 4) (nonempty : s.ring.count ≠ 0)
    (ra : a.rst=0) (rb : b.rst=0) (rc : c.rst=0)
    (wa : a.commit_ready=0) (wb : b.commit_ready=0)
    (firstJ : selected a s.ring.head j) (firstN : selected a s.ring.head n)
    (secondJ : returned b s.ring.head (s.rows.get s.ring.head).payload.tag j)
    (secondN : returned b s.ring.head (s.rows.get s.ring.head).payload.tag n) :
    let t := (Net.triad_spool s a).1
    let u := (Net.triad_spool t b).1
    let out := (Net.triad_spool u c).2
    out.cv = 1 ∧ (out.cert_tag,out.cert_src,out.cert_pos,out.cert_layout) =
      let row := (s.rows.get s.ring.head).payload
      (row.tag,row.src,row.pos,row.layout) := by
  simp only [edge_refines]
  let t := (step s a).1
  let u := (step t b).1
  let k := s.ring.head
  have one (node : Row.Node) := advance s a k node rfl legal nonempty ra wa
  obtain ⟨th,tlive,tne,p1,_,_,_⟩ := one j
  have two (node : Row.Node) := advance t b k node th tlive tne rb wb
  obtain ⟨uh,ulive,une,p2,_,_,carry⟩ := two j
  change (t.rows.get k).payload = (s.rows.get k).payload at p1
  change (u.rows.get k).payload = (t.rows.get k).payload at p2
  have voted : Row.quorum (u.rows.get k).acked = 1 := by
    by_cases q : Row.quorum (t.rows.get k).acked = 1
    · exact carry q
    have ij := ((one j).2.2.2.2.1 firstJ).resolve_left q
    have in_ := ((one n).2.2.2.2.1 firstN).resolve_left q
    have wj : returned b k (t.rows.get k).payload.tag j := by rw [p1]; exact secondJ
    have wn : returned b k (t.rows.get k).payload.tag n := by rw [p1]; exact secondN
    rcases (two j).2.2.2.2.2.1 ij wj with done_ | hj
    · exact done_
    rcases (two n).2.2.2.2.2.1 in_ wn with done_ | hn
    · exact done_
    exact (Row.quorum_distinct _).mpr ⟨j,n,distinct,hj,hn⟩
  change u.ring.head = k at uh
  have hv : headVote u = 1 := by simpa only [headVote,Four.get_tab,uh] using voted
  have ready : (step u c).2.cv = 1 := by
    change (Ring.gate u.ring c.rst (headVote u) c.commit_ready).cv = 1
    rw [rc,hv]
    have valid (r : Ring.State) (cr : BitVec 1) (cap : r.count ≤ 4) (live : r.count ≠ 0) :
        (Ring.gate r 0 1 cr).cv = 1 := by simp only [Ring.gate]; bv_checked
    exact valid _ _ ulive une
  have cert := (ReceiptHistory.certificate_pins u c ready).1
  rw [uh,p2,p1] at cert
  exact ⟨ready,cert⟩

end Triad.NodeService
