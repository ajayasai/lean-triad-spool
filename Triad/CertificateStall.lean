import Triad.ReceiptPins
import Triad.Refinement

namespace Triad.ReceiptHistory

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem hold_controls (s : Ring.State) (rst hq cr va vb nextReady : BitVec 1)
    (offered : (Ring.gate s rst hq cr).cv = 1) (stall : cr = 0) :
    let g := Ring.gate s rst hq cr
    let d := Ring.next s g va vb
    g.flush = 0 ∧ g.pop = 0 ∧ ¬(Ring.put g va vb = 1 ∧ g.tail = s.head) ∧
    d.head = s.head ∧ (Ring.gate d 0 1 nextReady).cv = 1 := by
  simp only [Ring.gate,Ring.next,Ring.put,Ring.initial] at *
  bv_checked

private theorem held_row (r : Row.State) (p : Row.Payload) (head : BitVec 2) (count : BitVec 3)
    (q f retire : BitVec 1) (tail : BitVec 2) (put : BitVec 1) (i : Inputs)
    (quorum : q = 1) (run : f = 0) (wait_ : retire = 0) (preserve : ¬(put = 1 ∧ tail = head)) :
    let v := route head head count q r.issued r.payload.tag f retire tail put i.pick i.take i.ack i.ack_slot i.ack_tag
    Row.next r v.issue v.receipt v.clear v.load p = r := by
  dsimp only
  simp only [route,quorum,run,wait_,ite_eq_right preserve,Row.next,bits3]
  cases r
  simp

/-- A stalled certificate keeps its valid flag, every metadata bit and its receipt mask.
    Other slots may acquire, issue and receive in the intervening cycle. -/
theorem rtl_stalled_certificate (s : State) (a b : Inputs) (offered : (Net.triad_spool s a).2.cv = 1)
    (stall : a.commit_ready = 0) (noReset : b.rst = 0) :
    let old := (Net.triad_spool s a).2
    let new := (Net.triad_spool (Net.triad_spool s a).1 b).2
    new.cv = 1 ∧ (new.cert_tag,new.cert_src,new.cert_pos,new.cert_layout,new.cert_nodes) =
      (old.cert_tag,old.cert_src,old.cert_pos,old.cert_layout,old.cert_nodes) := by
  simp only [edge_refines] at offered ⊢
  let g := gate s a
  let n := (step s a).1
  let k := s.ring.head
  have c := hold_controls s.ring a.rst (headVote s) a.commit_ready (coreRun s a false).2.v1
    (coreRun s a true).2.v1 b.commit_ready offered stall
  have sameHead : n.ring.head = k := c.2.2.2.1
  obtain ⟨oldMeta,oldNodes,oldVote⟩ := certificate_pins s a offered
  have sameRow : n.rows.get k = s.rows.get k := by
    rw [show n.rows.get k = _ from row_edge s a k]
    exact held_row (s.rows.get k) (incoming s a) k s.ring.count _ _ _ _ _ a oldVote c.1 c.2.1 c.2.2.1
  have nextVote : headVote n = 1 := by simp only [headVote,Four.get_tab,sameHead,sameRow,oldVote,k]
  have newValid : (step n b).2.cv = 1 := by
    change (Ring.gate n.ring b.rst (headVote n) b.commit_ready).cv = 1
    rw [noReset,nextVote]
    exact c.2.2.2.2
  obtain ⟨newMeta,newNodes,_⟩ := certificate_pins n b newValid
  rw [sameHead,sameRow] at newMeta newNodes
  have ids := newMeta.trans oldMeta.symm
  exact ⟨newValid, by
    change ((step n b).2.cert_tag,(step n b).2.cert_src,(step n b).2.cert_pos,(step n b).2.cert_layout,(step n b).2.cert_nodes) = _
    rw [newNodes,oldNodes]
    exact congrArg (fun t : BitVec 16 × BitVec 1 × BitVec 8 × BitVec 2 =>
      (t.1,t.2.1,t.2.2.1,t.2.2.2,(s.rows.get k).acked)) ids⟩

end Triad.ReceiptHistory
