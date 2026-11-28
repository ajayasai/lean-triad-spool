import Triad.Provenance
import Triad.DiskHistory

namespace Triad.CertificateRecovery

private theorem systematic (data : BitVec 128) : (Quartet.Codec.encode data).extractLsb' 64 128 = data := by
  simp only [Quartet.Codec.encode]
  bv_checked

/-- A consumer may fetch any two certificate-named nodes at this address. Feeding the
    last actual writes back through a different instance recovers the certified 128-bit
    science word. Unselected return wires and the readback instance's state are arbitrary. -/
theorem certified_readback (prefix_ : List Inputs) (tx : Inputs) (seed : Disk) (reader : State) (rx : Inputs)
    (enough : 2 ≤ Dispersion.nodeCount rx.rd_present) :
    let s := (observe Net.triad_spool initial prefix_).1
    let k := s.ring.head
    let p := (Net.triad_spool s tx).2
    let disk := diskAfter Net.triad_spool k initial seed prefix_
    p.cv = 1 → rx.rd_layout = p.cert_layout →
    (∀ n, Row.hit rx.rd_present n → Row.hit p.cert_nodes n) →
    (∀ n : Row.Node, Row.hit rx.rd_present n → rx.rd_nodes.extractLsb' (64*n.val) 64 = (disk n).2) →
    let result := (Net.triad_spool reader rx).2
    (result.rd_data, result.rd_ok) = ((s.rows.get k).payload.stripe.extractLsb' 64 128,1) := by
  rw [final_state]
  dsimp only
  let s := after initial prefix_
  let k := s.ring.head
  let r := s.rows.get k
  let pins := (Net.triad_spool s tx).2
  let disk := diskAfter Net.triad_spool k initial seed prefix_
  intro valid layout subset returned
  have offered : (step s tx).2.cv = 1 := by rw [←edge_refines]; exact valid
  have fields := ReceiptHistory.certificate_pins s tx offered
  have layoutPin : pins.cert_layout = r.payload.layout := by
    change (Net.triad_spool s tx).2.cert_layout = _
    rw [edge_refines]
    exact congrArg (fun q => q.2.2.2) fields.1
  have masks : pins.cert_nodes = r.acked := by
    change (Net.triad_spool s tx).2.cert_nodes = _
    rw [edge_refines]
    exact fields.2.1
  have m := rtl_disk_history prefix_ k seed
  have lane (n : Row.Node) (h : Row.hit rx.rd_present n) :
      rx.rd_nodes.extractLsb' (64*n.val) 64 = ReceiptTrace.fragment r.payload n := by
    have selected : Row.hit pins.cert_nodes n := subset n h
    rw [masks] at selected
    have word := m.issued n (m.acked n selected)
    exact (returned n h).trans (congrArg Prod.snd word)
  obtain ⟨d, coded⟩ := encoded_row prefix_ k
  have eq : r.payload.stripe = Quartet.Codec.encode d := coded
  let parts : Dispersion.Nodes := (rx.rd_nodes.extractLsb' 0 64, rx.rd_nodes.extractLsb' 64 64,
                                      rx.rd_nodes.extractLsb' 128 64)
  have distribution : Dispersion.Agree rx.rd_present (Dispersion.scatter rx.rd_layout (Quartet.Codec.encode d)) parts := by
    rw [←eq, show rx.rd_layout = r.payload.layout from layout.trans layoutPin]
    exact ⟨lane 0,lane 1,lane 2⟩
  have corrected := Dispersion.repair_quorum rx.rd_layout rx.rd_present d parts enough distribution
  rw [edge_refines]
  change Dispersion.readback rx.rd_layout rx.rd_present parts = (r.payload.stripe.extractLsb' 64 128,1)
  rw [eq,systematic]
  exact corrected

/-- End to end from the earlier acquisition handshake to a later readback. The
    observed certificate labels the same admitted row whose exact source words are
    recovered from two or three storage nodes' last external writes. -/
theorem acquisition_to_readback (prefix_ : List Inputs) (tx : Inputs) (seed : Disk) (reader : State) (rx : Inputs)
    (enough : 2 ≤ Dispersion.nodeCount rx.rd_present) :
    let s := (observe Net.triad_spool initial prefix_).1
    let k := s.ring.head
    let p := (Net.triad_spool s tx).2
    let disk := diskAfter Net.triad_spool k initial seed prefix_
    p.cv = 1 → rx.rd_layout = p.cert_layout →
    (∀ n, Row.hit rx.rd_present n → Row.hit p.cert_nodes n) →
    (∀ n : Row.Node, Row.hit rx.rd_present n → rx.rd_nodes.extractLsb' (64*n.val) 64 = (disk n).2) →
    ∃ pre a tail, prefix_ = pre ++ a :: tail ∧
      let before := after initial pre
      let candidate := incoming before a
      let q := (Net.triad_spool reader rx).2
      push before a = 1 ∧ (gate before a).tail = k ∧
      Journal.certMeta p = Journal.metadata candidate ∧
      candidate.pos = (coreOf before (selected before)).j1.pos ∧
      sameLifetime k (step before a).1 tail ∧ (q.rd_data,q.rd_ok) = (scienceWord before,1) := by
  dsimp only
  intro valid layout subset returned
  let s := (observe Net.triad_spool initial prefix_).1
  obtain ⟨pre,a,tail,cut,pushed,slot,from_,encoded,pos,life⟩ := rtl_certificate_origin prefix_ tx valid
  have recovered := certified_readback prefix_ tx seed reader rx enough valid layout subset returned
  rw [encoded,systematic] at recovered
  have v : (step s tx).2.cv = 1 := by rw [←edge_refines]; exact valid
  have label := (ReceiptHistory.certificate_pins s tx v).1
  change Journal.certMeta (step s tx).2 = Journal.metadata (s.rows.get s.ring.head).payload at label
  rw [←edge_refines,from_] at label
  rw [from_] at pos
  exact ⟨pre,a,tail,cut,pushed,slot,label,pos,life,recovered⟩

/-- Fewer than two returning nodes suppress the actual readback data and validity pins,
    including during acquisition reset or while certificates are outstanding. -/
theorem insufficient_pins (s : State) (rx : Inputs) (few : Dispersion.nodeCount rx.rd_present < 2) :
    let p := (Net.triad_spool s rx).2
    (p.rd_data,p.rd_ok) = (0,0) := by
  rw [edge_refines]
  let parts : Dispersion.Nodes := (rx.rd_nodes.extractLsb' 0 64,rx.rd_nodes.extractLsb' 64 64,
                                    rx.rd_nodes.extractLsb' 128 64)
  exact Dispersion.repair_insufficient rx.rd_layout rx.rd_present parts few

end Triad.CertificateRecovery
