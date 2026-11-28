import Triad.ReceiptPins
import Triad.Refinement

namespace Triad.ReceiptHistory

open ReceiptTrace

abbrev Machine := State → Inputs → State × Pins

/-- Trace of actual pins for the current occupant of physical address k. A load and
    a clear each discard the entire older address history, including same-tag history. -/
def journal (edge : Machine) (k : BitVec 2) (s : State) (h : Journal) : List Inputs → Journal
  | [] => h
  | i :: rest =>
    let obs := edge s i
    let r := routeAt s i k
    journal edge k obs.1 (record h (incoming s i) r.clear r.load (busSample i obs.2)) rest


private theorem model_history (k : BitVec 2) (s : State) (h : Journal) (traffic : List Inputs)
    (ok : Sound k (s.rows.get k) h) :
    Sound k ((after s traffic).rows.get k) (journal step k s h traffic) := by
  induction traffic generalizing s h with
  | nil => exact ok
  | cons i rest ih =>
    apply ih
    rw [row_edge]
    apply ReceiptTrace.advance _ _ _ _ _ _ _ _ _ ok
    · exact issue_pins s i k
    · exact receipt_pins s i k

/-- One certificate includes the stored label, two or three named node bits, and for
    each named node an actual issued fragment followed later by its tagged receipt. -/
structure Certified (k : BitVec 2) (row : Row.Payload) (p : Pins) (samples : List Beat) : Prop where
  label : (p.cert_tag,p.cert_src,p.cert_pos,p.cert_layout) = (row.tag,row.src,row.pos,row.layout)
  two : ∃ j n : Row.Node, j ≠ n ∧ Row.hit p.cert_nodes j ∧ Row.hit p.cert_nodes n
  evidence : ∀ n, Row.hit p.cert_nodes n → Confirmed k row n samples

theorem rtl_certificate (prefix_ : List Inputs) (i : Inputs) :
    let s := (observe Net.triad_spool initial prefix_).1
    let k := s.ring.head
    let p := (Net.triad_spool s i).2
    let h := journal Net.triad_spool k initial ⟨Row.zero, []⟩ prefix_
    p.cv = 1 → Certified k (s.rows.get k).payload p h.samples := by
  rw [final_state, machine_refines]
  dsimp only
  let s := after initial prefix_
  let k := s.ring.head
  let h := journal step k initial ⟨Row.zero, []⟩ prefix_
  intro offered
  have init : Sound k (initial.rows.get k) ⟨Row.zero, []⟩ := by
    simp only [initial, Four.get_tab]; exact fresh k Row.zero
  have sound : Sound k (s.rows.get k) h := model_history k initial _ prefix_ init
  have cert := certificate_pins s i offered
  refine ⟨cert.1, ?_, ?_⟩
  · rw [cert.2.1]
    exact (Row.quorum_distinct _).mp cert.2.2
  · intro n bit
    rw [cert.2.1] at bit
    rw [sound.stored]
    exact sound.confirmed n bit

end Triad.ReceiptHistory
