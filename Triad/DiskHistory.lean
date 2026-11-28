import Triad.ReceiptHistory
import Triad.DispersionProof

namespace Triad.CertificateRecovery

/-- The three storage nodes' latest accepted (tag, fragment) at one physical address. -/
abbrev Disk := Row.Node → BitVec 16 × BitVec 64

def store (disk : Disk) (k : BitVec 2) (i : Inputs) (p : Pins) : Disk := fun n =>
  if i.pick.extractLsb' (2*n.val) 2 = k ∧ i.take.getLsbD n.val ∧ p.node_valid.getLsbD n.val then
    (p.node_tag.extractLsb' (16*n.val) 16, p.node_data.extractLsb' (64*n.val) 64)
  else disk n

/-- The disk observer samples only the external issue address, handshake, tag and data.
    It keeps existing contents across reset and physical slot reuse. -/
def diskAfter (edge : State → Inputs → State × Pins) (k : BitVec 2) (s : State) (disk : Disk) :
    List Inputs → Disk
  | [] => disk
  | i :: rest => diskAfter edge k (edge s i).1 (store disk k i (edge s i).2) rest

structure Matches (r : Row.State) (disk : Disk) : Prop where
  issued : ∀ n, Row.hit r.issued n → disk n = (r.payload.tag, ReceiptTrace.fragment r.payload n)
  acked : ∀ n, Row.hit r.acked n → Row.hit r.issued n

private theorem blank (p : Row.Payload) (disk : Disk) : Matches (Row.fresh p) disk := by
  constructor <;> intro n h <;> simp [Row.fresh, Row.hit] at h

private theorem advance (s : State) (i : Inputs) (k : BitVec 2) (disk : Disk)
    (m : Matches (s.rows.get k) disk) : Matches ((step s i).1.rows.get k) (store disk k i (step s i).2) := by
  rw [row_edge]
  let route_ := routeAt s i k
  let old := s.rows.get k
  by_cases l : route_.load = 1
  · simp only [Row.next, show (routeAt s i k).load = 1 from l, ite_true]; apply blank
  by_cases c : route_.clear = 1
  · simp only [Row.next, show (routeAt s i k).load ≠ 1 from l, show (routeAt s i k).clear = 1 from c,
      ite_false, ite_true, Row.initial]; apply blank
  have on (v : BitVec 1) (h : v ≠ 1) : v = 0 := (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) v h
  rw [show (routeAt s i k).load = 0 from on _ l, show (routeAt s i k).clear = 0 from on _ c]
  have ordinary := Row.ordinary old route_.issue route_.receipt (incoming s i)
  constructor
  · intro n written
    rw [(ordinary n).1]
    by_cases now_ : Row.hit route_.issue n
    · have physical := ReceiptHistory.issue_pins s i k n now_
      obtain ⟨addr, taken, valid, tag, word⟩ := physical
      have handshake := (ReceiptHistory.accepted_iff s i k n).mp now_
      simp only [Row.hit] at handshake
      rw [store, ite_eq_left handshake]
      exact Prod.ext tag word
    · have prior := ((ordinary n).2.1.mp written).resolve_right now_
      have quiet := fun h => now_ ((ReceiptHistory.accepted_iff s i k n).mpr h)
      simp only [Row.hit] at quiet
      rw [store, ite_eq_right quiet]
      exact m.issued n prior
  · intro n received
    apply (ordinary n).2.1.mpr
    rcases (ordinary n).2.2.mp received with was | fresh
    · exact Or.inl (m.acked n was)
    · exact Or.inl fresh.2

private theorem history (s : State) (disk : Disk) (k : BitVec 2) (traffic : List Inputs)
    (h : Matches (s.rows.get k) disk) :
    Matches ((after s traffic).rows.get k) (diskAfter step k s disk traffic) := by
  induction traffic generalizing s disk with
  | nil => exact h
  | cons i rest ih => exact ih _ _ (advance s i k disk h)

theorem rtl_disk_history (traffic : List Inputs) (k : BitVec 2) (seed : Disk) :
    Matches ((after initial traffic).rows.get k) (diskAfter Net.triad_spool k initial seed traffic) := by
  rw [machine_refines]
  apply history
  simp only [initial, Four.get_tab]
  exact blank _ _

end Triad.CertificateRecovery
