import Quartet.Types
import Triad.Row
import Triad.Ring

namespace Triad

structure Four (α : Type) where
  r0 : α
  r1 : α
  r2 : α
  r3 : α

def Four.get (a : Four α) (k : BitVec 2) := if k = 0 then a.r0 else if k = 1 then a.r1 else if k = 2 then a.r2 else a.r3
def Four.tab (f : BitVec 2 → α) : Four α := ⟨f 0,f 1,f 2,f 3⟩
theorem Four.get_tab (f : BitVec 2 → α) (k : BitVec 2) : (Four.tab f).get k = f k := by
  rcases (by decide : ∀ x : BitVec 2, x=0 ∨ x=1 ∨ x=2 ∨ x=3) k with h|h|h|h <;> subst k <;> rfl

structure State where
  a : Quartet.State
  b : Quartet.State
  ring : Ring.State
  rows : Four Row.State

structure Inputs where
  rst : BitVec 1
  cap_a : BitVec 140
  cap_b : BitVec 140
  live_ready : BitVec 2
  live_retry : BitVec 2
  pick : BitVec 6
  take : BitVec 3
  ack : BitVec 3
  ack_slot : BitVec 6
  ack_tag : BitVec 48
  commit_ready : BitVec 1
  rd_layout : BitVec 2
  rd_present : BitVec 3
  rd_nodes : BitVec 192

structure Pins where
  acq_ready : BitVec 4
  live_valid : BitVec 2
  live_a : BitVec 192
  live_b : BitVec 192
  node_valid : BitVec 3
  node_tag : BitVec 48
  node_data : BitVec 192
  cv : BitVec 1
  cert_tag : BitVec 16
  cert_src : BitVec 1
  cert_pos : BitVec 8
  cert_layout : BitVec 2
  cert_nodes : BitVec 3
  rd_ok : BitVec 1
  rd_data : BitVec 128
  deriving DecidableEq

def initial : State := ⟨Quartet.initial, Quartet.initial, Ring.initial, Four.tab (fun _ => Row.initial)⟩

end Triad
