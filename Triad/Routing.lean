import Triad.Types
import Triad.Dispersion
import Photon.Checked

namespace Triad

def bits3 (f : Nat → BitVec 1) := f 2 ++ f 1 ++ f 0

structure Route where
  offer : BitVec 3
  issue : BitVec 3
  receipt : BitVec 3
  clear : BitVec 1
  load : BitVec 1

def Route.ports (r : Route) := (r.offer,r.issue,r.receipt,r.clear,r.load)

def route (k head : BitVec 2) (count : BitVec 3) (q : BitVec 1) (issued : BitVec 3) (tag : BitVec 16)
    (flush pop : BitVec 1) (tail : BitVec 2) (push : BitVec 1) (pick : BitVec 6)
    (take ack : BitVec 3) (ackSlot : BitVec 6) (ackTag : BitVec 48) : Route :=
  let enabled := flush = 0 ∧ count ≤ 4 ∧ (k-head).setWidth 3 < count ∧ q = 0
  let offer := if enabled then ~~~issued else 0
  let issue := bits3 fun n => if offer.getLsbD n ∧ take.getLsbD n ∧ pick.extractLsb' (2*n) 2 = k then 1 else 0
  let receipt := bits3 fun n => if enabled ∧ ack.getLsbD n ∧ ackSlot.extractLsb' (2*n) 2 = k ∧
      ackTag.extractLsb' (16*n) 16 = tag then 1 else 0
  ⟨offer,issue,receipt,if flush=1 ∨ (pop=1 ∧ head=k) then 1 else 0, if push=1 ∧ tail=k then 1 else 0⟩

def nodeView (idx : BitVec 2) (flags : Four (BitVec 1)) (tags : Four (BitVec 16)) (frags : Four (BitVec 64)) :=
  let v := flags.get idx
  (v, if v=1 then tags.get idx else 0, if v=1 then frags.get idx else 0)

def metadata (r : Row.State) : BitVec 30 := r.payload.tag ++ r.payload.src ++ r.payload.pos ++ r.payload.layout ++ r.acked
def certView (idx : BitVec 2) (v : BitVec 1) (raw : Four (BitVec 30)) :=
  let w := if v=1 then raw.get idx else 0
  (w.extractLsb' 14 16,w.extractLsb' 13 1,w.extractLsb' 5 8,w.extractLsb' 3 2,w.extractLsb' 0 3)

theorem cert_fields (r : Row.State) :
    let w := metadata r
    (w.extractLsb' 14 16,w.extractLsb' 13 1,w.extractLsb' 5 8,w.extractLsb' 3 2,w.extractLsb' 0 3) =
      (r.payload.tag,r.payload.src,r.payload.pos,r.payload.layout,r.acked) := by
  simp only [metadata, Prod.mk.injEq]
  bv_checked
end Triad
