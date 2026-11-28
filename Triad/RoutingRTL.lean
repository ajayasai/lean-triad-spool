import Triad.Routing
import Triad.Cells

namespace Triad

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def routePorts (k h c q issued tag f p t u sel take ack aslot atag) :=
  (route k h c q issued tag f p t u sel take ack aslot atag).ports

theorem route_refines : Net.ts_route = routePorts := by
  funext k h c q issued tag f p t u sel take ack aslot atag
  simp only [Net.ts_route,routePorts,route,Route.ports,bits3,Nat.reduceMul,Prod.mk.injEq]
  bv_checked

def nodePorts (k a b c d t0 t1 t2 t3 d0 d1 d2 d3) := nodeView k ⟨a,b,c,d⟩ ⟨t0,t1,t2,t3⟩ ⟨d0,d1,d2,d3⟩
theorem node_refines : Net.ts_node = nodePorts := by
  funext k a b c d t0 t1 t2 t3 d0 d1 d2 d3
  rcases (by decide : ∀ x : BitVec 2, x=0 ∨ x=1 ∨ x=2 ∨ x=3) k with h|h|h|h <;> subst k <;> rfl

def certPorts (k v a b c d) := certView k v ⟨a,b,c,d⟩
theorem cert_refines : Net.ts_cert = certPorts := by
  funext k v a b c d
  rcases (by decide : ∀ x : BitVec 2, x=0 ∨ x=1 ∨ x=2 ∨ x=3) k with h|h|h|h <;> subst k <;> rfl

def pickPorts (k) (a b c d : BitVec 1) := (Four.mk a b c d).get k
theorem pick_refines : Net.ts_pickq = pickPorts := by
  funext k a b c d
  rcases (by decide : ∀ x : BitVec 2, x=0 ∨ x=1 ∨ x=2 ∨ x=3) k with h|h|h|h <;> subst k <;> rfl

end Triad
