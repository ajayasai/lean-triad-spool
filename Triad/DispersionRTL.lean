import Triad.Cells
import Triad.DispersionProof
import Quartet.CodecRTL

namespace Triad.Dispersion

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem scatter_refines : Net.ts_scatter = scatter := by
  funext l s
  by_cases a : l = 1 <;> by_cases b : l = 2 <;>
    simp only [Net.ts_scatter, scatter, distribute, a, b, ite_true, ite_false, Prod.mk.injEq] <;> bv_checked

theorem gather_refines : Net.ts_gather = gather := by
  funext l p a b c
  rcases (by decide : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) l with rfl|rfl|rfl|rfl <;>
    simp [Net.ts_gather, gather, erasures, restore, erasedPair] <;> bv_checked

/-- Recovery composes the extracted gather wiring with the extracted silicon codec. -/
theorem physical_readback (l : BitVec 2) (p : BitVec 3) (d : BitVec 128) (n : Nodes)
    (q : 2 ≤ nodeCount p) (ok : Agree p (Net.ts_scatter l (Quartet.Net.qa_encode d)) n) :
    let wire := Net.ts_gather l p n.1 n.2.1 n.2.2
    Quartet.Net.qa_repair wire.1 wire.2 = (d,1) := by
  rw [scatter_refines, Quartet.Codec.encode_refines] at ok
  rw [gather_refines, Quartet.Codec.repair_refines]
  exact repair_quorum l p d n q ok

end Triad.Dispersion
