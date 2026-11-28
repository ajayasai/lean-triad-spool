import Quartet.Codec
import Quartet.Extracted
import Photon.Checked

namespace Quartet.Codec

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem code4_refines : Net.qa_code4 = code4 := by
  funext a b c d
  simp only [Net.qa_code4, code4, timesX, Prod.mk.injEq]
  bv_checked

theorem fix4_refines : Net.qa_fix4 = fix4 := by
  funext a b c d p q m
  simp only [Net.qa_fix4, fix4, fixed, valid, sumBits, code4, scale, timesX, solvePair, Prod.mk.injEq]
  bv_checked

theorem encode_refines : Net.qa_encode = encode := by
  funext data
  simp only [Net.qa_encode, Net.link_qa_encode, code4_refines, encode, parityAt, column, gather,
    Nat.reduceAdd, Nat.reduceMul]
  bv_checked

theorem repair_refines : Net.qa_repair = repair := by
  funext s m
  simp only [Net.qa_repair, Net.link_qa_repair, fix4_refines, fix4, repair, repairAt, column,
    gather, Nat.reduceAdd, Nat.reduceMul, Prod.mk.injEq]
  bv_checked

end Quartet.Codec
