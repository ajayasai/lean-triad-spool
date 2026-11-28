import Triad.Provenance

namespace Triad.PinScience

/-- A capture monitor needs only the two raw detector buses, reset and the four ready bits. -/
def signals (i : Inputs) (p : Pins) (b : Bool) : Quartet.Inputs × Quartet.Pins :=
  let raw := if b then i.cap_b else i.cap_a
  (⟨i.rst,capture raw 70,capture raw 0,0,0,0,0,0,0⟩,
   ⟨p.acq_ready.extractLsb' (if b then 1 else 3) 1,
    p.acq_ready.extractLsb' (if b then 0 else 2) 1,0,0,0,0,0,0⟩)

def record (b right : Bool) (prior : Duplex.SampleHistory.Histories) (edge : Inputs × Pins) :=
  Quartet.Science.sampleEdge right prior (signals edge.1 edge.2 b)

private theorem slices (l r v w : BitVec 1) :
    let p := l ++ r ++ v ++ w
    p.extractLsb' 3 1 = l ∧ p.extractLsb' 2 1 = r ∧ p.extractLsb' 1 1 = v ∧ p.extractLsb' 0 1 = w := by
  dsimp only
  bv_checked

private theorem flush_eq (s : State) (i : Inputs) (legal : s.ring.count ≤ 4) : (gate s i).flush = i.rst := by
  have law := (Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).1
  have noBad := (by decide : ∀ c : BitVec 3, c≤4 → ¬4<c) _ legal
  have iff_ : (gate s i).flush = 1 ↔ i.rst=1 := by simpa only [gate,noBad,or_false] using law
  exact (by decide : ∀ a b : BitVec 1, (a=1 ↔ b=1) → a=b) _ _ iff_

private theorem congr_sample (a b : Quartet.Inputs) (p q : Quartet.Pins) (side : Bool)
    (h : Duplex.SampleHistory.Histories) (rst : a.rst=b.rst) (left : a.left=b.left) (right : a.right=b.right)
    (lready : p.l_ready=q.l_ready) (rready : p.r_ready=q.r_ready) :
    Quartet.Science.sampleEdge side h (a,p) = Quartet.Science.sampleEdge side h (b,q) := by
  cases side <;> simp only [Quartet.Science.sampleEdge,rst,left,right,lready,rready]

private theorem one (s : State) (i : Inputs) (b side : Bool) (h : Duplex.SampleHistory.Histories)
    (legal : s.ring.count≤4) : record b side h (i,(step s i).2) =
      Quartet.Science.sampleEdge side h (coreIn s i b,(coreRun s i b).2) := by
  apply congr_sample
  · exact (flush_eq s i legal).symm
  · rfl
  · rfl
  · let a := (coreRun s i false).2
    let z := (coreRun s i true).2
    have f := slices a.l_ready a.r_ready z.l_ready z.r_ready
    cases b
    · exact f.1
    · exact f.2.2.1
  · let a := (coreRun s i false).2
    let z := (coreRun s i true).2
    have f := slices a.l_ready a.r_ready z.l_ready z.r_ready
    cases b
    · exact f.2.1
    · exact f.2.2.2

private theorem monitor (s : State) (xs : List Inputs) (b side : Bool) (h : Duplex.SampleHistory.Histories)
    (legal : s.ring.count≤4) :
    (xs.zip (observe step s xs).2).foldl (record b side) h =
    (Quartet.Science.samplePins Quartet.step (coreOf s b) (projection s b xs)).foldl (Quartet.Science.sampleEdge side) h := by
  induction xs generalizing s h with
  | nil => rfl
  | cons i tail ih =>
    simp only [observe,projection,Quartet.Science.samplePins,List.zip_cons_cons,List.foldl_cons]
    rw [one s i b side h legal]
    have next := ih (step s i).1 (Quartet.Science.sampleEdge side h (coreIn s i b,(coreRun s i b).2)) (Journal.count_after_edge s i)
    rw [core_edge] at next
    exact next

/-- All 1,024 active bins are counts of the detector ticks accepted on the external
    input and ready pins. The observer discards an open history at reset or an accepted cut. -/
theorem rtl_all_bins (xs : List Inputs) (b side : Bool) (lag pair : Nat) (hl : lag<8) (hp : pair<16) :
    let run := observe Net.triad_spool initial xs
    let d := Quartet.sourceOf (coreOf run.1 b) side
    let h := (xs.zip run.2).foldl (record b side) ([],[])
    Photon.Science.represents (Photon.readBin (Photon.bank d.a d.a.wr_q) (16*lag+pair))
      (Photon.Science.pairCount lag pair d.a.pairs_q d.a.lags_q h.1) ∧
    Photon.Science.represents (Photon.readBin (Photon.bank d.b d.b.wr_q) (16*lag+pair))
      (Photon.Science.pairCount lag pair d.b.pairs_q d.b.lags_q h.2) := by
  dsimp only
  rw [final_state,trace_refines,monitor initial xs b side ([],[]) (by decide)]
  have base : coreOf initial b = Quartet.initial := by cases b <;> rfl
  rw [base]
  exact every_bin xs b side lag pair hl hp

end Triad.PinScience
