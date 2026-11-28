import Triad.JournalRTL
import Triad.Acquisition
import Quartet.ScienceMonitor

namespace Triad.FrameOrder

/-- Keep the 192-bit archive trailers for one instrument, in certificate order. -/
def trailer (side : Bool) (p : Row.Payload) : Option (BitVec 192) :=
  if p.src = BitVec.ofBool side ∧ p.pos = 129 then some p.stripe else none

private theorem self (s : State) (i : Inputs) (b : Bool) (ok : Acquired s) :
    (Journal.sideInput s i b).filterMap (trailer b) =
      (Quartet.Science.committed (coreOf s b) (coreIn s i b) true).map Quartet.Science.trailerValue := by
  let x := coreOf s b
  let u := coreIn s i b
  let g := Quartet.gateOf x u true
  have wire : (u.t1 = 1 ∧ (Quartet.step x u).2.v1 = 1) ↔ g.send = 1 :=
    and_comm.trans (Quartet.Join.public_gate x.j1 u.rst 0 u.t1).2.2.1.symm
  have pos : (if b then s.ring.pb else s.ring.pa) = x.j1.pos := ok.cursor b
  simp only [Journal.sideInput,Quartet.edge_refines]
  change (if u.t1 = 1 ∧ (Quartet.step x u).2.v1 = 1 then
      [⟨s.ring.tag,BitVec.ofBool b,if b then s.ring.pb else s.ring.pa,s.ring.layout,(Quartet.step x u).2.stripe1⟩]
    else []).filterMap (trailer b) =
      (if g.send = 1 ∧ x.j1.pos = 129 then [(Quartet.Alignment.front x.left true,Quartet.Alignment.front x.right true)] else []).map _
  rw [pos]
  by_cases transfer : u.t1 = 1 ∧ (Quartet.step x u).2.v1 = 1
  · rw [ite_eq_left transfer]
    have send := wire.mp transfer
    by_cases last : x.j1.pos = 129
    · rw [ite_eq_left (And.intro send last)]
      have raw := (Quartet.Alignment.exact_pair x u true (ok.alignment b) transfer.2).2.2
      change g.pair = Duplex.Store.read (Quartet.Alignment.front x.left true) x.j1.pos ++
        Duplex.Store.read (Quartet.Alignment.front x.right true) x.j1.pos at raw
      rw [last] at raw
      change List.filterMap (trailer b) [_] = [_]
      have out : (Quartet.step x u).2.stripe1 = Quartet.Science.trailerValue
          (Quartet.Alignment.front x.left true,Quartet.Alignment.front x.right true) :=
        congrArg Quartet.Codec.encode raw
      simp only [trailer,List.filterMap_cons,List.filterMap_nil,last,eq_self,and_self,ite_true,out]
    · have noEnd : ¬(g.send = 1 ∧ x.j1.pos = 129) := fun h => last h.2
      rw [ite_eq_right noEnd]
      simp only [trailer,List.filterMap_cons,List.filterMap_nil,eq_self,true_and,ite_eq_right last,List.map_nil]
  · have noEnd : ¬(g.send = 1 ∧ x.j1.pos = 129) := fun h => transfer (wire.mpr h.1)
    rw [ite_eq_right transfer,ite_eq_right noEnd]; rfl

private theorem other (s : State) (i : Inputs) (b c : Bool) (diff : b ≠ c) :
    (Journal.sideInput s i b).filterMap (trailer c) = [] := by
  have ne := (by decide : ∀ x y, x ≠ y → BitVec.ofBool x ≠ BitVec.ofBool y) b c diff
  let u := coreIn s i b
  let p := (Quartet.Net.quartet_archive (coreOf s b) u).2
  change (if u.t1 = 1 ∧ p.v1 = 1 then [⟨s.ring.tag,BitVec.ofBool b,position s.ring b,s.ring.layout,p.stripe1⟩] else []).filterMap (trailer c) = []
  by_cases send : u.t1 = 1 ∧ p.v1 = 1
  · simp only [ite_eq_left send,List.filterMap_cons,List.filterMap_nil,trailer,ne,false_and,ite_false]
  · rw [ite_eq_right send]; rfl

theorem source_trailers (s : State) (b : Bool) (xs : List Inputs) (ok : Acquired s) :
    (Journal.sourceTrace step s xs).filterMap (trailer b) =
      (Quartet.Science.completed (coreOf s b) true (projection s b xs)).map Quartet.Science.trailerValue := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (step s i).1 (acquired_next s i ok)
    rw [core_edge] at tail
    simp only [Journal.sourceTrace,projection,Quartet.Science.completed,List.map_append,List.filterMap_append,tail]
    cases b
    · rw [self s i false ok,other s i true false (by decide),List.append_nil]; rfl
    · rw [self s i true ok,other s i false true (by decide),List.nil_append]; rfl

private theorem reset_free (s : State) (b : Bool) (xs : List Inputs) (legal : s.ring.count ≤ 4)
    (normal : ∀ i ∈ xs, i.rst = 0) : ∀ u ∈ projection s b xs, u.rst = 0 := by
  induction xs generalizing s with
  | nil => simp [projection]
  | cons i rest ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · have zero : (gate s i).flush ≠ 1 := by
        intro reset
        rcases (Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).1.mp reset with rr|bad
        · rw [normal i (by simp)] at rr; contradiction
        · exact (by decide : ∀ n : BitVec 3, n ≤ 4 → ¬4 < n) _ legal bad
      exact (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ zero
    · exact ih _ (Journal.count_after_edge s i) (fun x hx => normal x (List.mem_cons_of_mem _ hx)) _ h

/-- For either instrument, certified and still-queued trailer stripes are exactly the
    encoded trailers of its completed four-plane frames after accounting for the starting
    queue. Each component of that same frame sequence also equals its corresponding
    sequence of sealed scientific images, including the recorder's starting and ending backlog. -/
theorem certified_frames (prefix_ xs : List Inputs) (b right : Bool) (normal : ∀ i ∈ xs, i.rst = 0) :
    let s := (observe Net.triad_spool initial prefix_).1
    let fin := (observe Net.triad_spool s xs).1
    let retired := (Journal.trace Net.triad_spool s xs).retired
    let d := coreOf s b
    let qx := projection s b xs
    let frames := Quartet.Science.completed d true qx
    ((retired ++ Journal.pending fin).filterMap (trailer b) =
      (Journal.pending s).filterMap (trailer b) ++ frames.map Quartet.Science.trailerValue) ∧
    (frames.map (Quartet.Science.half right) ++
      Duplex.ScienceDelivery.outstanding (Quartet.sourceOf (coreOf fin b) right) true =
      Duplex.ScienceDelivery.outstanding (Quartet.sourceOf d right) true ++
       (Duplex.ScienceDelivery.record (Quartet.sourceOf d right) true (Quartet.Science.project d qx right)).2) := by
  have fifo := (Journal.ordered_certificates prefix_ xs normal).1
  dsimp only at fifo ⊢
  rw [fifo,List.filterMap_append,final_state,final_state]
  let s := after initial prefix_
  have traceEq : Journal.sourceTrace Net.triad_spool s xs = Journal.sourceTrace step s xs := by rw [machine_refines]
  rw [traceEq,source_trailers s b xs (acquired prefix_)]
  refine ⟨rfl,?_⟩
  have base : coreOf initial b = Quartet.initial := by cases b <;> rfl
  have start := projected initial b prefix_
  rw [base] at start
  have hist := Quartet.Science.sealed_to_joined (projection initial b prefix_) (projection s b xs) true right
    (reset_free s b xs (Journal.reachable prefix_).legal normal)
  dsimp only at hist
  rw [start] at hist
  change (Quartet.Science.completed (coreOf s b) true (projection s b xs)).map _ ++ _ = _ at hist
  rw [projected s b xs] at hist
  exact hist

end Triad.FrameOrder
