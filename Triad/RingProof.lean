import Triad.Ring
import Photon.Checked

namespace Triad.Ring

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

local macro "ring_bits" : tactic => `(tactic|
  (simp only [gate, next, put, bumpPosition, bumpLayout, initial] at * <;> bv_checked))

/-- The old head is the sole candidate for certification. Capacity includes
    a same-edge retirement, even if all four physical rows were occupied. -/
theorem gate_law (s : State) (rst hq cr : BitVec 1) :
    let g := gate s rst hq cr
    (g.flush = 1 ↔ rst = 1 ∨ 4 < s.count) ∧
    (g.cv = 1 ↔ g.flush = 0 ∧ s.count ≠ 0 ∧ hq = 1) ∧
    (g.pop = 1 ↔ g.cv = 1 ∧ cr = 1) ∧
    (g.ca = 1 ↔ g.flush = 0 ∧ (s.count < 4 ∨ g.pop = 1) ∧ s.turn = 0) ∧
    (g.cb = 1 ↔ g.flush = 0 ∧ (s.count < 4 ∨ g.pop = 1) ∧ s.turn = 1) := by ring_bits

theorem admission (s : State) (rst hq cr va vb : BitVec 1) :
    let g := gate s rst hq cr
    (put g va vb = 1 ↔ (g.ca = 1 ∧ va = 1) ∨ (g.cb = 1 ∧ vb = 1)) ∧
    ¬(g.ca = 1 ∧ g.cb = 1) ∧
    ((g.ca = 1 → s.turn = 0) ∧ (g.cb = 1 → s.turn = 1)) := by ring_bits

theorem clears (s : State) (rst hq cr va vb : BitVec 1) (bad : rst = 1 ∨ 4 < s.count) :
    let g := gate s rst hq cr
    g.flush = 1 ∧ g.cv = 0 ∧ g.ca = 0 ∧ g.cb = 0 ∧ g.pop = 0 ∧
      put g va vb = 0 ∧ next s g va vb = initial := by
  have f := (gate_law s rst hq cr).1.mpr bad
  dsimp only
  refine ⟨f,?_,?_,?_,?_,?_,by simp only [next, f, ite_true]⟩ <;> ring_bits

theorem count_safe (s : State) (rst hq cr va vb : BitVec 1) :
    (next s (gate s rst hq cr) va vb).count ≤ 4 := by ring_bits

theorem bounded (s : State) (rst hq cr va vb : BitVec 1)
    (lay : s.layout ≤ 2) (a : s.pa ≤ 129) (b : s.pb ≤ 129) :
    let n := next s (gate s rst hq cr) va vb
    n.layout ≤ 2 ∧ n.pa ≤ 129 ∧ n.pb ≤ 129 := by ring_bits

theorem full_exchange (s : State) (hq cr va vb : BitVec 1) (full : s.count = 4)
    (pop : (gate s 0 hq cr).pop = 1) (push : put (gate s 0 hq cr) va vb = 1) :
    let g := gate s 0 hq cr
    let n := next s g va vb
    g.tail = s.head ∧ n.head = s.head+1 ∧ n.count = 4 := by ring_bits

def addrs (h : BitVec 2) (c : BitVec 3) : List (BitVec 2) :=
  match c.toNat with
  | 1 => [h]
  | 2 => [h,h+1]
  | 3 => [h,h+1,h+2]
  | 4 => [h,h+1,h+2,h+3]
  | _ => []

def queue (s : State) (cells : BitVec 2 → α) : List α := (addrs s.head s.count).map cells

def marks (fire : BitVec 1) (x : α) : List α := if fire = 1 then [x] else []

def write (cells : BitVec 2 → α) (g : Gate) (push : BitVec 1) (val : α) (k : BitVec 2) :=
  if push = 1 ∧ k = g.tail then val else cells k

theorem membership (s : State) (k : BitVec 2) : k ∈ addrs s.head s.count ↔ active s k := by
  have small : ∀ (h : BitVec 2) (c : BitVec 3) (i : BitVec 2),
    i ∈ addrs h c ↔ c ≤ 4 ∧ (i-h).setWidth 3 < c := by decide
  exact small _ _ _

theorem queue_congr (s : State) (a b : BitVec 2 → α) (h : ∀ k, active s k → a k = b k) :
    queue s a = queue s b := List.map_congr_left fun k hk => h k ((membership _ _).mp hk)

theorem retained (s : State) (hq cr va vb : BitVec 1) (k : BitVec 2) (legal : s.count ≤ 4) :
    let g := gate s 0 hq cr
    let n := next s g va vb
    active n k → ¬(put g va vb = 1 ∧ k = g.tail) → active s k ∧ ¬(g.pop = 1 ∧ k = s.head) := by
  dsimp only
  simp only [active]
  ring_bits

/-- A resident row's generation is determined by its distance from the current head. -/
def expectedTag (s : State) (k : BitVec 2) := s.tag - (s.count.setWidth 16 - (k-s.head).setWidth 16)

theorem tag_motion (s : State) (hq cr va vb : BitVec 1) (k : BitVec 2) (legal : s.count ≤ 4) :
    let g := gate s 0 hq cr
    let n := next s g va vb
    active n k → expectedTag n k =
      (if put g va vb = 1 ∧ k = g.tail then s.tag else expectedTag s k) := by
  dsimp only
  simp only [active, expectedTag]
  ring_bits

theorem distinct_tag (s : State) (k l : BitVec 2) (ak : active s k) (al : active s l) (diff : k ≠ l) :
    expectedTag s k ≠ expectedTag s l := by
  simp only [active, expectedTag] at *
  bv_checked

private theorem shape (h : BitVec 2) (c : BitVec 3) (pop push : BitVec 1) (legal : c ≤ 4)
    (notEmpty : pop = 1 → c ≠ 0) (room : push = 1 → c < 4 ∨ pop = 1) :
    marks pop (some h) ++
      (addrs (if pop = 1 then h+1 else h) (c+push.setWidth 3-pop.setWidth 3)).map
        (fun k => if push = 1 ∧ k = h+c.setWidth 2 then none else some k) =
    (addrs h c).map some ++ marks push none := by decide +revert

private theorem map_marks (f : α → β) (b : BitVec 1) (x : α) :
    (marks b x).map f = marks b (f x) := by
  by_cases h : b = 1
  · simp only [marks, ite_eq_left h, List.map_cons, List.map_nil]
  · simp only [marks, ite_eq_right h, List.map_nil]

private def fetch (val : α) (cells : BitVec 2 → α) (k : Option (BitVec 2)) := k.elim val cells

private theorem lift_write (cells : BitVec 2 → α) (val : α) (push : BitVec 1) (tail k : BitVec 2) :
    fetch val cells (if push = 1 ∧ k = tail then none else some k) =
      (if push = 1 ∧ k = tail then val else cells k) := by split <;> rfl

/-- The order law for a single physical edge. Mapping abstract names to arbitrary
    payloads preserves repeated values and works for in-place full-ring exchange. -/
theorem fifo_edge (s : State) (hq cr va vb : BitVec 1) (cells : BitVec 2 → α) (val : α)
    (legal : s.count ≤ 4) :
    let g := gate s 0 hq cr
    let push := put g va vb
    marks g.pop (cells s.head) ++ queue (next s g va vb) (write cells g push val) =
      queue s cells ++ marks push val := by
  let g := gate s 0 hq cr
  let push := put g va vb
  have run : g.flush ≠ 1 := by simp only [g]; ring_bits
  have nonempty : g.pop = 1 → s.count ≠ 0 := by simp only [g]; ring_bits
  have room : push = 1 → s.count < 4 ∨ g.pop = 1 := by simp only [push,g]; ring_bits
  have pat := shape s.head s.count g.pop push legal nonempty room
  have lift := congrArg (List.map (fetch val cells)) pat
  dsimp only at lift ⊢
  simp only [List.map_append, map_marks, List.map_map, Function.comp_def, lift_write] at lift
  change marks g.pop (cells s.head) ++ queue (next s g va vb) (write cells g push val) =
    queue s cells ++ marks push val
  simp only [queue, next, ite_eq_right run]
  exact lift

structure Input (α : Type) where
  hq : BitVec 1
  cr : BitVec 1
  va : BitVec 1
  vb : BitVec 1
  payload : α

structure Journal (α : Type) where
  final : State
  cells : BitVec 2 → α
  accepted : List α
  certified : List α
  grants : List (BitVec 1)

def run (s : State) (cells : BitVec 2 → α) : List (Input α) → Journal α
  | [] => ⟨s,cells,[],[],[]⟩
  | i :: rest =>
    let g := gate s 0 i.hq i.cr
    let push := put g i.va i.vb
    let more := run (next s g i.va i.vb) (write cells g push i.payload) rest
    { more with
      accepted := marks push i.payload ++ more.accepted
      certified := marks g.pop (cells s.head) ++ more.certified
      grants := (if g.ca = 1 ∨ g.cb = 1 then [s.turn] else []) ++ more.grants }

/-- For every reset-free interval of every length, retiring certificates and residual
    physical contents exactly partition the old queue followed by all admissions. -/
theorem fifo_history (s : State) (cells : BitVec 2 → α) (inputs : List (Input α)) (legal : s.count ≤ 4) :
    let j := run s cells inputs
    j.certified ++ queue j.final j.cells = queue s cells ++ j.accepted := by
  induction inputs generalizing s cells with
  | nil => simp [run]
  | cons i tail ih =>
    let g := gate s 0 i.hq i.cr
    let n := next s g i.va i.vb
    let push := put g i.va i.vb
    let w := write cells g push i.payload
    let j := run n w tail
    have head := fifo_edge s i.hq i.cr i.va i.vb cells i.payload legal
    have more := ih n w (count_safe s 0 i.hq i.cr i.va i.vb)
    change (marks g.pop (cells s.head) ++ j.certified) ++ queue j.final j.cells =
      queue s cells ++ (marks push i.payload ++ j.accepted)
    rw [List.append_assoc, show j.certified ++ queue j.final j.cells = queue n w ++ j.accepted from more,
      ← List.append_assoc, show marks g.pop (cells s.head) ++ queue n w = queue s cells ++ marks push i.payload from head,
      List.append_assoc]

def alternating : BitVec 1 → Nat → List (BitVec 1)
  | _, 0 => []
  | start, n+1 => start :: alternating (~~~start) n

/-- The complete grant trace alternates even if a granted source has no valid word.
    Arbitrarily many full-ring cycles may separate consecutive capacity opportunities. -/
theorem fairness (s : State) (cells : BitVec 2 → α) (inputs : List (Input α)) (legal : s.count ≤ 4) :
    let grants := (run s cells inputs).grants
    grants = alternating s.turn grants.length := by
  induction inputs generalizing s cells with
  | nil => rfl
  | cons i tail ih =>
    let g := gate s 0 i.hq i.cr
    let n := next s g i.va i.vb
    let w := write cells g (put g i.va i.vb) i.payload
    let xs := (run n w tail).grants
    have old : xs = alternating n.turn xs.length := ih n w (count_safe _ _ _ _ _ _)
    have flush : g.flush ≠ 1 := by simp only [g]; ring_bits
    change ((if g.ca = 1 ∨ g.cb = 1 then [s.turn] else []) ++ xs) =
      alternating s.turn (((if g.ca = 1 ∨ g.cb = 1 then [s.turn] else []) ++ xs).length)
    by_cases credit : g.ca = 1 ∨ g.cb = 1
    · have t : n.turn = ~~~s.turn := by simp only [n,next,ite_eq_right flush,ite_eq_left credit]
      simpa only [ite_eq_left credit,List.cons_append,List.nil_append,List.length_cons,alternating,t] using
        congrArg (List.cons s.turn) old
    · have t : n.turn = s.turn := by simp only [n,next,ite_eq_right flush,ite_eq_right credit]
      simpa only [ite_eq_right credit,List.nil_append,t] using old

end Triad.Ring
