import Quartet.Join
import Photon.Checked

namespace Quartet.Join

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def held (s : State) (right : Bool) := if right then s.hr else s.hl
def data (s : State) (right : Bool) := if right then s.dr else s.dl
def ready (g : Gate) (right : Bool) := if right then g.rr else g.rl

local macro "join_bits" : tactic => `(tactic|
  (simp only [gate, active, admission, next, captures, writeSide, initial,
    held, data, ready, sourcePos] at * <;> bv_checked))

/-- The buffered output is visible together with both halves, or is entirely zero. -/
theorem public_gate (s : State) (rst retry t : BitVec 1) :
    let g := gate s rst retry t
    (g.flush = 1 ↔ rst = 1 ∨ retry = 1 ∨ s.pos > 129) ∧
    (g.v = 1 ↔ g.flush = 0 ∧ s.hl = 1 ∧ s.hr = 1) ∧
    (g.send = 1 ↔ g.v = 1 ∧ t = 1) ∧
    g.pair = (if g.v = 1 then s.dl ++ s.dr else 0) := by join_bits

/-- Reset, retry and an invalid public cursor discard both partial holdings together. -/
theorem clears (s : State) (rst retry t vl vr : BitVec 1) (wl wr : BitVec 64)
    (bad : rst = 1 ∨ retry = 1 ∨ s.pos > 129) :
    let g := gate s rst retry t
    g.v = 0 ∧ g.rl = 0 ∧ g.rr = 0 ∧ g.pair = 0 ∧
    next s g vl vr wl wr = initial := by
  obtain ⟨flush,_,_,_⟩ := public_gate s rst retry t
  have f := flush.mpr bad
  dsimp only
  have z : next s (gate s rst retry t) vl vr wl wr = initial := by simp only [next, f, ite_true, initial]
  exact ⟨by join_bits, by join_bits, by join_bits, by join_bits, z⟩

theorem legal_after_edge (s : State) (rst retry t vl vr : BitVec 1) (wl wr : BitVec 64) :
    (next s (gate s rst retry t) vl vr wl wr).pos ≤ 129 := by join_bits

theorem public_position (s : State) (rst retry t vl vr : BitVec 1) (wl wr : BitVec 64) :
    let g := gate s rst retry t
    (next s g vl vr wl wr).pos =
      if g.flush = 1 ∨ (g.send = 1 ∧ s.pos = 129) then 0
      else if g.send = 1 then s.pos + 1 else s.pos := by join_bits

/-- An already visible pair remains offered with identical payload through a stall. -/
theorem stall_holds (s : State) (t vl vr : BitVec 1) (wl wr : BitVec 64)
    (present : (gate s 0 0 t).v = 1) (stall : t = 0) :
    next s (gate s 0 0 t) vl vr wl wr = s := by
  apply State.ext <;> join_bits

/-- A public trailer transfer is the only event that can release either source trailer. -/
theorem trailer_barrier (s : State) (rst retry t vl vr : BitVec 1) (wl wr : BitVec 64)
    (last : s.pos = 129) :
    let g := gate s rst retry t
    g.rl = g.send ∧ g.rr = g.send ∧ (g.send = 1 → next s g vl vr wl wr = initial) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · join_bits
  · join_bits
  · intro h
    apply State.ext <;> join_bits

/-- A ready source can present its trailer to an empty holding register without
    transferring the trailer, and the other source may arrive on another edge. -/
theorem trailer_copy (s : State) (right : Bool) (t vl vr : BitVec 1) (wl wr : BitVec 64)
    (last : s.pos = 129) (empty : held s right = 0) (valid : (if right then vr else vl) = 1) :
    let g := gate s 0 0 t
    let n := next s g vl vr wl wr
    g.send = 0 ∧ ready g right = 0 ∧ held n right = 1 ∧
      data n right = (if right then wr else wl) := by
  cases right <;> join_bits

/-- A physical source cursor agrees with the join's public cursor plus one held
    ordinary word. A peeked trailer must remain valid until its retirement. -/
theorem cursor_alignment (s : State) (right : Bool) (rst retry t vl vr : BitVec 1)
    (wl wr : BitVec 64)
    (stable : s.pos = 129 → held s right = 1 → (if right then vr else vl) = 1) :
    let g := gate s rst retry t
    let n := next s g vl vr wl wr
    let u := sourcePos s.pos (held s right)
    let raw := if right then vr else vl
    sourcePos n.pos (held n right) = if g.flush = 1 then 0 else
      if ready g right = 1 ∧ raw = 1 then (if u = 129 then 0 else u+1) else u := by
  cases right <;> join_bits

structure Arrival where
  vl : BitVec 1
  vr : BitVec 1
  wl : BitVec 64
  wr : BitVec 64

def advance (s : State) (a : Arrival) := next s (gate s 0 0 1) a.vl a.vr a.wl a.wr

/-- Number of edges through and including the pending trailer assuming both sources
    continuously present a word, the receiver is always ready, and there is no retry. -/
def remaining (s : State) : Nat :=
  (130 - s.pos.toNat) + (if s.pos < 129 then 1 else 0) +
    (if s.hl = 1 ∧ s.hr = 1 then 0 else 1)

def retiring (s : State) : Prop := s.pos = 129 ∧ (gate s 0 0 1).send = 1
instance (s : State) : Decidable (retiring s) := by unfold retiring; infer_instance

private theorem rank_step (s : State) (a : Arrival) (legal : s.pos ≤ 129)
    (vl : a.vl = 1) (vr : a.vr = 1) :
    if retiring s then remaining s = 1 else remaining s = remaining (advance s a) + 1 := by
  have bounded : s.pos.toNat ≤ 129 := legal
  by_cases both : s.hl = 1 ∧ s.hr = 1
  · have fire : (gate s 0 0 1).send = 1 := by join_bits
    by_cases last : s.pos = 129
    · have done_ : retiring s := ⟨last,fire⟩
      simp [done_, remaining, both, last]
    · have notDone : ¬retiring s := fun h => last h.1
      have pre : s.pos < 129 := by bv_checked
      have inc : (s.pos+1).toNat = s.pos.toNat+1 := by
        have small : ∀ p : BitVec 8, p < 129 → (p+1).toNat = p.toNat+1 := by decide
        exact small _ pre
      have pos : (advance s a).pos = s.pos+1 := by unfold advance; join_bits
      by_cases boundary : s.pos = 128
      · have empty : ¬((advance s a).hl = 1 ∧ (advance s a).hr = 1) := by unfold advance; join_bits
        rw [ite_eq_right notDone]
        simp only [remaining, both, empty, ite_false, pos, boundary]
        decide
      · have hold : (advance s a).hl = 1 ∧ (advance s a).hr = 1 := by unfold advance; join_bits
        have later : s.pos + 1 < 129 := by bv_checked
        rw [ite_eq_right notDone]
        simp only [remaining, both, pre, pos, later, hold, inc, ite_true]
        omega
  · have idle : (gate s 0 0 1).send = 0 := by join_bits
    have notDone : ¬retiring s := by
      intro h
      have fires := h.2
      rw [idle] at fires
      contradiction
    have pos : (advance s a).pos = s.pos := by unfold advance; join_bits
    have full : (advance s a).hl = 1 ∧ (advance s a).hr = 1 := by unfold advance; join_bits
    rw [ite_eq_right notDone]
    change remaining s = remaining (advance s a) + 1
    unfold remaining
    rw [ite_eq_right both, ite_eq_left full, pos]

/-- With both source words present, a ready edge consumes one service credit up
    to the terminal retirement. A stalled edge can prefill and never incurs debt. -/
theorem rank_credit (s : State) (t : BitVec 1) (wl wr : BitVec 64) (ok : s.pos ≤ 129)
    (keep : ¬((gate s 0 0 t).send = 1 ∧ s.pos = 129)) :
    remaining (next s (gate s 0 0 t) 1 1 wl wr) + t.toNat ≤ remaining s := by
  have bs : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bs t with h|h <;> subst t
  · let n := next s (gate s 0 0 0) 1 1 wl wr
    have same : n.pos = s.pos := by dsimp only [n]; join_bits
    have full : n.hl = 1 ∧ n.hr = 1 := by dsimp only [n]; join_bits
    change remaining n + 0 ≤ remaining s
    unfold remaining
    rw [ite_eq_left full, same]
    omega
  · have notDone : ¬retiring s := fun h => keep ⟨h.2,h.1⟩
    have h := rank_step s ⟨1,1,wl,wr⟩ ok rfl rfl
    rw [ite_eq_right notDone] at h
    exact Nat.le_of_eq h.symm

def completes (s : State) : List Arrival → Bool
  | [] => false
  | a :: rest => if retiring s then true else completes (advance s a) rest

/-- A fully supplied header-to-trailer attempt from reset finishes within 132 clocks:
    130 transfer edges, one initial fill and one trailer peek. -/
theorem service_bound (s : State) (traffic : List Arrival) (legal : s.pos ≤ 129)
    (supplied : ∀ a ∈ traffic, a.vl = 1 ∧ a.vr = 1)
    (time : remaining s ≤ traffic.length) : completes s traffic = true := by
  induction traffic generalizing s with
  | nil =>
    have bound : s.pos.toNat ≤ 129 := legal
    simp only [List.length_nil, remaining] at time
    omega
  | cons a tail ih =>
    obtain ⟨l,r⟩ := supplied a (by simp)
    have h := rank_step s a legal l r
    by_cases done_ : retiring s
    · simp [completes, done_]
    · rw [ite_eq_right done_] at h
      rw [completes, ite_eq_right done_]
      apply ih (advance s a) (legal_after_edge _ _ _ _ _ _ _ _)
      · intro d mem
        exact supplied d (List.mem_cons_of_mem _ mem)
      · simp only [List.length_cons] at time
        omega

theorem header_service (traffic : List Arrival) (len : 132 ≤ traffic.length)
    (present : ∀ a ∈ traffic, a.vl = 1 ∧ a.vr = 1) : completes initial traffic = true := by
  exact service_bound initial traffic (by decide) present (by simpa [remaining,initial] using len)

end Quartet.Join
