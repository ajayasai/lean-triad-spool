import Triad.RingProof

namespace Triad.Ring

/-- Mathematical admission counters between resets. These counters never wrap. -/
structure Tally where
  a : Nat
  b : Nat

def Tally.total (t : Tally) := t.a + t.b

def labels (s : State) (t : Tally) : Prop :=
  s.tag = BitVec.ofNat 16 t.total ∧ s.layout = BitVec.ofNat 2 (t.total % 3) ∧
  s.pa = BitVec.ofNat 8 (t.a % 130) ∧ s.pb = BitVec.ofNat 8 (t.b % 130)

def updateTally (t : Tally) (g : Gate) (va vb : BitVec 1) : Tally :=
  ⟨if g.ca = 1 ∧ va = 1 then t.a+1 else t.a, if g.cb = 1 ∧ vb = 1 then t.b+1 else t.b⟩

theorem initial_labels : labels initial ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

private theorem tag_succ (n : Nat) : BitVec.ofNat 16 n + 1 = BitVec.ofNat 16 (n+1) :=
  (BitVec.ofNat_add n 1).symm

private theorem layout_succ (n : Nat) : bumpLayout (BitVec.ofNat 2 (n%3)) = BitVec.ofNat 2 ((n+1)%3) := by
  have small : ∀ i : Fin 3, bumpLayout (BitVec.ofNat 2 i.val) = BitVec.ofNat 2 ((i.val+1)%3) := by decide
  simpa only [Nat.mod_add_mod] using small ⟨n%3, Nat.mod_lt _ (by decide)⟩

private theorem position_succ (n : Nat) :
    bumpPosition (BitVec.ofNat 8 (n%130)) = BitVec.ofNat 8 ((n+1)%130) := by
  have small : ∀ i : Fin 130, bumpPosition (BitVec.ofNat 8 i.val) = BitVec.ofNat 8 ((i.val+1)%130) := by decide
  simpa only [Nat.mod_add_mod] using small ⟨n%130, Nat.mod_lt _ (by decide)⟩

/-- An admitted stripe advances exactly its own archive word counter and the
    global tag and layout. The tag and position statements include every wrap. -/
theorem labels_next (s : State) (t : Tally) (hq cr va vb : BitVec 1)
    (legal : s.count ≤ 4) (before : labels s t) :
    let g := gate s 0 hq cr
    labels (next s g va vb) (updateTally t g va vb) := by
  let g := gate s 0 hq cr
  have run : g.flush ≠ 1 := by
    intro h
    rcases (gate_law s 0 hq cr).1.mp h with z|bad
    · contradiction
    · bv_checked
  have law := admission s 0 hq cr va vb
  obtain ⟨ht,hl,ha,hb⟩ := before
  change labels (next s g va vb) (updateTally t g va vb)
  by_cases a : g.ca = 1 ∧ va = 1
  · have b : ¬(g.cb = 1 ∧ vb = 1) := fun h => law.2.1 ⟨a.1,h.1⟩
    have fire : put g va vb = 1 := law.1.mpr (Or.inl a)
    simp only [labels, next, updateTally, ite_eq_right run, ite_eq_left fire, ite_eq_left a, ite_eq_right b,
      ht,hl,ha,hb,tag_succ, layout_succ, position_succ, Tally.total, Nat.add_right_comm]
    repeat' constructor
  · by_cases b : g.cb = 1 ∧ vb = 1
    · have fire : put g va vb = 1 := law.1.mpr (Or.inr b)
      simp only [labels, next, updateTally, ite_eq_right run, ite_eq_left fire, ite_eq_right a, ite_eq_left b,
        ht,hl,ha,hb,tag_succ,layout_succ,position_succ, Tally.total, Nat.add_assoc]
      repeat' constructor
    · have fire : put g va vb ≠ 1 := fun h => (law.1.mp h).elim a b
      simp only [labels, next, updateTally, ite_eq_right run, ite_eq_right fire, ite_eq_right a, ite_eq_right b,
        ht,hl,ha,hb]
      repeat' constructor

end Triad.Ring
