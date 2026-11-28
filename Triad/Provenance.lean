import Triad.Acquisition
import Triad.Journal
import Triad.Refinement

namespace Triad

theorem after_append (s : State) (xs ys : List Inputs) : after s (xs++ys) = after (after s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem snoc_ind {M : List Inputs → Prop} (xs : List Inputs) (nil : M [])
    (snoc : ∀ ys i, M ys → M (ys++[i])) : M xs := by
  have go (pr rest : List Inputs) (h : M pr) : M (pr++rest) := by
    induction rest generalizing pr with
    | nil => simpa only [List.append_nil] using h
    | cons i tail ih => simpa only [List.append_assoc,List.singleton_append] using ih (pr++[i]) (snoc pr i h)
  exact go [] xs nil

/-- Every physical slot always holds an encoded word, including reset and cleared slots. -/
theorem encoded_row (xs : List Inputs) (k : BitVec 2) :
    ∃ d : BitVec 128, ((after initial xs).rows.get k).payload.stripe = Quartet.Codec.encode d := by
  induction xs using snoc_ind with
  | nil =>
    refine ⟨0,?_⟩
    change ((Four.tab (fun _ => Row.initial)).get k).payload.stripe = _
    rw [Four.get_tab]; decide
  | snoc xs i ih =>
    let s := after initial xs
    rw [after_append]
    change ∃ d, ((step s i).1.rows.get k).payload.stripe = Quartet.Codec.encode d
    rw [row_edge]
    let r := routeAt s i k
    change ∃ d, (Row.next (s.rows.get k) r.issue r.receipt r.clear r.load (incoming s i)).payload.stripe = Quartet.Codec.encode d
    by_cases loaded : r.load=1
    · have push_ := ((Journal.route_controls s i k).1.mp loaded).1
      exact ⟨scienceWord s, by simpa only [Row.next,ite_eq_left loaded,Row.fresh] using
        (admitted_science s i (acquired xs) push_).2⟩
    · by_cases clear : r.clear=1
      · exact ⟨0,by simp only [Row.next,ite_eq_right loaded,ite_eq_left clear]; decide⟩
      · simpa only [Row.next,ite_eq_right loaded,ite_eq_right clear] using ih

/-- None of the suffix edges clear or reallocate this particular physical row. -/
def sameLifetime (k : BitVec 2) (s : State) : List Inputs → Prop
  | [] => True
  | i::xs => (routeAt s i k).clear ≠ 1 ∧ (routeAt s i k).load ≠ 1 ∧ sameLifetime k (step s i).1 xs

private theorem lifetime_snoc (k : BitVec 2) (s : State) (xs : List Inputs) (i : Inputs)
    (old : sameLifetime k s xs) (clear : (routeAt (after s xs) i k).clear ≠ 1)
    (load : (routeAt (after s xs) i k).load ≠ 1) : sameLifetime k s (xs++[i]) := by
  induction xs generalizing s with
  | nil => exact ⟨clear,load,trivial⟩
  | cons a rest ih => exact ⟨old.1,old.2.1,ih _ old.2.2 clear load⟩

/-- An allocation witness identifies the actual admission edge, the source pair at
    that edge, and uninterrupted ownership through the rest of the supplied trace. -/
def Origin (k : BitVec 2) (xs : List Inputs) (payload : Row.Payload) : Prop :=
  ∃ pre i tail, xs=pre++i::tail ∧
    let s := after initial pre
    push s i=1 ∧ (gate s i).tail=k ∧ payload=incoming s i ∧
    payload.stripe=Quartet.Codec.encode (scienceWord s) ∧
    payload.pos=(coreOf s (selected s)).j1.pos ∧ sameLifetime k (step s i).1 tail

theorem occupied_origin (xs : List Inputs) (k : BitVec 2)
    (live : Ring.active (after initial xs).ring k) : Origin k xs ((after initial xs).rows.get k).payload := by
  induction xs using snoc_ind with
  | nil =>
    obtain ⟨_,h⟩ := live
    exact False.elim ((by decide : ∀ x : BitVec 2, ¬ (x-0).setWidth 3 < (0 : BitVec 3)) k h)
  | snoc xs i ih =>
    let s := after initial xs
    let g := gate s i
    rw [after_append] at live ⊢
    change Ring.active (step s i).1.ring k at live
    change Origin k (xs++[i]) ((step s i).1.rows.get k).payload
    have z : i.rst=0 := by
      by_cases h : i.rst=0
      · exact h
      exfalso
      have one := (by decide : ∀ b : BitVec 1, b ≠ 0 → b=1) _ h
      have reset := (Ring.clears s.ring i.rst (headVote s) i.commit_ready (Journal.va s i) (Journal.vb s i) (Or.inl one)).2.2.2.2.2.2
      have zero : (step s i).1.ring = Ring.initial := reset
      rw [zero] at live
      exact (by decide : ∀ j, ¬ Ring.active Ring.initial j) k live
    have legal := (Journal.reachable xs).legal
    have data := Journal.physical_write s i k z legal live
    change ((step s i).1.rows.get k).payload =
      (if push s i=1 ∧ k=g.tail then incoming s i else (s.rows.get k).payload) at data
    by_cases newRow : push s i=1 ∧ k=g.tail
    · rw [ite_eq_left newRow] at data
      obtain ⟨pos,code⟩ := admitted_science s i (acquired xs) newRow.1
      exact ⟨xs,i,[],rfl,newRow.1,newRow.2.symm,data,data ▸ code,data ▸ pos,trivial⟩
    · rw [ite_eq_right newRow] at data
      have gateEq : Ring.gate s.ring 0 (headVote s) i.commit_ready = g := by simp only [g,gate,z]
      have held := Ring.retained s.ring (headVote s) i.commit_ready (Journal.va s i) (Journal.vb s i) k legal
      dsimp only at held
      rw [gateEq] at held
      have before := held live newRow
      have notLoad := fun h => newRow ⟨((Journal.route_controls s i k).1.mp h).1,((Journal.route_controls s i k).1.mp h).2.symm⟩
      have notClear : (routeAt s i k).clear ≠ 1 := by
        intro clear
        rcases (Journal.route_controls s i k).2.mp clear with f|pop
        · rcases (Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).1.mp f with reset|bad
          · rw [z] at reset; contradiction
          · exact (by decide : ∀ c : BitVec 3, c ≤ 4 → ¬4 < c) _ legal bad
        · exact before.2 ⟨pop.1,pop.2.symm⟩
      obtain ⟨pre,a,tail,split_,push_,slot,val,encoded,pos,life⟩ := ih before.1
      have stateEq : after (step (after initial pre) a).1 tail = s := by
        change _ = after initial xs
        rw [split_,after_append]; rfl
      refine ⟨pre,a,tail++[i],by simp only [split_,List.append_assoc,List.cons_append],push_,slot,data.trans val,
        (congrArg Row.Payload.stripe data).trans encoded,(congrArg Row.Payload.pos data).trans pos,?_⟩
      apply lifetime_snoc _ _ _ _ life <;> rwa [stateEq]

/-- Every offered certificate names the source data from a unique slot lifetime. -/
theorem rtl_certificate_origin (xs : List Inputs) (i : Inputs) :
    let s := (observe Net.triad_spool initial xs).1
    (Net.triad_spool s i).2.cv=1 → Origin s.ring.head xs (s.rows.get s.ring.head).payload := by
  rw [final_state,machine_refines]
  dsimp only
  let s := after initial xs
  intro valid
  obtain ⟨_,nonempty,_⟩ := (Ring.gate_law s.ring i.rst (headVote s) i.commit_ready).2.1.mp valid
  apply occupied_origin
  have legal := (Journal.reachable xs).legal
  change Ring.active s.ring s.ring.head
  refine ⟨legal,?_⟩
  have h := (by decide : ∀ (k : BitVec 2) (c : BitVec 3), c≠0 → (k-k).setWidth 3<c) s.ring.head s.ring.count nonempty
  exact h

end Triad
