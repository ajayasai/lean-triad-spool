import Quartet.Alignment
import Quartet.JoinProof
import Duplex.ReplayService

namespace Quartet.Service

def resident (s : State) (lane right : Bool) := Alignment.hot (sourceOf s right) lane = 1
def image (s : State) (lane right : Bool) := Alignment.front (sourceOf s right) lane
def symbolAt (l r : Duplex.Store.Image) (n : Nat) :=
  Codec.encode (Duplex.Store.word l n ++ Duplex.Store.word r n)
def packet (l r : Duplex.Store.Image) := (List.range 130).map (symbolAt l r)
def offered (p : Pins) (lane : Bool) := if lane then p.v1 else p.v0
def stripe (p : Pins) (lane : Bool) := if lane then p.stripe1 else p.stripe0

/-- Receiver monitor using only public ready, valid and stripe pins. -/
def transfers (edge : State → Inputs → State × Pins) (s : State) (lane : Bool) : List Inputs → List (BitVec 192)
  | [] => []
  | i :: tail =>
    let n := (edge s i).1
    let p := (edge s i).2
    let more := transfers edge n lane tail
    if offered p lane = 1 ∧ sinkReady i lane = 1 then stripe p lane :: more else more

def credits (lane : Bool) : List Inputs → Nat
  | [] => 0
  | i :: tail => (sinkReady i lane).toNat + credits lane tail

private theorem view (s : State) (i : Inputs) (lane : Bool) :
    offered (step s i).2 lane = (gateOf s i lane).v ∧
    stripe (step s i).2 lane = Codec.encode (gateOf s i lane).pair := by cases lane <;> exact ⟨rfl,rfl⟩

private theorem unmuted (s : State) (i : Inputs) (lane : Bool) (ok : Alignment.Invariant s)
    (run : i.rst = 0) (noRetry : rewind i lane = 0) : (gateOf s i lane).flush = 0 := by
  have bounded := ok.bound lane
  simp only [gateOf, Join.gate, Join.active, run, noRetry, bounded]
  rfl

private theorem source_valid (s : State) (i : Inputs) (lane right : Bool) (ok : Alignment.Invariant s)
    (run : i.rst = 0) (noRetry : rewind i lane = 0) (live : resident s lane right) :
    validPin (sideRun s i right).2 lane = 1 := by
  let d := sourceOf s right
  let u := sideInput s i right
  have m := (Duplex.Ctrl.reader_motion (Duplex.controlOf d) (Duplex.command d u) lane (ok.side lane right).legal run).1
  have pass : Duplex.Ctrl.retryIn (Duplex.command d u) lane = (gateOf s i lane).flush := by cases lane <;> rfl
  have v := m.mpr ⟨live, pass.trans (unmuted s i lane ok run noRetry)⟩
  cases lane <;> exact v

theorem owned_next (s : State) (i : Inputs) (lane right : Bool) (ok : Alignment.Invariant s)
    (run : i.rst = 0) (live : resident s lane right)
    (stay : ¬((gateOf s i lane).send = 1 ∧ (joinOf s lane).pos = 129)) :
    resident (step s i).1 lane right ∧ image (step s i).1 lane right = image s lane right := by
  let d := sourceOf s right
  let u := sideInput s i right
  have noPop : Duplex.Ctrl.retire (Duplex.outcome d u) lane ≠ 1 :=
    fun h => stay ((Alignment.joint_retirement s i lane right ok run).mp h)
  have legal := (ok.side lane right).legal
  have hot := Duplex.Ctrl.live_after (Duplex.controlOf d) (Duplex.command d u) lane legal run live noPop
  have same := Duplex.front_holds d u lane legal run live noPop
  simp only [resident, image, side_edge]
  exact ⟨hot, same⟩

private theorem exact_stripe (s : State) (i : Inputs) (lane : Bool) (ok : Alignment.Invariant s)
    (v : (gateOf s i lane).v = 1) :
    stripe (step s i).2 lane = symbolAt (image s lane false) (image s lane true) (joinOf s lane).pos.toNat := by
  let j := joinOf s lane
  obtain ⟨_, visible, _, out⟩ := Join.public_gate j i.rst (rewind i lane) (sinkReady i lane)
  obtain ⟨_,hl,hr⟩ := visible.mp v
  have l := ((ok.side lane false).buffered hl).2
  have r := ((ok.side lane true).buffered hr).2
  change j.dl = Duplex.Store.read (image s lane false) j.pos at l
  change j.dr = Duplex.Store.read (image s lane true) j.pos at r
  change (gateOf s i lane).pair = (if (gateOf s i lane).v = 1 then j.dl ++ j.dr else 0) at out
  rw [(view s i lane).2, out, ite_eq_left v, l, r]
  rfl

private theorem suffix (l r : Duplex.Store.Image) (k : Nat) (hk : k < 130) :
    (packet l r).drop k = symbolAt l r k :: (packet l r).drop (k+1) := by
  have within : k < (packet l r).length := by simpa [packet] using hk
  rw [List.drop_eq_getElem_cons within]
  simp [packet]

/-- A resident pair completes within its remaining credits. Stalled cycles can fill
    an empty half, including peeking a trailer, without costing an extra ready edge. -/
theorem delivered (s : State) (lane : Bool) (traffic : List Inputs) (ok : Alignment.Invariant s)
    (live : ∀ right, resident s lane right)
    (ordinary : ∀ i ∈ traffic, i.rst = 0 ∧ rewind i lane = 0)
    (enough : Join.remaining (joinOf s lane) ≤ credits lane traffic) :
    let k := (joinOf s lane).pos.toNat
    (transfers step s lane traffic).take (130-k) = (packet (image s lane false) (image s lane true)).drop k := by
  dsimp only
  induction traffic generalizing s with
  | nil =>
    have bound : (joinOf s lane).pos.toNat ≤ 129 := ok.bound lane
    simp only [Join.remaining, credits] at enough
    omega
  | cons i tail ih =>
    let j := joinOf s lane
    let g := gateOf s i lane
    let n := (step s i).1
    let l := image s lane false
    let r := image s lane true
    have bound : j.pos ≤ 129 := ok.bound lane
    have kt : j.pos.toNat < 130 := (by decide : ∀ p : BitVec 8, p ≤ 129 → p.toNat < 130) _ bound
    obtain ⟨run,again⟩ := ordinary i (by simp)
    have nextOrd := fun x (hx : x ∈ tail) => ordinary x (List.mem_cons_of_mem _ hx)
    have wire : (offered (step s i).2 lane = 1 ∧ sinkReady i lane = 1) ↔ g.send = 1 := by
      rw [(view s i lane).1]
      exact (Join.public_gate j i.rst (rewind i lane) (sinkReady i lane)).2.2.1.symm
    by_cases endNow : g.send = 1 ∧ j.pos = 129
    · have vis := (wire.mpr endNow.1).1
      rw [(view s i lane).1] at vis
      have term := exact_stripe s i lane ok vis
      change stripe (step s i).2 lane = symbolAt l r j.pos.toNat at term
      change (transfers step s lane (i :: tail)).take (130-j.pos.toNat) = (packet l r).drop j.pos.toNat
      rw [transfers, ite_eq_left (wire.mpr endNow.1), term, endNow.2]
      change [symbolAt l r 129] = (packet l r).drop 129
      rw [suffix _ _ _ (by decide)]
      have done_ : (packet l r).drop 130 = [] := List.drop_eq_nil_iff.mpr (by simp [packet])
      rw [done_]
    · have owned := fun b => owned_next s i lane b ok run (live b) endNow
      have raw := fun b => source_valid s i lane b ok run again (live b)
      have nextJ : joinOf n lane = Join.next j (Join.gate j 0 0 (sinkReady i lane)) 1 1
          (wordPin (sideRun s i false).2 lane) (wordPin (sideRun s i true).2 lane) := by
        rw [show joinOf n lane = nextJoin s i lane from join_edge s i lane]
        simp only [nextJoin, gateOf, raw, run, again, j]
      have gg : g = Join.gate j 0 0 (sinkReady i lane) := by simp only [g,gateOf,run,again,j]
      have nc := Join.rank_credit j (sinkReady i lane) (wordPin (sideRun s i false).2 lane)
        (wordPin (sideRun s i true).2 lane) bound (by rw [←gg]; exact endNow)
      rw [←nextJ] at nc
      change Join.remaining j ≤ (sinkReady i lane).toNat + credits lane tail at enough
      have enough' : Join.remaining (joinOf n lane) ≤ credits lane tail := by omega
      have keep := ih n (Alignment.advance s i ok) (fun b => (owned b).1) nextOrd enough'

      have sameL : image n lane false = l := (owned false).2
      have sameR : image n lane true = r := (owned true).2
      rw [sameL, sameR] at keep
      have motion := Join.public_position j i.rst (rewind i lane) (sinkReady i lane)
        (validPin (sideRun s i false).2 lane) (validPin (sideRun s i true).2 lane)
        (wordPin (sideRun s i false).2 lane) (wordPin (sideRun s i true).2 lane)
      change (nextJoin s i lane).pos = (if g.flush = 1 ∨ (g.send = 1 ∧ j.pos = 129) then 0 else
        if g.send = 1 then j.pos+1 else j.pos) at motion
      rw [←join_edge s i lane] at motion
      change (joinOf n lane).pos = _ at motion
      have noFlush : g.flush ≠ 1 := by rw [show g.flush = 0 from unmuted s i lane ok run again]; decide
      rw [ite_eq_right (fun h => h.elim noFlush endNow)] at motion
      change (transfers step s lane (i :: tail)).take (130-j.pos.toNat) = (packet l r).drop j.pos.toNat
      by_cases fire : g.send = 1
      · have vis := (wire.mpr fire).1
        rw [(view s i lane).1] at vis
        have term : stripe (step s i).2 lane = symbolAt l r j.pos.toNat := exact_stripe s i lane ok vis
        have notLast := fun last => endNow ⟨fire,last⟩
        have inc := (by decide : ∀ x : BitVec 8, x ≤ 129 → x ≠ 129 → (x+1).toNat = x.toNat+1)
          _ bound notLast
        rw [ite_eq_left fire] at motion
        rw [motion, inc] at keep
        rw [transfers, ite_eq_left (wire.mpr fire), term, suffix l r j.pos.toNat kt]
        have count : 130-j.pos.toNat = (130-(j.pos.toNat+1))+1 := by omega
        rw [count, List.take_succ_cons]
        exact congrArg (List.cons (symbolAt l r j.pos.toNat)) keep
      · rw [ite_eq_right fire] at motion
        rw [motion] at keep
        rw [transfers, ite_eq_right (fun h => fire (wire.mp h))]
        exact keep

/-- A retry at any partial position restarts both original packets. Stalls and
    retries by the other subscriber are unrestricted, including on the retry edge. -/
theorem retry_delivery (s : State) (i : Inputs) (lane : Bool) (traffic : List Inputs)
    (ok : Alignment.Invariant s) (live : ∀ right, resident s lane right)
    (run : i.rst = 0) (retry : rewind i lane = 1)
    (ordinary : ∀ x ∈ traffic, x.rst = 0 ∧ rewind x lane = 0)
    (enough : 132 ≤ credits lane traffic) :
    (transfers step s lane (i::traffic)).take 130 = packet (image s lane false) (image s lane true) := by
  let n := (step s i).1
  let j := joinOf s lane
  let g := gateOf s i lane
  have clear := Join.clears j i.rst (rewind i lane) (sinkReady i lane)
    (validPin (sideRun s i false).2 lane) (validPin (sideRun s i true).2 lane)
    (wordPin (sideRun s i false).2 lane) (wordPin (sideRun s i true).2 lane) (Or.inr (Or.inl retry))
  have mute : g.v = 0 := clear.1
  have silent : offered (step s i).2 lane ≠ 1 := by rw [(view s i lane).1, mute]; decide
  have start : joinOf n lane = Join.initial := (join_edge s i lane).trans clear.2.2.2.2
  have stay : ¬(g.send = 1 ∧ j.pos = 129) := by
    intro h
    have vis := ((Join.public_gate j i.rst (rewind i lane) (sinkReady i lane)).2.2.1.mp h.1).1
    exact silent ((view s i lane).1.trans vis)
  have owned := fun r => owned_next s i lane r ok run (live r) stay
  have budget : Join.remaining (joinOf n lane) ≤ credits lane traffic := by rw [start]; exact enough
  have full := delivered n lane traffic (Alignment.advance s i ok) (fun r => (owned r).1) ordinary budget
  dsimp only at full
  rw [start, show image n lane false = image s lane false from (owned false).2,
    show image n lane true = image s lane true from (owned true).2] at full
  rw [transfers, ite_eq_right (fun h => silent h.1)]
  exact full

end Quartet.Service
