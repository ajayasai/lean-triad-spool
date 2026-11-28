import Quartet.Codec

namespace Triad.Dispersion

abbrev Nodes := BitVec 64 × BitVec 64 × BitVec 64

/-- Physical node order for the three two-shard fragments. Layout 3 aliases layout 0. -/
def distribute {α : Type} (layout : BitVec 2) (u v w : α) : α × α × α :=
  if layout = 1 then (w,u,v) else if layout = 2 then (v,w,u) else (u,v,w)

def restore {α : Type} (layout : BitVec 2) (n0 n1 n2 : α) : α × α × α :=
  if layout = 1 then (n1,n2,n0) else if layout = 2 then (n2,n0,n1) else (n0,n1,n2)

def scatter (layout : BitVec 2) (stripe : BitVec 192) : Nodes :=
  distribute layout (stripe.extractLsb' 128 64) (stripe.extractLsb' 64 64) (stripe.extractLsb' 0 64)

def erasedPair (available : Bool) : BitVec 2 := if available then 0 else 3

def erasures (layout : BitVec 2) (present : BitVec 3) : BitVec 6 :=
  let (u,v,w) := restore layout (present.getLsbD 0) (present.getLsbD 1) (present.getLsbD 2)
  erasedPair w ++ erasedPair v ++ erasedPair u

def gather (layout : BitVec 2) (present : BitVec 3) (n0 n1 n2 : BitVec 64) : BitVec 192 × BitVec 6 :=
  let (u,v,w) := restore layout n0 n1 n2
  (u ++ v ++ w, erasures layout present)

/-- An absent node's entire return value is unconstrained. -/
def Agree (present : BitVec 3) (sent got : Nodes) : Prop :=
  (present.getLsbD 0 = true → got.1 = sent.1) ∧
  (present.getLsbD 1 = true → got.2.1 = sent.2.1) ∧
  (present.getLsbD 2 = true → got.2.2 = sent.2.2)

def nodeCount (present : BitVec 3) : Nat := (List.range 3).countP present.getLsbD

end Triad.Dispersion
