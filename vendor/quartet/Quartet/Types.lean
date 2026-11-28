import Duplex.Types
import Quartet.Join

namespace Quartet

structure Capture where
  in_valid : BitVec 1
  cut : BitVec 1
  a_v0 : BitVec 1
  a_v1 : BitVec 1
  a_m0 : BitVec 4
  a_m1 : BitVec 4
  a_pairs : BitVec 16
  a_lags : BitVec 8
  b_v0 : BitVec 1
  b_v1 : BitVec 1
  b_m0 : BitVec 4
  b_m1 : BitVec 4
  b_pairs : BitVec 16
  b_lags : BitVec 8
  deriving DecidableEq

structure Inputs where
  rst : BitVec 1
  left : Capture
  right : Capture
  t0 : BitVec 1
  t1 : BitVec 1
  retry0 : BitVec 1
  retry1 : BitVec 1
  rx_stripe : BitVec 192
  erase : BitVec 6
  deriving DecidableEq

structure State where
  left : Duplex.State
  right : Duplex.State
  j0 : Join.State
  j1 : Join.State

structure Pins where
  l_ready : BitVec 1
  r_ready : BitVec 1
  v0 : BitVec 1
  v1 : BitVec 1
  stripe0 : BitVec 192
  stripe1 : BitVec 192
  repair_data : BitVec 128
  repair_ok : BitVec 1
  deriving DecidableEq

def initial : State := ⟨Duplex.initial, Duplex.initial, Join.initial, Join.initial⟩
end Quartet
