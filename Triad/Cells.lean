-- Generated from the Triad combinational netlist.
import Std

namespace Triad.Net

set_option maxRecDepth 65536

def ts_quorum
    («acked» : BitVec 3) : BitVec 1 :=
  let w0 : BitVec 2 := ((0 : BitVec 1) ++ (BitVec.extractLsb' 0 1 «acked»)) + ((0 : BitVec 1) ++ (BitVec.extractLsb' 1 1 «acked»))
  let w1 : BitVec 2 := w0 + ((0 : BitVec 1) ++ (BitVec.extractLsb' 2 1 «acked»))
  let w2 : BitVec 1 := BitVec.ofBool (decide (w1 ≥ (2 : BitVec 2)))
  w2

def ts_row
    («tag» : BitVec 16) («src» : BitVec 1) («pos» : BitVec 8) («layout» : BitVec 2) («stripe» : BitVec 192) («issued» : BitVec 3) («acked» : BitVec 3) («issue» : BitVec 3) («receipt» : BitVec 3) («clear» : BitVec 1) («load» : BitVec 1) («in_tag» : BitVec 16) («in_src» : BitVec 1) («in_pos» : BitVec 8) («in_layout» : BitVec 2) («in_stripe» : BitVec 192) : BitVec 16 × BitVec 1 × BitVec 8 × BitVec 2 × BitVec 192 × BitVec 3 × BitVec 3 :=
  let w0 : BitVec 219 := if «clear» = 1 then (0 : BitVec 219) else («tag» ++ «src» ++ «pos» ++ «layout» ++ «stripe»)
  let w1 : BitVec 219 := if «load» = 1 then («in_tag» ++ «in_src» ++ «in_pos» ++ «in_layout» ++ «in_stripe») else w0
  let w2 : BitVec 1 := BitVec.ofBool ((«load» != 0) || («clear» != 0))
  let w3 : BitVec 3 := «issued» ||| «issue»
  let w4 : BitVec 3 := if w2 = 1 then (0 : BitVec 3) else w3
  let w5 : BitVec 1 := BitVec.ofBool ((«load» != 0) || («clear» != 0))
  let w6 : BitVec 3 := «issued» &&& «receipt»
  let w7 : BitVec 3 := «acked» ||| w6
  let w8 : BitVec 3 := if w5 = 1 then (0 : BitVec 3) else w7
  ((BitVec.extractLsb' 203 16 w1), (BitVec.extractLsb' 202 1 w1), (BitVec.extractLsb' 194 8 w1), (BitVec.extractLsb' 192 2 w1), (BitVec.extractLsb' 0 192 w1), w4, w8)

def ts_admit
    («rst» : BitVec 1) («head» : BitVec 2) («count» : BitVec 3) («turn» : BitVec 1) («hq» : BitVec 1) («cr» : BitVec 1) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 2 :=
  let w0 : BitVec 1 := BitVec.ofBool (decide («count» > (4 : BitVec 3)))
  let w1 : BitVec 1 := BitVec.ofBool ((«rst» != 0) || (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool (w1 == (0 : BitVec 1))
  let w3 : BitVec 1 := BitVec.ofBool («count» != (0 : BitVec 3))
  let w4 : BitVec 1 := BitVec.ofBool ((w2 != 0) && (w3 != 0))
  let w5 : BitVec 1 := BitVec.ofBool ((w4 != 0) && («hq» != 0))
  let w6 : BitVec 1 := BitVec.ofBool ((w5 != 0) && («cr» != 0))
  let w7 : BitVec 1 := BitVec.ofBool (w1 == (0 : BitVec 1))
  let w8 : BitVec 1 := BitVec.ofBool (decide («count» < (4 : BitVec 3)))
  let w9 : BitVec 1 := BitVec.ofBool ((w8 != 0) || (w6 != 0))
  let w10 : BitVec 1 := BitVec.ofBool ((w7 != 0) && (w9 != 0))
  let w11 : BitVec 1 := BitVec.ofBool («turn» == (0 : BitVec 1))
  let w12 : BitVec 1 := BitVec.ofBool ((w10 != 0) && (w11 != 0))
  let w13 : BitVec 1 := BitVec.ofBool ((w10 != 0) && («turn» != 0))
  let w14 : BitVec 2 := «head» + (BitVec.extractLsb' 0 2 «count»)
  (w1, w5, w6, w12, w13, w14)

def ts_advance
    («head» : BitVec 2) («count» : BitVec 3) («tag» : BitVec 16) («layout» : BitVec 2) («turn» : BitVec 1) («pa» : BitVec 8) («pb» : BitVec 8) («flush» : BitVec 1) («pop» : BitVec 1) («ca» : BitVec 1) («cb» : BitVec 1) («va» : BitVec 1) («vb» : BitVec 1) : BitVec 1 × BitVec 2 × BitVec 3 × BitVec 16 × BitVec 2 × BitVec 1 × BitVec 8 × BitVec 8 :=
  let w0 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w1 : BitVec 1 := BitVec.ofBool ((«ca» != 0) && («va» != 0))
  let w2 : BitVec 1 := BitVec.ofBool ((«cb» != 0) && («vb» != 0))
  let w3 : BitVec 1 := BitVec.ofBool ((w1 != 0) || (w2 != 0))
  let w4 : BitVec 1 := BitVec.ofBool ((w0 != 0) && (w3 != 0))
  let w5 : BitVec 2 := «head» + ((0 : BitVec 1) ++ «pop»)
  let w6 : BitVec 2 := if «flush» = 1 then (0 : BitVec 2) else w5
  let w7 : BitVec 3 := «count» + ((0 : BitVec 2) ++ w4)
  let w8 : BitVec 3 := w7 - ((0 : BitVec 2) ++ «pop»)
  let w9 : BitVec 3 := if «flush» = 1 then (0 : BitVec 3) else w8
  let w10 : BitVec 16 := «tag» + ((0 : BitVec 15) ++ w4)
  let w11 : BitVec 16 := if «flush» = 1 then (0 : BitVec 16) else w10
  let w12 : BitVec 1 := BitVec.ofBool (decide («layout» ≥ (2 : BitVec 2)))
  let w13 : BitVec 2 := «layout» + (1 : BitVec 2)
  let w14 : BitVec 2 := if w12 = 1 then (0 : BitVec 2) else w13
  let w15 : BitVec 2 := if w4 = 1 then w14 else «layout»
  let w16 : BitVec 2 := if «flush» = 1 then (0 : BitVec 2) else w15
  let w17 : BitVec 1 := BitVec.ofBool ((«ca» != 0) || («cb» != 0))
  let w18 : BitVec 1 := «turn» ^^^ w17
  let w19 : BitVec 1 := if «flush» = 1 then (0 : BitVec 1) else w18
  let w20 : BitVec 1 := BitVec.ofBool (decide («pa» ≥ (129 : BitVec 8)))
  let w21 : BitVec 8 := «pa» + (1 : BitVec 8)
  let w22 : BitVec 8 := if w20 = 1 then (0 : BitVec 8) else w21
  let w23 : BitVec 8 := if w1 = 1 then w22 else «pa»
  let w24 : BitVec 8 := if «flush» = 1 then (0 : BitVec 8) else w23
  let w25 : BitVec 1 := BitVec.ofBool (decide («pb» ≥ (129 : BitVec 8)))
  let w26 : BitVec 8 := «pb» + (1 : BitVec 8)
  let w27 : BitVec 8 := if w25 = 1 then (0 : BitVec 8) else w26
  let w28 : BitVec 8 := if w2 = 1 then w27 else «pb»
  let w29 : BitVec 8 := if «flush» = 1 then (0 : BitVec 8) else w28
  (w4, w6, w9, w11, w16, w19, w24, w29)

def ts_scatter
    («layout» : BitVec 2) («stripe» : BitVec 192) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w2 : BitVec 64 := if w1 = 1 then (BitVec.extractLsb' 64 64 «stripe») else (BitVec.extractLsb' 128 64 «stripe»)
  let w3 : BitVec 64 := if w0 = 1 then (BitVec.extractLsb' 0 64 «stripe») else w2
  let w4 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w5 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w6 : BitVec 64 := if w5 = 1 then (BitVec.extractLsb' 0 64 «stripe») else (BitVec.extractLsb' 64 64 «stripe»)
  let w7 : BitVec 64 := if w4 = 1 then (BitVec.extractLsb' 128 64 «stripe») else w6
  let w8 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w9 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w10 : BitVec 64 := if w9 = 1 then (BitVec.extractLsb' 128 64 «stripe») else (BitVec.extractLsb' 0 64 «stripe»)
  let w11 : BitVec 64 := if w8 = 1 then (BitVec.extractLsb' 64 64 «stripe») else w10
  (w3, w7, w11)

def ts_gather
    («layout» : BitVec 2) («present» : BitVec 3) («node0» : BitVec 64) («node1» : BitVec 64) («node2» : BitVec 64) : BitVec 192 × BitVec 6 :=
  let w0 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w2 : BitVec 64 := if w1 = 1 then «node1» else «node2»
  let w3 : BitVec 64 := if w0 = 1 then «node0» else w2
  let w4 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w5 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w6 : BitVec 64 := if w5 = 1 then «node0» else «node1»
  let w7 : BitVec 64 := if w4 = 1 then «node2» else w6
  let w8 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w9 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w10 : BitVec 64 := if w9 = 1 then «node2» else «node0»
  let w11 : BitVec 64 := if w8 = 1 then «node1» else w10
  let w12 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w13 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w14 : BitVec 1 := if w13 = 1 then (BitVec.extractLsb' 2 1 «present») else (BitVec.extractLsb' 0 1 «present»)
  let w15 : BitVec 1 := if w12 = 1 then (BitVec.extractLsb' 1 1 «present») else w14
  let w16 : BitVec 1 := BitVec.ofBool (w15 == (0 : BitVec 1))
  let w17 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w18 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w19 : BitVec 1 := if w18 = 1 then (BitVec.extractLsb' 0 1 «present») else (BitVec.extractLsb' 1 1 «present»)
  let w20 : BitVec 1 := if w17 = 1 then (BitVec.extractLsb' 2 1 «present») else w19
  let w21 : BitVec 1 := BitVec.ofBool (w20 == (0 : BitVec 1))
  let w22 : BitVec 1 := BitVec.ofBool («layout» == (1 : BitVec 2))
  let w23 : BitVec 1 := BitVec.ofBool («layout» == (2 : BitVec 2))
  let w24 : BitVec 1 := if w23 = 1 then (BitVec.extractLsb' 1 1 «present») else (BitVec.extractLsb' 2 1 «present»)
  let w25 : BitVec 1 := if w22 = 1 then (BitVec.extractLsb' 0 1 «present») else w24
  let w26 : BitVec 1 := BitVec.ofBool (w25 == (0 : BitVec 1))
  ((w11 ++ w7 ++ w3), (w26 ++ w26 ++ w21 ++ w21 ++ w16 ++ w16))

def ts_route
    («k» : BitVec 2) («head» : BitVec 2) («count» : BitVec 3) («q» : BitVec 1) («issued» : BitVec 3) («tag» : BitVec 16) («flush» : BitVec 1) («pop» : BitVec 1) («tail» : BitVec 2) («push» : BitVec 1) («pick» : BitVec 6) («take» : BitVec 3) («ack» : BitVec 3) («ack_slot» : BitVec 6) («ack_tag» : BitVec 48) : BitVec 3 × BitVec 3 × BitVec 3 × BitVec 1 × BitVec 1 :=
  let w0 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w1 : BitVec 1 := BitVec.ofBool (decide («count» ≤ (4 : BitVec 3)))
  let w2 : BitVec 1 := BitVec.ofBool ((w0 != 0) && (w1 != 0))
  let w3 : BitVec 2 := «k» - «head»
  let w4 : BitVec 1 := BitVec.ofBool (decide (((0 : BitVec 1) ++ w3) < «count»))
  let w5 : BitVec 1 := BitVec.ofBool ((w2 != 0) && (w4 != 0))
  let w6 : BitVec 1 := BitVec.ofBool («q» == (0 : BitVec 1))
  let w7 : BitVec 1 := BitVec.ofBool ((w5 != 0) && (w6 != 0))
  let w8 : BitVec 3 := ~~~«issued»
  let w9 : BitVec 3 := if w7 = 1 then w8 else (0 : BitVec 3)
  let w10 : BitVec 1 := BitVec.ofBool (((BitVec.extractLsb' 0 1 w9) != 0) && ((BitVec.extractLsb' 0 1 «take») != 0))
  let w11 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 0 2 «pick») == «k»)
  let w12 : BitVec 1 := BitVec.ofBool ((w10 != 0) && (w11 != 0))
  let w13 : BitVec 1 := BitVec.ofBool (((BitVec.extractLsb' 1 1 w9) != 0) && ((BitVec.extractLsb' 1 1 «take») != 0))
  let w14 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 2 2 «pick») == «k»)
  let w15 : BitVec 1 := BitVec.ofBool ((w13 != 0) && (w14 != 0))
  let w16 : BitVec 1 := BitVec.ofBool (((BitVec.extractLsb' 2 1 w9) != 0) && ((BitVec.extractLsb' 2 1 «take») != 0))
  let w17 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 4 2 «pick») == «k»)
  let w18 : BitVec 1 := BitVec.ofBool ((w16 != 0) && (w17 != 0))
  let w19 : BitVec 1 := BitVec.ofBool ((w7 != 0) && ((BitVec.extractLsb' 0 1 «ack») != 0))
  let w20 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 0 2 «ack_slot») == «k»)
  let w21 : BitVec 1 := BitVec.ofBool ((w19 != 0) && (w20 != 0))
  let w22 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 0 16 «ack_tag») == «tag»)
  let w23 : BitVec 1 := BitVec.ofBool ((w21 != 0) && (w22 != 0))
  let w24 : BitVec 1 := BitVec.ofBool ((w7 != 0) && ((BitVec.extractLsb' 1 1 «ack») != 0))
  let w25 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 2 2 «ack_slot») == «k»)
  let w26 : BitVec 1 := BitVec.ofBool ((w24 != 0) && (w25 != 0))
  let w27 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 16 16 «ack_tag») == «tag»)
  let w28 : BitVec 1 := BitVec.ofBool ((w26 != 0) && (w27 != 0))
  let w29 : BitVec 1 := BitVec.ofBool ((w7 != 0) && ((BitVec.extractLsb' 2 1 «ack») != 0))
  let w30 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 4 2 «ack_slot») == «k»)
  let w31 : BitVec 1 := BitVec.ofBool ((w29 != 0) && (w30 != 0))
  let w32 : BitVec 1 := BitVec.ofBool ((BitVec.extractLsb' 32 16 «ack_tag») == «tag»)
  let w33 : BitVec 1 := BitVec.ofBool ((w31 != 0) && (w32 != 0))
  let w34 : BitVec 1 := BitVec.ofBool («head» == «k»)
  let w35 : BitVec 1 := BitVec.ofBool ((«pop» != 0) && (w34 != 0))
  let w36 : BitVec 1 := BitVec.ofBool ((«flush» != 0) || (w35 != 0))
  let w37 : BitVec 1 := BitVec.ofBool («tail» == «k»)
  let w38 : BitVec 1 := BitVec.ofBool ((«push» != 0) && (w37 != 0))
  (w9, (w18 ++ w15 ++ w12), (w33 ++ w28 ++ w23), w36, w38)

def ts_node
    («idx» : BitVec 2) («c0» : BitVec 1) («c1» : BitVec 1) («c2» : BitVec 1) («c3» : BitVec 1) («t0» : BitVec 16) («t1» : BitVec 16) («t2» : BitVec 16) («t3» : BitVec 16) («d0» : BitVec 64) («d1» : BitVec 64) («d2» : BitVec 64) («d3» : BitVec 64) : BitVec 1 × BitVec 16 × BitVec 64 :=
  let w0 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 2))
  let w2 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 2))
  let w3 : BitVec 1 := if w2 = 1 then «c2» else «c3»
  let w4 : BitVec 1 := if w1 = 1 then «c1» else w3
  let w5 : BitVec 1 := if w0 = 1 then «c0» else w4
  let w6 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 2))
  let w7 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 2))
  let w8 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 2))
  let w9 : BitVec 16 := if w8 = 1 then «t2» else «t3»
  let w10 : BitVec 16 := if w7 = 1 then «t1» else w9
  let w11 : BitVec 16 := if w6 = 1 then «t0» else w10
  let w12 : BitVec 16 := if w5 = 1 then w11 else (0 : BitVec 16)
  let w13 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 2))
  let w14 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 2))
  let w15 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 2))
  let w16 : BitVec 64 := if w15 = 1 then «d2» else «d3»
  let w17 : BitVec 64 := if w14 = 1 then «d1» else w16
  let w18 : BitVec 64 := if w13 = 1 then «d0» else w17
  let w19 : BitVec 64 := if w5 = 1 then w18 else (0 : BitVec 64)
  (w5, w12, w19)

def ts_cert
    («idx» : BitVec 2) («cv» : BitVec 1) («m0» : BitVec 30) («m1» : BitVec 30) («m2» : BitVec 30) («m3» : BitVec 30) : BitVec 16 × BitVec 1 × BitVec 8 × BitVec 2 × BitVec 3 :=
  let w0 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 2))
  let w2 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 2))
  let w3 : BitVec 30 := if w2 = 1 then «m2» else «m3»
  let w4 : BitVec 30 := if w1 = 1 then «m1» else w3
  let w5 : BitVec 30 := if w0 = 1 then «m0» else w4
  let w6 : BitVec 30 := if «cv» = 1 then w5 else (0 : BitVec 30)
  ((BitVec.extractLsb' 14 16 w6), (BitVec.extractLsb' 13 1 w6), (BitVec.extractLsb' 5 8 w6), (BitVec.extractLsb' 3 2 w6), (BitVec.extractLsb' 0 3 w6))

def ts_pickq
    («idx» : BitVec 2) («q0» : BitVec 1) («q1» : BitVec 1) («q2» : BitVec 1) («q3» : BitVec 1) : BitVec 1 :=
  let w0 : BitVec 1 := BitVec.ofBool («idx» == (0 : BitVec 2))
  let w1 : BitVec 1 := BitVec.ofBool («idx» == (1 : BitVec 2))
  let w2 : BitVec 1 := BitVec.ofBool («idx» == (2 : BitVec 2))
  let w3 : BitVec 1 := if w2 = 1 then «q2» else «q3»
  let w4 : BitVec 1 := if w1 = 1 then «q1» else w3
  let w5 : BitVec 1 := if w0 = 1 then «q0» else w4
  w5

end Triad.Net
