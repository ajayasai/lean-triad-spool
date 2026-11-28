-- Generated from the complete quartet_archive hierarchy.
import Quartet.Types
import Duplex.Extracted

namespace Quartet.Net

set_option maxRecDepth 65536

def qa_gate
    («rst» : BitVec 1) («retry» : BitVec 1) («t» : BitVec 1) («pos» : BitVec 8) («hl» : BitVec 1) («hr» : BitVec 1) («dl» : BitVec 64) («dr» : BitVec 64) : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 128 × BitVec 1 × BitVec 1 :=
  let w0 : BitVec 1 := BitVec.ofBool ((«rst» != 0) || («retry» != 0))
  let w1 : BitVec 1 := BitVec.ofBool (decide («pos» > (129 : BitVec 8)))
  let w2 : BitVec 1 := BitVec.ofBool ((w0 != 0) || (w1 != 0))
  let w3 : BitVec 1 := BitVec.ofBool (w2 == (0 : BitVec 1))
  let w4 : BitVec 1 := BitVec.ofBool («pos» == (129 : BitVec 8))
  let w5 : BitVec 1 := BitVec.ofBool (w2 == (0 : BitVec 1))
  let w6 : BitVec 1 := BitVec.ofBool ((w5 != 0) && («hl» != 0))
  let w7 : BitVec 1 := BitVec.ofBool ((w6 != 0) && («hr» != 0))
  let w8 : BitVec 1 := BitVec.ofBool ((w7 != 0) && («t» != 0))
  let w9 : BitVec 1 := BitVec.ofBool («hl» == (0 : BitVec 1))
  let w10 : BitVec 1 := BitVec.ofBool (decide («pos» < (128 : BitVec 8)))
  let w11 : BitVec 1 := BitVec.ofBool ((w8 != 0) && (w10 != 0))
  let w12 : BitVec 1 := BitVec.ofBool ((w9 != 0) || (w11 != 0))
  let w13 : BitVec 1 := if w4 = 1 then w8 else w12
  let w14 : BitVec 1 := BitVec.ofBool ((w3 != 0) && (w13 != 0))
  let w15 : BitVec 1 := BitVec.ofBool (w2 == (0 : BitVec 1))
  let w16 : BitVec 1 := BitVec.ofBool («pos» == (129 : BitVec 8))
  let w17 : BitVec 1 := BitVec.ofBool («hr» == (0 : BitVec 1))
  let w18 : BitVec 1 := BitVec.ofBool ((w17 != 0) || (w11 != 0))
  let w19 : BitVec 1 := if w16 = 1 then w8 else w18
  let w20 : BitVec 1 := BitVec.ofBool ((w15 != 0) && (w19 != 0))
  let w21 : BitVec 128 := if w7 = 1 then («dl» ++ «dr») else (0 : BitVec 128)
  (w14, w20, w7, w21, w8, w2)

def qa_latch
    («pos» : BitVec 8) («hl» : BitVec 1) («hr» : BitVec 1) («dl» : BitVec 64) («dr» : BitVec 64) («rl» : BitVec 1) («rr» : BitVec 1) («send» : BitVec 1) («flush» : BitVec 1) («vl» : BitVec 1) («vr» : BitVec 1) («wl» : BitVec 64) («wr» : BitVec 64) : BitVec 8 × BitVec 1 × BitVec 1 × BitVec 64 × BitVec 64 :=
  let w0 : BitVec 1 := BitVec.ofBool («pos» == (129 : BitVec 8))
  let w1 : BitVec 1 := BitVec.ofBool ((«send» != 0) && (w0 != 0))
  let w2 : BitVec 1 := BitVec.ofBool ((«flush» != 0) || (w1 != 0))
  let w3 : BitVec 8 := «pos» + (1 : BitVec 8)
  let w4 : BitVec 8 := if «send» = 1 then w3 else «pos»
  let w5 : BitVec 8 := if w2 = 1 then (0 : BitVec 8) else w4
  let w6 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w7 : BitVec 1 := BitVec.ofBool («hl» == (0 : BitVec 1))
  let w8 : BitVec 1 := BitVec.ofBool («send» == (0 : BitVec 1))
  let w9 : BitVec 1 := BitVec.ofBool ((w7 != 0) && (w8 != 0))
  let w10 : BitVec 1 := if w0 = 1 then w9 else «rl»
  let w11 : BitVec 1 := BitVec.ofBool ((«vl» != 0) && (w10 != 0))
  let w12 : BitVec 1 := BitVec.ofBool («send» == (0 : BitVec 1))
  let w13 : BitVec 1 := BitVec.ofBool ((w12 != 0) && («hl» != 0))
  let w14 : BitVec 1 := BitVec.ofBool ((w11 != 0) || (w13 != 0))
  let w15 : BitVec 1 := BitVec.ofBool ((w6 != 0) && (w14 != 0))
  let w16 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w17 : BitVec 1 := BitVec.ofBool («hr» == (0 : BitVec 1))
  let w18 : BitVec 1 := BitVec.ofBool («send» == (0 : BitVec 1))
  let w19 : BitVec 1 := BitVec.ofBool ((w17 != 0) && (w18 != 0))
  let w20 : BitVec 1 := if w0 = 1 then w19 else «rr»
  let w21 : BitVec 1 := BitVec.ofBool ((«vr» != 0) && (w20 != 0))
  let w22 : BitVec 1 := BitVec.ofBool («send» == (0 : BitVec 1))
  let w23 : BitVec 1 := BitVec.ofBool ((w22 != 0) && («hr» != 0))
  let w24 : BitVec 1 := BitVec.ofBool ((w21 != 0) || (w23 != 0))
  let w25 : BitVec 1 := BitVec.ofBool ((w16 != 0) && (w24 != 0))
  let w26 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w27 : BitVec 1 := BitVec.ofBool ((w26 != 0) && (w11 != 0))
  let w28 : BitVec 1 := BitVec.ofBool ((«flush» != 0) || («send» != 0))
  let w29 : BitVec 64 := if w28 = 1 then (0 : BitVec 64) else «dl»
  let w30 : BitVec 64 := if w27 = 1 then «wl» else w29
  let w31 : BitVec 1 := BitVec.ofBool («flush» == (0 : BitVec 1))
  let w32 : BitVec 1 := BitVec.ofBool ((w31 != 0) && (w21 != 0))
  let w33 : BitVec 64 := if w28 = 1 then (0 : BitVec 64) else «dr»
  let w34 : BitVec 64 := if w32 = 1 then «wr» else w33
  (w5, w15, w25, w30, w34)

def qa_code4
    («a» : BitVec 4) («b» : BitVec 4) («c» : BitVec 4) («d» : BitVec 4) : BitVec 4 × BitVec 4 :=
  let w0 : BitVec 4 := «a» ^^^ «b»
  let w1 : BitVec 4 := w0 ^^^ «c»
  let w2 : BitVec 4 := w1 ^^^ «d»
  let w3 : BitVec 4 := if (BitVec.extractLsb' 3 1 «b») = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w4 : BitVec 4 := ((BitVec.extractLsb' 0 3 «b») ++ (0 : BitVec 1)) ^^^ w3
  let w5 : BitVec 4 := «a» ^^^ w4
  let w6 : BitVec 4 := if (BitVec.extractLsb' 3 1 «c») = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w7 : BitVec 4 := ((BitVec.extractLsb' 0 3 «c») ++ (0 : BitVec 1)) ^^^ w6
  let w8 : BitVec 4 := if (BitVec.extractLsb' 3 1 w7) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w9 : BitVec 4 := ((BitVec.extractLsb' 0 3 w7) ++ (0 : BitVec 1)) ^^^ w8
  let w10 : BitVec 4 := w5 ^^^ w9
  let w11 : BitVec 4 := if (BitVec.extractLsb' 3 1 «d») = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w12 : BitVec 4 := ((BitVec.extractLsb' 0 3 «d») ++ (0 : BitVec 1)) ^^^ w11
  let w13 : BitVec 4 := if (BitVec.extractLsb' 3 1 w12) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w14 : BitVec 4 := ((BitVec.extractLsb' 0 3 w12) ++ (0 : BitVec 1)) ^^^ w13
  let w15 : BitVec 4 := if (BitVec.extractLsb' 3 1 w14) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w16 : BitVec 4 := ((BitVec.extractLsb' 0 3 w14) ++ (0 : BitVec 1)) ^^^ w15
  let w17 : BitVec 4 := w10 ^^^ w16
  (w2, w17)

def qa_fix4
    («a» : BitVec 4) («b» : BitVec 4) («c» : BitVec 4) («d» : BitVec 4) («p» : BitVec 4) («q» : BitVec 4) («mask» : BitVec 6) : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 :=
  let w0 : BitVec 3 := ((0 : BitVec 2) ++ (BitVec.extractLsb' 0 1 «mask»)) + ((0 : BitVec 2) ++ (BitVec.extractLsb' 1 1 «mask»))
  let w1 : BitVec 3 := w0 + ((0 : BitVec 2) ++ (BitVec.extractLsb' 2 1 «mask»))
  let w2 : BitVec 3 := w1 + ((0 : BitVec 2) ++ (BitVec.extractLsb' 3 1 «mask»))
  let w3 : BitVec 3 := w2 + ((0 : BitVec 2) ++ (BitVec.extractLsb' 4 1 «mask»))
  let w4 : BitVec 3 := w3 + ((0 : BitVec 2) ++ (BitVec.extractLsb' 5 1 «mask»))
  let w5 : BitVec 1 := BitVec.ofBool (decide (w4 ≤ (2 : BitVec 3)))
  let w6 : BitVec 4 := if (BitVec.extractLsb' 0 1 «mask») = 1 then (0 : BitVec 4) else «a»
  let w7 : BitVec 4 := «q» ^^^ w6
  let w8 : BitVec 4 := if (BitVec.extractLsb' 1 1 «mask») = 1 then (0 : BitVec 4) else «b»
  let w9 : BitVec 4 := if (BitVec.extractLsb' 3 1 w8) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w10 : BitVec 4 := ((BitVec.extractLsb' 0 3 w8) ++ (0 : BitVec 1)) ^^^ w9
  let w11 : BitVec 4 := w7 ^^^ w10
  let w12 : BitVec 4 := if (BitVec.extractLsb' 2 1 «mask») = 1 then (0 : BitVec 4) else «c»
  let w13 : BitVec 4 := if (BitVec.extractLsb' 3 1 w12) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w14 : BitVec 4 := ((BitVec.extractLsb' 0 3 w12) ++ (0 : BitVec 1)) ^^^ w13
  let w15 : BitVec 4 := if (BitVec.extractLsb' 3 1 w14) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w16 : BitVec 4 := ((BitVec.extractLsb' 0 3 w14) ++ (0 : BitVec 1)) ^^^ w15
  let w17 : BitVec 4 := w11 ^^^ w16
  let w18 : BitVec 4 := if (BitVec.extractLsb' 3 1 «mask») = 1 then (0 : BitVec 4) else «d»
  let w19 : BitVec 4 := if (BitVec.extractLsb' 3 1 w18) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w20 : BitVec 4 := ((BitVec.extractLsb' 0 3 w18) ++ (0 : BitVec 1)) ^^^ w19
  let w21 : BitVec 4 := if (BitVec.extractLsb' 3 1 w20) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w22 : BitVec 4 := ((BitVec.extractLsb' 0 3 w20) ++ (0 : BitVec 1)) ^^^ w21
  let w23 : BitVec 4 := if (BitVec.extractLsb' 3 1 w22) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w24 : BitVec 4 := ((BitVec.extractLsb' 0 3 w22) ++ (0 : BitVec 1)) ^^^ w23
  let w25 : BitVec 4 := w17 ^^^ w24
  let w26 : BitVec 4 := «p» ^^^ w6
  let w27 : BitVec 4 := w26 ^^^ w8
  let w28 : BitVec 4 := w27 ^^^ w12
  let w29 : BitVec 4 := w28 ^^^ w18
  let w30 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w31 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w30
  let w32 : BitVec 4 := w25 ^^^ w31
  let w33 : BitVec 4 := if (BitVec.extractLsb' 3 1 w32) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w34 : BitVec 4 := ((BitVec.extractLsb' 0 3 w32) ++ (0 : BitVec 1)) ^^^ w33
  let w35 : BitVec 4 := if (BitVec.extractLsb' 3 1 w32) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w36 : BitVec 4 := ((BitVec.extractLsb' 0 3 w32) ++ (0 : BitVec 1)) ^^^ w35
  let w37 : BitVec 4 := if (BitVec.extractLsb' 3 1 w36) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w38 : BitVec 4 := ((BitVec.extractLsb' 0 3 w36) ++ (0 : BitVec 1)) ^^^ w37
  let w39 : BitVec 4 := w34 ^^^ w38
  let w40 : BitVec 4 := if (BitVec.extractLsb' 3 1 w32) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w41 : BitVec 4 := ((BitVec.extractLsb' 0 3 w32) ++ (0 : BitVec 1)) ^^^ w40
  let w42 : BitVec 4 := if (BitVec.extractLsb' 3 1 w41) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w43 : BitVec 4 := ((BitVec.extractLsb' 0 3 w41) ++ (0 : BitVec 1)) ^^^ w42
  let w44 : BitVec 4 := if (BitVec.extractLsb' 3 1 w43) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w45 : BitVec 4 := ((BitVec.extractLsb' 0 3 w43) ++ (0 : BitVec 1)) ^^^ w44
  let w46 : BitVec 4 := w39 ^^^ w45
  let w47 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w48 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w47
  let w49 : BitVec 4 := if (BitVec.extractLsb' 3 1 w48) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w50 : BitVec 4 := ((BitVec.extractLsb' 0 3 w48) ++ (0 : BitVec 1)) ^^^ w49
  let w51 : BitVec 4 := w25 ^^^ w50
  let w52 : BitVec 4 := if (BitVec.extractLsb' 3 1 w51) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w53 : BitVec 4 := ((BitVec.extractLsb' 0 3 w51) ++ (0 : BitVec 1)) ^^^ w52
  let w54 : BitVec 4 := w51 ^^^ w53
  let w55 : BitVec 4 := if (BitVec.extractLsb' 3 1 w51) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w56 : BitVec 4 := ((BitVec.extractLsb' 0 3 w51) ++ (0 : BitVec 1)) ^^^ w55
  let w57 : BitVec 4 := if (BitVec.extractLsb' 3 1 w56) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w58 : BitVec 4 := ((BitVec.extractLsb' 0 3 w56) ++ (0 : BitVec 1)) ^^^ w57
  let w59 : BitVec 4 := if (BitVec.extractLsb' 3 1 w58) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w60 : BitVec 4 := ((BitVec.extractLsb' 0 3 w58) ++ (0 : BitVec 1)) ^^^ w59
  let w61 : BitVec 4 := w54 ^^^ w60
  let w62 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w63 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w62
  let w64 : BitVec 4 := if (BitVec.extractLsb' 3 1 w63) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w65 : BitVec 4 := ((BitVec.extractLsb' 0 3 w63) ++ (0 : BitVec 1)) ^^^ w64
  let w66 : BitVec 4 := if (BitVec.extractLsb' 3 1 w65) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w67 : BitVec 4 := ((BitVec.extractLsb' 0 3 w65) ++ (0 : BitVec 1)) ^^^ w66
  let w68 : BitVec 4 := w25 ^^^ w67
  let w69 : BitVec 4 := if (BitVec.extractLsb' 3 1 w68) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w70 : BitVec 4 := ((BitVec.extractLsb' 0 3 w68) ++ (0 : BitVec 1)) ^^^ w69
  let w71 : BitVec 4 := if (BitVec.extractLsb' 4 1 «mask») = 1 then w25 else w29
  let w72 : BitVec 4 := if (BitVec.extractLsb' 3 1 «mask») = 1 then w70 else w71
  let w73 : BitVec 4 := if (BitVec.extractLsb' 2 1 «mask») = 1 then w61 else w72
  let w74 : BitVec 4 := if (BitVec.extractLsb' 1 1 «mask») = 1 then w46 else w73
  let w75 : BitVec 4 := if (BitVec.extractLsb' 0 1 «mask») = 1 then w74 else «a»
  let w76 : BitVec 4 := if w5 = 1 then w75 else (0 : BitVec 4)
  let w77 : BitVec 4 := w29 ^^^ w46
  let w78 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w79 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w78
  let w80 : BitVec 4 := if (BitVec.extractLsb' 3 1 w79) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w81 : BitVec 4 := ((BitVec.extractLsb' 0 3 w79) ++ (0 : BitVec 1)) ^^^ w80
  let w82 : BitVec 4 := w25 ^^^ w81
  let w83 : BitVec 4 := if (BitVec.extractLsb' 3 1 w82) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w84 : BitVec 4 := ((BitVec.extractLsb' 0 3 w82) ++ (0 : BitVec 1)) ^^^ w83
  let w85 : BitVec 4 := w82 ^^^ w84
  let w86 : BitVec 4 := if (BitVec.extractLsb' 3 1 w82) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w87 : BitVec 4 := ((BitVec.extractLsb' 0 3 w82) ++ (0 : BitVec 1)) ^^^ w86
  let w88 : BitVec 4 := if (BitVec.extractLsb' 3 1 w87) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w89 : BitVec 4 := ((BitVec.extractLsb' 0 3 w87) ++ (0 : BitVec 1)) ^^^ w88
  let w90 : BitVec 4 := w85 ^^^ w89
  let w91 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w92 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w91
  let w93 : BitVec 4 := if (BitVec.extractLsb' 3 1 w92) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w94 : BitVec 4 := ((BitVec.extractLsb' 0 3 w92) ++ (0 : BitVec 1)) ^^^ w93
  let w95 : BitVec 4 := if (BitVec.extractLsb' 3 1 w94) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w96 : BitVec 4 := ((BitVec.extractLsb' 0 3 w94) ++ (0 : BitVec 1)) ^^^ w95
  let w97 : BitVec 4 := w25 ^^^ w96
  let w98 : BitVec 4 := if (BitVec.extractLsb' 3 1 w97) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w99 : BitVec 4 := ((BitVec.extractLsb' 0 3 w97) ++ (0 : BitVec 1)) ^^^ w98
  let w100 : BitVec 4 := if (BitVec.extractLsb' 3 1 w99) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w101 : BitVec 4 := ((BitVec.extractLsb' 0 3 w99) ++ (0 : BitVec 1)) ^^^ w100
  let w102 : BitVec 4 := if (BitVec.extractLsb' 3 1 w97) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w103 : BitVec 4 := ((BitVec.extractLsb' 0 3 w97) ++ (0 : BitVec 1)) ^^^ w102
  let w104 : BitVec 4 := if (BitVec.extractLsb' 3 1 w103) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w105 : BitVec 4 := ((BitVec.extractLsb' 0 3 w103) ++ (0 : BitVec 1)) ^^^ w104
  let w106 : BitVec 4 := if (BitVec.extractLsb' 3 1 w105) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w107 : BitVec 4 := ((BitVec.extractLsb' 0 3 w105) ++ (0 : BitVec 1)) ^^^ w106
  let w108 : BitVec 4 := w101 ^^^ w107
  let w109 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w110 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w109
  let w111 : BitVec 4 := if (BitVec.extractLsb' 3 1 w110) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w112 : BitVec 4 := ((BitVec.extractLsb' 0 3 w110) ++ (0 : BitVec 1)) ^^^ w111
  let w113 : BitVec 4 := if (BitVec.extractLsb' 3 1 w112) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w114 : BitVec 4 := ((BitVec.extractLsb' 0 3 w112) ++ (0 : BitVec 1)) ^^^ w113
  let w115 : BitVec 4 := w25 ^^^ w114
  let w116 : BitVec 4 := if (BitVec.extractLsb' 4 1 «mask») = 1 then w115 else w29
  let w117 : BitVec 4 := if (BitVec.extractLsb' 3 1 «mask») = 1 then w108 else w116
  let w118 : BitVec 4 := if (BitVec.extractLsb' 2 1 «mask») = 1 then w90 else w117
  let w119 : BitVec 4 := if (BitVec.extractLsb' 0 1 «mask») = 1 then w77 else w118
  let w120 : BitVec 4 := if (BitVec.extractLsb' 1 1 «mask») = 1 then w119 else «b»
  let w121 : BitVec 4 := if w5 = 1 then w120 else (0 : BitVec 4)
  let w122 : BitVec 4 := w29 ^^^ w61
  let w123 : BitVec 4 := w29 ^^^ w90
  let w124 : BitVec 4 := if (BitVec.extractLsb' 3 1 w29) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w125 : BitVec 4 := ((BitVec.extractLsb' 0 3 w29) ++ (0 : BitVec 1)) ^^^ w124
  let w126 : BitVec 4 := if (BitVec.extractLsb' 3 1 w125) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w127 : BitVec 4 := ((BitVec.extractLsb' 0 3 w125) ++ (0 : BitVec 1)) ^^^ w126
  let w128 : BitVec 4 := if (BitVec.extractLsb' 3 1 w127) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w129 : BitVec 4 := ((BitVec.extractLsb' 0 3 w127) ++ (0 : BitVec 1)) ^^^ w128
  let w130 : BitVec 4 := w25 ^^^ w129
  let w131 : BitVec 4 := if (BitVec.extractLsb' 3 1 w130) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w132 : BitVec 4 := ((BitVec.extractLsb' 0 3 w130) ++ (0 : BitVec 1)) ^^^ w131
  let w133 : BitVec 4 := if (BitVec.extractLsb' 3 1 w130) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w134 : BitVec 4 := ((BitVec.extractLsb' 0 3 w130) ++ (0 : BitVec 1)) ^^^ w133
  let w135 : BitVec 4 := if (BitVec.extractLsb' 3 1 w134) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w136 : BitVec 4 := ((BitVec.extractLsb' 0 3 w134) ++ (0 : BitVec 1)) ^^^ w135
  let w137 : BitVec 4 := if (BitVec.extractLsb' 3 1 w136) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w138 : BitVec 4 := ((BitVec.extractLsb' 0 3 w136) ++ (0 : BitVec 1)) ^^^ w137
  let w139 : BitVec 4 := w132 ^^^ w138
  let w140 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w141 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w140
  let w142 : BitVec 4 := if (BitVec.extractLsb' 3 1 w141) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w143 : BitVec 4 := ((BitVec.extractLsb' 0 3 w141) ++ (0 : BitVec 1)) ^^^ w142
  let w144 : BitVec 4 := w25 ^^^ w143
  let w145 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w146 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w145
  let w147 : BitVec 4 := if (BitVec.extractLsb' 3 1 w146) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w148 : BitVec 4 := ((BitVec.extractLsb' 0 3 w146) ++ (0 : BitVec 1)) ^^^ w147
  let w149 : BitVec 4 := if (BitVec.extractLsb' 3 1 w148) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w150 : BitVec 4 := ((BitVec.extractLsb' 0 3 w148) ++ (0 : BitVec 1)) ^^^ w149
  let w151 : BitVec 4 := w144 ^^^ w150
  let w152 : BitVec 4 := if (BitVec.extractLsb' 4 1 «mask») = 1 then w151 else w29
  let w153 : BitVec 4 := if (BitVec.extractLsb' 3 1 «mask») = 1 then w139 else w152
  let w154 : BitVec 4 := if (BitVec.extractLsb' 1 1 «mask») = 1 then w123 else w153
  let w155 : BitVec 4 := if (BitVec.extractLsb' 0 1 «mask») = 1 then w122 else w154
  let w156 : BitVec 4 := if (BitVec.extractLsb' 2 1 «mask») = 1 then w155 else «c»
  let w157 : BitVec 4 := if w5 = 1 then w156 else (0 : BitVec 4)
  let w158 : BitVec 4 := w29 ^^^ w70
  let w159 : BitVec 4 := w29 ^^^ w108
  let w160 : BitVec 4 := w29 ^^^ w139
  let w161 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w162 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w161
  let w163 : BitVec 4 := w25 ^^^ w162
  let w164 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w165 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w164
  let w166 : BitVec 4 := if (BitVec.extractLsb' 3 1 w165) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w167 : BitVec 4 := ((BitVec.extractLsb' 0 3 w165) ++ (0 : BitVec 1)) ^^^ w166
  let w168 : BitVec 4 := w163 ^^^ w167
  let w169 : BitVec 4 := if (BitVec.extractLsb' 3 1 w25) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w170 : BitVec 4 := ((BitVec.extractLsb' 0 3 w25) ++ (0 : BitVec 1)) ^^^ w169
  let w171 : BitVec 4 := if (BitVec.extractLsb' 3 1 w170) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w172 : BitVec 4 := ((BitVec.extractLsb' 0 3 w170) ++ (0 : BitVec 1)) ^^^ w171
  let w173 : BitVec 4 := if (BitVec.extractLsb' 3 1 w172) = 1 then (3 : BitVec 4) else (0 : BitVec 4)
  let w174 : BitVec 4 := ((BitVec.extractLsb' 0 3 w172) ++ (0 : BitVec 1)) ^^^ w173
  let w175 : BitVec 4 := w168 ^^^ w174
  let w176 : BitVec 4 := if (BitVec.extractLsb' 4 1 «mask») = 1 then w175 else w29
  let w177 : BitVec 4 := if (BitVec.extractLsb' 2 1 «mask») = 1 then w160 else w176
  let w178 : BitVec 4 := if (BitVec.extractLsb' 1 1 «mask») = 1 then w159 else w177
  let w179 : BitVec 4 := if (BitVec.extractLsb' 0 1 «mask») = 1 then w158 else w178
  let w180 : BitVec 4 := if (BitVec.extractLsb' 3 1 «mask») = 1 then w179 else «d»
  let w181 : BitVec 4 := if w5 = 1 then w180 else (0 : BitVec 4)
  (w76, w121, w157, w181, w5)

def link_qa_encode
    (qa_code4 : BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 × BitVec 4)
    («data» : BitVec 128) : BitVec 192 :=
  let w0 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 96 4 «data») (BitVec.extractLsb' 64 4 «data») (BitVec.extractLsb' 32 4 «data») (BitVec.extractLsb' 0 4 «data»)
  let w1 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 100 4 «data») (BitVec.extractLsb' 68 4 «data») (BitVec.extractLsb' 36 4 «data») (BitVec.extractLsb' 4 4 «data»)
  let w2 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 104 4 «data») (BitVec.extractLsb' 72 4 «data») (BitVec.extractLsb' 40 4 «data») (BitVec.extractLsb' 8 4 «data»)
  let w3 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 108 4 «data») (BitVec.extractLsb' 76 4 «data») (BitVec.extractLsb' 44 4 «data») (BitVec.extractLsb' 12 4 «data»)
  let w4 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 112 4 «data») (BitVec.extractLsb' 80 4 «data») (BitVec.extractLsb' 48 4 «data») (BitVec.extractLsb' 16 4 «data»)
  let w5 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 116 4 «data») (BitVec.extractLsb' 84 4 «data») (BitVec.extractLsb' 52 4 «data») (BitVec.extractLsb' 20 4 «data»)
  let w6 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 120 4 «data») (BitVec.extractLsb' 88 4 «data») (BitVec.extractLsb' 56 4 «data») (BitVec.extractLsb' 24 4 «data»)
  let w7 : BitVec 4 × BitVec 4 := qa_code4 (BitVec.extractLsb' 124 4 «data») (BitVec.extractLsb' 92 4 «data») (BitVec.extractLsb' 60 4 «data») (BitVec.extractLsb' 28 4 «data»)
  («data» ++ w7.1 ++ w6.1 ++ w5.1 ++ w4.1 ++ w3.1 ++ w2.1 ++ w1.1 ++ w0.1 ++ w7.2 ++ w6.2 ++ w5.2 ++ w4.2 ++ w3.2 ++ w2.2 ++ w1.2 ++ w0.2)

def qa_encode := link_qa_encode qa_code4

def link_qa_repair
    (qa_fix4 : BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 4 → BitVec 6 → BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1)
    («stripe» : BitVec 192) («mask» : BitVec 6) : BitVec 128 × BitVec 1 :=
  let w0 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 160 4 «stripe») (BitVec.extractLsb' 128 4 «stripe») (BitVec.extractLsb' 96 4 «stripe») (BitVec.extractLsb' 64 4 «stripe») (BitVec.extractLsb' 32 4 «stripe») (BitVec.extractLsb' 0 4 «stripe») «mask»
  let w1 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 164 4 «stripe») (BitVec.extractLsb' 132 4 «stripe») (BitVec.extractLsb' 100 4 «stripe») (BitVec.extractLsb' 68 4 «stripe») (BitVec.extractLsb' 36 4 «stripe») (BitVec.extractLsb' 4 4 «stripe») «mask»
  let w2 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 168 4 «stripe») (BitVec.extractLsb' 136 4 «stripe») (BitVec.extractLsb' 104 4 «stripe») (BitVec.extractLsb' 72 4 «stripe») (BitVec.extractLsb' 40 4 «stripe») (BitVec.extractLsb' 8 4 «stripe») «mask»
  let w3 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 172 4 «stripe») (BitVec.extractLsb' 140 4 «stripe») (BitVec.extractLsb' 108 4 «stripe») (BitVec.extractLsb' 76 4 «stripe») (BitVec.extractLsb' 44 4 «stripe») (BitVec.extractLsb' 12 4 «stripe») «mask»
  let w4 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 176 4 «stripe») (BitVec.extractLsb' 144 4 «stripe») (BitVec.extractLsb' 112 4 «stripe») (BitVec.extractLsb' 80 4 «stripe») (BitVec.extractLsb' 48 4 «stripe») (BitVec.extractLsb' 16 4 «stripe») «mask»
  let w5 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 180 4 «stripe») (BitVec.extractLsb' 148 4 «stripe») (BitVec.extractLsb' 116 4 «stripe») (BitVec.extractLsb' 84 4 «stripe») (BitVec.extractLsb' 52 4 «stripe») (BitVec.extractLsb' 20 4 «stripe») «mask»
  let w6 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 184 4 «stripe») (BitVec.extractLsb' 152 4 «stripe») (BitVec.extractLsb' 120 4 «stripe») (BitVec.extractLsb' 88 4 «stripe») (BitVec.extractLsb' 56 4 «stripe») (BitVec.extractLsb' 24 4 «stripe») «mask»
  let w7 : BitVec 4 × BitVec 4 × BitVec 4 × BitVec 4 × BitVec 1 := qa_fix4 (BitVec.extractLsb' 188 4 «stripe») (BitVec.extractLsb' 156 4 «stripe») (BitVec.extractLsb' 124 4 «stripe») (BitVec.extractLsb' 92 4 «stripe») (BitVec.extractLsb' 60 4 «stripe») (BitVec.extractLsb' 28 4 «stripe») «mask»
  ((w7.1 ++ w6.1 ++ w5.1 ++ w4.1 ++ w3.1 ++ w2.1 ++ w1.1 ++ w0.1 ++ w7.2.1 ++ w6.2.1 ++ w5.2.1 ++ w4.2.1 ++ w3.2.1 ++ w2.2.1 ++ w1.2.1 ++ w0.2.1 ++ w7.2.2.1 ++ w6.2.2.1 ++ w5.2.2.1 ++ w4.2.2.1 ++ w3.2.2.1 ++ w2.2.2.1 ++ w1.2.2.1 ++ w0.2.2.1 ++ w7.2.2.2.1 ++ w6.2.2.2.1 ++ w5.2.2.2.1 ++ w4.2.2.2.1 ++ w3.2.2.2.1 ++ w2.2.2.2.1 ++ w1.2.2.2.1 ++ w0.2.2.2.1), w0.2.2.2.2)

def qa_repair := link_qa_repair qa_fix4

def link_quartet_archive
    (recorder : Duplex.State → Duplex.Inputs → Duplex.State × Duplex.Pins)
    (qa_gate : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 8 → BitVec 1 → BitVec 1 → BitVec 64 → BitVec 64 → BitVec 1 × BitVec 1 × BitVec 1 × BitVec 128 × BitVec 1 × BitVec 1)
    (qa_latch : BitVec 8 → BitVec 1 → BitVec 1 → BitVec 64 → BitVec 64 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 64 → BitVec 64 → BitVec 8 × BitVec 1 × BitVec 1 × BitVec 64 × BitVec 64)
    (qa_encode : BitVec 128 → BitVec 192)
    (qa_repair : BitVec 192 → BitVec 6 → BitVec 128 × BitVec 1)
    (s : State) (i : Inputs) : State × Pins :=
  let w0 : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 128 × BitVec 1 × BitVec 1 := qa_gate i.rst i.retry0 i.t0 s.j0.pos s.j0.hl s.j0.hr s.j0.dl s.j0.dr
  let w1 : BitVec 1 × BitVec 1 × BitVec 1 × BitVec 128 × BitVec 1 × BitVec 1 := qa_gate i.rst i.retry1 i.t1 s.j1.pos s.j1.hl s.j1.hr s.j1.dl s.j1.dr
  let w2 := recorder s.left {rst := i.rst, in_valid := i.left.in_valid, cut := i.left.cut, a_v0 := i.left.a_v0, a_v1 := i.left.a_v1, a_m0 := i.left.a_m0, a_m1 := i.left.a_m1, a_pairs := i.left.a_pairs, a_lags := i.left.a_lags, b_v0 := i.left.b_v0, b_v1 := i.left.b_v1, b_m0 := i.left.b_m0, b_m1 := i.left.b_m1, b_pairs := i.left.b_pairs, b_lags := i.left.b_lags, t0 := w0.1, t1 := w1.1, retry0 := w0.2.2.2.2.2, retry1 := w1.2.2.2.2.2}
  let w3 := recorder s.right {rst := i.rst, in_valid := i.right.in_valid, cut := i.right.cut, a_v0 := i.right.a_v0, a_v1 := i.right.a_v1, a_m0 := i.right.a_m0, a_m1 := i.right.a_m1, a_pairs := i.right.a_pairs, a_lags := i.right.a_lags, b_v0 := i.right.b_v0, b_v1 := i.right.b_v1, b_m0 := i.right.b_m0, b_m1 := i.right.b_m1, b_pairs := i.right.b_pairs, b_lags := i.right.b_lags, t0 := w0.2.1, t1 := w1.2.1, retry0 := w0.2.2.2.2.2, retry1 := w1.2.2.2.2.2}
  let w4 : BitVec 8 × BitVec 1 × BitVec 1 × BitVec 64 × BitVec 64 := qa_latch s.j0.pos s.j0.hl s.j0.hr s.j0.dl s.j0.dr w0.1 w0.2.1 w0.2.2.2.2.1 w0.2.2.2.2.2 w2.2.v0 w3.2.v0 w2.2.w0 w3.2.w0
  let w5 : BitVec 8 × BitVec 1 × BitVec 1 × BitVec 64 × BitVec 64 := qa_latch s.j1.pos s.j1.hl s.j1.hr s.j1.dl s.j1.dr w1.1 w1.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2 w2.2.v1 w3.2.v1 w2.2.w1 w3.2.w1
  let w6 : BitVec 192 := qa_encode w0.2.2.2.1
  let w7 : BitVec 192 := qa_encode w1.2.2.2.1
  let w8 : BitVec 128 × BitVec 1 := qa_repair i.rx_stripe i.erase
  ({left := w2.1, right := w3.1, j0 := {pos := w4.1, hl := w4.2.1, hr := w4.2.2.1, dl := w4.2.2.2.1, dr := w4.2.2.2.2}, j1 := {pos := w5.1, hl := w5.2.1, hr := w5.2.2.1, dl := w5.2.2.2.1, dr := w5.2.2.2.2}}, {l_ready := w2.2.in_ready, r_ready := w3.2.in_ready, v0 := w0.2.2.1, v1 := w1.2.2.1, stripe0 := w6, stripe1 := w7, repair_data := w8.1, repair_ok := w8.2})

def quartet_archive := link_quartet_archive Duplex.Net.duplex_replay qa_gate qa_latch qa_encode qa_repair

end Quartet.Net
