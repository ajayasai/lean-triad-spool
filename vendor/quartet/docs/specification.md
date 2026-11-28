# Quartet Archive · final digital interface specification, revision 1.0

Two independently paced fluorescence instruments record two four-detector fields each. A live monitor and an archive need the corresponding four-plane window as one replayable record. The instruments can close windows on different edges. A consumer can pause or rewind even when one recorder has already supplied its part of a word. Six parallel storage or transport shards protect the four detector words against the known loss of any two shards.

## Q1. Capture and frame identity

There is one rising-edge clock and one synchronous active-high reset. The two instrument ports are named `l_*` and `r_*`. Each has its own `in_valid`, `cut`, `ready`, and two sets of sampled detector inputs `a_*` and `b_*`. For each detector plane, `v0, v1` select two successive ticks, `m0, m1` supply 4-bit detector masks, and `pairs, lags` are the 16-bit and 8-bit enables for the next window. A side accepts a beat when its in_valid and ready pins are both high. Cuts close that side's two planes together after the beat. The opposite instrument is free to stall or continue. All 512 bins across the four planes retain the directed, positive-lag, sticky-saturating counting contract of [Duplex Replay](../vendor/duplex/docs/specification.md).

For each subscriber, pair the *nth* completed window on the left with the *nth* completed window on the right since the most recent common reset. This is ordinal alignment. The laboratory controls acquisition windows and any intended physical-time relationship separately. A side that never closes its next window can stall that paired stream indefinitely. Wrapping 12-bit epoch tags do not select or discard packets.

## Q2. Public pins

| Direction | Signals | Semantics |
| --- | --- | --- |
| Input | `clk, rst` | Rising-edge state update, active-high synchronous reset |
| Input | `l_*`, `r_*` capture inputs | 70 capture bits per instrument as specified above |
| Input | `t0, t1, retry0, retry1` | Independent receiver-ready and retry controls |
| Output | `l_ready, r_ready` | Independent capture readiness |
| Output | `v0, v1, stripe0[191:0], stripe1[191:0]` | Each subscriber accepts one encoded stripe on valid and ready. Invalid streams drive zero. |
| Input | `rx_stripe[191:0], erase[5:0]` | Stateless repair request with known erased shard locations |
| Output | `repair_data[127:0], repair_ok` | Combinational response to the current request, available even on a reset or replay edge |

There are 343 input bits excluding the clock and 517 output bits. Outputs describe old state before the active edge. Reset cancels outstanding windows, packets and credits in both instruments, clears both subscriber join buffers, and suppresses both output streams. The pure repair function has no retained state.

## Q3. Independent paired-stream join

Each subscriber has two 64-bit holding registers with independent full flags, and an 8-bit public position, initially zero. A packet transfers a joined header, 128 joined bin words and a joined trailer, for 130 transfers in total. Each 64-bit half contains two detector-plane words in their acquisition order. Output is offered only when both holding registers are full. It presents their *old* contents. The subscriber's retry suppresses its own valid and transfer on that edge, rewinds its copies of both source packets, clears its holdings and position, and has priority over ready. Other subscribers retain their independent positions.

* At positions 0–127, an empty half accepts a valid source word independently of the other half and the receiver. When the receiver takes a pair, each half can accept a replacement word on that same edge. Without a replacement a consumed half becomes empty with zero data.
* At position 128 a missing half may be filled. Accepting the complete pair clears both halves without refilling and advances to the trailer.
* At position 129 each empty half can *sample* its source trailer into its holding register without acknowledging it. These sampled words remain owned by the source recorders. The public transfer of the complete trailer is the only edge that acknowledges either source trailer. It acknowledges both on that edge, clears both holdings, and resets the public position to zero. The next header is fetched on a later edge.
* Without a transfer, position stays fixed. A stalled, valid pair retains its contents unless that subscriber retries or reset occurs. If a raw join position exceeds 129, its own stream is suppressed, its join state clears and the corresponding cursors in both recorders rewind on the next edge. The other subscriber continues normally.

When both front packets are already resident at the beginning of a fresh attempt and no reset or further local retry intervenes, 132 receiver-ready edges suffice for all 130 paired transfers, including one extra fill edge at the header and one at the trailer. Both recorders can continue acquiring while readers are stalled until their documented packet and measurement buffers fill.

## Q4. Archive code and repair

Bits 191:160, 159:128, 127:96, and 95:64 of a stripe hold the four 32-bit data shards D0 (left A), D1 (left B), D2 (right A), and D3 (right B). Bits 63:32 and 31:0 hold P and Q. Each column of four-bit nibbles is a symbol in GF(16), with bit zero the constant polynomial coefficient and irreducible polynomial x⁴+x+1. The same column in every shard corresponds to the same four bit positions. For every column:

    P = D0 + D1 + D2 + D3
    Q = D0 + x·D1 + x²·D2 + x³·D3

Addition is XOR. There are eight parallel columns. The code applies to headers and trailers as well as scientific payload words. Plane CRCs remain the independently computed CRCs from their acquisition frames.

Erasure mask bit k corresponds to shard k in order D0, D1, D2, D3, P, Q. With zero, one, or two set bits, `repair_ok=1`. Erased inputs may contain arbitrary data. If the surviving shards equal those of an encoded stripe, all 128 reconstructed bits must equal the original data. With three or more set bits the result is `repair_ok=0, repair_data=0`. On inconsistent surviving shards with a supported mask, retain present data, use P for a single data erasure when available, and otherwise use Q. For two missing data shards, solve the two parity equations. The valid bit reports support for the erasure mask. Detecting unmarked corruption is outside its meaning.

## Q5. Verification boundary

The two 30,123-bit recorders and two 138-bit joins contain 60,522 synchronous state bits. The reference defines old-state pins and all next-state bits for every binary input and register encoding. From reset, cursor and buffer invariants must additionally establish exact pair identity, ordered delivery, safe retry, joint trailer retirement and the stated service bound. The erasure theorem must hold for every 128-bit data value and arbitrary replacement values in up to two named erased shards. The proof covers synchronous binary RTL using the elaborator and checked hierarchy import. Detector analog behavior, physical synchronization of the experiments, timing closure, electrical faults, and fabricated silicon are outside this contract.
