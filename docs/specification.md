# Triad Spool digital specification, revision 1.0

Two 16-detector Quartet Archive engines share three storage nodes. Each engine retains its independent live receiver. Its archive receiver supplies 130 encoded stripes per frame. The spool interleaves the two streams, disperses each stripe across the nodes, accepts receipts out of order and certifies stripes in their original global admission order. Either pair of nodes holding the issued fragments can reconstruct the original four 32-bit detector words.

## Acquisition and arbitration

One rising-edge clock samples all binary signals. A synchronous high reset restores every register to its specified initial state. Two complete [Quartet engines](../vendor/quartet/docs/specification.md) implement four independently paced instruments, eight detector planes and 1,024 directed positive-lag bins. Their archive inputs never request a retry. The two live outputs retain independent ready and retry inputs.

A four-slot circular queue has a 2-bit head, a 3-bit occupancy, a 16-bit next tag, a 2-bit next layout, a one-bit turn and two 8-bit archive word positions. All start at zero. On each edge with space, or an accepted head certificate freeing space now, the selected source alone receives one credit. A selects turn zero. The turn toggles after every credit opportunity, including an unused one, and holds while blocked. An offered stripe on a granted source is admitted at the old tail, head plus occupancy modulo four. It receives the old tag, layout, source and source position. Admission increments the tag modulo 65,536, advances layout through 0,1,2,0 and advances that source's position through 0 to 129 then zero. Other traffic does not advance these counters. Position 129 is the frame trailer. These are per-stripe certificates. Each source has 130 ordered certificates per completely certified frame.

## Storage transactions

Each physical slot contains its stripe and metadata, a three-bit issue mask and a three-bit receipt mask. Every node independently selects one physical slot per cycle. It sees a valid write exactly when that slot is occupied, has no quorum yet and has never issued to that node in its current lifetime. The node accepts by asserting its take bit. It receives the old tag and its 64-bit fragment. An invalid offer drives zero tag and data. Changing a node's selected slot explicitly changes the request.

A receipt independently names one physical slot and a 16-bit tag on each node. Accept it only on an occupied, pre-quorum slot with matching old tag and a previous issue to the same node. A first issue and its simultaneous receipt cannot acknowledge each other. Repeats are idempotent. Receipts for another live row may pass a stalled head. Reaching any two distinct acknowledgements freezes both masks for that row. Three can be recorded if accepted together.

The certificate is valid precisely when the old FIFO head is occupied and has a quorum. It exposes tag, source, position, layout and the acknowledged node mask. While stalled the offered certificate is stable. Acceptance retires exactly that row. A full queue can retire its head and admit another stripe into the same physical slot on one edge. The new occupant starts with empty masks. New issues and receipts cannot be inherited by a replacement. Other empty slots and certificates expose no stale data. The old-state outputs precede all synchronous updates.

A receipt is the node's assertion that it retained the exact issued fragment. A deployment that interprets a certificate as physical durability must enforce that node contract and drop old responses across reset and before reusing the same (slot, tag). Tags are finite. A delayed response carrying the same coordinates as a newly issued transaction is indistinguishable on these pins. The safety and ordering claims about binary RTL behavior apply to arbitrary pin traces.

The host may use the four physical addresses again after retirement. The readback theorem at certificate presentation uses the most recent accepted write for each certified node at that address. An archive serving historical reads must preserve or copy those fragments under a longer-lived identifier before overwriting them.

## Dispersion and readback

Split the 192-bit Quartet stripe from high to low into U=(D0,D1), V=(D2,D3), W=(P,Q). Each group has 64 bits. Rotate the groups on admission as follows.

| Layout | Node 0 | Node 1 | Node 2 |
| --- | --- | --- | --- |
| 0 | U | V | W |
| 1 | W | U | V |
| 2 | V | W | U |

The combinational read port accepts a layout, three node-presence bits and three 64-bit fragments. It reverses the rotation and marks both shards of each absent group as erased. For any original payload and any two or three present nodes with the correct fragments, it returns that payload and asserts success, regardless of absent-node values. Fewer than two present nodes return zero data and clear success. Layout code 3 aliases 0 for raw readback. This port remains live during reset. Incorrect data from a node marked present are outside the erasure guarantee.

## Pin layout and raw state

| Inputs excluding clock | Widths |
| --- | --- |
| `rst, cap_a, cap_b, live_ready, live_retry` | 1, 140, 140, 2, 2 |
| `pick, take, ack, ack_slot, ack_tag, commit_ready` | 6, 3, 3, 6, 48, 1 |
| `rd_layout, rd_present, rd_nodes` | 2, 3, 192 |

| Outputs | Widths |
| --- | --- |
| `acq_ready, live_valid, live_a, live_b` | 4, 2, 192, 192 |
| `node_valid, node_tag, node_data` | 3, 48, 192 |
| `cv, cert_tag, cert_src, cert_pos, cert_layout, cert_nodes` | 1, 16, 1, 8, 2, 3 |
| `rd_ok, rd_data` | 1, 128 |

Packed node fields start with node 0 at the least-significant end. Live bit 0 is A. Capture readiness from high to low is A.left, A.right, B.left, B.right. Each 140-bit capture word packs left then right from high to low. Each 70-bit side packs `in_valid, cut`, then the A and B planes in order, each as `v0, v1, m0[3:0], m1[3:0], pairs[15:0], lags[7:0]`.

The design has 549 sampled input bits, 793 output bits and 121,984 synchronous state bits. There are 121,044 bits in the recorders, 900 bits in four rows and 40 bits in the ring. A raw occupancy of 5–7 acts as a common reset, including on both acquisition engines. Raw layouts at or above 2 wrap to zero on the next admission. Raw positions at or above 129 wrap to zero on the next admission from that source. The binary step model defines all other encodings. Unbounded acquisition, ordering and ownership guarantees use initialized or reachable state. External disk retention and analog, clock-domain, physical timing and power behavior are outside the digital model.
