# Triad Spool

Triad Spool is a synchronous 32-detector acquisition and archival controller. Two independent 16-detector engines share three external storage nodes. Each scientific word is recoverable from any two nodes that accepted its fragments and acknowledged retention. The controller can issue another stripe and accept receipts out of order while the oldest stripe waits for its second receipt. A separate certificate stream reports completed stripes in global admission order.

| | Quartet Archive | Triad Spool |
| --- | ---: | ---: |
| Detector planes / detectors | 4 / 16 | 8 / 32 |
| Independently paced capture instruments | 2 | 4 |
| Scientific coincidence bins | 512 | 1,024 |
| Synchronous register bits | 60,522 | 121,984 |
| Public output bits | 517 | 793 |

The shared four-slot queue adds three independently addressed write channels, three tagged receipt channels, fair arbitration between the two archive streams, an in-order commit channel and a three-node readback port. Each engine retains its independent live monitor with replay. The [specification](docs/specification.md) defines every pin, transaction and reset case. The [implementation plan and prior-art review](docs/plan.md) records the design choice and searches.

## What Lean verifies

| Requirement | Proof |
| --- | --- |
| Every output and next register bit matches the specification from every binary starting state, across any finite input history. The extractor rechecks all four hardware layers from one elaboration. | [RTL trace refinement](Triad/Refinement.lean) |
| All eight detector planes accumulate the defined accepted-sample counts. Each admitted stripe encodes the two original recorder words at the selected science frame position. Every occupied row has a concrete earlier admission and uninterrupted ownership since then. | [External detector pins](Triad/PinScience.lean) · [Acquisition](Triad/Acquisition.lean) · [Row origin](Triad/Provenance.lean) |
| The two engines receive alternating credit opportunities across stalls. Between resets, the ordered certificates followed by pending rows equal the previous backlog followed by all admissions. Live tags remain distinct across 16-bit wrap, with source positions tracked modulo 130. | [Physical transaction journals](Triad/JournalRTL.lean) |
| For each source, certified and still-queued trailers match the sealed scientific frame sequence in order, accounting for the recorder backlog at both ends of the interval. | [Frame ordering](Triad/FrameOrder.lean) |
| Each named node in a valid certificate has an earlier accepted write with the correct slot, tag and 64-bit fragment, followed strictly later by its matching receipt. A stalled certificate retains every metadata and receipt bit. | [Receipt trace](Triad/ReceiptHistory.lean) · [Stall stability](Triad/CertificateStall.lean) |
| Readback from any two certified nodes reconstructs the systematic scientific word, using the actual write port histories. Initially retained disk values and values supplied for absent nodes may be arbitrary. | [Disk history](Triad/DiskHistory.lean) · [Certificate recovery](Triad/CertificateRecovery.lean) |
| Two distinct nodes selecting and accepting a resident head on one edge, then issuing matching receipts on the next, suffice for a valid certificate on the following cycle while commit is held off. | [Two-edge service](Triad/NodeService.lean) |
| External reset and invalid raw occupancy restore both recorders, all four rows and the ring. The combinational readback remains available. | [Global reset](Triad/Reset.lean) |

A certificate records evidence on digital pins. Physical durability depends on each node retaining the fragment it acknowledges. The integration contract requires flushing obsolete responses across reset and before the same physical slot and 16-bit tag are reused. Unbounded stalls are allowed. The proofs use synchronous binary semantics and the pinned Verilog front end and restricted netlist importer. Timing closure, four-state behavior and storage-media retention require separate validation.

## Design iteration and independent checks

The baseline counted three receipt bits and compared the sum with two. The optimized circuit computes the same majority function directly. Lean checked both versions against the same quorum specification. The pinned generic Yosys mapping reduced one slot's receipt-to-quorum path from **11 gates and seven levels to three gates and two levels**. These numbers describe this combinational path only. [Quorum RTL](rtl/row.v) · [Measurement script](tools/row_cost.py)

An independent Python model uses a queue and node-write history to check all public Verilog pins. The deterministic Icarus run covers 5,933 cycles, 3,132 certificates, 3,128 full-queue retire/replace edges and all 32 readback layout/presence combinations. Five separately synthesized RTL faults require a concrete arithmetic counterexample and rejection of the original named refinement theorem. [Scoreboard](tools/cosim.py) · [Mutation harness](tools/mutations.py)

## Reproduction

Use Git, Python 3.10 or later, Elan and Icarus Verilog. The repository pins Lean 4.36.0, the proof dependency and Yosys. From the repository root on Linux:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python tools/verify.py --mutation
.venv/bin/python tools/row_cost.py
.venv/bin/python tools/cosim.py
```

The same sequence runs on a fresh private GitHub Actions runner. [CI workflow](.github/workflows/verify.yml)
