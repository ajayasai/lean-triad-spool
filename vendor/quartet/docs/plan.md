# Implementation plan and prior-art review

1. Freeze the independent capture, ordinal alignment, subscriber retry, trailer retirement, parity and erasure semantics.
2. Vendor the pinned Duplex Replay hierarchy twice as stateful instances. Build separate join control and data logic for each subscriber, a systematic encoder and a stateless known-erasure decoder.
3. Elaborate the complete Verilog hierarchy in one Yosys run. Re-extract and compare the inherited Photon and Duplex machines from that same netlist, then translate the new actual cells, registers and module connections to Lean.
4. Prove encoder and decoder correctness including arbitrary erased values. Prove join cursor alignment, packet identity, independent retry, trailer ownership, service and the composition of the complete RTL over unbounded histories.
5. Make a measured logic change to the join datapath. Keep both revisions in Git. Prove the new implementation against the same functional contract and check semantic counterexamples for real RTL faults.
6. Simulate source Verilog against a separate science/frame/repair scoreboard, audit proof axioms, and repeat verification on a clean private GitHub Actions runner.

## Public comparisons

A search on 28 November 2026 covered open photon time taggers, FPGA event builders, stream joins, replay buffers, multicast acquisition and hardware erasure coding. BrightEyes-TTM and Swabian provide open FPGA acquisition systems. The Alex Forencich stream library supplies frame join and broadcast components. OpenForge documents an RTL Reed–Solomon erasure engine including P/Q parity. PSI's Jungfraujoch also implements FPGA-based detector readout and frame processing. The reviewed sources did not document the complete contract combining independently paced dual-plane recorders, two independently rewinding ordinal joins, speculative data prefetch with joint trailer release, and six-shard protection and repair. The finding is limited to the published designs reviewed. [Jungfraujoch FPGA data flow](https://jungfraujoch.readthedocs.io/en/latest/FPGA_DESIGN.html) · [BrightEyes-TTM](https://github.com/VicidominiLab/BrightEyes-TTM) · [Swabian FPGA link](https://github.com/swabianinstruments/TimeTagger-FPGALink-Reference) · [Verilog AXI stream components](https://github.com/alexforencich/verilog-axis) · [OpenForge erasure engine](https://openforge-eda.org/ip/accelerators/of_acc_erasure/)

The inherited RTL and proof sources are from [Duplex Replay revision cdaf1c7](https://github.com/ajayasai/lean-duplex-replay/tree/cdaf1c7e7b3de93e23445c1a38603c28e723efcd). Their vendored copies allow clean verification without credentials for a second repository.
