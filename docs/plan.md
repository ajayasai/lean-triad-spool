# Implementation plan and public comparisons

1. Freeze the interface and old-state handshake rules, including same-slot reuse, counter wrap and the storage-node receipt assumptions.
2. Integrate two pinned Quartet machines with a four-entry issue/receipt window, a fair two-source scheduler, rotating three-node dispersion and a standalone read port.
3. Elaborate the entire Verilog hierarchy with Yosys. Recheck all three inherited netlist models and translate the new combinational cells, registers, clock and pin connections into Lean.
4. Prove arbitrary-state edge and trace refinement, FIFO conservation, per-source ordering, issue-before-acknowledgement, quorum ownership and reconstruction from any two nodes.
5. Iterate the RTL implementation of quorum detection. Verify both revisions, measure the generic logic and reject deliberately faulted RTL with executable counterexamples.
6. Simulate all public output pins with an independent model and repeat the build and proof audit in private GitHub Actions.

The public review on 28 November 2026 covered FPGA scientific readout, erasure-coded distributed storage and hardware replication. Caribou implements distributed smart storage with FPGA replication. DeLiBA² includes FPGA-accelerated distributed storage and erasure coding. Jungfraujoch implements detector acquisition and processing. A separate FPGA archive search included BrightEyes and open RTL Reed–Solomon blocks. None of the reviewed designs documented the combined requirement of eight coincidence planes, independently replayable live acquisition, a generation-tagged out-of-order three-node receipt window, global in-order certification and two-node recovery of every certified stripe. This is a finding about the public designs reviewed. [Caribou](https://github.com/fpgasystems/caribou) · [DeLiBA²](https://www.esa.informatik.tu-darmstadt.de/assets/publications/materials/2023/2023_TRETS_BK.pdf) · [Jungfraujoch FPGA](https://jungfraujoch.readthedocs.io/en/latest/FPGA_DESIGN.html) · [BrightEyes-TTM](https://github.com/VicidominiLab/BrightEyes-TTM) · [OpenForge erasure engine](https://openforge-eda.org/ip/accelerators/of_acc_erasure/)

The two Quartet instances use the same pinned source with independent registers. [Quartet Archive revision 25a3a49](https://github.com/ajayasai/lean-quartet-archive/tree/25a3a4985802ba9130989a248fd6873f1e37871c)
