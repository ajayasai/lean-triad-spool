"""Translate the new combinational modules. Full verification also renders these from the complete hierarchy."""
import argparse
import importlib.util
import json
import subprocess

from synth import ROOT, yosys

loader = importlib.util.spec_from_file_location("quartet_reader", ROOT / "vendor/quartet/tools/extract.py")
q = importlib.util.module_from_spec(loader)
loader.loader.exec_module(q)
g = q.duplex.importer("triad_cells")
P = g.ports
ports = {
    "ts_quorum": ("acked:3", "quorum:1"),
    "ts_row": ("tag:16 src:1 pos:8 layout:2 stripe:192 issued:3 acked:3 issue:3 receipt:3 clear:1 load:1 in_tag:16 in_src:1 in_pos:8 in_layout:2 in_stripe:192",
               "nt:16 ns:1 np:8 nl:2 nw:192 ni:3 na:3"),
    "ts_admit": ("rst:1 head:2 count:3 turn:1 hq:1 cr:1", "flush:1 cv:1 pop:1 ca:1 cb:1 tail:2"),
    "ts_advance": ("head:2 count:3 tag:16 layout:2 turn:1 pa:8 pb:8 flush:1 pop:1 ca:1 cb:1 va:1 vb:1", "push:1 nh:2 nc:3 nt:16 nl:2 nu:1 na:8 nb:8"),
    "ts_scatter": ("layout:2 stripe:192", "node0:64 node1:64 node2:64"),
    "ts_gather": ("layout:2 present:3 node0:64 node1:64 node2:64", "stripe:192 erase:6"),
    "ts_route": ("k:2 head:2 count:3 q:1 issued:3 tag:16 flush:1 pop:1 tail:2 push:1 pick:6 take:3 ack:3 ack_slot:6 ack_tag:48",
                 "offer:3 issue:3 receipt:3 clear:1 load:1"),
    "ts_node": ("idx:2 c0:1 c1:1 c2:1 c3:1 t0:16 t1:16 t2:16 t3:16 d0:64 d1:64 d2:64 d3:64", "v:1 tag:16 data:64"),
    "ts_cert": ("idx:2 cv:1 m0:30 m1:30 m2:30 m3:30", "tag:16 src:1 pos:8 layout:2 nodes:3"),
    "ts_pickq": ("idx:2 q0:1 q1:1 q2:1 q3:1", "q:1"),
}
modules = {k:(P(a),P(b)) for k,(a,b) in ports.items()}
g.MODULES, g.CHILDREN, g.TOP = modules, {}, "triad_spool"

def render(net):
    return "\n\n".join(["-- Generated from the Triad combinational netlist.\nimport Std", "namespace Triad.Net",
        "set_option maxRecDepth 65536", *(g.Extractor(k, net[k]).generate() for k in modules), "end Triad.Net\n"])

def checked(path, value, update):
    if update:
        path.write_text(value, encoding="utf-8", newline="\n")
    else:
        g.require(path.read_text(encoding="utf-8") == value, f"stale extracted model {path.name}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    (ROOT / "build").mkdir(exist_ok=True)
    src = " ".join("rtl/" + k + ".v" for k in ["row","ring","dispersion","routing"])
    subprocess.run([yosys(), "-Q","-T","-q","-p",f"read_verilog {src}; proc; opt_clean; check -assert; write_json build/cells.json"], cwd=ROOT, check=True)
    net = json.loads((ROOT/"build/cells.json").read_text())["modules"]
    checked(ROOT/"Triad/Cells.lean", render(net), args.regenerate)
