"""Extract the three-level hierarchy and bind both independent stateful recorder instances."""

import argparse
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
vendor = ROOT / "vendor/duplex"
spec = importlib.util.spec_from_file_location("duplex_import", vendor / "tools/extract.py")
duplex = importlib.util.module_from_spec(spec)
spec.loader.exec_module(duplex)
g = duplex.importer("quartet_gates")
ports = g.ports

TOP, CORE = "quartet_archive", "duplex_replay"
INSTANCES = {"recorder_l": "left", "recorder_r": "right"}
modules = {
    "qa_gate": (ports("rst:1 retry:1 t:1 pos:8 hl:1 hr:1 dl:64 dr:64"),
                ports("rl:1 rr:1 v:1 pair:128 send:1 flush:1")),
    "qa_latch": (ports("pos:8 hl:1 hr:1 dl:64 dr:64 rl:1 rr:1 send:1 flush:1 vl:1 vr:1 wl:64 wr:64"),
                 ports("np:8 nhl:1 nhr:1 ndl:64 ndr:64")),
    "qa_code4": (ports("a:4 b:4 c:4 d:4"), ports("p:4 q:4")),
    "qa_fix4": (ports("a:4 b:4 c:4 d:4 p:4 q:4 mask:6"), ports("x:4 y:4 z:4 w:4 ok:1")),
    "qa_encode": (ports("data:128"), ports("stripe:192")),
    "qa_repair": (ports("stripe:192 mask:6"), ports("data:128 ok:1")),
}
children = ["qa_gate", "qa_latch", "qa_encode", "qa_repair"]
g.MODULES = {**modules, CORE: duplex.g.TOP_PORTS}
g.CHILDREN = {"qa_encode": ["qa_code4"], "qa_repair": ["qa_fix4"], TOP: [CORE, *children]}
g.TOP = TOP
registers = {"pos": 8, "hl": 1, "hr": 1, "dl": 64, "dr": 64}
g.REGS = {f"{key}{lane}": size for lane in (0,1) for key,size in registers.items()}
capture = {name: w for name,w in duplex.g.TOP_PORTS[0].items()
           if name not in {"clk","rst","t0","t1","retry0","retry1"}}
g.TOP_PORTS = ({"clk": 1, "rst": 1, **{f"{side}_{pin}": w for side in ("l","r") for pin,w in capture.items()},
                **ports("t0:1 t1:1 retry0:1 retry1:1 rx_stripe:192 erase:6")},
               ports("l_ready:1 r_ready:1 v0:1 v1:1 stripe0:192 stripe1:192 repair_data:128 repair_ok:1"))


class Composition(g.Extractor):
    def word(self, key):
        instance, pin = key
        if instance in INSTANCES:
            return self.emit(instance) + ".2." + pin
        if instance == "input" and pin[:2] in {"l_", "r_"}:
            return "i." + ("left" if pin[0] == "l" else "right") + "." + pin[2:]
        if instance == "state":
            return f"s.j{pin[-1]}.{pin[:-1]}"
        return super().word(key)

    def emit(self, name):
        if name not in INSTANCES:
            return super().emit(name)
        if name in self.names:
            return self.names[name]
        g.require(name not in self.active, "combinational loop through recorder")
        self.active.add(name)
        cell = self.comb[name]
        wires = cell["connections"]
        g.require(cell["type"] == CORE and wires["clk"] == self.ports["clk"]["bits"], "wrong recorder or clock")
        fields = [f"{pin} := {self.signal(wires[pin])}" for pin in duplex.g.TOP_PORTS[0] if pin != "clk"]
        ref = f"w{len(self.lines)}"
        self.lines.append(f"  let {ref} := recorder s.{INSTANCES[name]} {{" + ", ".join(fields) + "}")
        self.names[name] = ref
        self.active.remove(name)
        return ref

    def generate(self):
        actual = {i for i,c in self.comb.items() if c["type"] == CORE}
        g.require(actual == INSTANCES.keys(), "unexpected stateful recorder instances")
        args = ["    (recorder : Duplex.State → Duplex.Inputs → Duplex.State × Duplex.Pins)"]
        for child in children:
            ins, outs = modules[child]
            sig = " → ".join([*map(g.bv, ins.values()), g.result_type(outs)])
            args.append(f"    ({child} : {sig})")
        fields = [f"{side} := {self.emit(name)}.1" for name,side in INSTANCES.items()]
        for lane in (0,1):
            parts = []
            for key in registers:
                bits = self.state_bits[f"{key}{lane}"]
                parts.append(f"{key} := {self.signal([self.next_bits[b] for b in bits])}")
            fields.append(f"j{lane} := {{" + ", ".join(parts) + "}")
        out = [f"{key} := {self.signal(self.ports[key]['bits'])}" for key in self.outputs]
        g.require(self.names.keys() == self.comb.keys(), "disconnected parent logic")
        return "\n".join(["def link_quartet_archive", *args, "    (s : State) (i : Inputs) : State × Pins :=",
                          *self.lines, "  ({" + ", ".join(fields) + "}, {" + ", ".join(out) + "})", "",
                          "def quartet_archive := link_quartet_archive Duplex.Net.duplex_replay " + " ".join(children)])


def extract(root, update=False):
    net = json.loads((root / "build/netlist.json").read_text(encoding="utf-8"))["modules"]
    inherited = {*duplex.photon.MODULES, duplex.core, *duplex.modules, CORE}
    g.require(set(net) == inherited | set(modules) | {TOP}, "unexpected design hierarchy")
    ph, dp = duplex.render({"modules": {k: net[k] for k in inherited}})
    for path, data in [("vendor/photon/Photon/Extracted.lean", ph), ("Duplex/Extracted.lean", dp)]:
        g.require((root / "vendor/duplex" / path).read_text(encoding="utf-8") == data,
                  f"inherited machine differs from checked model {path}")
    model = "\n\n".join(["-- Generated from the complete quartet_archive hierarchy.\nimport Quartet.Types\nimport Duplex.Extracted",
                         "namespace Quartet.Net", "set_option maxRecDepth 65536",
                         *(g.Extractor(k, net[k]).generate() for k in modules),
                         Composition(TOP, net[TOP]).generate(), "end Quartet.Net\n"])
    dest = root / "Quartet/Extracted.lean"
    if update:
        dest.write_text(model, encoding="utf-8", newline="\n")
    else:
        g.require(dest.read_text(encoding="utf-8") == model, "tracked Quartet model is stale")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    extract(ROOT, parser.parse_args().regenerate)
