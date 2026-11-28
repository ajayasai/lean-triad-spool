"""Check inherited layers from the full elaboration, then translate the new state and all pins."""
import argparse
import json

from cells import checked, g, modules, P, q, render
from synth import ROOT

TOP, CORE = "triad_spool", "quartet_archive"
engines = {"engine_a":"a", "engine_b":"b"}
ring = P("head:2 count:3 tag:16 layout:2 turn:1 pa:8 pb:8")
row = P("tag:16 src:1 pos:8 layout:2 stripe:192 issued:3 acked:3")
g.MODULES = {**modules, CORE:q.g.TOP_PORTS}
g.CHILDREN = {TOP:[CORE,*modules]}
g.TOP, g.REGS = TOP, {**ring, **{f"{k}{j}":w for j in range(4) for k,w in row.items()}}
g.TOP_PORTS = (P("clk:1 rst:1 cap_a:140 cap_b:140 live_ready:2 live_retry:2 pick:6 take:3 ack:3 ack_slot:6 ack_tag:48 commit_ready:1 rd_layout:2 rd_present:3 rd_nodes:192"),P("acq_ready:4 live_valid:2 live_a:192 live_b:192 node_valid:3 node_tag:48 node_data:192 cv:1 cert_tag:16 cert_src:1 cert_pos:8 cert_layout:2 cert_nodes:3 rd_ok:1 rd_data:128"))

class Top(g.Extractor):
    def word(self, key):
        instance,pin = key
        if instance in engines:
            return self.emit(instance) + ".2." + pin
        if instance == "state":
            if pin in ring:
                return "s.ring." + pin
            field = pin[:-1]
            prefix = "payload." if field not in ("issued","acked") else ""
            return f"s.rows.r{pin[-1]}.{prefix}{field}"
        return super().word(key)

    def emit(self, name):
        if name not in engines:
            return super().emit(name)
        if name in self.names:
            return self.names[name]
        g.require(name not in self.active,"combinational cycle through engine")
        self.active.add(name)
        cell = self.comb[name]
        wires = cell["connections"]
        g.require(cell["type"] == CORE and wires["clk"] == self.ports["clk"]["bits"],"wrong acquisition engine or clock")
        def capture(side):
            return "{" + ", ".join(f"{k} := {self.signal(wires[side+'_'+k])}" for k in q.capture) + "}"
        fields = [f"left := {capture('l')}",f"right := {capture('r')}"]
        fields.extend(f"{p} := {self.signal(wires[p])}" for p in q.g.TOP_PORTS[0]
                      if p != "clk" and not p.startswith(("l_","r_")))
        ref = f"w{len(self.lines)}"
        self.lines.append(f"  let {ref} := engine s.{engines[name]} {{" + ", ".join(fields) + "}")
        self.names[name] = ref
        self.active.remove(name)
        return ref

    def generate(self):
        g.require({k for k,c in self.comb.items() if c["type"] == CORE} == engines.keys(),"unexpected engine instances")
        def nxt(pin):
            return self.signal([self.next_bits[b] for b in self.state_bits[pin]])
        args = ["    (engine : Quartet.State → Quartet.Inputs → Quartet.State × Quartet.Pins)"]
        for k,(ins,outs) in modules.items():
            args.append(f"    ({k} : " + " → ".join([*map(g.bv,ins.values()),g.result_type(outs)]) + ")")
        fields = [f"{v} := {self.emit(k)}.1" for k,v in engines.items()]
        fields += ["ring := {" + ", ".join(f"{k} := {nxt(k)}" for k in ring) + "}"]
        rows = []
        for j in range(4):
            pay = ", ".join(f"{k} := {nxt(k+str(j))}" for k in row if k not in ("issued","acked"))
            rows.append("r%d := {payload := {%s}, issued := %s, acked := %s}" % (j,pay,nxt("issued"+str(j)),nxt("acked"+str(j))))
        fields += ["rows := {" + ", ".join(rows) + "}"]
        pins = [f"{k} := {self.signal(self.ports[k]['bits'])}" for k in self.outputs]
        g.require(self.names.keys() == self.comb.keys(),"disconnected top-level logic")
        return "\n".join(["def link_triad_spool",*args,"    (s : State) (i : Inputs) : State × Pins :=",
            *self.lines,"  ({" + ", ".join(fields) + "}, {" + ", ".join(pins) + "})","",
            "def triad_spool := link_triad_spool Quartet.Net.quartet_archive " + " ".join(modules)])

def extract(root,update=False):
    net = json.loads((root/"build/netlist.json").read_text(encoding="utf-8"))["modules"]
    dp = q.duplex
    base = {*dp.photon.MODULES,dp.core,*dp.modules,q.CORE}
    g.require(set(net) == base | set(q.modules) | {CORE} | set(modules) | {TOP}, "unexpected source hierarchy")
    ph,du = dp.render({"modules":{k:net[k] for k in base}})
    qt = "\n\n".join(["-- Generated from the complete quartet_archive hierarchy.\nimport Quartet.Types\nimport Duplex.Extracted",
        "namespace Quartet.Net","set_option maxRecDepth 65536",*(q.g.Extractor(k, net[k]).generate() for k in q.modules),
        q.Composition(CORE,net[CORE]).generate(),"end Quartet.Net\n"])
    v = root/"vendor/quartet"
    for path,value in (("vendor/duplex/vendor/photon/Photon/Extracted.lean",ph),("vendor/duplex/Duplex/Extracted.lean",du),
                       ("Quartet/Extracted.lean",qt)):
        checked(v/path,value,False)
    checked(root/"Triad/Cells.lean",render(net),update)
    top = "\n\n".join(["-- Generated from the complete triad_spool hierarchy.\nimport Triad.Types\nimport Triad.Cells\nimport Quartet.Extracted",
        "namespace Triad.Net","set_option maxRecDepth 65536",Top(TOP,net[TOP]).generate(),"end Triad.Net\n"])
    checked(root/"Triad/Extracted.lean",top,update)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate",action="store_true")
    extract(ROOT,parser.parse_args().regenerate)
