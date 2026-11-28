"""Compare the measured generic gate cones of both 64-bit join holding registers."""

from functools import cache
import hashlib
import json
from pathlib import Path
import tempfile
import subprocess

from synth import ROOT, yosys


BASELINE_SHA256 = 'b5ba7b76d61dafb4ca0f6d8ae2cfbf94ab4770c59780c3b23ccfa639d79a65d6'
HOLD_OLD = '    wire hold_old = !(flush || send);\n'
BASE_L = "flush ? 64'b0 : grab_l ? wl : send ? 64'b0 : dl"
BASE_R = "flush ? 64'b0 : grab_r ? wr : send ? 64'b0 : dr"
OPT_L = "(!flush && grab_l) ? wl : hold_old ? dl : 64'b0"
OPT_R = "(!flush && grab_r) ? wr : hold_old ? dr : 64'b0"


def replace_data(source, old, new):
    for a, b in zip(old, new):
        if source.count(a) != 1:
            raise ValueError("Data assignment does not match the measured RTL")
        source = source.replace(a, b)
    return source


def measure(source):
    with tempfile.TemporaryDirectory(prefix="quartet-join-cost-") as directory:
        work = Path(directory)
        (work / "join.v").write_text(source, encoding="utf-8")
        passes = ("read_verilog join.v; hierarchy -check -top qa_latch; "
                  "proc; flatten; opt; techmap; opt; write_json mapped.json")
        subprocess.run([yosys(), "-Q", "-T", "-q", "-p", passes], cwd=work, check=True)
        net = json.loads((work / "mapped.json").read_text(encoding="utf-8"))["modules"]["qa_latch"]
    primary = {b for p in net["ports"].values() if p["direction"] == "input" for b in p["bits"]}
    data = {b for port in ("dl", "dr", "wl", "wr") for b in net["ports"][port]["bits"]}
    drivers = {}
    for cell in net["cells"].values():
        direction = cell["port_directions"]
        wires = cell["connections"]
        ins = [b for k in wires if direction[k] == "input" for b in wires[k]]
        outs = [b for k in wires if direction[k] == "output" for b in wires[k]]
        if len(outs) != 1 or not cell["type"].startswith("$_"):
            raise ValueError(f"unexpected mapped gate {cell['type']}")
        drivers[outs[0]] = ins
    seen = set()

    @cache
    def depths(bit):
        if bit in data:
            return 0, 0
        if bit in primary or bit in ("0", "1"):
            return 0, None
        seen.add(bit)
        children = [depths(x) for x in drivers[bit]]
        paths = [n for _, n in children if n is not None]
        return 1 + max(n for n, _ in children), (1 + max(paths) if paths else None)

    needles = [depths(b) for k in ("ndl", "ndr") for b in net["ports"][k]["bits"]]
    return len(seen), max(n for n, _ in needles), max(n for _, n in needles if n is not None)


def main():
    current = (ROOT / "rtl/join.v").read_text(encoding="utf-8")
    base = replace_data(current, (OPT_L, OPT_R), (BASE_L, BASE_R)).replace(HOLD_OLD, "")
    if hashlib.sha256(base.encode()).hexdigest() != BASELINE_SHA256:
        raise ValueError("Baseline source differs from revision f1520ad")
    runs = (("cascaded", base, (402, 8, 3)), ("shared enables", current, (278, 8, 2)))
    for label, source, expected in runs:
        count, levels, data = measure(source)
        print(f"{label}: {count} payload-cone gates, {levels} levels from any input, "
              f"{data} levels from payload inputs", flush=True)
        if (count, levels, data) != expected:
            raise SystemExit(f"Measured gate network differs from expected {expected}")


if __name__ == "__main__":
    main()
