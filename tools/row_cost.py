"""Measure the output cone of the quorum circuit that permits head-row retirement."""

from functools import cache
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from synth import ROOT, yosys


BASELINE_HASH = "1e0101ab41753d22404f9a56e23c718316e1f8361f784b45f7154da8b39711b8"
BASELINE = """    wire [1:0] count = {1'b0,acked[0]} + {1'b0,acked[1]} + {1'b0,acked[2]};
    assign quorum = count >= 2'd2;"""
OPTIMIZED = "    assign quorum = acked[2] ? (acked[0] | acked[1]) : (acked[0] & acked[1]);"


def measure(source):
    with tempfile.TemporaryDirectory(prefix="triad-quorum-") as directory:
        work = Path(directory)
        (work / "row.v").write_text(source, encoding="utf-8")
        passes = ("read_verilog row.v; hierarchy -check -top ts_quorum; "
                  "proc; flatten; opt; techmap; opt; write_json mapped.json")
        subprocess.run([yosys(), "-Q", "-T", "-q", "-p", passes], cwd=work, check=True)
        circuit = json.loads((work / "mapped.json").read_text(encoding="utf-8"))["modules"]["ts_quorum"]

    primary = set(circuit["ports"]["acked"]["bits"])
    drivers = {}
    for cell in circuit["cells"].values():
        io = cell["port_directions"]
        pins = cell["connections"]
        outputs = [bit for port in pins if io[port] == "output" for bit in pins[port]]
        if len(outputs) != 1 or not cell["type"].startswith("$_"):
            raise ValueError(f"Unexpected generic gate {cell['type']}")
        drivers[outputs[0]] = [bit for port in pins if io[port] == "input" for bit in pins[port]]

    cone = set()

    @cache
    def depth(bit):
        if bit in primary or bit in ("0", "1"):
            return 0
        cone.add(bit)
        return 1 + max(depth(x) for x in drivers[bit])

    levels = depth(circuit["ports"]["quorum"]["bits"][0])
    return len(cone), levels


def main():
    final = (ROOT / "rtl/row.v").read_text(encoding="utf-8")
    if final.count(OPTIMIZED) != 1:
        raise ValueError("Missing optimized quorum assignment")
    first = final.replace(OPTIMIZED, BASELINE)
    if hashlib.sha256(first.encode()).hexdigest() != BASELINE_HASH:
        raise ValueError("Recovered baseline source differs from revision 863e46d")
    for name, source, expected in (("counter", first, (11, 7)), ("majority", final, (3, 2))):
        gates, levels = measure(source)
        print(f"{name}: {gates} generic gates, {levels} levels from receipt bits to retirement vote", flush=True)
        if (gates, levels) != expected:
            raise ValueError(f"Unexpected mapped retirement path, expected {expected}")


if __name__ == "__main__":
    main()
