"""Prove concrete RTL counterexamples and require rejection of five unchanged Lean refinements."""

import argparse
from dataclasses import dataclass
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from extract import extract
from synth import ROOT, synthesize

# Reuse the checked negative-test harness from the frozen predecessor. Its diagnostic
# checker requires an actual semantic failure inside the named theorem's source range.
harness_spec = importlib.util.spec_from_file_location("quartet_mutations", ROOT/"vendor/quartet/tools/mutations.py")
harness = importlib.util.module_from_spec(harness_spec)
sys.modules[harness_spec.name] = harness
harness_spec.loader.exec_module(harness)


@dataclass(frozen=True)
class Fault:
    name: str
    file: str
    original: str
    replacement: str
    module: str
    theorem: str
    probe: str
    good: int
    bad: int


FAULTS = (
    Fault("Accept a single storage receipt as a quorum", "row.v",
          "acked[2] ? (acked[0] | acked[1]) : (acked[0] & acked[1])", "|acked",
          "RowRTL","quorum_refines","Net.ts_quorum 1",0,1),
    Fault("Accept a receipt for a write first issued on this edge", "row.v",
          "acked | (issued & receipt)", "acked | ((issued | issue) & receipt)",
          "RowRTL","row_refines",
          "let (_,_,_,_,_,_,a) := Net.ts_row 3 0 4 1 8 0 0 1 1 0 0 0 0 0 0 0; a",0,1),
    Fault("Accept a stale tag on a reused physical slot", "routing.v",
          "ack_tag[16*n+:16] == tag", "ack_tag[16*n+:16] != tag",
          "RoutingRTL","route_refines",
          "let (_,_,a,_,_) := Net.ts_route 0 0 1 0 1 11 0 0 1 0 0 0 1 0 10; a",0,1),
    Fault("Write the other systematic group in place of parity", "dispersion.v",
          "assign node0 = layout == 1 ? w :", "assign node0 = layout == 1 ? v :",
          "DispersionRTL","scatter_refines","(Net.ts_scatter 1 1).1",1,0),
    Fault("Advance source B's frame position on a source A admission", "ring.v",
          "!take_b ? pb", "!take_a ? pb",
          "RingRTL","advance_refines",
          "let (_,_,_,_,_,_,_,b) := Net.ts_advance 0 0 0 0 0 17 5 0 0 1 0 1 0; b",5,6),
)


def grade_probe(project, env, lean, fault, mutated):
    cells = project/"Triad/Cells.lean"
    harness.run([lean,"-o",cells.with_suffix(".olean"),cells],project,env)
    value = fault.bad if mutated else fault.good
    distinct = f" ∧ actual ≠ {fault.good}" if mutated else ""
    probe = project/"Witness.lean"
    probe.write_text(f"import Triad.Cells\nopen Triad\nset_option maxRecDepth 65536\n"
                     f"def actual := {fault.probe}\nexample : actual = {value}{distinct} := by decide\n",
                     encoding="utf-8")
    harness.run([lean,probe],project,env)


def exercise(fault, project, lean, external):
    shutil.copytree(ROOT/"Triad",project/"Triad")
    inherited = ("vendor/quartet","vendor/quartet/vendor/duplex","vendor/quartet/vendor/duplex/vendor/photon")
    for directory in ("rtl", *(p+"/rtl" for p in inherited)):
        shutil.copytree(ROOT/directory,project/directory)
    lib = ROOT/".lake/build/lib/lean"
    for prefix,family in zip(inherited, ("Quartet","Duplex","Photon"), strict=True):
        path = f"{prefix}/{family}/Extracted.lean"
        (project/path).parent.mkdir(exist_ok=True)
        shutil.copy2(ROOT/path,project/path)
        shutil.copytree(lib/family,project/family,copy_function=harness.copy_compiled)
        for old in lib.glob(f"{family}.olean*"):
            harness.copy_compiled(old,project/old.name)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(project),*external]))
    grade_probe(project,env,lean,fault,False)

    source = project/"rtl"/fault.file
    text = source.read_text(encoding="utf-8")
    if text.count(fault.original) != 1:
        raise ValueError(f"{fault.name}: expected exactly one mutation site")
    source.write_text(text.replace(fault.original,fault.replacement),encoding="utf-8")
    synthesize(project)
    extract(project,update=True)
    grade_probe(project,env,lean,fault,True)

    built = {"Cells"}
    def dependencies(path):
        return re.findall(r"^import Triad\.(\w+)\s*$",path.read_text(encoding="utf-8"),re.M)
    def build(module):
        if module in built:
            return
        path = project/"Triad"/(module+".lean")
        for dependency in dependencies(path):
            build(dependency)
        harness.run([lean,"-o",path.with_suffix(".olean"),path],project,env)
        built.add(module)

    target = project/"Triad"/(fault.module+".lean")
    harness.target_prefix(target,fault.theorem)
    for dependency in dependencies(target):
        build(dependency)
    result = harness.run([lean,target],project,env,check=False)
    harness.assert_rejected(result,target,fault.theorem)
    print(f"{fault.name}: original={fault.good}, mutant={fault.bad}; "
          f"counterexample checked and {fault.theorem} rejected",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only",type=int,choices=range(1,len(FAULTS)+1))
    args = parser.parse_args()
    query = 'import json,os,shutil; print(json.dumps([shutil.which("lean"),os.environ["LEAN_PATH"]]))'
    lean, search = json.loads(harness.run(["lake","env",sys.executable,"-c",query],ROOT).stdout.splitlines()[-1])
    lib = (ROOT/".lake/build/lib/lean").resolve()
    external = [str(Path(p).resolve()) for p in search.split(os.pathsep) if p and Path(p).resolve()!=lib]
    for index,fault in enumerate(FAULTS,1):
        if args.only is not None and index!=args.only:
            continue
        with tempfile.TemporaryDirectory(prefix="triad-spool-mutant-") as work:
            exercise(fault,Path(work),lean,external)


if __name__ == "__main__":
    main()
