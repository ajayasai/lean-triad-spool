"""Require concrete kernel-checked counterexamples and failure of the original RTL theorem."""

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from extract import extract
from synth import ROOT, synthesize


@dataclass(frozen=True)
class Fault:
    name: str
    file: str
    old: str
    new: str
    spec: str
    proof: str
    theorem: str
    witness: str


FAULTS = (
    Fault("Release a lone left trailer before public commit", "join.v",
          "assign rl = !flush && (pos == 8'd129 ? send", "assign rl = !flush && (pos == 8'd129 ? !hl",
          "Join", "JoinRTL", "gate_refines", """
def expected := (Join.gate ⟨129,0,1,0,5⟩ 0 0 1).rl
def actual := (Net.qa_gate 0 0 1 129 0 1 0 5).1
example : expected = 0 ∧ actual = 1 := by decide
example : expected ≠ actual := by decide
"""),
    Fault("Fill both halves from the left recorder", "join.v",
          "ndr = (!flush && grab_r) ? wr", "ndr = (!flush && grab_r) ? wl",
          "Join", "JoinRTL", "latch_refines", """
def g := Join.gate Join.initial 0 0 0
def expected := (Join.next Join.initial g 0 1 3 7).dr
def actual := (Net.qa_latch 0 0 0 0 0 1 1 0 0 0 1 3 7).2.2.2.2
example : expected = 7 ∧ actual = 3 := by decide
example : expected ≠ actual := by decide
"""),
    Fault("Assign the wrong field coefficient to D3", "codec.v",
          " ^ twice(twice(twice(d)));", " ^ twice(twice(d));",
          "Codec", "CodecRTL", "code4_refines", """
def expected := (Codec.code4 0 0 0 1).2
def actual := (Net.qa_code4 0 0 0 1).2
example : expected = 8 ∧ actual = 4 := by decide
example : expected ≠ actual := by decide
"""),
    Fault("Use the wrong inverse when D1 and P are erased", "codec.v",
          "mask[4] ? scale(4'h9, sq) : sp", "mask[4] ? scale(4'h1, sq) : sp",
          "Codec", "CodecRTL", "fix4_refines", """
def expected := (Codec.fix4 0 15 0 0 0 12 18).2.1
def actual := (Net.qa_fix4 0 15 0 0 0 12 18).2.1
example : expected = 6 ∧ actual = 12 := by decide
example : expected ≠ actual := by decide
"""),
    Fault("Close the right acquisition using the left cut", "quartet_archive.v",
          ".in_valid(r_in_valid), .cut(r_cut)", ".in_valid(r_in_valid), .cut(l_cut)",
          "Spec", "Wiring", "binding_refines", """
def blank : Capture := ⟨0,0,0,0,0,0,65535,255,0,0,0,0,65535,255⟩
def beat : Inputs := ⟨0, blank, {blank with in_valid := 1, cut := 1},0,0,0,0,0,0⟩
def expected := (step initial beat).1.right.a.epoch_q
def actual := (Net.quartet_archive initial beat).1.right.a.epoch_q
example : expected = 1 ∧ actual = 0 := by decide
example : expected ≠ actual := by decide
"""),
)


def run(cmd, directory, env=None, check=True):
    res = subprocess.run(cmd, cwd=directory, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if check and res.returncode:
        raise RuntimeError(f"{cmd} failed\n{res.stdout[:18000]}")
    return res


def assert_rejected(res, file, theorem):
    lines = file.read_text(encoding="utf-8").splitlines()
    begin = next(i for i, line in enumerate(lines, 1) if re.match(rf"theorem {theorem}\b", line))
    end = next((i for i, line in enumerate(lines[begin:], begin + 1)
                if re.match(r"^(?:private )?(?:theorem|def|end)\b", line)), len(lines) + 1)
    errs = re.findall(r"(\w+\.lean):(\d+):\d+: error(?:\([^)]*\))?: ([^\n]*)", res.stdout)
    reasons = ("counterexample", "unsolved goals", "not definitionally equal", "tactic `rfl` failed")
    if res.returncode == 0 or not errs or any(f != file.name or not begin <= int(n) < end
            or not any(r in msg.lower() for r in reasons) for f, n, msg in errs):
        raise RuntimeError(f"unexpected diagnostic for {theorem}\n{res.stdout[:18000]}")


def target_prefix(path, name):
    """Check the unmodified theorem and its preceding declarations in their original namespace."""
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if re.match(rf"theorem {name}\b", line))
    # Our theorem statements and proof continuations are indented. The next
    # unindented command (or its doc comment) belongs to a different declaration.
    stop = next(i for i in range(start + 1, len(lines))
                if lines[i].strip() and not lines[i][0].isspace())
    closure = next(line for line in reversed(lines) if re.match(r"^end\s+[\w.]+\s*$", line))
    path.write_text("".join(lines[:stop]) + "\n" + closure, encoding="utf-8")


def copy_compiled(src, dst):
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)
    return dst


def exercise(fault, project, lean, external):
    for directory in ("rtl", "Quartet", "vendor/duplex/rtl", "vendor/duplex/vendor/photon/rtl"):
        shutil.copytree(ROOT / directory, project / directory)
    for inherited in ("vendor/duplex/Duplex/Extracted.lean", "vendor/duplex/vendor/photon/Photon/Extracted.lean"):
        dest = project / inherited
        dest.parent.mkdir(exist_ok=True)
        shutil.copy2(ROOT / inherited, dest)
    file = project / "rtl" / fault.file
    source = file.read_text(encoding="utf-8")
    if source.count(fault.old) != 1:
        raise ValueError(f"{fault.name}: expected exactly one matching mutation site")
    file.write_text(source.replace(fault.old, fault.new), encoding="utf-8")
    synthesize(project)
    extract(project, update=True)
    # Both inherited hardware functions must match re-extraction before sharing their proof objects.
    lib = ROOT / ".lake/build/lib/lean"
    for family in ("Photon", "Duplex"):
        shutil.copytree(lib / family, project / family, copy_function=copy_compiled)
        for old in lib.glob(f"{family}.olean*"):
            copy_compiled(old, project / old.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(project), *external]))
    built = set()

    def deps(path):
        return re.findall(r"^import Quartet\.(\w+)$", path.read_text(encoding="utf-8"), re.M)

    def build(module):
        if module in built:
            return
        path = project / "Quartet" / (module + ".lean")
        for d in deps(path):
            build(d)
        run([lean, "-o", path.with_suffix(".olean"), path], project, env)
        built.add(module)

    proof = project / "Quartet" / (fault.proof + ".lean")
    for mod in ["Extracted", fault.spec, *deps(proof)]:
        build(mod)
    file = project / "Witness.lean"
    file.write_text(f"import Quartet.Extracted\nimport Quartet.{fault.spec}\nopen Quartet\n"
                    "set_option maxRecDepth 32768\n" + fault.witness, encoding="utf-8")
    run([lean, file], project, env)
    target_prefix(proof, fault.theorem)
    assert_rejected(run([lean, proof], project, env, check=False), proof, fault.theorem)
    print(f"{fault.name}: counterexample checked and {fault.theorem} rejected", flush=True)


def main():
    query = 'import json,os,shutil; print(json.dumps([shutil.which("lean"),os.environ["LEAN_PATH"]]))'
    lean, search = json.loads(run(["lake", "env", sys.executable, "-c", query], ROOT).stdout.splitlines()[-1])
    lib = (ROOT / ".lake/build/lib/lean").resolve()
    external = [str(Path(p).resolve()) for p in search.split(os.pathsep) if p and Path(p).resolve() != lib]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", type=int, choices=range(1, len(FAULTS)+1))
    only = parser.parse_args().only
    for index, fault in enumerate(FAULTS, 1):
        if only is not None and only != index:
            continue
        with tempfile.TemporaryDirectory(prefix="quartet-archive-mutant-") as work:
            exercise(fault, Path(work), lean, external)


if __name__ == "__main__":
    main()
