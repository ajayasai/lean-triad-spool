"""Elaborate production Verilog, compare the four imported layers, check proofs and audit axioms."""
import argparse
import subprocess
import sys

from extract import extract
from synth import ROOT, synthesize

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--mutation", action="store_true")
    args = parser.parse_args()
    synthesize(ROOT)
    extract(ROOT,update=args.regenerate)
    # Stage the largest independent bit-vector certificates separately to bound peak memory.
    for target in ("Duplex","Quartet.JoinRTL","Quartet.CodecRTL","Quartet.CodecRecovery","Quartet",
                   "Triad.Refinement","Triad.Provenance","Triad"):
        subprocess.run(["lake","build",target],cwd=ROOT,check=True)
    subprocess.run(["lake","env","lean","tools/audit.lean"],cwd=ROOT,check=True)
    if args.mutation:
        subprocess.run([sys.executable,"tools/mutations.py"],cwd=ROOT,check=True)

if __name__ == "__main__":
    main()
