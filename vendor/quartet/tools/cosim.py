"""Compare the complete Verilog ports to independent instruments, packet cursors and an erasure oracle."""

import argparse
from collections import Counter
from dataclasses import dataclass, field
from functools import cache
import importlib.util
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SEED = 0x41CA7E26
spec = importlib.util.spec_from_file_location("duplex_oracle", ROOT / "vendor/duplex/tools/cosim.py")
duplex = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = duplex
spec.loader.exec_module(duplex)


def gf(x, y):
    """Scalar polynomial multiplication with reduction by x^4 + x + 1."""
    p = 0
    for j in range(4):
        if (x >> j) & 1:
            p ^= y << j
    for j in range(6, 3, -1):
        if (p >> j) & 1:
            p ^= 0x13 << (j-4)
    return p


PRODUCT = [[gf(c, x) for x in range(16)] for c in range(16)]
ROWS = ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (1,1,1,1), (1,2,4,8))


def mix(coefs, lanes):
    result = 0
    for c, w in zip(coefs, lanes, strict=True):
        if c == 1:
            result ^= w
        elif c:
            result ^= sum(PRODUCT[c][(w >> j) & 15] << j for j in range(0,32,4))
    return result


def unpack(x, n):
    return [(x >> (32*j)) & 0xffffffff for j in reversed(range(n))]


def concat(lanes):
    return duplex.pack([(w, 32) for w in lanes])


def stripe(words):
    return concat([*words, mix(ROWS[4], words), mix(ROWS[5], words)])


@cache
def decoder(mask):
    """Invert the first four surviving generator rows, systematic rows first."""
    keep = [j for j in range(6) if mask & (1 << j) == 0][:4]
    if len(keep) < 4:
        return None
    a = [list(ROWS[s]) + [int(i == j) for j in range(4)] for i, s in enumerate(keep)]
    for col in range(4):
        pivot = next(i for i in range(col,4) if a[i][col])
        a[col], a[pivot] = a[pivot], a[col]
        inv = next(i for i in range(1,16) if PRODUCT[i][a[col][col]] == 1)
        a[col] = [PRODUCT[inv][x] for x in a[col]]
        for row in range(4):
            if row != col:
                factor = a[row][col]
                a[row] = [x ^ PRODUCT[factor][y] for x, y in zip(a[row], a[col], strict=True)]
    return keep, [r[4:] for r in a]


def repair(mask, received):
    matrix = decoder(mask)
    if matrix is None:
        return 0, 0
    keep, inv = matrix
    original = unpack(received, 6)
    survivors = [original[j] for j in keep]
    return concat([mix(row, survivors) for row in inv]), 1


@dataclass(frozen=True)
class Capture:
    valid: int = 0
    cut: int = 0
    a: duplex.Detectors = field(default_factory=duplex.Detectors)
    b: duplex.Detectors = field(default_factory=duplex.Detectors)

    def fields(self):
        return [(self.valid,1),(self.cut,1),*self.a.fields(),*self.b.fields()]


@dataclass(frozen=True)
class Inputs:
    rst: int = 0
    left: Capture = field(default_factory=Capture)
    right: Capture = field(default_factory=Capture)
    t0: int = 1
    t1: int = 1
    retry0: int = 0
    retry1: int = 0
    received: int = 0
    erase: int = 0

    def packed(self):
        return duplex.pack([(self.rst,1), *self.left.fields(), *self.right.fields(),
                            (self.t0,1),(self.t1,1),(self.retry0,1),(self.retry1,1),
                            (self.received,192),(self.erase,6)])


class Reader:
    def __init__(self):
        self.seq = self.pos = 0
        self.sampled = [False, False]


class Recorder:
    """Retrieve data by unbounded publication ordinal and word index, not mirrored data registers."""
    def __init__(self):
        self.sides = [duplex.Instrument(), duplex.Instrument()]
        self.readers = [Reader(), Reader()]
        self.cov = Counter()

    def edge(self, i):
        valids, stripes = [], []
        advance = [[0,0],[0,0]]
        retry = [i.retry0, i.retry1]
        for lane, (r, take) in enumerate(zip(self.readers, (i.t0,i.t1), strict=True)):
            valid = not (i.rst or retry[lane]) and all(r.sampled)
            valids.append(int(valid))
            old = [s.frames.get(r.seq) for s in self.sides]
            # A stripe is recomputed from the original immutable acquisition images each presentation.
            expected = [shard for frame in old for shard in unpack(frame[r.pos],2)] if valid else []
            stripes.append(stripe(expected) if valid else 0)
            if i.rst:
                self.readers[lane] = Reader()
                continue
            if retry[lane]:
                if any(r.sampled):
                    self.cov[("retry", "header" if r.pos == 0 else "trailer" if r.pos == 129 else "body")] += 1
                    self.cov["retry_one_side"] += sum(r.sampled) == 1
                r.pos = 0
                r.sampled = [False, False]
                continue
            send = valid and take
            if valid and not take:
                self.cov[("stall", r.pos if r.pos in (0,129) else 1)] += 1
            sampled_next = []
            for side, frame in enumerate(old):
                # Admission capacity for an ordinary source word versus a final commit pulse.
                h = r.sampled[side]
                if frame is not None:
                    assert self.sides[side].next_id[lane] == r.seq
                    assert self.sides[side].cursor[lane] == r.pos + int(h and r.pos < 129)
                assert not h or frame is not None
                if r.pos == 129:
                    advance[side][lane] = int(send)
                    sampled_next.append(False if send else frame is not None)
                else:
                    can_get = not h or (send and r.pos < 128)
                    advance[side][lane] = int(can_get)
                    sampled_next.append((can_get and frame is not None) or (h and not send))
                    self.cov["replace"] += h and send and can_get and frame is not None
            r.sampled = sampled_next
            if sum(r.sampled) == 1:
                self.cov["right_first" if r.sampled[1] else "left_first"] += 1
            if send:
                if r.pos == 129:
                    r.seq += 1
                    self.cov[f"finished{lane}"] += 1
                    r.pos = 0
                else:
                    r.pos += 1

        intake = []
        for side, cap in enumerate((i.left,i.right)):
            block = duplex.Beat(i.rst,cap.valid,cap.cut,cap.a,cap.b,*advance[side],*retry)
            pins = self.sides[side].edge(block)
            intake.append(pins >> 130)
        if self.readers[0].seq != self.readers[1].seq:
            self.cov["independent_ordinal"] += 1
        fixed, ok = repair(i.erase, i.received)
        self.cov[("mask",i.erase)] += 1
        return duplex.pack([(intake[0],1),(intake[1],1),(valids[0],1),(valids[1],1),
                            (stripes[0],192),(stripes[1],192),(fixed,128),(ok,1)])


def generate(path):
    rng = random.Random(SEED)
    rec = Recorder()
    count = 0
    def detector():
        return duplex.Detectors(rng.randrange(2),rng.randrange(2),rng.randrange(16),rng.randrange(16),
                                rng.getrandbits(16),rng.getrandbits(8))
    def cap(cut, valid=1):
        return Capture(valid,cut,detector(),detector())
    with path.open("w",encoding="ascii",newline="\n") as fp:
        def edge(**fields):
            nonlocal count
            mask = count % 64
            words = [rng.getrandbits(32) for _ in range(4)]
            wire = unpack(stripe(words),6)
            for k in range(6):
                if mask & (1 << k):
                    wire[k] = rng.getrandbits(32)
            rx = concat(wire)
            if (count // 64) % 3 == 0:
                rx = rng.getrandbits(192)  # independently inconsistent surviving parity
            elif mask.bit_count() <= 2:
                assert repair(mask,rx) == (concat(words),1)
            inp = Inputs(received=rx,erase=mask,**fields)
            pins = rec.edge(inp)
            fp.write(f"{inp.packed():086x} {pins:0130x}\n")
            count += 1
        def until(ok, limit=3500, **fields):
            for _ in range(limit):
                if ok():
                    return
                edge(**fields)
            raise AssertionError(f"scenario did not converge on edge {count}")
        def drain():
            # Supply any missing partner windows so each sequence can finish.
            for _ in range(3500):
                l, r = (s.epoch for s in rec.sides)
                if l == r and all(not s.sources and not s.frames and not s.assembling for s in rec.sides):
                    return
                edge(left=cap(1) if l<r else Capture(),right=cap(1) if r<l else Capture())
            raise AssertionError("could not drain both archives")

        edge(rst=1)
        for _ in range(2):
            edge(left=cap(1),t0=0,t1=0)
        until(lambda: rec.readers[0].sampled == [True, False],t0=0,t1=0)
        edge(retry0=1,t1=0)
        for _ in range(2):
            edge(right=cap(1),t1=0)
        until(lambda: rec.readers[0].pos == 35,t1=0)
        edge(t0=1,retry0=1,t1=0)
        until(lambda: rec.readers[0].pos == 129 and all(rec.readers[0].sampled),t1=0)
        edge(t0=0,t1=0)
        edge(t0=1,retry0=1,t1=0)
        until(lambda: rec.readers[0].seq == 2,t1=0)
        drain()

        edge(right=cap(1), t0=0,t1=0)
        until(lambda: rec.readers[1].sampled == [False,True],t0=0,t1=0)
        edge(left=cap(1),t0=0,t1=0)
        until(lambda: all(rec.readers[0].sampled),t0=0,t1=0)
        edge(t0=0,t1=0)
        edge()
        edge(t0=0,t1=0)
        until(lambda: all(r.pos == 129 and all(r.sampled) for r in rec.readers))
        edge()
        edge(rst=1)
        # Force reset while the leading recorder has an acquired word and the other has none.
        edge(left=cap(1))
        until(lambda: rec.readers[0].sampled[0])
        edge(rst=1)
        for _ in range(4000):
            edge(left=cap(rng.randrange(27)==0,rng.randrange(6)!=0),
                 right=cap(rng.randrange(39)==0,rng.randrange(5)!=0),
                 t0=rng.randrange(5)!=0,t1=rng.randrange(4)!=0,
                 retry0=rng.randrange(600)==0,retry1=rng.randrange(700)==0)
        drain()
    required = ["left_first","right_first","independent_ordinal","retry_one_side","replace",
                *(("stall",k) for k in (0,1,129)), *(("retry",k) for k in ("header","body","trailer")),
                *(("mask",k) for k in range(64))]
    if any(not rec.cov[k] for k in required):
        raise AssertionError(f"missing coverage {[(k,rec.cov[k]) for k in required if not rec.cov[k]]}")
    return count, rec.cov


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", type=Path, help="write identical pin expectations without invoking Icarus")
    args = parser.parse_args()
    if args.vectors:
        count, cov = generate(args.vectors)
    else:
        iv, vvp = shutil.which("iverilog"), shutil.which("vvp")
        if not iv or not vvp:
            raise SystemExit("Install iverilog and vvp to run the source testbench")
        with tempfile.TemporaryDirectory(prefix="quartet-archive-") as tmp:
            work = Path(tmp)
            count, cov = generate(work / "vectors.txt")
            src = [*sorted((ROOT/"rtl").glob("*.v")), *sorted((ROOT/"vendor/duplex/rtl").glob("*.v")),
                   *sorted((ROOT/"vendor/duplex/vendor/photon/rtl").glob("*.v"))]
            subprocess.run([iv,"-g2012","-s","tb","-o","sim.vvp",*src,ROOT/"tests/tb.sv"],cwd=work,check=True)
            subprocess.run([vvp,"sim.vvp"],cwd=work,check=True)
    print(f"{count} edges, {cov['finished0']}/{cov['finished1']} committed packets, "
          f"{cov['replace']} ordinary replacements, all 64 erasure masks, seed {SEED:#x}")


if __name__ == "__main__":
    main()
