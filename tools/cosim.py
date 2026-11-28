"""Exercise all Triad Spool RTL pins against two instrument models and an ordered transaction log."""

import argparse
from collections import Counter, deque
from dataclasses import dataclass, field
import importlib.util
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SEED = 0x713A420C
spec = importlib.util.spec_from_file_location("quartet_oracle", ROOT / "vendor/quartet/tools/cosim.py")
quartet = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = quartet
spec.loader.exec_module(quartet)

pack = quartet.duplex.pack
Capture = quartet.Capture
Detectors = quartet.duplex.Detectors


def grouped(values, width):
    """Physical node zero is always the least significant packed field."""
    return sum(v << (width * n) for n, v in enumerate(values))


def groups(stripe, layout):
    # Place systematic pair 0, systematic pair 1, and parity at successive nodes.
    canonical = [(stripe >> n) & ((1 << 64) - 1) for n in (128, 64, 0)]
    return [canonical[(n - layout % 3) % 3] for n in range(3)]


def readback(layout, present, values):
    rotation = layout % 3
    canonical = [values[(n + rotation) % 3] for n in range(3)]
    erase = sum(3 << (2*n) for n in range(3) if not (present >> ((n + rotation) % 3)) & 1)
    return quartet.repair(erase, pack([(v,64) for v in canonical]))


@dataclass(frozen=True)
class Bus:
    pick: tuple = (0,0,0)
    take: int = 0
    ack: int = 0
    ack_slot: tuple = (0,0,0)
    ack_tag: tuple = (0,0,0)


@dataclass(frozen=True)
class Inputs:
    rst: int = 0
    a: tuple = (Capture(), Capture())
    b: tuple = (Capture(), Capture())
    live_ready: int = 3
    live_retry: int = 0
    bus: Bus = field(default_factory=Bus)
    commit: int = 0
    layout: int = 0
    present: int = 0
    nodes: tuple = (0,0,0)

    def packed(self):
        captures = [pair for port in (*self.a,*self.b) for pair in port.fields()]
        return pack([(self.rst,1), *captures, (self.live_ready,2), (self.live_retry,2),
                     (grouped(self.bus.pick,2),6), (self.bus.take,3), (self.bus.ack,3),
                     (grouped(self.bus.ack_slot,2),6), (grouped(self.bus.ack_tag,16),48), (self.commit,1),
                     (self.layout,2), (self.present,3), (grouped(self.nodes,64),192)])


@dataclass
class Transaction:
    serial: int
    src: int
    index: int
    stripe: int
    writes: dict = field(default_factory=dict)
    receipts: set = field(default_factory=set)

    @property
    def tag(self):
        return self.serial % 65536

    @property
    def layout(self):
        return self.serial % 3

    @property
    def slot(self):
        return self.serial % 4


def bits_set(indices):
    return sum(1 << n for n in indices)


class Oracle:
    def __init__(self):
        self.instruments = [quartet.Recorder(), quartet.Recorder()]
        self.rows = deque()
        self.serial = 0
        self.turn = 0
        self.sent = [0, 0]
        self.cov = Counter()
        self.commits = [deque(), deque()]
        self.audits = deque(maxlen=96)

    def edge(self, inp):
        # Public certificate describes the oldest completed transaction in admission order.
        first = self.rows[0] if self.rows else None
        cv = int(not inp.rst and first is not None and len(first.receipts) >= 2)
        cert = (first.tag,first.src,first.index,first.layout,bits_set(first.receipts)) if cv else (0,0,0,0,0)
        pop = cv and inp.commit
        credit = not inp.rst and (len(self.rows) < 4 or pop)

        intake, live_valid, live_stripe, arch_valid, arch_stripe = [], [], [], [], []
        for src, (left, right) in enumerate((inp.a, inp.b)):
            word = self.instruments[src].edge(quartet.Inputs(
                rst=inp.rst,left=left,right=right,t0=(inp.live_ready >> src) & 1,
                retry0=(inp.live_retry >> src) & 1,t1=int(credit and self.turn == src)))
            intake.append(word >> 515)
            live_valid.append((word >> 514) & 1)
            arch_valid.append((word >> 513) & 1)
            live_stripe.append((word >> 321) & ((1 << 192)-1))
            arch_stripe.append((word >> 129) & ((1 << 192)-1))

        # Each node chooses both its issue slot and an independently addressed receipt.
        # The shelf holds complete transaction objects in insertion order, not a mirrored register array.
        shelf = {r.slot:r for r in self.rows}
        node_valid, node_tag, node_data = [0]*3, [0]*3, [0]*3
        issued, accepted = [], []
        for n in range(3):
            row = shelf.get(inp.bus.pick[n])
            if not inp.rst and row is not None and len(row.receipts)<2 and n not in row.writes:
                node_valid[n] = 1
                node_tag[n] = row.tag
                node_data[n] = groups(row.stripe,row.layout)[n]
                if inp.bus.take & (1 << n):
                    issued.append((n,row,node_data[n]))
            ackrow = shelf.get(inp.bus.ack_slot[n])
            if not inp.rst and inp.bus.ack & (1 << n) and ackrow is not None:
                if ackrow.tag != inp.bus.ack_tag[n]:
                    self.cov["wrong_tag"] += 1
                elif len(ackrow.receipts) >= 2:
                    self.cov["late"] += 1
                elif n not in ackrow.writes:
                    self.cov["early"] += 1
                elif n in ackrow.receipts:
                    self.cov["duplicate"] += 1
                else:
                    accepted.append((n,ackrow))

        data, ok = readback(inp.layout,inp.present,inp.nodes)
        self.cov[("read",inp.layout,inp.present)] += 1
        out = pack([(grouped(reversed(intake),2),4),(grouped(live_valid,1),2),
                    (live_stripe[0],192),(live_stripe[1],192),(grouped(node_valid,1),3),
                    (grouped(node_tag,16),48),(grouped(node_data,64),192),(cv,1),
                    *zip(cert,(16,1,8,2,3),strict=True),(ok,1),(data,128)])
        if inp.rst:
            self.cov["reset_partial"] += bool(self.rows)
            self.rows.clear()
            self.commits = [deque(),deque()]
            self.turn = self.serial = 0
            self.sent = [0,0]
            return out
        for n,row,payload in issued:
            row.writes[n] = payload
        for n,row in accepted:
            row.receipts.add(n)
        push = credit and arch_valid[self.turn]
        self.cov["out_of_order"] += any(len(row.receipts)>=2 for row in list(self.rows)[1:]) and not cv
        self.cov["full_replace"] += bool(pop and push and len(self.rows)==4)
        self.cov["cert_stall"] += bool(cv and not inp.commit)
        if pop:
            assert self.rows.popleft() is first
            assert self.commits[first.src].popleft() == (first.serial,first.index,first.stripe)
            raw = first.stripe >> 64
            present = bits_set(first.receipts)
            fragments = tuple(first.writes.get(n,0) for n in range(3))
            assert readback(first.layout,present,fragments) == (raw,1)
            self.audits.append((first.layout,present,fragments,raw))
            self.cov[("receipt",present)] += 1
            self.cov[("position",first.src,first.index)] += 1
        if push:
            pos = self.sent[self.turn] % 130
            row = Transaction(self.serial,self.turn,pos,arch_stripe[self.turn])
            self.rows.append(row)
            self.commits[self.turn].append((row.serial,row.index,row.stripe))
            self.sent[self.turn] += 1
            self.serial += 1
            self.cov["inserted"] += 1
        if credit:
            self.turn ^= 1
        return out


def generate(path):
    rng = random.Random(SEED)
    oracle = Oracle()
    edges = 0

    def detector():
        return Detectors(rng.randrange(2),rng.randrange(2),rng.randrange(16),rng.randrange(16),
                         rng.getrandbits(16),rng.getrandbits(8))

    def instrument(prob, valid=1):
        return tuple(Capture(valid,rng.randrange(prob)==0,detector(),detector()) for _ in range(2))

    def plan(drain=False):
        rows = list(oracle.rows)
        picks, slots, tags = [], [], []
        take = ack = 0
        for n in range(3):
            empty = [r for r in rows if len(r.receipts)<2 and n not in r.writes]
            pending = [r for r in rows if len(r.receipts)<2 and n in r.writes and n not in r.receipts]
            pick = rng.choice(empty).slot if empty and (drain or rng.randrange(5)) else rng.randrange(4)
            target = rng.choice(pending) if pending and (drain or rng.randrange(4)) else rng.choice(rows) if rows else None
            picks.append(pick)
            slots.append(target.slot if target else rng.randrange(4))
            good = drain or rng.randrange(6)
            tags.append(target.tag if good and target else rng.randrange(65536))
            take |= int(bool(drain or rng.randrange(3))) << n
            ack |= int(bool(drain or rng.randrange(3))) << n
        return Bus(tuple(picks),take,ack,tuple(slots),tuple(tags))

    with path.open("w",encoding="ascii",newline="\n") as out:
        def edge(**overrides):
            nonlocal edges
            layout, present = (edges//8)%4, edges%8
            # Exercise all physical presence masks on arbitrary return values, on consistent
            # codewords with poison in missing nodes, and on fragments from real issue transfers.
            raw = rng.getrandbits(128)
            original = quartet.stripe(quartet.unpack(raw,4))
            nodes = groups(original,layout)
            if edges % 5 == 0:
                nodes = [rng.getrandbits(64) for _ in range(3)]
            else:
                nodes = [x if (present >> n) & 1 else rng.getrandbits(64) for n,x in enumerate(nodes)]
                assert readback(layout,present,nodes) == ((raw,1) if present.bit_count()>=2 else (0,0))
            if oracle.audits and edges % 7 == 2:
                layout, present, fragments, raw = rng.choice(oracle.audits)
                nodes = [x if (present >> n)&1 else rng.getrandbits(64) for n,x in enumerate(fragments)]
                assert readback(layout,present,nodes) == (raw,1)
                oracle.cov["issued_readback"] += 1
            inp = Inputs(layout=layout,present=present,nodes=tuple(nodes),**overrides)
            expected = oracle.edge(inp)
            out.write(f"{inp.packed():x} {expected:x}\n")
            edges += 1

        def until(done, opts, bound=15000):
            for _ in range(bound):
                if done():
                    return
                edge(**opts())
            raise AssertionError(f"stimulus did not converge on edge {edges}")

        edge(rst=1)
        for _ in range(2):
            edge(a=instrument(1),b=instrument(1))
        until(lambda: len(oracle.rows)==4, lambda:{})
        young, old = oracle.rows[-1], oracle.rows[0]

        def one(row, take, ack, tag=None):
            return Bus((row.slot,)*3,take,ack,(row.slot,)*3,(row.tag if tag is None else tag,)*3)
        edge(bus=one(young,7,7))
        edge(bus=one(young,0,7,young.tag ^ 8))
        edge(bus=one(young,0,7))
        edge(bus=one(young,0,7))
        edge(bus=one(old,7,0))
        edge(bus=one(old,0,1))
        edge(bus=one(old,0,1))
        edge(bus=one(old,0,2))
        edge(bus=one(old,0,4))
        edge(commit=1)
        for _ in range(30):
            edge(bus=plan(),commit=rng.randrange(2),live_retry=1 if _==7 else 0)
        edge(rst=1)
        for _ in range(2):
            edge(a=instrument(1),b=instrument(1))
        for j in range(4800):
            edge(a=instrument(37,int(rng.randrange(6)!=0)),b=instrument(51,int(rng.randrange(7)!=0)),
                 bus=plan(), commit=int(rng.randrange(5)!=0),live_ready=rng.randrange(4),
                 live_retry=((j%401)==35) | (((j%563)==71)<<1))
        # Complete a backlog of paired frames on each recorder, independent of source cut skew.
        def drain():
            fields = dict(bus=plan(True),commit=1)
            for src,key in enumerate(("a","b")):
                ep = [x.epoch for x in oracle.instruments[src].sides]
                fields[key] = tuple(Capture(1,1) if ep[n]<ep[1-n] else Capture() for n in range(2))
            return fields
        def drained():
            return not oracle.rows and all(
                inst.sides[0].epoch == inst.sides[1].epoch and
                all(not side.sources and not side.frames and not side.assembling for side in inst.sides)
                for inst in oracle.instruments)
        until(drained,drain)

    cover = oracle.cov
    required = ["wrong_tag","early","late","duplicate","reset_partial","full_replace","out_of_order",
                "cert_stall","issued_readback",*(("receipt",m) for m in (3,5,6,7)),
                *(("read",l,p) for l in range(4) for p in range(8)),
                *(("position",s,p) for s in range(2) for p in range(130))]
    missing = [str(k) for k in required if not cover[k]]
    if missing:
        raise AssertionError(f"missing scenarios: {', '.join(missing)}")
    return edges,cover


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors",type=Path,help="write deterministic vectors without running Icarus")
    args = parser.parse_args()
    if args.vectors:
        edges, cover = generate(args.vectors)
    else:
        iv, vvp = shutil.which("iverilog"), shutil.which("vvp")
        if not iv or not vvp:
            raise SystemExit("install Icarus Verilog (iverilog and vvp)")
        with tempfile.TemporaryDirectory(prefix="triad-sim-") as tmp:
            work = Path(tmp)
            edges, cover = generate(work/"vectors.txt")
            sources = sorted((ROOT/"rtl").glob("*.v")) + sorted((ROOT/"vendor").rglob("rtl/*.v"))
            subprocess.run([iv,"-g2012","-s","tb","-o","sim.vvp",*sources,ROOT/"tests/tb.sv"],cwd=work,check=True)
            subprocess.run([vvp,"sim.vvp"],cwd=work,check=True)
    commits = sum(cover["receipt",m] for m in (3,5,6,7))
    print(f"{edges} edges, {commits} FIFO certificates, {cover['full_replace']} full replacements, "
          f"{cover['issued_readback']} readbacks of issued fragments, 32 layout/presence combinations")


if __name__ == "__main__":
    main()
