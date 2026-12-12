"""Paired native benchmarks. The timer only surrounds complete in-memory batches."""
import argparse
import csv
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import subprocess
import time
from datetime import datetime, timezone

from fixtures import FAMILIES, ORDERS, BATCHES, encode, fixture
from reference import check, BINARY, HERE

METHODS = ("cold", "warm", "profile", "raw", "reused", "lookup")
WILLIAMS = (0, 1, 5, 2, 4, 3)
TARGET_NS = 3_000_000
MASK64 = (1 << 64)-1
COLUMNS = ["run", "session", "position", "workload", "method", "reps", "elapsed_ns", "digest"]


def checksum(values, reps):
    value = 2166136261
    for v in values:
        value = (value*16777619 + v + 1) & MASK64
    return (reps*value) & MASK64


def cases():
    return list(itertools.product(FAMILIES, ORDERS, BATCHES))


def sequence(run, session):
    # All six positions within each orientation, each run. The two
    # directions use opposite ends of one fixed query bank.
    cases_ = cases()
    key = lambda t: hashlib.sha256(f"{run}/{session}/{t}".encode()).digest()
    for family, n, k in sorted(cases_, key=key):
        reverse = bool((session+run) % 2)
        shift = (session//2 + run*3 + cases_.index((family, n, k))) % 6
        for position, offset in enumerate(WILLIAMS):
            yield family, n, k, reverse, position, METHODS[(shift+offset) % 6]


def jobs(checked):
    blocks = {}
    for family, n, k in cases():
        case = checked[f"{family}-{n}"]
        for reverse in [False, True]:
            j = fixture(family, n, k, reverse)
            answers = list(zip(case["queries"], case["answers"]))
            if reverse:
                answers.reverse()
            if [tuple(q) for q, _ in answers[:k]] != j[-1]:
                raise ValueError(f"{j[0]}: query order mismatch")
            blocks[family, n, k, reverse] = (j[0], encode(j), [v for _, v in answers[:k]])
    return blocks


def run_blocks(commands):
    payload = "".join(f"{m}:{r} {c[1]}\n" for m, r, c in commands)
    start = time.perf_counter_ns()
    run = subprocess.run([str(BINARY), "--time"], input=payload, text=True,
                         capture_output=True, env=dict(os.environ, LEAN_NUM_THREADS="1"))
    wall = time.perf_counter_ns()-start
    if run.returncode:
        raise RuntimeError(run.stderr or run.stdout[-300:])
    records = run.stdout.splitlines()
    if len(records) != len(commands):
        raise ValueError(f"received {len(records)} of {len(commands)} rows")
    values = []
    for line, (m, r, c) in zip(records, commands):
        label, method, iters, elapsed, digest = line.split()
        if (c[0], m, r, checksum(c[2], r)) != (label, method, int(iters), int(digest)):
            raise ValueError(f"wrong record or answer checksum: {line}")
        if int(elapsed) <= 0:
            raise ValueError("invalid elapsed time")
        values.append((int(elapsed), int(digest)))
    return values, wall


def calibrate(blocks, root):
    # Calibration is kept separate. The same counts are used in both runs.
    pilot = []
    for key, c in blocks.items():
        for method in METHODS:
            n, k = key[1:3]
            reps = 1000 if method == "lookup" else max(1, 512//(n*k))
            pilot.append((method, reps, c))
    times, wall = run_blocks(pilot)
    counts = {}
    with (root/"calibration.csv").open("x", newline="") as fp:
        out = csv.writer(fp, lineterminator="\n")
        out.writerow(["workload","method","pilot_reps","pilot_ns","selected_reps"])
        for (m, r, c), (dt, _) in zip(pilot, times):
            chosen = max(1, min(250000, math.ceil(TARGET_NS*r/dt)))
            counts[c[0], m] = chosen
            out.writerow([c[0],m,r,dt,chosen])
    return counts, wall


def environment():
    def get(cmd):
        return subprocess.check_output(cmd,text=True).strip()

    cpu = platform.machine()
    if platform.system() == "Darwin":
        cpu = get(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"])
    return dict(cpu=cpu, machine=platform.machine(), platform=platform.system(),
                os=platform.mac_ver()[0] or platform.release(), lean=get(["lean","--version"]),
                python=platform.python_version(), runner_threads=1,
                binary_sha256=hashlib.sha256(BINARY.read_bytes()).hexdigest(),
                code_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                             for f in ["EdgeCore.lean","Check.lean","FastCheck.lean","Solver.lean",
                                       "Measure.lean","fixtures.py","benchmark.py","reference.py"]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True,
                        help="new directory, e.g. replay-results")
    opt = parser.parse_args()
    root = opt.out.resolve()
    root.mkdir(exist_ok=False)
    metadata = dict(start_utc=datetime.now(timezone.utc).isoformat(),
                    target_ns=TARGET_NS, environment=environment(), sessions=[])
    checked = check()
    (root/"fixtures.json").write_text(json.dumps(checked,indent=2,sort_keys=True)+"\n")
    blocks = jobs(checked)
    counts, metadata['calibration_wall_ns'] = calibrate(blocks, root)
    print("Validated 24 graphs, 768 queries and all certificate checks. Calibrated.",flush=True)
    for run in (1, 2):
        with (root/f"run{run}.csv").open("x",newline="") as fp:
            out = csv.writer(fp, lineterminator="\n")
            out.writerow(COLUMNS)
            for session in range(12):
                plan = list(sequence(run,session))
                commands = []
                for family, n, k, reverse, position, method in plan:
                    j = blocks[family,n,k,reverse]
                    commands.append((method,1,j))
                    commands.append((method,counts[j[0],method],j))
                load = list(os.getloadavg()) if hasattr(os,"getloadavg") else None
                data, wall = run_blocks(commands)
                for idx, (_,_,_,_,position,method) in enumerate(plan):
                    _, reps, j = commands[2*idx+1]
                    dt,z = data[2*idx+1]
                    out.writerow([run,session,position,j[0],method,reps,dt,z])
                fp.flush()
                metadata["sessions"].append(dict(run=run,session=session,wall_ns=wall,
                                                 load_before=load,measured=len(plan)))
                (root/"environment.json").write_text(json.dumps(metadata,indent=2)+"\n")
                print(f"run {run} session {session+1:2}/12: {wall/1e9:.2f} s", flush=True)
    metadata["end_utc"]=datetime.now(timezone.utc).isoformat()
    (root/"environment.json").write_text(json.dumps(metadata,indent=2)+"\n")


if __name__=="__main__":
    main()
