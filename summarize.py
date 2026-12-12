"""Audit all timing records and recompute paired statistics with no data trimming."""
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median, quantiles
import argparse
import csv
import hashlib
import json
import math

from fixtures import FAMILIES, ORDERS, BATCHES, encode, fixture
from benchmark import METHODS, COLUMNS, TARGET_NS, cases, checksum, jobs, sequence

HERE = Path(__file__).parent.resolve()
COMP = ("cold", "warm", "raw", "reused")


def validate(root):
    meta = json.loads((root/"environment.json").read_text())
    if meta["target_ns"] != TARGET_NS or len(meta["sessions"]) != 24:
        raise ValueError("unexpected number of sessions or calibration target")
    for path, digest in meta["environment"]["code_sha256"].items():
        if hashlib.sha256((HERE/path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path} differs from measurement code")
    checked = json.loads((root/"fixtures.json").read_text())
    if len(checked) != len(FAMILIES)*len(ORDERS):
        raise ValueError("missing graph")
    for family in FAMILIES:
        for n in ORDERS:
            job = fixture(family, n, max(BATCHES))
            if hashlib.sha256(encode(job).encode()).hexdigest() != checked[f"{family}-{n}"]["sha256"]:
                raise ValueError("changed fixture")
    blocks = jobs(checked)
    calib = {}
    with (root/"calibration.csv").open() as fp:
        for r in csv.DictReader(fp):
            expected = max(1,min(250000,math.ceil(TARGET_NS*int(r["pilot_reps"])/int(r["pilot_ns"]))))
            key = (r["workload"],r["method"])
            if key in calib or int(r["selected_reps"]) != expected:
                raise ValueError("duplicate or inconsistent calibration")
            calib[key] = expected
    if len(calib) != len(blocks)*len(METHODS):
        raise ValueError("incomplete calibration")
    values = {}
    pos = Counter()
    for run in (1, 2):
        with (root/f"run{run}.csv").open() as fp:
            reader = csv.DictReader(fp)
            if reader.fieldnames != COLUMNS:
                raise ValueError("unexpected header")
            for session in range(12):
                for family, n, k, rev, position, mode in sequence(run,session):
                    lab, _, answers = blocks[family,n,k,rev]
                    r = next(reader)
                    m = calib[lab,mode]
                    key = (run,session,family,n,k,mode)
                    actual = (int(r["run"]),int(r["session"]),int(r["position"]),
                              r["workload"], r["method"], int(r["reps"]), int(r["digest"]))
                    target = (run,session,position,lab,mode,m,checksum(answers,m))
                    if actual != target or key in values or int(r["elapsed_ns"]) <= 0:
                        raise ValueError(f"{key} invalid: {actual} expected {target}")
                    values[key] = int(r["elapsed_ns"])/m/1000  # microseconds per whole batch
                    pos[run,family,n,k,rev,mode,position] += 1
            if next(reader,None) is not None:
                raise ValueError("extra timing records")
    if len(values) != 20736 or len(pos) != len(values) or set(pos.values()) != {1}:
        raise ValueError("incomplete or unbalanced timing grid")
    print(f"PASS: {len(values)} native groups, {len(calib)} calibrations, balanced and checksummed")
    return values


def percentile_triplet(xs):
    a,b,c = quantiles(xs,n=4,method="inclusive")
    return a,b,c


def stats(values):
    rows = []
    for run in (1,2):
        for family,n,k in cases():
            row = dict(run=run,family=family,n=n,q=k)
            samples = {m:[values[run,j,family,n,k,m] for j in range(12)] for m in METHODS}
            for m,ts in samples.items():
                lo,med,hi = percentile_triplet(ts)
                row[m+"_us"] = med
                row[m+"_p25"] = lo
                row[m+"_p75"] = hi
            for m in COMP:
                pairs = list(zip(samples[m],samples["profile"]))
                diff = [u-v for u,v in pairs]
                lo,med,hi = percentile_triplet(diff)
                row[m+"_minus_profile_us"] = med
                row[m+"_minus_profile_p25"] = lo
                row[m+"_minus_profile_p75"] = hi
                row[m+"_over_profile"] = median(u/v for u,v in pairs)
                row[m+"_positive"] = sum(x>0 for x in diff)
                for direction in (0,1):
                    sub = [x for j,x in enumerate(diff) if (run+j)%2==direction]
                    row[m+("_reverse" if direction else "_forward")] = median(sub)
            rows.append(row)
    return rows


def summary(rows):
    by_size=[]
    for q in BATCHES:
        current = [r for r in rows if r["q"]==q]
        for m in COMP:
            win = lambda r: r[m+"_minus_profile_us"]>0
            key = lambda r: (r["family"],r["n"])
            a,b = [{key(r) for r in current if r["run"]==i and win(r)} for i in (1,2)]
            all_positive = [r for r in current if r[m+"_positive"]==12]
            by_size.append(dict(q=q,baseline=m,win1=len(a),win2=len(b),both=len(a&b),
                                discordant=len(a^b),never=len(current)//2-len(a|b),
                                both_orders_both_runs=sum(
                                    min(r[m+"_forward"],r[m+"_reverse"])>0 and
                                    min(z[m+"_forward"],z[m+"_reverse"])>0
                                    for r in current for z in current
                                    if r["run"]==1 and z["run"]==2 and key(r)==key(z)),
                                every_session=sum(
                                    key(r)==key(z) for r in all_positive for z in all_positive
                                    if r["run"]==1 and z["run"]==2)))
    return by_size


def tabulate(rows):
    import io
    buf=io.StringIO()
    w=csv.DictWriter(buf,fieldnames=list(rows[0]),lineterminator="\n")
    w.writeheader()
    for row in rows:
        w.writerow({k:f"{v:.9f}" if isinstance(v,float) else str(v) for k,v in row.items()})
    return buf.getvalue()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path,nargs="?",default=HERE/"results")
    parser.add_argument("--write",action="store_true",help="create tables in a new results directory")
    args=parser.parse_args()
    root=args.directory
    rows=stats(validate(root))
    by_size=summary(rows)
    for name,data in [("cells.csv",rows),("summary.csv",by_size)]:
        text=tabulate(data)
        if args.write:
            with (root/name).open("x", encoding="utf-8",newline="") as fp:
                fp.write(text)
        elif (root/name).read_text()!=text:
            raise ValueError(f"summary mismatch: {name}")
    print(tabulate(by_size),end="")


if __name__=="__main__":
    main()
