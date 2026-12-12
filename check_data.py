"""Compare a fresh run of the executable to recorded small and large results."""
import argparse
import csv
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from reference import check, BINARY, HERE


def driver_controls():
    def case(*args):
        return subprocess.run([str(BINARY),"--case",*args],text=True,capture_output=True)

    valid = "path 4 0 3 3 0 1 1 2 2 3 0 3 0 2".split()
    if case(*valid).stdout.strip() != "path 1 1 7 2 1":
        raise ValueError("path control failed")
    for args,why in [
        ("bad 3 0 0 0", "terminals must be distinct"),
        ("bad 3 0 2 1 0 0", "increasing edge endpoints"),
        ("bad 3 0 2 1 1 0", "increasing edge endpoints"),
        ("bad 3 0 2 1 0 1 0 1", "duplicate edge or non-fresh query"),
        ("bad 3 0 2 1 0 3", "vertex out of range")]:
        result = case(*args.split())
        if not result.returncode or why not in result.stderr:
            raise ValueError(f"unexpected malformed-input outcome: {args}")
    print("PASS: direct path example and five invalid-input controls",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--through",type=int,choices=[5,6],default=6)
    args=p.parse_args()
    driver_controls()
    path = HERE / "results"
    # JSON serialization turns Python tuples into JSON arrays.
    if json.loads(json.dumps(check())) != json.loads((path/"fixtures.json").read_text()):
        raise ValueError("native or independent large-graph answer changed")
    print("PASS: 24 base graphs, both extreme sides and 768 changed values checked with Dinic",
          flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        csvfile=Path(tmp)/"small.csv"
        subprocess.run([sys.executable,"-B",str(HERE/"exhaustive.py"),
                        "--through",str(args.through),"--record",str(csvfile)],check=True)
        with csvfile.open() as f, (path/"exhaustive.csv").open() as ref:
            if list(csv.DictReader(f)) != [r for r in csv.DictReader(ref) if int(r["n"])<=args.through]:
                raise ValueError("small-graph totals differ from the records")
    print("PASS: exhaustive counts match the supplied records",flush=True)


if __name__=="__main__":
    main()
