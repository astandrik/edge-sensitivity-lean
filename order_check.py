"""Post-hoc sensitivity check. Reverse only the order inside each fixed query subset."""
import argparse
import csv
import hashlib
from itertools import permutations, product
from pathlib import Path
from statistics import median, quantiles

from benchmark import run_blocks, checksum, environment
from fixtures import fixture, encode
from reference import check

HERE = Path(__file__).parent.resolve()
ORDERS = tuple(permutations(("cold","warm","profile")))
FIELDS = ["run","session","position","family","q","subset","order","method","reps",
          "elapsed_ns","digest"]
REPS = 12


def design(run, session, checked):
    all_cases = list(product(("dense","bipartite"), (4,8,16), ("first","last"), ("f","r")))
    key = lambda a: hashlib.sha256(f"paired/{run}/{session}/{a}".encode()).digest()
    for i, (family,q,subset,order) in enumerate(sorted(all_cases, key=key)):
        label,n,s,t,es,qs=fixture(family,128,q,False)
        full = checked[f"{family}-128"]
        bank = list(zip(full["queries"],full["answers"]))
        part = bank[:q] if subset == "first" else bank[-q:]
        if order == "r":
            part.reverse()
        job = (f"{family}.{q}.{subset}.{order}",n,s,t,es,[tuple(x) for x,_ in part])
        data = (job[0],encode(job),[v for _,v in part])
        cell = all_cases.index((family,q,subset,order))
        for pos,method in enumerate(ORDERS[(session+run+cell)%6]):
            yield [run,session,pos,family,q,subset,order,method,REPS], data


def measure(path):
    import json
    checked = check()
    env = environment()
    meta = dict(environment=env, wall_ns=[])
    with path.open("x",newline="") as fp:
        out=csv.writer(fp,lineterminator="\n")
        out.writerow(FIELDS)
        for run in (1,2):
            for session in range(12):
                plan = list(design(run,session,checked))
                commands = [(row[7],r,job) for row,job in plan for r in (1,REPS)]
                results,wall = run_blocks(commands)
                meta["wall_ns"].append(wall)
                for i,(row,_) in enumerate(plan):
                    out.writerow(row + list(results[2*i+1]))
                fp.flush()
            print("finished diagnostic run",run,flush=True)
    path.with_suffix(".json").write_text(json.dumps(meta,indent=2)+"\n")


def audit(path):
    import json
    env = json.loads(path.with_suffix(".json").read_text())
    checked = json.loads((path.parent/"fixtures.json").read_text())
    primary = json.loads((path.parent/"environment.json").read_text())
    if (env['environment']['code_sha256'] != primary['environment']['code_sha256']
            or len(env['wall_ns']) != 24):
        raise ValueError("unmatched diagnostic setup")
    cells={}
    with path.open() as fp:
        rows = csv.reader(fp)
        if next(rows) != FIELDS:
            raise ValueError("bad header")
        for run,session in product((1,2),range(12)):
            for wanted,job in design(run,session,checked):
                line = next(rows)
                if line[:-2] != list(map(str,wanted)) or int(line[-1]) != checksum(job[2],REPS):
                    raise ValueError(f"mismatched order diagnostic: {line}")
                r,j,_,f,q,subset,order,m,_ = wanted
                cells[r,j,f,q,subset,order,m] = int(line[-2])/REPS/1000
        if next(rows,None) is not None or len(cells)!=1728:
            raise ValueError("missing or duplicate diagnostic records")
    print("PASS: 1728 counterbalanced diagnostic groups")
    for f,q,sub,order in product(("dense","bipartite"),(4,8,16),("first","last"),("f","r")):
        result=[]
        for r in (1,2):
            diff=[cells[r,j,f,q,sub,order,"warm"]-cells[r,j,f,q,sub,order,"profile"]
                  for j in range(12)]
            a,med,c=quantiles(diff,n=4,method="inclusive")
            result.append(f"{med:.1f} [{a:.1f}, {c:.1f}], {sum(d>0 for d in diff)}/12")
        print(f,q,sub,order," / ".join(result))
    return cells


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path,nargs="?",default=HERE/"results")
    p.add_argument("--measure", action="store_true")
    args=p.parse_args()
    file=args.directory/"order-check.csv"
    if args.measure:
        measure(file)
    audit(file)
