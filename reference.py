"""Cross-check every larger query using independent Python Dinic flows."""
from collections import deque
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
from fixtures import FAMILIES, ORDERS, BATCHES, encode, fixture

HERE = Path(__file__).parent.resolve()
BINARY = HERE / ".lake/build/bin/Measure"


def dinic(n, es, s, t):
    # Reverse the adjacency order relative to the Lean BFS. Use a blocking
    # flow per level graph, not the single-path producer in Solver.lean.
    c = [dict() for _ in range(n)]
    for x, y in es:
        c[x][y] = c[y][x] = 1
    adj = [sorted(row) for row in c]
    result = 0
    while True:
        level = [-1] * n
        level[s] = 0
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if level[v] == -1 and c[u][v]:
                    level[v] = level[u] + 1
                    queue.append(v)
        if level[t] < 0:
            break
        ptr = [0]*n

        def send(u, mass):
            if u == t:
                return mass
            while ptr[u] < len(adj[u]):
                v = adj[u][ptr[u]]
                if c[u][v] and level[v] == level[u]+1:
                    delta = send(v, min(mass, c[u][v]))
                    if delta:
                        c[u][v] -= delta
                        c[v][u] += delta
                        return delta
                ptr[u] += 1
            return 0

        while True:
            delta = send(s, n)
            if not delta:
                break
            result += delta
    rev = {t}
    queue = deque([t])
    while queue:
        v = queue.popleft()
        for u in adj[v]:
            if c[u][v] and u not in rev:
                rev.add(u)
                queue.append(u)
    low = sum(1 << i for i in range(n) if level[i] >= 0)
    high = sum(1 << i for i in range(n) if i not in rev)
    return result, low, high


def check(binary=BINARY):
    jobs = [fixture(family, n, max(BATCHES)) for family, n in product(FAMILIES, ORDERS)]
    encoded = "".join(encode(job) + "\n" for job in jobs)
    raw = subprocess.run([str(binary), "--verify"], input=encoded, text=True,
                         capture_output=True)
    if raw.returncode:
        raise RuntimeError(raw.stderr or raw.stdout[-300:])
    records = raw.stdout.splitlines()
    if len(records) != len(jobs):
        raise ValueError("unexpected number of native results")
    results = {}
    for j, line in zip(jobs, records):
        label, n, s, t, edges, queries = j
        key, *numbers = line.split()
        if key != label or len(numbers) != 3+len(queries):
            raise ValueError(f"{label}: wrong native record")
        base, low, high, *values = map(int, numbers)
        if (base, low, high) != dinic(n, edges, s, t):
            raise ValueError(f"{label}: extreme cuts or base value disagree")
        for (u, v), answer in zip(queries, values):
            expected = dinic(n, edges + [(u, v)], s, t)[0]
            if expected != answer:
                raise ValueError(f"{label}: found {answer}, expected {expected}")
        group = label.split("-")[0]
        results[f"{group}-{n}"] = dict(n=n, m=len(edges), s=s, t=t, base=base, left=low,
                                       upper=high, queries=queries, answers=values,
                                       sha256=hashlib.sha256(encode(j).encode()).hexdigest())
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    opt = parser.parse_args()
    data = check()
    count = sum(len(row['answers']) for row in data.values())
    print(f"PASS: {len(data)} graphs, {count} independent insertions. All certificates accepted.")
    if opt.record:
        opt.record.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
