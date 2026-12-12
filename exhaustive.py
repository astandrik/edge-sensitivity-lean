"""Independent check of every labelled graph, terminal pair and new edge through n=6."""
import argparse
from collections import Counter
import csv
from itertools import combinations
from pathlib import Path
import subprocess

HERE = Path(__file__).parent.resolve()
BINARY = HERE / ".lake/build/bin/Measure"
FIELDS = ["n", "graphs", "terminals", "insertions", "increases", "false_positive",
          "false_negative", "profile_disagreements", "value_disagreements"]


def deletion_dp(n, edges):
    """Minimum number of edges whose deletion disconnects each pair.

    A disconnected pair has value zero. Otherwise delete one edge and take
    the least continuation cost. All submasks have already been computed.
    """
    values = []
    for g in range(1 << len(edges)):
        reach = [1 << i for i in range(n)]
        smaller = []
        for i, (a, b) in enumerate(edges):
            if (g >> i) & 1:
                reach[a] |= 1 << b
                reach[b] |= 1 << a
                smaller.append(g ^ (1 << i))
        for i in range(n):
            for j in range(n):
                if (reach[j] >> i) & 1:
                    reach[j] |= reach[i]
        values.append([1 + min(values[sm][j] for sm in smaller)
                       if (reach[u] >> v) & 1 else 0
                       for j, (u, v) in enumerate(edges)])
    return values


def check_order(n, output):
    edges = list(combinations(range(n), 2))
    sizes = deletion_dp(n, edges)
    popcounts = [bin(g).count("1") for g in range(len(sizes))]
    cross = [sum(1 << i for i, (a, b) in enumerate(edges) if (s >> a ^ s >> b) & 1)
             for s in range(1 << n)]
    sides = [[s for s in range(1 << n) if (s >> a) & 1 and not (s >> b) & 1]
             for a, b in edges]
    stats = Counter(n=n, graphs=len(sizes))
    for g, before in enumerate(sizes):
        connected2 = [[i == j for j in range(n)] for i in range(n)]
        for (u, v), k in zip(edges, before):
            connected2[u][v] = connected2[v][u] = k >= 2
        queries = [i for i in range(len(edges)) if not (g >> i) & 1]
        for j, (s, t) in enumerate(edges):
            tag = f"{n}.{g}.{j}"
            line = output.readline().split()
            if len(line) != 4 + len(queries) or line[0] != tag:
                raise ValueError(f"{tag}: missing or misordered native output {line[:5]}")
            base, low, high, *updates = map(int, line[1:])
            k = before[j]
            mins = [a for a in sides[j] if popcounts[cross[a] & g] == k]
            if not mins or any(popcounts[cross[a] & g] < k for a in sides[j]):
                raise ValueError(f"{tag}: deletion DP disagrees with cut enumeration")
            lo, hi = (1 << n) - 1, 0
            for a in mins:
                lo &= a
                hi |= a
            if (base, low, high) != (k, lo, hi) or lo not in mins or hi not in mins:
                raise ValueError(f"{tag}: wrong extreme cut profile")
            stats["terminals"] += 1
            for idx, result in zip(queries, updates):
                x, y = edges[idx]
                exact = sizes[g | (1 << idx)][j]
                all_separate = all((cross[a] >> idx) & 1 for a in mins)
                if result != exact or k + int(all_separate) != exact:
                    raise ValueError(f"{tag}: incorrect sensitivity for edge {x},{y}")
                stats["insertions"] += 1
                stats["increases"] += int(exact > k)
                # Falsification control: naively substitute 2-edge reachability
                # into the ordinary three-case connectivity update.
                naive = (connected2[s][t] or (connected2[s][x] and connected2[y][t])
                         or (connected2[s][y] and connected2[x][t]))
                if naive and (exact >= 2) != (k >= 1):
                    raise ValueError(f"{tag}: positive endpoint test violates positive_iff")
                if exact > k and x not in (s, t) and y not in (s, t) and n < k + 3:
                    raise ValueError(f"{tag}: nonincident gain violates order_bound")
                if naive != (exact >= 2):
                    stats["false_positive" if naive else "false_negative"] += 1
    m = len(edges)
    if stats["insertions"] != m*m*(1 << (m-1)):
        raise ValueError(f"coverage failure for n={n}")
    return {key: stats[key] for key in FIELDS}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(2, 7), default=6)
    parser.add_argument("--record", type=Path, help="write the verified per-order summary")
    parser.add_argument("--input", type=Path, help="check an existing --all output stream")
    args = parser.parse_args()
    proc = None
    if args.input:
        stream = args.input.open(encoding="utf-8")
    else:
        proc = subprocess.Popen([str(BINARY), "--all", str(args.through)],
                                stdout=subprocess.PIPE, text=True)
        stream = proc.stdout
    rows = []
    try:
        for n in range(2, args.through + 1):
            row = check_order(n, stream)
            rows.append(row)
            print(row, flush=True)
        if stream.readline():
            raise ValueError("unexpected extra result")
    finally:
        stream.close()
        if proc:
            code = proc.wait()
            if code:
                raise SystemExit(f"native checker exited with {code}")
    out = {k: sum(row[k] for row in rows) for k in FIELDS if k != "n"}
    print("PASS", out, flush=True)
    if args.record:
        with args.record.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=FIELDS, lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
