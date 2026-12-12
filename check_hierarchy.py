"""Independent checks for the information hierarchy, including all tree edge splits.

Run with lake env python3 -B check_hierarchy.py. No third-party Python packages.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess

from fixtures import encode
from reference import BINARY, HERE, dinic


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exported():
    raw = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Instances.lean"],
                         cwd=HERE, capture_output=True, check=True, text=True)
    records = {}
    for line in raw.stdout.splitlines():
        label, *fields = line.split()
        row = tuple(map(int, fields))
        if label == "case":
            k, n, s, t, x, y = row
            require(k not in records and (s, t, x, y) == (0, 1, 2, 3), "wrong case")
            require(n == max(6, k + 3), "wrong number of vertices")
            records[k] = {"n": n, "G": [], "H": [], "T": []}
        else:
            require(label in ("G", "H", "T"), "unexpected export field")
            records[k][label].append(row)
    require(set(records) == set(range(2, 13)), "incomplete exported range")
    return records


def vertex_pairs(n):
    return list(combinations(range(n), 2))


def normalize(edges):
    return sorted(tuple(sorted(pair)) for pair in edges)


def expected(k, n):
    # Independently transcribed from the paper. Labels s,t,x,y,a,w,b = 0,...,6.
    g = [(0, 1), (0, 2), (2, 4), (1, 3), (0, 4), (0, 5), (1, 5)]
    if k >= 3:
        g.append((1, 4))
    if k >= 4:
        g.extend([(0, 6), (1, 6), (3, 6)])
    for i in range(7, n):
        g.extend([(0, i), (1, i)])
    swap = {2: 5, 5: 2}
    h = [(swap.get(i, i), swap.get(j, j)) for i, j in g]
    return normalize(g), normalize(h)


def split(mask, u, v):
    return ((mask >> u) ^ (mask >> v)) & 1


def cuts(n, edges):
    """Count each unordered bipartition once, with the largest label on side zero."""
    return [(mask, sum(split(mask, *edge) for edge in edges))
            for mask in range(1, 1 << (n - 1))]


def profile(n, records, u, v):
    full = (1 << n) - 1
    best, low, high = n, full, 0
    for side, cost in records:
        if cost > best or not split(side, u, v):
            continue
        if cost < best:
            best, low, high = cost, full, 0
        source = side if side & (1 << u) else full ^ side
        low &= source
        high |= source
    require(best < n, "missing cut")
    return best, low, high


def after(records, u, v):
    return min(d + split(side, 2, 3) for side, d in records if split(side, u, v))


def check_five():
    result = {}
    for n in (4, 5):
        allowed = [e for e in vertex_pairs(n) if e != (2, 3)]
        groups = {}
        total = eligible = improved = 0
        for mask in range(1 << len(allowed)):
            edges = [e for i, e in enumerate(allowed) if mask & (1 << i)]
            records = cuts(n, edges)
            old = profile(n, records, 0, 1)[0]
            predicted = after(records, 0, 1)
            total += 1
            if old != n - 3:
                continue
            eligible += 1
            deg = tuple(sum(v in p for p in edges) for v in range(n))
            improved += int(predicted > old)
            if n == 5:
                test = deg[0] >= 3 and deg[1] >= 3 and deg[4] >= 2
                require(test == (predicted == 3), f"three-degree test failed on {edges}")
            groups.setdefault(deg, set()).add(predicted)
        require(all(len(s) == 1 for s in groups.values()), "mixed responses at fixed degrees")
        result[str(n)] = dict(all=total, old_value=n-3, eligible=eligible,
                              increases=improved, degree_vectors=len(groups))
    require((result["5"]["all"], result["5"]["eligible"], result["5"]["increases"]) ==
            (512, 168, 10), "wrong five-vertex control")
    # Two five-vertex paths have equal labelled degrees and values.
    def path(seq):
        return list(zip(seq, seq[1:]))

    paths = [path([3, 0, 1, 2, 4]), path([3, 0, 2, 1, 4])]
    require([after(cuts(5, p), 0, 1) for p in paths] == [2, 1], "wrong path response")
    for p in paths:
        require([sum(v in e for e in p) for v in range(5)] == [2, 2, 2, 1, 1], "path degrees")
        require(all(profile(5, cuts(5, p), a, b)[0] == 1 for a, b in vertex_pairs(5)), "path values")
    return result


def subtrees(n, tree):
    """Recover every fundamental partition from the listed parent links alone."""
    require(len(tree) == n - 1, "wrong number of edges")
    parent = {child: p for child, p, _, _ in tree}
    require(set(parent) == set(range(1, n)), "invalid parent domain")
    sides = {child: 0 for child in parent}
    for v in range(n):
        node = v
        visited = set()
        while node != 0:
            require(node in parent and node not in visited, "invalid parent chain")
            visited.add(node)
            sides[node] |= 1 << v
            node = parent[node]
    for child, _, weight, mask in tree:
        require(weight > 0 and sides[child] == mask, "invalid weight or branch")
    return parent, sides


def verify_graph(k, which, n, tree, edges):
    labels = vertex_pairs(n)
    records = cuts(n, edges)
    degree = [sum(v in e for e in edges) for v in range(n)]
    require(min(degree) >= (2 if k >= 4 else 1), "unexpected degree floor")
    parent, sides = subtrees(n, tree)
    weights = {v: w for v, _, w, _ in tree}
    for child in parent:
        require(weights[child] == sum(split(sides[child], *e) for e in edges),
                "fundamental partition does not have the indicated weight")
    jobs = [(f"{k}.{which}.{a}.{b}", n, a, b, edges, [(2, 3)]) for a, b in labels]
    raw = subprocess.run([str(BINARY), "--verify"], capture_output=True, check=True, text=True,
                         input="".join(encode(job) + "\n" for job in jobs))
    lines = raw.stdout.splitlines()
    require(len(lines) == len(jobs), "missing native records")
    table = []
    tied = 0
    for (u, v), job, line in zip(labels, jobs, lines):
        name, *numbers = line.split()
        old, low, high = profile(n, records, u, v)
        new = after(records, u, v)
        require(name == job[0] and list(map(int, numbers)) == [old, low, high, new],
                f"native discrepancy at {job[0]}")
        require(dinic(n, edges, u, v) == (old, low, high) and
                dinic(n, edges + [(2, 3)], u, v)[0] == new, f"flow discrepancy at {job[0]}")
        path = [z for z in parent if split(sides[z], u, v)]
        require(min(weights[z] for z in path) == old, "path bottleneck")
        tied += int(sum(weights[z] == old for z in path) > 1)
        if u == 0:
            # Traverse towards the root. Ties are settled closest to the terminal.
            child = v
            while weights[child] != old:
                child = parent[child]
            require(sides[child] == ((1 << n) - 1) ^ high, "nearest terminal side")
        if (u, v) == (0, 1):
            require(old == k and new == k + int(which == "G"), "wrong designated response")
            terminal = dict(after=new, source_min=low, sink_min=((1 << n) - 1) ^ high)
        table.append(old)
    return dict(degree=degree, table=table, terminal=terminal, tied_paths=tied,
                cut_count=len(records))


def tree_controls(row):
    """The last control passes every ordinary cut-tree test and fails only minimality."""
    n = row["n"]
    edges, tree = normalize(row["G"]), row["T"]

    def reject(candidate, expected):
        try:
            verify_graph(3, "G", n, candidate, edges)
        except ValueError as ex:
            if str(ex) == expected:
                return
            raise
        raise ValueError(f"missed negative control: {expected}")

    reject([(u, p, w + int(u == 1), mask) for u, p, w, mask in tree],
           "fundamental partition does not have the indicated weight")
    cycle = {2: 5, 5: 2}
    reject([(u, cycle.get(u, p), w, mask) for u, p, w, mask in tree],
           "invalid parent chain")

    # Move the free arm w from s to t in the tree of G (Figure 1).
    # All edge splits are minimum, but {t,y,w} strictly contains {t,y}.
    candidate = [(u, 1 if u == 5 else p, w, mask | (1 << 5) if u == 1 else mask)
                 for u, p, w, mask in tree]
    subtrees(n, candidate)
    for _, _, weight, side in candidate:
        require(weight == sum(split(side, *e) for e in edges), "control changed a cut cost")
    records = cuts(n, edges)
    for i, j in vertex_pairs(n):
        best = min(w for _, _, w, side in candidate if split(side, i, j))
        require(best == profile(n, records, i, j)[0], "control changed a path minimum")
    reject(candidate, "nearest terminal side")
    print("PASS: incorrect weight, parent cycle and nonminimal cut tree rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, help="write a new verification record")
    args = parser.parse_args()
    small = check_five()
    print("PASS: fixed labels, small order checks", small, flush=True)
    examples = exported()
    profiles = partitions = branches = 0
    for k, row in examples.items():
        n = row["n"]
        g, h = normalize(row["G"]), normalize(row["H"])
        require((g, h) == expected(k, n), "source graph differs from paper")
        a = verify_graph(k, "G", n, row["T"], g)
        b = verify_graph(k, "H", n, row["T"], h)
        require(a["degree"] == b["degree"] and a["table"] == b["table"], "old data disagree")
        require(a["terminal"]["sink_min"] == b["terminal"]["sink_min"] and
                a["terminal"]["source_min"] != b["terminal"]["source_min"], "lost distinction")
        profiles += 2 * len(a["table"])
        partitions += 2 * a["cut_count"]
        branches += 2 * len(row["T"])
        row.update(degrees=a["degree"], values=a["table"], tied_paths=a["tied_paths"],
                   after_G=a["terminal"], after_H=b["terminal"])
    tree_controls(examples[3])
    record = dict(controls=small, instances=examples, profiles=profiles,
                  unordered_partitions=partitions, fundamental_cuts=branches)
    text = json.dumps(record, sort_keys=True, indent=2) + "\n"
    if args.record:
        with args.record.open("x") as stream:
            stream.write(text)
    else:
        require(text == (HERE / "results/hierarchy.json").read_text(), "archived record mismatch")
    print(f"PASS: k=2..12, {profiles} profiles, {partitions} unordered cuts, "
          f"{branches} tree splits, all root-facing nearest sides")


if __name__ == "__main__":
    main()
