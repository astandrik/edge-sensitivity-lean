"""Independent labelled examples for the sharp order bound in Twins.lean."""
from itertools import combinations
import subprocess

from fixtures import encode
from reference import BINARY, dinic


def edges(k, separate):
    # Terminals 0,1. Proposed edge 2,3. There are k-1 two-edge branches.
    graph = [(0, 1), (0, 2), (int(separate), 3)]
    for v in range(4, k + 3):
        graph.extend([(0, v), (1, v)])
    return sorted(graph)


def check():
    count = 0
    for k in range(1, 17):
        n = k + 3
        pairs = list(combinations(range(n), 2))
        tables = []
        for separate in (False, True):
            es = edges(k, separate)
            query = (2, 3)
            jobs = [(f"{k}.{int(separate)}.{a}.{b}", n, a, b, es, [query]) for a, b in pairs]
            proc = subprocess.run([str(BINARY), "--verify"], text=True, capture_output=True,
                                  input="".join(encode(job) + "\n" for job in jobs), check=True)
            lines = proc.stdout.splitlines()
            if len(lines) != len(jobs):
                raise ValueError(f"{k}: incomplete native verification")
            table = {}
            for job, line in zip(jobs, lines):
                a, b = job[2:4]
                name, value, low, high, answer = line.split()
                original = dinic(n, es, a, b)
                after = dinic(n, es + [query], a, b)[0]
                if (name != job[0] or tuple(map(int, (value, low, high))) != original or
                        int(answer) != after):
                    raise ValueError(f"{job[0]}: disagreement with independent flow")
                table[a, b] = original[0]
                if (a, b) == (0, 1) and (original[0], after) != (k, k + int(separate)):
                    raise ValueError(f"{job[0]}: wrong response to the designated insertion")
                count += 1
            tables.append(table)
        if tables[0] != tables[1]:
            raise ValueError(f"k={k}: the two original all-pairs tables must agree")
    print(f"PASS: sharp pairs for k=1..16, {count} original profiles and inserted values")


if __name__ == "__main__":
    check()
