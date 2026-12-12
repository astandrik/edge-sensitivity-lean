"""Deterministic graph and query families for Measure. No third-party packages."""
from hashlib import sha256
from itertools import combinations

FAMILIES = ("path", "rings", "cliques", "bipartite", "sparse", "dense")
ORDERS = (16, 32, 64, 128)
BATCHES = (1, 2, 4, 8, 16, 32)


def graph(family, n):
    h = n // 2
    left, right = list(range(h)), list(range(h, n))
    if family == "path":
        es = {(i, i + 1) for i in range(n - 1)}
    elif family == "rings":
        es = {(i, i + 1) for i in range(n - 1)}
        es.update(((0, h - 1), (h, n - 1)))
    elif family == "cliques":
        es = set(combinations(left, 2)) | set(combinations(right, 2))
        es.add((h - 1, h))
    elif family == "bipartite":
        # Swap the final vertex into the class containing 0.
        left[-1], right[-1] = right[-1], left[-1]
        es = {tuple(sorted((u, v))) for u in left for v in right}
    elif family in ("sparse", "dense"):
        # Fixed-size hash samples, omitting the terminal pair. These are
        # reproducible extra fixtures, not a population sample.
        def key(e):
            return sha256(f"46654-graph/{family}/{n}/{e[0]}/{e[1]}".encode()).digest()

        pool = [(a, b) for a, b in combinations(range(n), 2) if (a, b) != (0, n-1)]
        m = 2*n if family == "sparse" else n*(n-1)//8
        es = set(sorted(pool, key=key)[:m])
    else:
        raise ValueError(family)
    return sorted(es)


def bank(family, n):
    es = graph(family, n)
    missing = set(combinations(range(n), 2)) - set(es)
    terminals = (0, n - 1)
    if terminals not in missing or len(missing) < max(BATCHES):
        raise ValueError("invalid test family")
    missing.remove(terminals)

    def key(edge):
        a, b = edge
        return sha256(f"46654/{family}/{n}/{a}/{b}".encode()).digest()

    return [terminals] + sorted(missing, key=key)[:max(BATCHES)-1]


def fixture(family, n, size, reverse=False):
    es = graph(family, n)
    qs = bank(family, n)
    if reverse:
        qs.reverse()
    qs = qs[:size]
    label = f"{family}-{n}-{size}-{'r' if reverse else 'f'}"
    return label, n, 0, n - 1, es, qs


def encode(job):
    label, n, s, t, es, qs = job
    return " ".join(map(str, [label, n, s, t, len(es)] +
                        [v for edge in es + qs for v in edge]))
