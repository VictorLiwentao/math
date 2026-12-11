"""Verify the 12321 example independently of check.py. Python standard library.
The TSV was produced by the sparse solver. No matrix data from that solver is trusted.
"""

from collections import defaultdict, Counter
from pathlib import Path
from itertools import product, combinations, combinations_with_replacement, permutations
from functools import cache
from csv import DictReader
from math import prod

w = (1, 2, 3, 2, 1)
S = (1, 2, 3)
L = 12


def positions(bits):
    return frozenset(i for i, c in enumerate(bits) if c == "1")


def phases(i, j):
    m = {0: 1, 1: 3, 2: 2}[abs(w[i] - w[j])]
    return (6 // m, -(6 // m))


def balanced(c):
    # (1-shift by 6)(1-shift by 4). No roots of unity in this test.
    return all(
        c[j] + c[(j - 10) % L] == c[(j - 6) % L] + c[(j - 4) % L] for j in range(L)
    )


def integer(c):
    # Exact weight of an integer-valued entry at a primitive 12th root
    # by reducing modulo X^4-X^2+1.
    a = [c[i] for i in range(12)]
    for j in range(11, 3, -1):
        a[j - 2] += a[j]
        a[j - 4] -= a[j]
    assert a[1:4] == [0, 0, 0]
    return a[0]


@cache
def paths(i):
    # Generate every decreasing sequence, including all edge labels.
    out = []
    for k in range(i + 1):
        for h in combinations(range(i), k):
            path = (i,) + h[::-1]
            for steps in product(*(phases(a, b) for a, b in zip(path, path[1:]))):
                out.append((path, sum(steps) % L))
    return out


@cache
def move(C, s):
    out = []
    for start, t in enumerate(w):
        if t != s:
            continue
        for path, p in paths(start):
            if any(j not in C for j in path[:-1]):
                continue
            i = path[-1]
            if i in C:
                out.append((C, (w[i],), p))
            else:
                out.append((C | {i}, (), p))
    return out


@cache
def families(B, f):
    return [
        sum(ps) % L
        for ps in product(
            *([p for path, p in paths(i) if f.issuperset(path)] for i in B)
        )
    ]


cells = [positions("".join(b)) for b in product("01", repeat=5)]
slots = defaultdict(list)
indices = {}
for A in sorted(cells, key=len):
    if not A:
        continue
    for B in cells:
        if len(B) > len(A):
            continue
        for m in combinations_with_replacement(S, len(A) - len(B)):
            indices[A, B, m] = len(indices)
            slots[A].append((B, m, indices[A, B, m]))
cert = {"a": {}, "b": {}}
with Path(__file__).with_name("certificate.tsv").open() as f:
    for row in DictReader(f, delimiter="\t"):
        A = positions(row["input_bits"])
        B = positions(row["output_bits"])
        m = tuple(map(int, row["decoration"].strip("-")))
        col = indices[A, B, m]
        vec = cert[row["color"]]
        assert col not in vec and int(row["phase"]) in (0, 6)
        vec[col] = int(row["phase"])
assert all(set(cert[a]) - set(cert[b]) for a, b in [("a", "b"), ("b", "a")])

# Rank witness in F13. 2 has order 12, and Phi_12(2)=13.
assert pow(2, 12, 13) == 1 and pow(2, 4, 13) != 1 and pow(2, 6, 13) != 1
piv = {}


def eliminate(t):
    t = {j: a % 13 for j, a in t.items() if a % 13}
    while t:
        j = max(t)
        if j not in piv:
            z = pow(t[j], -1, 13)
            piv[j] = {i: z * a % 13 for i, a in t.items()}
            return
        z = t[j]
        for k, b in piv[j].items():
            a = (t.get(k, 0) - z * b) % 13
            if a:
                t[k] = a
            else:
                t.pop(k, None)


rows = edges = 0
for C in cells:
    for s in S:
        graph = defaultdict(list)
        for A, mu, p in move(C, s):
            for B, m, j in slots[A]:
                graph[B, tuple(sorted(mu + m))].append((j, p))
        for B, m, j in slots[C]:
            for H, mu, p in move(B, s):
                graph[H, tuple(sorted(mu + m))].append((j, (p + 6) % L))
        for E in graph.values():
            rows += 1
            edges += len(E)
            for vec in cert.values():
                c = Counter((p + vec[j]) % L for j, p in E if j in vec)
                assert balanced(c)
            row = Counter()
            for j, p in E:
                row[j] += pow(2, p, 13)
            eliminate(row)

assert len(indices) == 2222 and len(piv) == 2220
print("First graph:", rows, "nonempty rows,", len(indices), "slots,", edges, "edges.")
print(
    "Rank at least",
    len(piv),
    "mod 13. Two independent phase-balanced tables give equality in characteristic zero.",
)

# Compute endpoints and down sets independently with permutations of four letters.
F = []
for bits in product("01", repeat=5):
    x = list(range(4))
    D = set()
    for i, (b, s) in enumerate(zip(bits, w)):
        if x[s - 1] > x[s]:
            D.add(i)
        if b == "1":
            x[s - 1], x[s] = x[s], x[s - 1]
    if x == list(range(4)):
        F.append(("".join(bits), frozenset(D)))
assert [a for a, D in F] == ["00000", "01010", "10001", "11011"]


def unbalanced(G, rows, cols):
    # Literally enumerate color multisets and signed matchings on this square.
    groups = defaultdict(Counter)
    for perm in permutations(cols):
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        for edges in product(*(G[i][j] for i, j in zip(rows, perm))):
            color = tuple(sorted(c for _, c in edges if c))
            phase = (sum(p for p, _ in edges) + 6 * odd) % 12
            groups[color][phase] += 1
    return any(not balanced(c) for c in groups.values())


kept = []
for d in (0, 1, 2):
    cols = [("lower", a, D) for a, D in F if len(D) < d] + [
        (kind, a, D) for kind in ("routed", "bare") for a, D in F if len(D) == d
    ]
    G = []
    for f, _ in F:
        r = []
        for kind, a, A in cols:
            if kind != "routed":
                r.append([(p, "") for p in families(A, positions(f))])
            else:
                r.append(
                    [
                        ((p + vec[j]) % L, c)
                        for c, vec in cert.items()
                        for B, m, j in slots[A]
                        if j in vec
                        for p in families(B, positions(f))
                    ]
                )
        G.append(r)
    if d == 1:
        # Check the displayed matrix in the paper, independently of the minor test.
        M = []
        for row in G:
            y = []
            for col in row:
                assert not any(c == "b" for p, c in col)
                y.append(integer(Counter(p for p, c in col)))
            M.append(y)
        assert M == [
            [1, -1, 0, 0, 0],
            [1, -2, 0, -1, 0],
            [1, -1, 0, 0, -1],
            [1, -3, 0, -2, -1],
        ]
    J = next(
        J
        for k in range(min(len(cols), len(F)), -1, -1)
        for J in combinations(range(len(cols)), k)
        if any(unbalanced(G, I, J) for I in combinations(range(len(F)), k))
    )
    chosen = [cols[j][1] for j in J if cols[j][0] == "bare"]
    kept.extend(chosen)
    print(
        "Degree",
        d,
        "first largest columns",
        tuple(j + 1 for j in J),
        "selected masks",
        chosen,
    )
assert kept == ["00000", "10001"]
print("Verified identity polynomial for 12321 in A3: 1 + q.")
