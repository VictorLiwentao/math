"""Exact examples of the finite certificate. Run with Python 3.10 or later."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


# Flatten planar steps in time order. All examples use two equal time cells.
ENDS = (F(1, 2), F(1))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True)) / F(len(ENDS))


def combine(weights, points):
    return tuple(sum(w*v for w, v in zip(weights, col, strict=True))
                 for col in zip(*points, strict=True))


def rotate(k, x):
    """Apply J^k, with J the counterclockwise quarter turn."""
    for _ in range(k % 4):
        x = tuple(v for a, b in zip(x[::2], x[1::2]) for v in (-b, a))
    return x


def disk_atom(b, times):
    """Integer normals with integer lengths suffice for these examples."""
    assert len(b) == len(times) == 3 and all(t in (0, *ENDS) for t in times)
    assert combine((1, 1, 1), b) == (0, 0)
    mass = 0
    for x, y in b:
        h = isqrt(x*x + y*y)
        assert h*h == x*x + y*y
        mass += h
    assert mass > 0
    p = tuple(F(sum(c for c, t in zip(col, times) if t >= end), mass)
              for end in ENDS for col in zip(*b))
    assert dot(p, p) <= F(1, 4)
    return p


def tests(k, q):
    """The two transposed maps (U ± JU)^T for U = J^k."""
    u, v = rotate(-k, q), rotate(-k-1, q)
    pair = tuple(combine((1, s), (u, v)) for s in (1, -1))
    center = combine((F(1, 2), F(1, 2)), pair)
    assert center == u and dot(u, u) <= F(1, 4)
    return pair


def solve(matrix, rhs):
    """Exact Gauss-Jordan elimination. A missing pivot means dependence."""
    rows = [r + [b] for r, b in zip(matrix, rhs)]
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i, r in enumerate(rows):
            if i != j:
                rows[i] = [x - r[j]*y for x, y in zip(r, rows[j])]
    return tuple(r[-1] for r in rows)


def project(points):
    """Return the nearest point to 0 and a sparse probability certificate."""
    for size in range(1, min(len(points), len(points[0])+1)+1):
        for indices in combinations(range(len(points)), size):
            face = [points[i] for i in indices]
            base = face[0]
            edges = [combine((1, -1), (p, base)) for p in face[1:]]
            coeff = solve([[dot(x, y) for y in edges] for x in edges],
                          [-dot(x, base) for x in edges])
            if coeff is None:
                continue
            weights = (1 - sum(coeff), *coeff)
            if min(weights) <= 0:  # Smaller supports were already checked.
                continue
            g = combine(weights, face)
            gg = dot(g, g)
            if all(dot(p, g) >= gg for p in points):
                assert sum(weights) == 1 and all(dot(p, g) == gg for p in face)
                return g, tuple(zip(indices, weights))
    raise AssertionError("No supporting simplex found")


def check_word(word):
    points = [p for k, q in enumerate(word) for p in tests(k, q)]
    g, certificate = project(points)
    # Check the certificate against the original list, including duplicates.
    weights = dict(certificate)
    assert sum(weights.values()) == 1 and min(weights.values()) > 0
    assert combine([weights.get(i, 0) for i in range(len(points))], points) == g
    gg = dot(g, g)
    assert all(dot(g, p) >= gg for p in points)
    if gg:  # Otherwise the probability vector certifies infeasibility.
        velocity = tuple(x / gg for x in g)
        assert min(dot(p, velocity) for p in points) == 1
        assert dot(velocity, velocity) == 1 / gg
    return g, gg


def examples():
    normals = ((1, 0), (-1, 0), (0, 0))
    x = disk_atom(normals, (1, 0, 0))
    y = rotate(1, disk_atom(normals, (F(1, 2), 0, 0)))
    mixed = combine((F(1, 2), F(1, 2)), (x, y))
    assert disk_atom(((3, 0), (0, 4), (-3, -4)), (1, F(1, 2), 0)) == (
        F(1, 4), F(1, 3), F(1, 4), 0)
    # Each pair averages to U^T q, of norm <= 1/2 for any letter.
    # Hence unit scores require norm >= 2. This disk word attains equality.
    g, gg = check_word(tuple(rotate(k, x) for k in range(4)))
    assert g == x == (F(1, 2), 0)*2 and gg == F(1, 4)
    print("Disk with four headings gives g = e1/2 and beta = 2.")

    # Restricted toy table only. At U the available letters are U{x,mixed,-x}.
    histogram = Counter()
    for letters in product((x, mixed, rotate(2, x)), repeat=4):
        word = tuple(rotate(k, q) for k, q in enumerate(letters))
        _, gg = check_word(word)
        histogram[gg] += 1
    assert histogram == {0: 50, F(1, 152): 14, F(1, 12): 14, F(3, 32): 1, F(1, 4): 2}
    # A unit-score velocity v satisfies <v,g> >= 1, so ||v||² >= 1/gg.
    assert min(1/r for r in histogram if r) == 4
    print("Toy vocabulary only (81 words)")
    print("  count   ||g||^2   lower bound on squared norm")
    for r in sorted(histogram):
        bound = 1/r if r else "infeasible"
        print(f"{histogram[r]:7}   {str(r):7}   {bound}")


def switch():
    tau = F(1, 10**6)
    # Both sides are linear in a after replacing d by its largest value.
    for a in (1, 4):
        d = F("0.987") * a
        assert F("1.005") * F("1.003") * d < (1 - tau) * a
    assert 1 - 34 * tau > F("0.98")**2
    assert F(3, 2) * F("0.98")**2 - 1 > F("0.44")
    assert F("0.44") >= 16 * (1 - F("0.987")**2)
    assert F(5, 2)*F("0.98")**2 > 2
    assert F("0.98")**2 * 2 > 17 * F("0.002003")
    assert F("1.003") * 200 * tau < F("0.001")
    assert F(4 * 14**2, 3 * 2**14) < F(1, 32)
    assert 4 * (F(1, 8) + F(1, 32)) < F("0.98")
    print("Switch inequalities verified for 1 <= a <= 4, d/a <= 0.987")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    examples()
    switch()
