"""Rational certificates for a Euclidean distance matrix containing radicals."""
from fractions import Fraction as Q
from math import isqrt

POINTS = ((2, 2, 3), (3, 9, 0), (6, 7, 0), (7, 7, 5),
          (7, 8, 1), (8, 5, 8), (8, 6, 2))
B = 10**12
D = [[Q(isqrt(B*B*sum((v-w)**2 for v, w in zip(x, y))), B)
      for y in POINTS] for x in POINTS]


def inverse(matrix):
    n = len(matrix)
    rows = [row[:] + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        p = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[p] = rows[p], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(n):
            if i != j:
                a = rows[j][i]
                rows[j] = [x-a*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def bounds(indices):
    n = len(indices)
    inv = inverse([[D[i][j] for j in indices] for i in indices])
    z = [sum(row) for row in inv]
    eta = max(sum(map(abs, row)) for row in inv) * Q(n, B)
    assert eta < 1
    err = eta * max(map(abs, z)) / (1-eta)
    total = sum(z)
    assert total > n*err
    # The normalized-coordinate error follows by subtracting z_i/total
    # before bounding the numerator and using the lower bound on the sum.
    p = [v/total for v in z]
    error = [(err + abs(v)*n*err)/(total-n*err) for v in p]
    return z, err, p, error


def main():
    _, _, p, e = bounds(list(range(7)))
    assert Q(-9, 1000) < p[2]-e[2] < p[2]+e[2] < Q(-8, 1000)
    active = [0, 1, 2, 4, 5, 6]
    z, err, p, e = bounds(active)
    assert all(v > h for v, h in zip(p, e))
    assert Q(16, 10000) < p[2]-e[2] < p[2]+e[2] < Q(17, 10000)
    # For positive z, the inactive potential is below the level exactly when
    # the unnormalized potential is below 1.
    assert all(v > err for v in z)
    upper = sum((D[3][j]+Q(1, B))*(v+err) for j, v in zip(active, z))
    assert upper < 1
    print("Signed mass at point 3 lies in (-0.009,-0.008).")
    print("Optimal positive mass at point 3 lies in (0.0016,0.0017).")
    print("All six active masses and the inactive potential gap certified.")


if __name__ == "__main__":
    main()
