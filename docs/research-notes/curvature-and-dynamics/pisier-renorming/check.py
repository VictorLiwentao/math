"""Finite arithmetic checks for 'Renorming curved Banach spaces'.

Use Python 3.10+ without -O. No numerical approximation or packages.
These examples check identities in the paper, not the universal theorem.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def verify_cuts():
    count = 0
    for n in range(1, 8):
        signs = [tuple(1 if j < k else -1 for j in range(n))
                 for k in range(1, n + 1)]
        for row in product((-2, -1, 0, 1, 2), repeat=n):
            nz = [a for a in row if a]
            if sum(x * y < 0 for x, y in zip(nz, nz[1:])) > 1:
                continue
            assert any(all(a * s * orientation == abs(a) for a, s in zip(row, sign))
                       for orientation in (-1, 1) for sign in signs)
            count += 1
    return count


def verify_hilbert():
    for n in range(2, 51):
        direct = sum(F(1, abs(i - j)) for i in range(n)
                     for j in range(n) if i != j) / n
        assert direct == 2 * sum(F(1, k) for k in range(1, n)) - F(2 * (n - 1), n)


def verify_reverse():
    """Check loss, change of weights and reverse Cauchy on rational inputs.

    Use real two-dimensional Euclidean unit vectors as complex phases.
    Here zeta may be arbitrary. With a norming zeta the projection term
    checked below is exactly v_i w_i in the paper.
    """
    rng = Random(22)
    phases = [(F(3 * s, 5), F(4 * t, 5)) for s, t in product((-1, 1), repeat=2)]
    phases += [(F(0), F(1)), (F(1), F(0))]

    def inner(x, y):
        return x[0] * y[0] + x[1] * y[1]

    def mul(x, y):
        return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]

    def rotate_back(x, y):
        return mul((x[0], -x[1]), y)

    for _ in range(128):
        m, n = rng.randrange(1, 6), rng.randrange(1, 6)
        I, J = range(m), range(n)
        a = [[F(rng.randrange(4), 3 * max(m, n)) for j in J] for i in I]
        u = [F(rng.randrange(7), 7) for j in J]
        v = [sum(a[i][j] * u[j] for j in J) for i in I]
        b = [sum(a[i][j] * v[i] for i in I) for j in J]
        lam = [[rng.choice(phases) for j in J] for i in I]
        xi = [rng.choice(phases) for j in J]
        zeta = [rng.choice(phases) for i in I]
        dots = [[inner(mul(lam[i][j], xi[j]), zeta[i]) for j in J] for i in I]
        e2 = [[2 - 2 * dots[i][j] for j in J] for i in I]
        loss = sum(v[i] * a[i][j] * u[j] * e2[i][j] / 2 for i in I for j in J)
        assert loss == sum(v[i] * (v[i] - sum(a[i][j] * u[j] * dots[i][j]
                                              for j in J)) for i in I)
        swapped = sum(v[i] * a[i][j] * b[j] * e2[i][j] for i in I for j in J)
        assert abs(swapped - 2 * loss) <= 4 * sum(b[j] * abs(u[j] - b[j]) for j in J)
        for j in J:
            diff = [sum(a[i][j] * v[i] * rotate_back(lam[i][j], zeta[i])[d] for i in I)
                    - b[j] * xi[j][d] for d in (0, 1)]
            assert inner(diff, diff) <= b[j] * sum(a[i][j] * v[i] * e2[i][j] for i in I)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"Cut sign decompositions checked on {verify_cuts()} rows.")
    verify_hilbert()
    print("Hilbert sums verified for n = 2 through 50.")
    verify_reverse()
    print("Weighted identities verified on 128 rational examples.")
