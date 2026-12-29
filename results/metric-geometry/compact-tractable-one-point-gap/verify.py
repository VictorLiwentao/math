"""Exact finite check of Lemma 3.1, including every off-diagonal entry."""
from fractions import Fraction as Q


def check(n, private_units):
    # q = exp(t/n**2). Intersections are counted in units of 1/n**2.
    q = Q(11, 10)
    # Each point carries its four coefficients in O, U, V, W.
    points = [(frozenset(), (1, -n, -n, n*n))]
    for i in range(n):
        points.append((frozenset([("a", i)]), (0, 1, 0, -n)))
        points.append((frozenset([("b", i)]), (0, 0, 1, -n)))
    for i in range(n):
        for j in range(n):
            for k in range(n):
                features = {("a", i), ("b", j), ("p", i, j, k)}
                points.append((frozenset(features), (0, 0, 0, Q(1, n))))

    def measure(features):
        return sum(private_units if item[0] == "p" else n for item in features)

    gram = [[Q(0)] * 4 for _ in range(4)]
    data = [Q(0)] * 4
    for x, cx in points:
        for i, u in enumerate(cx):
            if not u:
                continue
            data[i] += u*q**measure(x)
            for y, cy in points:
                term = u*q**(2*measure(x & y))
                for j, v in enumerate(cy):
                    if v:
                        gram[i][j] += v*term

    a, b = q**n, q**private_units
    diag = [1, n*(a*a-1), n*(a*a-1), n*n*(a*a-1)**2 + n*a**4*(b*b-1)]
    assert gram == [[diag[i] if i == j else 0 for j in range(4)] for i in range(4)]
    assert data == [1, n*(a-1), n*(a-1), n*n*(a*a*b-2*a+1)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact assertions.")
    for level in range(1, 6):
        for private_units in (1, 2, 5):
            check(level, private_units)
    print("All 16 Gram entries and four interpolated values agree on 15 exact tests.")
