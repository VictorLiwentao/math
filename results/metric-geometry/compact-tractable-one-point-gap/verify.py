"""Verify the two-test Gram matrix directly with exact rational inner products."""
from fractions import Fraction as Q


def check(n, private_units):
    # q = exp(t/n**2). Intersections are counted in units of 1/n**2.
    q = Q(11, 10)
    points = [(frozenset(), n*n)]
    for i in range(n):
        points.append((frozenset([("a", i)]), -n))
        points.append((frozenset([("b", i)]), -n))
    for i in range(n):
        for j in range(n):
            for k in range(n):
                features = {("a", i), ("b", j), ("p", i, j, k)}
                points.append((frozenset(features), Q(1, n)))

    def measure(features):
        return sum(private_units if item[0] == "p" else n for item in features)

    assert sum(c for _, c in points) == 0
    norm = sum(a*b*q**(2*measure(x & y)) for x, a in points for y, b in points)
    data = sum(c*q**measure(x) for x, c in points)
    assert norm == n**2*(q**(2*n)-1)**2 + n*q**(4*n)*(q**(2*private_units)-1)
    assert data == n**2*(q**(2*n+private_units)-2*q**n+1)


if __name__ == "__main__":
    for level in range(1, 6):
        for private_units in (1, 2, 5):
            check(level, private_units)
    print("Exact signed Gram and interpolation identities hold at five levels and three private interval lengths.")
