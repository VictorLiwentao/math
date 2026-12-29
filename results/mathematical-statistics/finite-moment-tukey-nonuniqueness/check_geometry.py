"""Exact finite checks for Figure 1 and Lemma 2.2. Standard library only."""
from fractions import Fraction as Q


def twice_area(a, b, c):
    return abs((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))


def check():
    origin = (0, 0)
    unit = twice_area(origin, (1, 0), (0, 1))
    median = twice_area(origin, (1, 0), (Q(1, 2), Q(1, 2)))
    vertex = twice_area(origin, (Q(2, 3), 0), (0, Q(2, 3)))
    assert median == unit * Q(1, 2)
    assert vertex == unit * Q(4, 9)
    for d in range(2, 101):
        # Inverse of the relative volume at the barycenter.
        inverse = Q(d+1, d)**d
        quadratic = 2 + Q(d-1, 2*d)
        assert inverse >= quadratic >= Q(9, 4)
        assert Q(d, d+1)**d <= Q(4, 9)
    eta = Q(1, 108)
    upper = Q(4, 9) + Q(1, 36)
    assert upper == Q(17, 36)
    assert Q(1, 2) - (upper + 2*eta) == eta
    assert upper + 2*eta - eta/2 > upper


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact assertions.")
    check()
    print("Triangle areas, simplex inequalities (d = 2 through 100), and slack agree.")
