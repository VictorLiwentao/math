"""Exact projection and moment checks for the energy rigidity argument."""
from fractions import Fraction as Q
from itertools import product


def midpoint(points, u):
    z = [sum(a*b for a, b in zip(x, u)) for x in points]
    return Q(min(z)+max(z), 2)


def main():
    for a, b in product(range(-4, 5), repeat=2):
        p = (Q(a, 3), Q(b, 3), 1-Q(a+b, 3))
        x = (-2, 1, 4)
        energy = sum(pi*pj*abs(i-j) for i, pi in zip(x, p) for j, pj in zip(x, p))
        deficit = 2*sum(3*(f-Q(1, 2))**2 for f in (p[0], p[0]+p[1]))
        assert Q(3)-energy == deficit
    tri = [(0, 0), (1, 0), (0, 1)]
    assert [midpoint(tri, u) for u in [(1, 0), (0, 1), (1, 1)]] == [Q(1, 2)]*3
    # A square has zero midpoint, but its squared half-width violates the
    # parallelogram identity which every quadratic form must satisfy.
    h2 = lambda u: (abs(u[0])+abs(u[1]))**2
    assert h2((1, 1))+h2((1, -1)) != 2*h2((1, 0))+2*h2((0, 1))
    print("Signed cut identity and independent obstructions for a triangle and square verified.")


if __name__ == "__main__":
    main()
