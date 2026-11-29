"""Exact finite check of the base segments and the private bump neighborhoods."""
from fractions import Fraction as F
from itertools import product


def circle(t, radius):
    denominator = 1 + t*t
    return (radius*(1-t*t)/denominator, radius*2*t/denominator)


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def segment_distance_squared(point, start, edge):
    offset = difference(point, start)
    # All edge directions below have unit length.
    t = max(0, min(1, dot(offset, edge)))
    residual = tuple(x - t*y for x, y in zip(offset, edge))
    return dot(residual, residual)


if __name__ == "__main__":
    n = 4
    probes = [circle(F(i), F(3, 5)) + (0, 0) for i in range(n)]
    labels = list(product((0, 1), repeat=n))
    sites = [(0, 0) + circle(F(j), F(4, 5)) for j in range(len(labels))]
    edges = [(p, difference(q, p)) for q in sites for p in probes]
    assert all(dot(edge, edge) == 1 for _, edge in edges)
    separations = []
    for k, (p, edge) in enumerate(edges):
        midpoint = tuple(x + t/2 for x, t in zip(p, edge))
        sep = min(segment_distance_squared(midpoint, a, v)
                  for j, (a, v) in enumerate(edges) if j != k)
        assert sep > 0
        separations.append(sep)
    # Radius below each such separation protects all unmarked segments.
    print(f"{len(edges)} rational unit segments, each with a private midpoint.")
    print(f"Smallest squared midpoint separation in this example: {min(separations)}.")
