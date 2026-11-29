"""Exact two-stage recovery of projected minimum laws from triangle coverage."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

LAW = {(-1, 0): F(1, 10), (0, 0): F(1, 5), (1, 0): F(3, 10),
       (0, -1): F(1, 4), (0, 1): F(3, 20)}


def section(triangle, offset):
    """Intersect a closed triangle, including a degenerate one, with a vertical line."""
    heights = [y for x, y in triangle if x == offset]
    for (x0, y0), (x1, y1) in combinations(triangle, 2):
        if min(x0, x1) < offset < max(x0, x1):
            heights.append(y0 + (offset - x0) * (y1 - y0) / (x1 - x0))
    if heights:
        return min(heights), max(heights)
    return None


def project_direction(u, v):
    transform = {p: (F(u*p[0] + v*p[1]), F(-v*p[0] + u*p[1])) for p in LAW}
    triangles = [
        (tuple(transform[p] for p in triple), prod(LAW[p] for p in triple))
        for triple in product(LAW, repeat=3)
    ]

    def recover_hit(offset):
        pieces = []
        for triangle, weight in triangles:
            interval = section(triangle, offset)
            if interval is not None:
                pieces.append((*interval, weight))
        knots = sorted({a for l, r, _ in pieces for a in (l, r)})
        def coverage(y):
            return sum(w for l, r, w in pieces if l <= y <= r)
        total = F(0)
        previous = knots[0] - 2 if knots else 0
        for y in knots:
            jump = coverage(y) - coverage((previous + y)/2)
            assert jump >= 0
            total += jump
            previous = y
        return total

    knots = sorted({x for x, _ in transform.values()})
    previous = knots[0] - 2
    minimum_cdf = 0
    for x in knots:
        minimum_cdf += recover_hit(x) - recover_hit((previous + x)/2)
        original_cdf = sum(w for p, w in LAW.items() if transform[p][0] <= x)
        assert minimum_cdf == 1 - (1-original_cdf)**3
        previous = x
    assert minimum_cdf == 1


if __name__ == "__main__":
    assert sum(LAW.values()) == 1
    for direction in [(1, 0), (0, 1), (1, 1), (2, -1), (3, 7)]:
        project_direction(*direction)
    print("Five projected laws recovered exactly from 125 weighted ordered triangles.")
