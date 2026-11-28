"""Exact small examples. On at most three pair vertices every graph is perfect.

We evaluate the weighted independence number by enumeration. For the tiny
graphs used here the clique inequalities of theta give a matching upper
bound (only the empty graph, one edge, the two-edge path and a triangle occur).
"""

from fractions import Fraction as Q
from itertools import combinations, product


def integrand(distance, threshold):
    pairs = list(combinations(range(len(distance)), 2))
    assert len(pairs) <= 3
    conflict = set()
    for e, f in combinations(range(len(pairs)), 2):
        i, j = pairs[e]
        a, b = pairs[f]
        bottleneck = min(max(distance[i][a], distance[j][b]),
                         max(distance[i][b], distance[j][a]))
        if bottleneck < threshold:
            conflict.add((e, f))
    best = 0
    for mask in range(1 << len(pairs)):
        if any(mask >> e & mask >> f & 1 for e, f in conflict):
            continue
        best = max(best, sum(distance[i][j] for e, (i, j) in enumerate(pairs)
                             if mask >> e & 1))
    return best


def score(distance):
    ends = sorted({Q(0), Q(1)} | {d for row in distance for d in row if 0 < d < 1})
    return sum((b - a) * integrand(distance, (a + b) / 2)
               for a, b in zip(ends, ends[1:]))


def matrix(a, b, c):
    return ((0, a, b), (a, 0, c), (b, c, 0))


def valid(d):
    return all(d[i][j] != 0 or d[i] == d[j] for i in range(3) for j in range(3))


def main():
    levels = [Q(i, 4) for i in (0, 1, 2, 3, 4, 8)]
    scores = {key: score(matrix(*key)) for key in product(levels, repeat=3)
              if valid(matrix(*key))}
    strict = 0
    for key, value in scores.items():
        a, b, c = key
        assert value == scores[b, c, a] == scores[b, a, c]
        if a == 0:
            assert b == c and value == score(((0, c), (c, 0)))
        if a and b:
            assert value > scores[0, c, c]
        for other, old in scores.items():
            if key != other and all(x >= y for x, y in zip(key, other)):
                assert value > old
                strict += 1
    # A concyclic list of three dissimilarities violating the triangle bound.
    key = Q(1, 4), Q(1, 4), Q(2)
    assert scores[key] == Q(17, 8)
    print(f"{len(scores)} admissible arrays, {strict} strict comparisons; "
          f"nonmetric sample = {scores[key]}")


if __name__ == "__main__":
    main()
