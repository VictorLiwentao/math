"""Exact certificate for the unique sample Tukey median. Run with Python 3."""
from itertools import combinations, permutations
from math import prod


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def check(points):
    labels = range(len(points))
    signed_permutations = []
    for perm in permutations(range(4)):
        inversions = sum(a > b for a, b in combinations(perm, 2))
        signed_permutations.append((perm, (-1) ** inversions))

    def det(indices):
        return sum(
            sign * prod(points[i][j] for i, j in zip(indices, perm))
            for perm, sign in signed_permutations
        )

    minors = {indices: det(indices) for indices in combinations(labels, 4)}
    supports = []
    for triangle in ((0, 1, 2), (3, 4, 5)):
        assert all(sum(points[i][j] for i in triangle) == 0 for j in range(4))
        supports.append(frozenset(triangle))

    for simplex in combinations(labels, 5):
        cofactors = [
            (-1) ** j * minors[simplex[:j] + simplex[j + 1 :]] for j in range(5)
        ]
        assert sum(cofactors) != 0, ("affine dependence", simplex)
        if min(cofactors) > 0 or max(cofactors) < 0:
            supports.append(frozenset(simplex))

    for deleted in combinations(labels, 4):
        assert any(s.isdisjoint(deleted) for s in supports), ("deletion", deleted)

    forms = ((2, -1), (-1, 2), (-1, -1))
    for offset, omitted in ((0, {3, 4, 5}), (2, {0, 1, 2})):
        # Each triple of normals sums to zero and contains an independent pair.
        for a, b in forms:
            normal = (a, b, 0, 0) if offset == 0 else (0, 0, a, b)
            signs = [dot(normal, p) for p in points]
            assert {i for i, v in enumerate(signs) if v == 0} == omitted
            assert sum(v > 0 for v in signs) == 4
    assert all(any(p) for p in points)
    upper = (2, -1, 200, -100)
    assert sum(dot(upper, p) >= 0 for p in points) == 5
    print("3003 affine independence and 1365 convex-hull deletion checks passed.")
    print("Six supporting directions pin the depth-five region to the origin.")
    print("A seventh direction attains depth five there.")


if __name__ == "__main__":
    # The first two triangles remain centered. Integer perturbations of the
    # nine remaining vertices remove the reference grid's affine degeneracies.
    scale = 1000000
    triangle = [(scale, 0), (0, scale), (-scale, -scale)]
    sample = [v + (0, 0) for v in triangle] + [(0, 0) + w for w in triangle]
    offsets = (
        (-9234, 3923, -317, -4852),
        (-8521, 2936, 36, -4790),
        (-3633, -9128, -7430, 5812),
        (-5240, -8260, -2162, 2389),
        (7360, 6891, -7122, 3930),
        (-9848, 8476, -8265, -2083),
        (9947, 4438, -9805, -2208),
        (6119, 2822, -8139, -9251),
        (8500, 4318, 6437, -9979),
    )
    grid = (v + w for v in triangle for w in triangle)
    sample.extend(
        tuple(a + b for a, b in zip(point, delta))
        for point, delta in zip(grid, offsets)
    )
    check(sample)
