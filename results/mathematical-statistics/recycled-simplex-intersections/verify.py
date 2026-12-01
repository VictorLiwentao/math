"""Verify the four indexed planes with integer and rational arithmetic."""
from fractions import Fraction
from itertools import permutations


def determinant(rows):
    total = 0
    for perm in permutations(range(len(rows))):
        inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:])
        term = (-1) ** inversions
        for row, column in zip(rows, perm):
            term *= row[column]
        total += term
    return total


def plane(triangle):
    rows = [tuple(point) + (1,) for point in triangle]
    return tuple((-1) ** j * determinant([r[:j] + r[j + 1:] for r in rows])
                 for j in range(4))


points = [(0, 0, 0), (6, 0, 0), (0, 6, 0), (2, 2, 1),
          (2, 2, -1), (1, 2, 1), (1, 2, -1)]
groups = [(1, 2, 3), (1, 4, 5), (2, 6, 7), (3, 4, 7)]
normals = [plane([points[i - 1] for i in group]) for group in groups]
crossing = (Fraction(12, 7), Fraction(12, 7), 0, 1)
values = [sum(x * y for x, y in zip(normal, crossing)) for normal in normals]
assert values[:3] == [0, 0, 0] and values[3] != 0
assert determinant(normals) != 0
print(f"Four-plane determinant {determinant(normals)}; fourth-plane residual {values[3]}.")
