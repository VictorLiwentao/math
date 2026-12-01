"""Check the wedge counterexample by exact face optimization after symmetry."""
from fractions import Fraction as F
from itertools import combinations, product


def stationary(matrix, face):
    augmented = [[matrix[i][j] for j in face] + [F(1)] for i in face]
    for j in range(len(face)):
        pivot = next((i for i in range(j, len(face)) if augmented[i][j]), None)
        if pivot is None:
            return None
        augmented[j], augmented[pivot] = augmented[pivot], augmented[j]
        row = [x / augmented[j][j] for x in augmented[j]]
        augmented[j] = row
        for i in range(len(face)):
            if i != j:
                factor = augmented[i][j]
                augmented[i] = [x - factor*y for x, y in zip(augmented[i], row)]
    weights = [row[-1] for row in augmented]
    return sum(weights) if min(weights) >= 0 else None


def maximum(leaves):
    origin, group_g, group_j = 0, range(1, 5), range(5, 8)
    atoms = list(range(8 + leaves))
    def basal(i):
        return F(3, 8) if i in group_j else F(1, 2)
    def similarity(i, j):
        if i == j:
            return F(1)
        if origin in (i, j):
            return basal(max(i, j))
        if i >= 8 or j >= 8:
            return basal(i)*basal(j)
        return F(1, 4) if (i in group_g) == (j in group_g) else F(1, 2)
    for i, j, k in product(atoms, repeat=3):
        assert similarity(i, j) >= similarity(i, k)*similarity(k, j)
    blocks = [[origin], group_g, group_j, range(8, 8+leaves)]
    matrix = [[sum(similarity(i, j) for i in left for j in right)/(len(left)*len(right))
               for right in blocks] for left in blocks]
    values = []
    for size in range(1, 5):
        for face in combinations(range(4), size):
            value = stationary(matrix, face)
            if value is not None:
                values.append(value)
    # Each nonnegative stationary candidate gives an attainable objective.
    # A maximum on a singular face also occurs on a proper face by moving
    # along a null direction until a weight vanishes.
    return max(values)


d1, d2, d3 = map(maximum, (1, 2, 3))
assert (d1, d2, d3) == (F(5, 2), F(192, 71), F(32, 11))
assert d1 + d3 - 2*d2 == F(1, 1562)
print("Exact maximum diversities:", d1, d2, d3, "  defect:", d1 + d3 - 2*d2)
