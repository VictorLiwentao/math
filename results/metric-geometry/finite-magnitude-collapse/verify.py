"""Compare the closed formula with a direct exact solution of the weighting equations."""
from fractions import Fraction as F
from math import comb


def magnitude(sets, q):
    rows = [[q ** (a ^ b).bit_count() for b in sets] + [F(1)] for a in sets]
    for col, row in enumerate(rows):
        pivot = row[col]
        assert pivot  # All leading principal minors are positive.
        rows[col] = [entry / pivot for entry in row]
        for i, other in enumerate(rows):
            if i != col:
                factor = other[col]
                rows[i] = [a - factor * b for a, b in zip(other, rows[col])]
    return sum(row[-1] for row in rows)


for n in range(1, 5):
    for k in range(n + 1):
        sets = [a for a in range(2 ** n) if a.bit_count() <= k]
        for q in [F(1, 2), F(3, 5)]:
            expected = sum(comb(n, j) * ((1-q)/(1+q)) ** j for j in range(k+1))
            assert magnitude(sets, q) == expected
print("Exact truncated-cube weighting equations verified.")
