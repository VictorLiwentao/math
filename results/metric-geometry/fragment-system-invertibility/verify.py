"""Build the fragment matrix directly on two sample configurations. All entries are rational
when the length unit is log(2), so elimination can check the rank exactly.
"""
from fractions import Fraction
from itertools import product


def fragment_matrix(centers, r):
    dimension = len(centers[0])
    dirs = [d for d in product((-1, 0, 1), repeat=dimension) if any(d)]
    labels = list(product(centers, dirs))
    lookup = {pair: i for i, pair in enumerate(labels)}
    rows = [[Fraction(0) for _ in labels] for _ in labels]
    for col, (p, s) in enumerate(labels):
        face = [(v+r*d, v+r*d) if d else (v-r, v+r) for v,d in zip(p,s)]
        for q in centers:
            direction = tuple(-1 if b <= c-r else 1 if a >= c+r else 0
                              for (a,b),c in zip(face,q))
            assert any(direction)
            target = [v+r*d for v,d in zip(q,direction)]
            gap = sum(max(a-x, x-b, 0) for x,(a,b) in zip(target,face))
            rows[lookup[q, direction]][col] = Fraction(1, 2**gap)
    return rows


def nonsingular(rows):
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return False
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for j in range(col+1, len(rows)):
            scale = rows[j][col] / rows[col][col]
            rows[j] = [a-scale*b for a,b in zip(rows[j],rows[col])]
    return True


for centers in [[(0,), (4,), (9,)], [(0,0), (0,5), (5,0), (10,10)]]:
    assert nonsingular(fragment_matrix(centers, 1))
print("Exact fragment matrix rank verified in dimensions one and two.")
