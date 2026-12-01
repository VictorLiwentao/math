"""Check the concrete metric, clone average and correlated pentagon law exactly."""
from fractions import Fraction as F
from itertools import product

q, m = F(1, 8), 9
vertices = list(product(range(5), range(m)))

def distance(x, y):
    if x == y:
        return 0
    return 1 if (x[0] - y[0]) % 5 in (1, 4) else 2

assert all(distance(x, z) <= distance(x, y) + distance(y, z)
           for x, y, z in product(vertices, repeat=3))
effective = [[sum(q ** distance((i, a), (j, b)) for a, b in product(range(m), repeat=2)) / m**2
              for j in range(5)] for i in range(5)]
code = [(i, 2*i % 5) for i in range(5)]
energy = sum(effective[a][c] * effective[b][d] for a, b in code for c, d in code) / len(code)**2
single = q*q + (q-q*q)/2
assert 1/energy == F(640, 3) and 1/single == F(128, 9)
assert single**2 / energy == F(135, 128)
print("45-point metric and product witness verified. Gain factor 135/128.")
