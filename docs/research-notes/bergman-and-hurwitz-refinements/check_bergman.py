"""Exact arithmetic from Example 1.5 of arXiv:2610.17135v2."""
from math import comb

n = 86_106_728
a = 903598313047527539740873361127
b = 153726837006487614300883187864409
c = 27088208064732157450346837429873287
flats = sum(comb(n, j) for j in range(1, 7))
quadratics = comb(flats + 1, 2)
assert n == 2 * (81**4 + 81**2 + 81 + 1)
assert 101**2 * b**2 < 100**2 * a * c
assert 2 * (n - 1) <= 10**68 - 1
assert 200 * quadratics * (n - 1) <= (10**68 - 1) * b
print("All three strict-gap and size estimates verified.")
