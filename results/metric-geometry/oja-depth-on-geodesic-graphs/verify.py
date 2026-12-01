"""Check the repeated-label polynomial and the hub-to-port comparison."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def repeated_cost(s):
    radii = [1 - s] + [1 + s] * 5
    value = sum(2 * radii[i] * radii[j] * radii[k]
                for i, j, k in product(range(6), repeat=3) if len({i, j, k}) < 3)
    return value / 216


# Both sides have degree at most three, so four rational evaluations suffice.
for s in [F(0), F(1, 5), F(1, 2), F(1)]:
    polynomial = 2 * (96 + 192 * s + 168 * s**2 + 64 * s**3) / 216
    assert repeated_cost(s) == polynomial

counts = Counter(len({i, j, k}) for i, j, k in product(range(1, 6), repeat=3))
assert counts[3] == 60
assert F(60, 216)**2 * 288 > repeated_cost(F(0))**2
print("Repeated-label cubic verified identically; port loss exceeds hub loss.")
