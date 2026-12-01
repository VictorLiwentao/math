"""Exact leading-coefficient checks; the manuscript treats the remainders."""
from fractions import Fraction as F
a = F(1, 100)
s = 1 + 3 * a / 4
low, high = 1 - a / 2, 1 + a / 2
distance_gap = s**2 * low - high
first = high**2 - s**2 * low**2
third = F(3, 4) * a**2 * (1 - s**2)
assert distance_gap > 0
assert first - 3 * abs(third) > 0
print(f"Mean-distance quadratic coefficient difference before normalization: {distance_gap}.")
print(f"Strict first-harmonic margin over the third harmonic: {first - 3*abs(third)}.")
