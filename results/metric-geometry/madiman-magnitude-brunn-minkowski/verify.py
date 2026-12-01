"""Check the final rational certificate in the Euclidean rectangle counterexample."""
from fractions import Fraction

t = Fraction(1, 1000)
width = Fraction(1, 100)
long_half = 2 - width
energy_bound = 2 - Fraction(1, 48)
assert (long_half + width) / 2 == 1
upper = 1 / (1 - t * energy_bound)
lower = 1 + t * long_half
assert upper == Fraction(48000, 47905)
assert lower == Fraction(100199, 100000)
assert upper < lower
print(f"Rectangle lower bound minus square upper bound = {lower - upper}")
