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

# For beta in (0,1], subtracting 4 beta/1000 dominates t M (2-epsilon).
# This tests the uniform coefficient after dividing the margin by beta.
margin = Fraction(1, 48) - Fraction(1, 100) - Fraction(4, 1000)
assert margin == Fraction(41, 6000) > 0
assert Fraction(3, 8) * (Fraction(1, 2) - Fraction(4, 9)) == Fraction(1, 48)
assert lower - upper == Fraction(6619, 958100000)
print(f"Uniform comparison margin after division by p-1 is at least {margin}.")
