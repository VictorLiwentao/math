"""Rational certificate for the strict planar triangle-inequality violation."""
from fractions import Fraction as F

t = F(1, 99)
axis_integral = F(4, 3)
oblique_integral = axis_integral - F(2, 10) + F(2, 3000)
axis_squared = 1 / (2 * axis_integral)
oblique_squared = 1 / (2 * oblique_integral)
assert 1 + 1 / t == 100
assert axis_squared == F(3, 8) < F(5, 8) ** 2
assert oblique_squared == F(250, 567) > F(13, 20) ** 2
assert F(13, 20) > F(5, 8) + t
print("The oblique gauge exceeds 13/20 while the triangle bound is below 13/20.")
