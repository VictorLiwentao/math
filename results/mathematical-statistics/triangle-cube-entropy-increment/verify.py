"""Exact integration of the order-two power ratios for the triangle and square."""

from fractions import Fraction
from math import factorial, prod


def simplex_moment(*exponents):
    """Mean of a barycentric monomial for a uniform point of a triangle."""
    return Fraction(2 * prod(factorial(k) for k in exponents), factorial(2 + sum(exponents)))


corner_second_moment = 4 * simplex_moment(2, 2, 0)
central_second_moment = (
    1 - 6 * simplex_moment(2, 0, 0)
    + 3 * simplex_moment(4, 0, 0)
    + 6 * simplex_moment(2, 2, 0)
)
triangle_ratio = 4 * (3 * corner_second_moment + central_second_moment) / 4
square_ratio = Fraction(2, 3) ** 2
assert corner_second_moment == Fraction(2, 45)
assert central_second_moment == Fraction(4, 15)
assert triangle_ratio == Fraction(2, 5) < square_ratio == Fraction(4, 9)
print(f'Exponentiated entropy gains at order two: triangle {1 / triangle_ratio}, square {1 / square_ratio}.')
