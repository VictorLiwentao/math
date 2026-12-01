"""Cross-check the factored sign certificate using polynomial interpolation."""
from fractions import Fraction as Q
from itertools import product


def main():
    # Both expressions are polynomials in (dimension, exponent), of degree at
    # most three in either variable. Four distinct values per variable suffice.
    for d, b in product(range(2, 6), map(Q, [-1, 0, 1, 2])):
        p = 2 - b
        h = (d - p) / 2
        obstruction = d * h * (p + 4) - (d + 2) * p * (1 - h)
        factored = (4 - b) * ((d + 1) * b + d**2 - 2 * d - 2)
        assert obstruction == factored
    print('The moment obstruction has the claimed polynomial factorization.')


if __name__ == '__main__':
    main()
