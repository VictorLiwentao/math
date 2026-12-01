"""Check the exact margins in the explicit 1/3, 1/2, 2/3 circle example."""
from fractions import Fraction as Q


def main():
    a = Q(1, 12)
    hi = (1 - a) ** -3
    lo = (1 + a) ** -3
    assert hi < 2 * lo and hi < Q(9, 4)
    assert 3 * a * (1 - a) ** -4 < 1
    beta = Q(3, 2)
    cubic = beta * (beta - 1) * (beta - 2) / 6
    third_fourier_term = cubic * a**3 / 8
    assert third_fourier_term == -Q(1, 221184)
    # The integral bound is below 1/L because 2*sqrt(hi) < 3 < pi.
    assert third_fourier_term + Q(1, 10**6) < 0
    print('The metric bounds and the strict third Fourier coefficient margin hold.')


if __name__ == '__main__':
    main()
