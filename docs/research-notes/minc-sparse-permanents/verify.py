"""Exact certificates and independent examples for the sparse permanent note."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for first in range(minimum, n + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


@cache
def block_coefficient(s, h):
    """Coefficients of z in [v^h] 2^(s-1) R_s(z,v), in ascending order."""
    result = [0] * (s + 1)
    for k in range(h, s // 2 + 1):
        prefactor = comb(s, 2 * k) * comb(k, h)
        for a in range(s - 2 * k + 1):
            for b in range(k - h + 1):
                result[2 * h + a + b] += (
                    prefactor * comb(s - 2 * k, a) * comb(k - h, b) * 2**b
                )
    return result


def normalized(r):
    """Return (n!)^2 times the normalized subpermanents."""
    n = len(r) - 1
    return [
        x * n**j * factorial(j) * factorial(n - j)**2
        for j, x in enumerate(r)
    ]


def small_half_interval():
    checked = 0
    for n in range(2, 10):
        for sizes in partitions(n):
            for exponents in product(*(range(s // 2 + 1) for s in sizes)):
                r = [1]
                for s, h in zip(sizes, exponents):
                    r = multiply(r, block_coefficient(s, h))
                q = normalized(r)
                for ell in range(n + 1):
                    chord = 2**ell * ((2*n - ell) * q[0] + ell * q[n])
                    curve = 2*n * sum(comb(ell, j) * q[j] for j in range(ell + 1))
                    if curve > chord:
                        raise ArithmeticError((sizes, exponents, ell))
                    checked += 1
    return checked


def cycle_counts(n):
    # Unweighted j-matchings on the cycle of length 2n (n >= 2).
    return [
        (2*n * comb(2*n - j, j)) // (2*n - j)
        for j in range(n + 1)
    ]


def middle_half_interval():
    checked = 0
    for n in range(10, 128):
        q = normalized([m * 2**(n-j) for j, m in enumerate(cycle_counts(n))])
        for ell in range(n + 1):
            truncated_curve = 2*n * sum(comb(ell, j) * q[j] for j in range(2, ell + 1))
            chord = 2**ell * ell * (q[n] - q[0])
            if truncated_curve > chord:
                raise ArithmeticError((n, ell))
            checked += 1
    return checked


def direct_matchings(sizes, weights, denominator):
    """Count weighted matchings by exposing rows, with no cycle-polynomial formula."""
    n = sum(sizes)
    states = {0: 1}
    start = 0
    for size, weight in zip(sizes, weights):
        for row in range(size):
            if size == 1:
                edges = [(start, denominator)]
            else:
                edges = [(start + row, weight),
                         (start + (row + 1) % size, denominator - weight)]
            following = states.copy()
            for mask, count in states.items():
                for col, value in edges:
                    bit = 1 << col
                    if not mask & bit:
                        following[mask | bit] = following.get(mask | bit, 0) + count * value
            states = following
        start += size
    r = [0] * (n + 1)
    for mask, count in states.items():
        r[mask.bit_count()] += count
    return r


def check_ratio_examples():
    matrices = 0
    denominator = 6
    for n in range(2, 9):
        for sizes in partitions(n):
            choices = [(6,) if s == 1 else (1, 2, 3) for s in sizes]
            for weights in product(*choices):
                r = direct_matchings(sizes, weights, denominator)
                for j in range(n):
                    left = (j + 1) * (2*n-j-1) * r[j+1]
                    right = denominator * (n-j) * (2*n-2*j-1) * r[j]
                    if left < right or (sizes == (n,) and weights == (3,) and left != right):
                        raise ArithmeticError((n, sizes, weights, j))
                matrices += 1
    return matrices


def endpoint_examples():
    # Exact signs of (chord - curve) for the single balanced cycle.
    for n in (128, 256):
        q = normalized([m * 2**(n-j) for j, m in enumerate(cycle_counts(n))])
        for c, sign in ((5, -1), (7, 1)):
            delta = Fraction(c, n*n)
            chord = (1-delta)*q[n] + delta*q[0]
            curve = sum(comb(n,j)*(1-delta)**j*delta**(n-j)*q[j] for j in range(n+1))
            if sign * (chord - curve) <= 0:
                raise ArithmeticError((n, c))
    return 4


if __name__ == "__main__":
    print("Exact coefficient comparisons, orders 2 through 9:", small_half_interval())
    print("Exact coefficient comparisons, orders 10 through 127:", middle_half_interval())
    print("Weighted matrices checked by independent matching enumeration:", check_ratio_examples())
    print("Exact endpoint sign checks:", endpoint_examples())
