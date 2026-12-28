"""Exact local identities in the manuscript. Uses only the Python standard library.

These finite algebra checks do not certify the analysis or the strict gap.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import ceil


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def two_column_inverse():
    # Recover both longitudinal frequencies from their sum and two nonparallel axes.
    vectors = list(product(range(-1, 2), repeat=3))
    checked = 0
    for a, b in product(vectors, repeat=2):
        u, v, w = dot(a, a), dot(b, b), dot(a, b)
        det = u*v-w*w
        if det == 0:
            continue
        for s, t in product((-2, 0, 3), repeat=2):
            z = [s*x+t*y for x, y in zip(a, b)]
            assert Q(v*dot(a, z)-w*dot(b, z), det) == s
            assert Q(u*dot(b, z)-w*dot(a, z), det) == t
            checked += 1
    return checked


def grades():
    # Equation (3.4) and decomposition of the multiplier at i.
    tests = 0
    for u, v in product((-2, -1, 0, 1, 2), repeat=2):
        def cols(r):
            a = 1 if r % 2 else u
            return a*u, a*v
        for r, s in product(range(1, 14), repeat=2):
            x, y = cols(r)
            xp, yp = cols(s)
            assert x*yp-xp*y == 0
            # Coordinates dual to y for odd grades.
            assert r % 2 == 0 or y == v
            tests += 1
    for powers in product(range(4), repeat=6):
        deg = sum(j*n for j, n in enumerate(powers, 1))
        ordinary_odd = sum(powers[::2])
        refl = sum((j//2)*n for j, n in enumerate(powers, 1))
        assert (deg-ordinary_odd-2*refl) % 4 == 0
        tests += 1
    return tests


def schmidt():
    # Use rational square roots and normalize their squares to sum to one.
    tests = 0
    for size in range(1, 8):
        for seq in combinations_with_replacement(range(1, 7), size):
            s = list(reversed(seq))
            mass = dot(s, s)
            p = [Q(a*a, mass) for a in s]
            eta = p[0]
            n = ceil(2 / eta)
            p += [Q(0)]*(n+1)
            s += [0]*(n+1)
            k = next(k for k in range(n) if p[k]-p[k+1] >= eta/(2*n))
            assert Q((s[k]-s[k+1])**2, mass) >= (eta/(4*n))**2
            # The loss identity at a transposition of two Schmidt directions.
            for a, b in zip(s, s[1:]):
                assert 2*a*b+(a-b)**2 == a*a+b*b
            tests += 1
    return tests


if __name__ == "__main__":
    print("Nonparallel reconstructions:", two_column_inverse())
    print("Grade and parity identities:", grades())
    print("Schmidt spectra:", schmidt())
