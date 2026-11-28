"""Exact positive-spectrum traces for rational, rank-deficient Gram examples."""
from fractions import Fraction as F
from itertools import product


def multiply(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def trace_power(a, q):
    (x, y), (z, w) = a
    if q < 0:
        det = x * w - y * z
        a = ((w / det, -y / det), (-z / det, x / det))
    res = ((1, 0), (0, 1))
    for _ in range(abs(q)):
        res = multiply(res, a)
    return res[0][0] + res[1][1]


def gram_check(rows, weights):
    p = tuple(F(x, sum(weights)) for x in weights)
    # The 2-by-2 feature covariance has the positive spectrum of the weighted Gram matrix.
    cov = tuple(tuple(sum(w * x[i] * x[j] for x, w in zip(rows, p)) for j in range(2)) for i in range(2))
    assert cov[0][0] * cov[1][1] > cov[0][1] ** 2
    sim = multiply(rows, tuple(zip(*rows)))
    d = [sum(z * w for z, w in zip(row, p)) for row in sim]
    binary = all(z in (0, 1) for row in sim for z in row)
    for q in (-7, -2, -1, 0, 2, 3, 7):
        lhs = trace_power(cov, q)
        rhs = sum(w * r ** (q - 1) for w, r in zip(p, d))
        assert lhs >= rhs if q < 1 else lhs <= rhs
        assert (lhs == rhs) == binary


if __name__ == '__main__':
    basis = [(1, 0), (0, 1)]
    directions = [*basis, (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))]
    for extra in product(directions, repeat=2):
        for weights in ((1, 1, 1, 1), (1, 2, 5, 8)):
            gram_check(basis + list(extra), weights)
    print('Verified seven integer orders on 32 weighted singular Gram examples.')
