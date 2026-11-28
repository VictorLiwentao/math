"""Exact finite certificates for the triangular Graham partition theorem."""
from fractions import Fraction
from functools import cache
from math import isqrt, lcm


def triangle(k):
    return k * (k + 1) // 2


def possible_weights(budget, cap):
    """Bit n in row j means weight n with reciprocal sum j/2520."""
    unit = 2520
    rows = [0] * (budget + 1)
    rows[0] = 1
    mask = (1 << (cap + 1)) - 1
    for k in range(2, (isqrt(8 * cap + 1) - 1) // 2 + 1):
        if unit % k:
            continue
        step = unit // k
        for j in range(step, budget + 1):
            rows[j] |= (rows[j - step] << triangle(k)) & mask
    return rows[budget]


def unrestricted_at(n):
    largest = (isqrt(8 * n + 1) - 1) // 2
    unit = lcm(*range(1, largest + 1))

    @cache
    def search(k, weight, budget):
        if not weight or not budget:
            return weight == budget == 0
        cost = triangle(k)
        if cost > weight or k * cost * budget > unit * weight:
            return False
        step = unit // k
        bound = min(weight // cost, budget // step)
        return any(search(k + 1, weight - i * cost, budget - i * step)
                   for i in range(bound + 1))

    return search(1, n, unit)


def main():
    ordinary = possible_weights(2520, 6024)
    missing = [n for n in range(645, 6025) if not (ordinary >> n) & 1]
    assert missing == [680]
    indices = [24, 16, 16, 12, 4, 4, 4]  # Kim's published table
    assert sum(map(triangle, indices)) == 680
    assert sum(Fraction(1, k) for k in indices) == 1
    third = possible_weights(840, 38000)
    assert all((third >> n) & 1 for n in range(5400, 38001))
    assert not unrestricted_at(644)
    print('Verified the base intervals, the exceptional witness for 680, and the impossibility at 644.')


if __name__ == '__main__':
    main()
