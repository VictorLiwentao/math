"""Exact finite checks of the entropy encoding and the fixed-length decoder."""
from collections import Counter
from math import prod


def partitions(n, least=1):
    if n == 0:
        yield ()
    for first in range(least, n + 1):
        for tail in partitions(n - first, first):
            yield (first,) + tail


def factors(n):
    result = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] += 1
            n //= p
        p += 1
    if n > 1:
        result[n] += 1
    return result


def check(n):
    codes = Counter()
    for row in partitions(n):
        exponent = Counter()
        occurrences = Counter()
        factored = [factors(k) for k in row]
        for k, divisors in zip(row, factored):
            for p, order in divisors.items():
                exponent[p] += k * order
                occurrences[p] += order
        code = prod(k ** k for k in row)
        assert prod(p ** v for p, v in exponent.items()) == code
        codes[code] += 1
        for cutoff in (2, 3, 5):
            if (all(any(p > cutoff for p in div) for div in factored)
                    and all(total == 1 for p, total in occurrences.items() if p > cutoff)):
                assert sorted({v for p, v in exponent.items() if p > cutoff}) == list(row)
    return len(codes)


if __name__ == '__main__':
    counts = [check(n) for n in range(1, 31)]
    assert counts[:8] == [1, 2, 3, 5, 7, 11, 15, 21]
    print('Checked the exact entropy code and private-prime decoder for every partition through 30.')
