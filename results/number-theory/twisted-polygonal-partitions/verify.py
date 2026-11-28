"""Check the finite gcd construction and its local obstructions."""
from functools import reduce
from math import gcd, isqrt


def polygon(m, k):
    return k + (m - 2) * k * (k - 1) // 2


def predicted(m, p):
    if p == 3 and m % 9 == 4:
        return 9
    if ((p == 3 and m % 3 == 1) or (p == 5 and m % 5 == 2)
            or (p == 7 and m % 7 == 4)):
        return p
    return 1


def check(m, p):
    squares = {i * i % p for i in range(1, p)}
    positive = [u for u in range(1, 2 * p + 1) if u % p in squares]
    negative = [v for v in range(1, 2 * p + 1) if v % p and v % p not in squares]
    blocks = [polygon(m, p), polygon(m, 2 * p)]
    blocks.extend(u * polygon(m, u) + v * polygon(m, v)
                  for u in positive for v in negative)
    d = predicted(m, p)
    assert reduce(gcd, blocks) == d
    if d > 1:
        for k in range(1, 2 * d + 1):
            signed = 0 if not k % p else (1 if k % p in squares else -1) * pow(k, -1, d)
            assert (polygon(m, k) - signed) % d == 0


if __name__ == '__main__':
    count = 0
    for p in range(3, 44, 2):
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        for m in range(3, 101):
            check(m, p)
            count += 1
    print(f'All {count} polygon and prime pairs agree with the classification.')
