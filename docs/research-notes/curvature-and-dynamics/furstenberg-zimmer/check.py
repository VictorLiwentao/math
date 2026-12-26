"""Exact checks for finite shadows of the skew product.
Run via python3 check.py. No third-party packages are used.
"""

from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# The vertex 4 is an off-path child of 0. Edge number 2 is missing.
edges = {0: (0, 1), 1: (1, 2), 3: (2, 3), 4: (0, 4)}
modulus = 1 << (max(edges) + 1)


def clock(t):
    x = t % modulus
    return edges.get((x & -x).bit_length() - 1)


def pullback(b, n, freq):
    k = list(freq)
    for j in reversed(range(n)):
        pair = clock(b + j)
        if pair is not None:
            v, w = pair
            k[w] += k[v]
    return tuple(k)


def forward(b, n, x):
    # The linear part of S^n. The translation contributes a scalar phase.
    y = list(x)
    for j in range(n):
        pair = clock(b + j)
        if pair is not None:
            v, w = pair
            y[v] += y[w]
    return y


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def check():
    frequencies = list(product((-1, 0, 1), repeat=5))
    duality = escapes = outside = bounds = 0
    for b in range(modulus):
        for n in (0, 1, 3, 9, 16, 31, 32, 33, 64, 95):
            images = [forward(b, n, [int(i == j) for j in range(5)])
                      for i in range(5)]
            counts = {}
            for ell, pair in edges.items():
                count = sum(clock(b+j) == pair for j in range(n))
                assert count >= n // (2 ** (ell+1))
                counts[pair] = count
                bounds += 1
            for k in frequencies:
                transformed = pullback(b, n, k)
                assert transformed == tuple(dot(k, y) for y in images)
                duality += 1
                if not any(k[:4]):
                    assert transformed == k
                    outside += 1
                for v, w in edges.values():
                    if k[v] and not any(k[:v]):
                        assert transformed[w] == k[w] + counts[v, w] * k[v]
                        escapes += 1
    print(f"{bounds} odometer bounds, {duality} exact transpose tests, "
          f"{escapes} edge formulas, {outside} off-path tests passed.")


if __name__ == "__main__":
    check()
