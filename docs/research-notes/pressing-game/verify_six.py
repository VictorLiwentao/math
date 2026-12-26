#!/usr/bin/env python3
"""Check pressing-sequence connectivity on every playable graph of order six.

Run with Python 3, using no third-party packages.
    python3 verify_six.py
    python3 verify_six.py --samples 170

Each symmetric binary matrix represents a bicolored graph. The diagonal is
the black indicator. Pressing label i with M_ii = 1 adds the outer product
of row i with itself, modulo two. We keep isolated zero rows in place.

Coverage. Relabel any successful order as 0,...,r-1. At step i, record
the current row of its pressed vertex. That row has zeros before i and a
one at i. The final all-zero matrix says that the original matrix is the
sum of the recorded outer products, i.e., M = U^t U over F_2 with U an
r-by-6 unit upper trapezoidal matrix. Conversely each such U gives a
playable matrix by pressing the first r vertices in order. Iterating
all the choices of the upper entries thus covers every playable graph
up to relabelling, with repetitions. Smaller graphs can be padded with
isolated white vertices.

Connectivity. Recursively try every black pivot, retaining precisely the
orders that reach zero. Two orders of length r can be joined by deleting
at most k letters and inserting at most k letters exactly when they
share a subsequence of length max(0,r-k). The connectedness test groups
orders sharing any such subsequence and takes the transitive closure.
For full permutations with subsequence length two we use the equivalent
shortcut that only an order and its reverse have no common ordered pair.

Sharpness. The explicit six-vertex graph in the draft is also constructed
directly from the edges and colors, independently of the traversal.
The larger randomized tests use a fixed seed and provide spot checks
only. A finite computation cannot prove the general assertion.
"""
import argparse
from functools import lru_cache
from itertools import combinations, product
from random import Random


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def gram(rows, n):
    matrix = [0] * n
    for row in rows:
        for i in range(n):
            if (row >> i) & 1:
                matrix[i] ^= row
    return tuple(matrix)


@lru_cache(maxsize=80000)
def successful(matrix):
    if not any(matrix):
        return (b"",)
    orders = []
    for i, row in enumerate(matrix):
        if (row >> i) & 1:
            residual = tuple(z ^ row if (z >> i) & 1 else z for z in matrix)
            head = bytes([i])
            orders.extend(head + tail for tail in successful(residual))
    return tuple(orders)


def connected(orders, n, k):
    if len(orders) <= 1:
        return True
    r = len(orders[0])
    length = max(0, r - k)
    if length == 0:
        return True
    if r == n and length == 2:
        # Any third permutation joins a pair of reversals in two moves.
        return len(orders) > 2 or orders[0] != orders[1][::-1]

    parent = list(range(len(orders)))

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    representatives = {}
    for i, order in enumerate(orders):
        for sub in combinations(order, length):
            j = representatives.setdefault(sub, i)
            if j != i:
                a, b = root(j), root(i)
                if a != b:
                    parent[max(a, b)] = min(a, b)
    return all(root(i) == 0 for i in range(len(orders)))


def check(matrix, r):
    orders = successful(matrix)
    require(bytes(range(r)) in orders, ("missing canonical order", matrix, r))
    require(all(len(o) == r for o in orders), ("length", matrix, r))
    require(connected(orders, len(matrix), 4), ("disconnected", matrix, r))
    return orders


def sharp_example():
    matrix = [0] * 6
    for i in (1, 5):
        matrix[i - 1] |= 1 << (i - 1)
    for i, j in ((1, 2), (2, 3), (3, 6), (6, 5), (5, 1), (3, 4)):
        matrix[i - 1] |= 1 << (j - 1)
        matrix[j - 1] |= 1 << (i - 1)
    matrix = tuple(matrix)
    orders = successful(matrix)
    labels = [tuple(i + 1 for i in o) for o in orders]
    require(labels == [(1, 2, 3, 4, 5, 6), (5, 6, 3, 4, 1, 2)], labels)
    first, second = orders
    lcs = max(m for m in range(7)
              if set(combinations(first, m)) & set(combinations(second, m)))
    require(lcs == 2, ("LCS", lcs))
    require(not connected(orders, 6, 3), "bound three would suffice")
    require(connected(orders, 6, 4), "bound four would not suffice")
    print("Sharp example, successful orders", labels, "LCS", lcs)
    return matrix


def exhaustive():
    sharp = sharp_example()
    total_matrices = total_orders = 0
    sharp_two_order_presentations = []
    n = 6
    print("rank  presentations  successful order occurrences")
    for r in range(n + 1):
        matrices = count = 0
        row_choices = [range(1 << i, 1 << n, 2 << i) for i in range(r)]
        for rows in product(*row_choices):
            matrix = gram(rows, n)
            orders = check(matrix, r)
            matrices += 1
            count += len(orders)
            if r == 6 and len(orders) == 2 and not connected(orders, n, 3):
                sharp_two_order_presentations.append(matrix)
        require(matrices == 1 << (r * (2*n - r - 1) // 2), (r, matrices))
        print(f"{r:4}  {matrices:13}  {count:28}", flush=True)
        total_matrices += matrices
        total_orders += count
    require(sharp_two_order_presentations == [sharp], sharp_two_order_presentations)
    require((total_matrices, total_orders) == (86561, 3418169),
            (total_matrices, total_orders))
    print("Totals", total_matrices, "presentations,", total_orders, "order occurrences")
    print("The example is the sole rank-six presentation with exactly two"
          " orders disconnected at bound three.")


def samples(count):
    rng = Random(2217)
    for n in (7, 8, 9):
        for _ in range(count):
            r = rng.randrange(max(4, n - 2), n + 1)
            rows = [(1 << i) | (rng.randrange(1 << (n-i-1)) << (i+1))
                    for i in range(r)]
            check(gram(rows, n), r)
        print("Random presentations passed at size", n, "count", count, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Verify the six-vertex pressing bound.")
    parser.add_argument("--samples", type=int, default=0,
                        help="additional random presentations per size 7, 8, 9")
    args = parser.parse_args()
    if args.samples < 0:
        parser.error("--samples must be nonnegative")
    exhaustive()
    if args.samples:
        samples(args.samples)
    print("PASS")
