#!/usr/bin/env python3
"""Small-instance checker for the port-moment walk formula.

Python 3.10+, standard library only.  Vertices in the reported graph are 1..n.

    python3 routes.py --check
    python3 routes.py 2 2
    python3 routes.py 2 2 --directed
    python3 routes.py 1 2 --order 3 --literal

--literal retains exact positive integer coefficients and all three exponents
at every named port. The default keeps only feasibility and uses a quotient
of the surviving supports. Both methods can require exponential space.
"""

from argparse import ArgumentParser
from collections import defaultdict, deque
from itertools import combinations, product
import json


def moore(d, k, directed):
    """Maximum out-degree for digraphs, maximum degree for graphs."""
    if d == 0 or k == 0:
        return 1
    return 1 + d * sum((d if directed else d - 1) ** j for j in range(k))


def pairs(n, directed):
    for u in range(n):
        for v in range(n):
            if u < v or (directed and u != v):
                yield u, v


def convolve(left, right, out):
    """Sparse polynomial product accumulated in out. Drop inconsistent ports.

    The defect l*q-s*s is the sum of squared pairwise differences of
    labels used so far, hence it cannot decrease in any subsequent product.
    """
    for x, cx in left.items():
        for y, cy in right.items():
            z = []
            for (l, s, q), (a, b, c) in zip(x, y):
                l, s, q = l + a, s + b, q + c
                if l * q != s * s:
                    break
                z.append((l, s, q))
            else:
                out[tuple(z)] += cx * cy


def literal(n, d, k, directed):
    """Return the entire surviving port polynomial, including coefficients."""
    zero = ((0, 0, 0),) * (n * d)
    one = {zero: 1}
    matrix = [[{} for _ in range(n)] for _ in range(n)]
    for u in range(n):
        matrix[u][u] = one  # Waiting is the constant monomial.
        for v in range(n):
            if u == v:
                continue
            for a in range(d):
                for b in ([None] if directed else range(d)):
                    t = list(zero)
                    t[u * d + a] = (1, v + 1, (v + 1)**2)
                    if b is not None:
                        t[v * d + b] = (1, u + 1, (u + 1)**2)
                    matrix[u][v][tuple(t)] = 1

    acc = one
    for u in range(n if directed else n - 1):
        row = [{} for _ in range(n)]
        row[u] = one
        for _ in range(k):
            new = [defaultdict(int) for _ in range(n)]
            for w, poly in enumerate(row):
                if poly:
                    for v in range(n):
                        convolve(poly, matrix[w][v], new[v])
            row = new
        for v in range(n):
            if u < v or (directed and u != v):
                new_acc = defaultdict(int)
                convolve(acc, row[v], new_acc)
                acc = new_acc
                if not acc:
                    return {}
    return dict(acc)


def decode(term, n, d):
    """Decode s/l at each used port. Repeated neighbors give just one arc."""
    rows = [0] * n
    for p, (l, s, q) in enumerate(term):
        if l:
            assert s % l == 0 and l * q == s * s
            neighbor = s // l
            assert 1 <= neighbor <= n and neighbor != p // d + 1
            rows[p // d] |= 1 << (neighbor - 1)
    return tuple(rows)


def extend(x, y, d):
    rows = []
    for a, b in zip(x, y):
        union = a | b
        if union.bit_count() > d:
            return None
        rows.append(union)
    return tuple(rows)


def too_many_collisions(rows, directed, allowance):
    """For k=2 each repeated endpoint wastes one of the Moore bound slots.

    Examine walks of length 0, 1, or 2 from each vertex, excluding immediate
    backtracks only for undirected graphs. Adding edges cannot recover slots
    already wasted. This test is optional and independent of port pruning.
    """
    for u, first in enumerate(rows):
        remaining = allowance
        seen = first | (1 << u)
        while first:
            bit = first & -first
            first ^= bit
            second = rows[bit.bit_length() - 1]
            if not directed:
                second &= ~(1 << u)
            remaining -= (seen & second).bit_count()
            if remaining < 0:
                return True
            seen |= second
    return False


def projected(n, d, k, directed):
    """Compute feasibility by sparse convolution of projected supports.

    Forget coefficients, erase multiplicity on a port, and identify equal
    destinations in each row. At a product, a union with at most d distinct
    destinations per row lifts by assigning a different port to each and
    consistently replacing the port choices in both factors. Conversely
    every surviving port term projects to such a union. Only supports are
    preserved. No witness count is inferred from the size of this set.
    """
    zero = (0,) * n
    allowance = moore(d, k, directed) - n
    edges = [[zero for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                row = list(zero)
                row[u] = 1 << v
                if not directed:
                    row[v] = 1 << u
                edges[u][v] = tuple(row)

    acc = {zero}
    for u in range(n if directed else n - 1):
        row = [set() for _ in range(n)]
        row[u].add(zero)
        for _ in range(k):
            new = [set() for _ in range(n)]
            for w, support in enumerate(row):
                for v in range(n):
                    for x in support:
                        z = extend(x, edges[w][v], d)
                        if z is not None:
                            new[v].add(z)
            row = new
        for v in range(n):
            if u < v or (directed and u != v):
                new_acc = set()
                for x in acc:
                    for y in row[v]:
                        z = extend(x, y, d)
                        if z is None or z in new_acc:
                            continue
                        if k == 2 and too_many_collisions(z, directed, allowance):
                            continue
                        new_acc.add(z)
                acc = new_acc
                if not acc:
                    return set()
    return acc


def valid(rows, d, k, directed):
    """Independent breadth-first distance and degree checks."""
    n = len(rows)
    if any(r.bit_count() > d or r >> n or (r >> u) & 1
           for u, r in enumerate(rows)):
        return False
    if not directed and any((rows[u] >> v) & 1 != (rows[v] >> u) & 1
                            for u, v in combinations(range(n), 2)):
        return False
    for start in range(n):
        dist = {start: 0}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            if dist[u] < k:
                for v in range(n):
                    if (rows[u] >> v) & 1 and v not in dist:
                        dist[v] = dist[u] + 1
                        queue.append(v)
        if len(dist) < n:
            return False
    return True


def brute(n, d, k, directed):
    """Enumerate every graph on this labeled vertex set, ignoring port data."""
    links = list(pairs(n, directed))
    for bits in product((0, 1), repeat=len(links)):
        rows = [0] * n
        for bit, (u, v) in zip(bits, links):
            if bit:
                rows[u] |= 1 << v
                if not directed:
                    rows[v] |= 1 << u
        if valid(rows, d, k, directed):
            yield tuple(rows)


def check():
    # Include n above the bound in individual feasibility checks, so that
    # failures test the product rather than a preliminary Moore-bound test.
    tested = failed = exact = 0
    for directed in (False, True):
        for n, d, k in product(range(1, 5), range(3), range(3)):
            expected = set(brute(n, d, k, directed))
            actual = projected(n, d, k, directed)
            case = n, d, k, directed
            assert actual == expected, case
            tested += 1
            failed += not actual
            if n < 4 or d < 2:
                terms = literal(n, d, k, directed)
                assert all(coefficient > 0 for coefficient in terms.values())
                assert {decode(t, n, d) for t in terms} == expected, case
                exact += 1
    for n, d, k in [(5, 2, 2), (5, 2, 1), (6, 2, 2), (6, 2, 3)]:
        expected = set(brute(n, d, k, False))
        actual = projected(n, d, k, False)
        assert actual == expected, (n, d, k)
        tested += 1
        failed += not actual
    # One-step paths between two vertices have d^2 choices of ports
    # (one undirected edge, or the two opposing directed arcs).
    for directed in (False, True):
        for d in range(1, 5):
            assert sum(literal(2, d, 1, directed).values()) == d * d
    print(f"{tested} projected-support comparisons with brute force, "
          f"including {failed} infeasible cases.")
    print(f"{exact} literal port-support comparisons and 8 coefficient checks.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?")
    parser.add_argument("k", type=int, nargs="?")
    parser.add_argument("--order", type=int, help="test only the given order")
    parser.add_argument("--directed", action="store_true")
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        if not __debug__:
            parser.error("the checker requires assertions, run without -O")
        check()
        return
    d, k, directed = args.d, args.k, args.directed
    if d is None or k is None or min(d, k) < 0:
        parser.error("supply nonnegative integers d and k, or --check")
    if args.order is not None and args.order < 1:
        parser.error("--order must be positive")
    orders = ([args.order] if args.order else range(moore(d, k, directed), 0, -1))
    for n in orders:
        if args.literal:
            terms = literal(n, d, k, directed)
            rows = decode(min(terms), n, d) if terms else None
        else:
            graphs = projected(n, d, k, directed)
            rows = min(graphs) if graphs else None
        if rows is not None:
            assert valid(rows, d, k, directed)
            print(json.dumps({"order": n, "directed": directed,
                              "edges": [[u + 1, v + 1] for u, v in pairs(n, directed)
                                        if (rows[u] >> v) & 1]}))
            return
    print(json.dumps({"order": args.order, "feasible": False}))


if __name__ == "__main__":
    main()
