"""Exact checks for the three-weight permanent note. Run with Python 3.9+."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod


def rate(weights):
    u, v, w = sorted(weights)
    if w >= u + v:
        return Fraction(w)
    denominator = 2 * (u*v + v*w + w*u) - (u*u + v*v + w*w)
    return Fraction(4*u*v*w, denominator)


def count_terms(rows, n):
    """Expand the permanent by matching choices, keeping the color exponents."""
    counts = Counter()

    def visit(row, occupied, red, blue):
        if row == n:
            counts[red, blue, n-red-blue] += 1
            return
        for color, target in enumerate(rows[row]):
            bit = 1 << target
            if not occupied & bit:
                visit(row+1, occupied | bit, red+(color == 0), blue+(color == 1))

    visit(0, 0, 0, 0)
    return counts


def evaluate(counts, weights):
    return sum(count * prod(w**e for w, e in zip(weights, powers))
               for powers, count in counts.items())


def check_order(n):
    weights_to_test = [(1, 1, 1), (10, 11, 12), (5, 5, 6),
                       (2, 3, 9), (2, 3, 5)]
    fact = factorial(n)
    simple = 0
    sums = Counter()
    permutations_n = list(permutations(range(n)))
    identity = tuple(range(n))
    for p, q in product(permutations_n, repeat=2):
        rows = list(zip(identity, p, q))
        counts = count_terms(rows, n)
        sums.update(counts)
        if any(len(set(row)) != 3 for row in rows):
            continue
        simple += 1
        for weights in weights_to_test:
            value = evaluate(counts, weights)
            assert value >= rate(weights)**n
            assert value >= Fraction(81, 32) * Fraction(4*sum(weights), 9)**n
            if weights == (2, 3, 5):
                assert value >= 2 * 5**n + (2 * 2**4 if n == 4 else 0)
    for a in range(n+1):
        for b in range(n-a+1):
            powers = (a, b, n-a-b)
            # Empirical counts sum over (n!)^2 equally likely pairs.
            predicted = Fraction(1, fact)
            for k in powers:
                predicted *= Fraction(factorial(n-k), factorial(k))
            assert Fraction(sums[powers], fact**2) == predicted
    print(f'n={n}: exact mean identity for every coefficient, {simple} disjoint pairs verified')


def check_critical_circulants():
    for n in range(3, 16):
        # Colors in order z, x, y; z=x+y. No nontrivial root evaluation.
        rows = [(i, (i+1) % n, (i+2) % n) for i in range(n)]
        value = evaluate(count_terms(rows, n), (5, 3, 2))
        expected = 2 * 5**n + (2 * 2**n if n % 2 == 0 else 0)
        assert value == expected


def check_even_extremizers():
    from functools import lru_cache

    p = (1, 2, 3, 4, 5, 0)
    q = (2, 5, 4, 0, 1, 3)
    graph = [set(pair) for pair in zip(p, q)]
    a, b, c, d = 0, 1, 2, 5

    def color_rows():
        n = len(graph)
        predecessor_lists = [[i for i, neighbors in enumerate(graph) if j in neighbors]
                             for j in range(n)]
        assert all(len(s) == 2 for s in graph + predecessor_lists)
        assert all(i not in graph[i] for i in range(n))
        # Alternate the two colors around each bipartite incidence cycle.
        first = [None] * n
        for start in range(n):
            if first[start] is not None:
                continue
            row, column = start, min(graph[start])
            while first[row] is None:
                first[row] = column
                other_row, = (i for i in predecessor_lists[column] if i != row)
                other_column, = (j for j in graph[other_row] if j != column)
                row, column = other_row, other_column
        second = [next(j for j in graph[i] if j != first[i]) for i in range(n)]
        assert sorted(first) == sorted(second) == list(range(n))
        return [(i, first[i], second[i]) for i in range(n)]

    for n in range(6, 21, 2):
        rows = color_rows()

        @lru_cache(None)
        def permanent(mask):
            row = mask.bit_count()
            if row == n:
                return 1
            return sum(w * permanent(mask | (1 << j))
                       for j, w in zip(rows[row], (5, 3, 2)) if not mask & (1 << j))

        assert permanent(0) == 2 * 5**n
        h, k = n, n + 1
        graph[a].remove(c)
        graph[a].add(h)
        assert graph[b] == {c, d}
        graph[b] = {h, k}
        graph.extend(({c, k}, {c, d}))
        c, d = h, k
    print('Even-order attaining matrices checked by exact permanents for n=6,8,...,20.')


if __name__ == '__main__':
    check_even_extremizers()
    for n in range(3, 6):
        check_order(n)
    check_critical_circulants()
    print('Critical circulant identities verified for n=3 through 15.')
