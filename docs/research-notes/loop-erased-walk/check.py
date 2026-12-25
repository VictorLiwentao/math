"""Exact small-graph checks for the suffix comparison.

The independent reference computation uses the absorbing Markov chain of
loop-erasure stacks.  It has no determinant or last-visit assumption.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import prod


def linear_solve(matrix, rhs):
    rows = [list(row) + [b] for row, b in zip(matrix, rhs)]
    for i in range(len(rows)):
        pivot = next(k for k in range(i, len(rows)) if rows[k][i])
        rows[pivot], rows[i] = rows[i], rows[pivot]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def all_subsets(xs):
    for k in range(len(xs) + 1):
        yield from (frozenset(a) for a in combinations(xs, k))


def run(P):
    n = len(P)
    full = frozenset(range(n))
    outside = n

    @lru_cache(None)
    def green(domain, a, b):
        vertices = sorted(domain)
        matrix = [[F(x == y) - P[x][y] for y in vertices] for x in vertices]
        values = linear_solve(matrix, [F(x == b) for x in vertices])
        return values[vertices.index(a)]

    def loop_weight(domain, path):
        weight = F(1)
        for v in path:
            weight *= green(domain, v, v)
            domain = domain - {v}
        return weight

    exact = bounds = 0
    for y in range(n):
        for domain in all_subsets(full):
            if y not in domain or len(domain) < 2:
                continue

            # A path may hit "outside" (success) or the forbidden sites
            # full - domain (failure).  The stack is chronological erasure.
            stacks = [(y,) + tail for k in range(len(domain))
                      for tail in permutations(domain - {y}, k)]
            indices = {stack: i for i, stack in enumerate(stacks)}
            matrix = [[F(i == j) for j in range(len(stacks))]
                      for i in range(len(stacks))]
            for i, stack in enumerate(stacks):
                for v in domain:
                    new = stack[:stack.index(v)+1] if v in stack else stack + (v,)
                    matrix[indices[new]][i] -= P[stack[-1]][v]
            visits = linear_solve(matrix, [F(i == 0) for i in range(len(stacks))])
            law = {s: visits[i] * P[s[-1]][outside] for i, s in enumerate(stacks)}
            successful = sum(law.values())
            assert successful == sum(green(domain, y, v)*P[v][outside] for v in domain)
            law = {s: value / successful for s, value in law.items()}

            for inner in all_subsets(domain):
                if y not in inner:
                    continue
                families = {}
                for stack, probability in law.items():
                    last = max(i for i, v in enumerate(stack) if v in inner)
                    families.setdefault(stack[last:], []).append((stack[:last+1], probability))
                for suffix, paths in families.items():
                    w = suffix[0]
                    slit = domain - set(suffix[1:])
                    q = prod(P[u][v] for u, v in zip(suffix, suffix[1:] + (outside,)))
                    factor = q*loop_weight(domain, suffix)/successful
                    target = factor*green(slit, y, w)/green(slit, w, w)
                    assert sum(v for _, v in paths) == target
                    exact += 1
                    for tube in all_subsets(slit):
                        if {y, w} <= tube:
                            lo = factor*green(tube, y, w)/green(tube, w, w)
                            true = sum(v for prefix, v in paths if set(prefix) <= tube)
                            assert lo <= true <= target
                            bounds += 1
    return exact, bounds


if __name__ == '__main__':
    total = [0, 0]
    for w in (
        [[0,1,1,1,1], [1,0,1,1,2], [1,1,0,1,3], [1,1,1,0,1]],
        [[0,1,0,3,1], [1,0,1,0,1], [0,1,0,2,1], [3,0,2,0,2]],
        [[1,2,3,4,1], [2,1,4,3,2], [3,4,1,2,3], [4,3,2,1,1]],
    ):
        pair = run([[F(q, sum(row)) for q in row] for row in w])
        total = [a + b for a, b in zip(total, pair)]
    print(f"{total[0]} suffix identities and {total[1]} restrictions passed")


def margins():
    # Finite numerical margins in Section 2. All values are exact.
    a, b = F(2, 5), F(3, 5)
    assert a/6 - b/27 > F(4, 100)
    assert a*32 - b/(F(1, 2)-F(1, 32)) > 2
    assert a/(F(9, 10)+F(1, 32)) - b/(4-F(1, 32)) > F(1, 5)
    assert 2*F(1, 5)*F(1, 32)**3 > F(1, 10**6)
    # Cauchy-Schwarz and truncation at small capacity
    assert F(1, 10**6)**2 / (4*10**8) > F(1, 10**21)
    assert F(1, 10**21) - 4*F(1, 10**25) > F(1, 10**24)
    c = F(1, 10**40)
    assert (F(1, 10**24)-32*256*c)/100 > F(1, 10**32)
    assert F(4, 100)*c/100 >= F(1, 10**44)
    # .99^100 < 1/2 pays for the scale ratio and the required tail
    assert F(99, 100)**100 < F(1, 2)
    assert 4*16*2**96 < 2**(10**5//100)
    # Unit exit cap, with slack for lattice overshoot
    t = F(1, 16)
    assert t + (3*t*t-1)/8 < -F(1, 32)
    assert F(1, 65) > F(1, 100)
    print('Numerical margins for the near-miss estimate passed')


if __name__ == '__main__':
    margins()
