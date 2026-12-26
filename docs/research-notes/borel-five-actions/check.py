"""Finite consistency checks for the paper. Python 3.10+, standard library only.

No search here can establish the infinite-space or spectral assertions.
Run without -O.
"""
from collections import defaultdict
from itertools import product, permutations

if not __debug__:
    raise SystemExit("Checks require enabled assertions.")


def finite_flow():
    """Local outflow condition on a proper region of a finite example.

    Two labelled bijections on three points. Enumerate their nonnegative
    integral arc weights up to 2. Check every possible active region E for
    which E and all destinations have positive excess. The two directed
    moves need not be inverse-closed for this purely local calculation.
    """
    X = range(3)
    tests = arrivals = loops = coincidences = 0
    for maps in product(permutations(X), repeat=2):
        for weights in product(range(3), repeat=6):
            arcs = [[] for _ in X]
            incoming = [0] * 3
            for x in X:
                for g in range(2):
                    y = maps[g][x]
                    for i in range(weights[2*x+g]):
                        arcs[x].append((g, i, y))
                        incoming[y] += 1
            positive = {x for x in X if len(arcs[x]) > incoming[x]}
            safe = [x for x in positive if all(p[x] in positive for p in maps)]
            C = max(map(len, arcs))
            for bits in range(1, 1 << len(safe)):
                E = [x for i, x in enumerate(safe) if bits >> i & 1]
                by_target = defaultdict(list)
                for x in E:
                    edges = arcs[x]
                    moves = edges + [(2, i, x) for i in range(len(edges), C+1)]
                    for slot, (g, i, y) in enumerate(moves):
                        by_target[y].append((g, i, x, slot))
                    loops += any(y == x for g, i, y in edges)
                    coincidences += maps[0][x] == maps[1][x] and len({g for g,i,y in edges}) == 2
                injection = {}
                for y, received in by_target.items():
                    assert len(received) <= C
                    assert len({(g, i) for g,i,x,slot in received}) == len(received)
                    for rank, (_, _, x, slot) in enumerate(sorted(received)):
                        injection[x, slot] = (y, rank)
                assert len(set(injection.values())) == len(injection) == len(E)*(C+1)
                arrivals += len(injection)
                tests += 1
    assert min(loops, coincidences) > 0
    print(f"Flow: {tests} active regions, {arrivals} label assignments, "
          f"{loops} sources with loops and {coincidences} with coincident moves.")


def matrix_test(sign):
    """Entries a+b*u with u^2=sign mod 3. Use u=1 when sign=1."""
    zero = (0, 0)

    def mod(a, b):
        return ((a+b) % 3, 0) if sign == 1 else (a % 3, b % 3)

    def mul(x, y):
        a, b = x
        c, d = y
        return mod(a*c+sign*b*d, a*d+b*c)

    def dot(row, col):
        terms = [mul(x, y) for x, y in zip(row, col)]
        return mod(sum(x for x, y in terms), sum(y for x, y in terms))

    def times(A, B):
        return [[dot(row, col) for col in zip(*B)] for row in A]

    def empty(A):
        return all(x == zero for row in A for x in row)

    letters = {}
    for i in (1, 2):
        for e in (1, -1):
            A = [[zero]*3 for _ in range(3)]
            A[0][0] = A[i][i] = mod(sign, 0)
            A[0][i], A[i][0] = mod(0, sign*e), mod(0, e)
            assert not empty(A)
            for a,b in permutations(range(3), 2):
                for c,d in permutations(range(3), 2):
                    assert mul(A[a][c], A[b][d]) == mul(A[a][d], A[b][c])
            letters[e*i] = A
    for i, j in product(letters, repeat=2):
        assert empty(times(letters[i], letters[j])) == (i == -j)
    print(f"Sign {sign:+d}: all four ranks and all 16 ordered letter products pass.")


def boxes():
    """Check the numerical slack for the free-word pigeonhole step."""
    from fractions import Fraction as F
    from math import log
    assert 9 * (F(6,10000) + F(1,100)) < F(1,10)
    assert log(2) - .1 > .5
    print("Pigeonhole exponents pass.")


if __name__ == "__main__":
    finite_flow()
    for sigma in (-1, 1):
        matrix_test(sigma)
    boxes()

