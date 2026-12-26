"""Enumerate all possible deletion chains for small labelled graphs."""
from fractions import Fraction
from itertools import combinations, permutations


def edge(x, y):
    return tuple(sorted((x, y)))


def cycles(n, L):
    out = []
    for k in range(min(n, L), 2, -1):
        for path in permutations(range(n), k):
            if path[0] == min(path) and path[1] < path[-1]:
                out.append(frozenset(edge(path[i-1], path[i]) for i in range(k)))
    return out


def distances(edges, x):
    dist = {x: 0}
    queue = [x]
    for u in queue:
        for a, b in edges:
            if u in (a, b) and (v := a + b - u) not in dist:
                dist[v] = dist[u]+1
                queue.append(v)
    return dist


def outcomes(edges, cs, prob=Fraction(1)):
    for i, c in enumerate(cs):
        if c <= edges:
            for e in sorted(c):
                yield from outcomes(edges-{e}, cs[i+1:], prob/len(c))
            return
    yield edges, prob


def test(n, E, cs):
    pairs = list(combinations(range(n), 2))
    base = [distances(E, x) for x in range(n)]
    assert all(len(a) == n for a in base)
    sums = {p: Fraction(0) for p in pairs}
    mass, count = Fraction(0), 0
    for H, p in outcomes(E, cs):
        assert H <= E and not any(c <= H for c in cs)
        ds = [distances(H, x) for x in range(n)]
        assert all(len(a) == n for a in ds)
        for x, y in pairs:
            assert ds[x][y] >= base[x][y]
            sums[x, y] += p*ds[x][y]
        mass += p
        count += 1
    assert mass == 1
    assert all(v <= 7*base[x][y] for (x, y), v in sums.items())
    return count


if __name__ == "__main__":
    graphs, instances, branches = 0, 0, 0
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        lists = [cycles(n, L) for L in range(3, max(3, n)+1)]
        for m in range(n-1, n+2):
            for es in combinations(possible, m):
                E = frozenset(es)
                if len(distances(E, 0)) < n:
                    continue
                graphs += 1
                for cs in lists:
                    branches += test(n, E, cs)
                    instances += 1
    print(f"{graphs} connected labelled graphs of order 2 to 5 and cycle rank at most two")
    print(f"{instances} graph-threshold pairs, {branches} deletion chains")
    # Three disjoint triangles joined by paths longer than twice the ball radius.
    n = 45
    E = frozenset([(i, i+1) for i in range(n-1)] + [(i, i+2) for i in (0, 21, 42)])
    assert test(n, E, cycles(n, 3)) == 27
    print("Separated triangles test passed")
