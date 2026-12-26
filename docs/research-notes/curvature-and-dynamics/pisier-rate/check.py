"""Exact finite checks for the disjoint-support and changing-root estimates.

The general argument is in paper.tex. Run with Python 3.10+ without -O.
"""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def paths(graph, start):
    found = {start: [start]}
    todo = deque([start])
    while todo:
        v = todo.popleft()
        for w in graph[v]:
            if w not in found:
                found[w] = found[v] + [w]
                todo.append(w)
    return found


def columns(support, path, largest, base, n):
    # Sparse integer columns for base**n * K_S, r=1/base.
    adj = {v: set() for v in support}
    for v, w in combinations(support, 2):
        route = path[v][w]
        if len(route) <= 4:             # L=3
            for a, b in zip(route, route[1:]):
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
    answer = {}
    for v in support:
        routes = paths(adj, v)
        root = (max if largest else min)(routes)
        answer[v] = {(w, j): base**(n-j) for j, w in enumerate(routes[root])}
    return answer


def inner(u, v):
    return sum(x*v.get(a, 0) for a, x in u.items())


def positive_definite(matrix):
    # Fraction-free symmetric elimination, exact Sylvester test.
    d = 1
    for i, row in enumerate(matrix):
        p = row[i]
        assert p > 0
        for j in range(i + 1, len(row)):
            for k in range(i + 1, len(row)):
                t = p*matrix[j][k] - matrix[j][i]*row[k]
                assert t % d == 0
                matrix[j][k] = t // d
        d = p


def verify(parents, base):
    n = len(parents)+1
    r = F(1, base)
    assert n*r**3 / (1-r**2) <= r**2
    graph = {v: set() for v in range(n)}
    for v, w in enumerate(parents, 1):
        graph[v].add(w)
        graph[w].add(v)
    path = [paths(graph, v) for v in graph]
    supports = [s for i in range(1, n+1) for s in combinations(graph, i)]
    maps = {(s, root): columns(s, path, root, base, n)
            for s in supports for root in (False, True)}
    checked, stars = 0, 0
    for (s, root), old in maps.items():
        gram = [[inner(old[v], old[w]) for w in s] for v in s]
        # The dual norm of every star is at most 1+1/r, before weighting.
        for center in graph:
            star = [base**n * (v in graph[center]) for v in s]
            positive_definite([[(1+base)**2*x - star[i]*star[j]
                                for j,x in enumerate(row)]
                               for i,row in enumerate(gram)])
            stars += 1
        for (u, root2), new in maps.items():
            if not set(s).issubset(u):
                continue
            diffs = [{t: old[v].get(t,0) - new[v].get(t,0)
                      for t in old[v].keys() | new[v].keys()} for v in s]
            positive_definite([[25*x - base**2*inner(diffs[i], diffs[j])
                                for j,x in enumerate(row)]
                               for i,row in enumerate(gram)])
            checked += 1
    return checked, stars


if __name__ == "__main__":
    trees = [(0,1,2,3,4,5), (0,0,0,0,0,0),
             (0,0,1,1,2,2), (0,1,2,3,3,3)]
    tests = [verify(t, b) for t,b in product(trees, (16,32))]
    print("nested-support Gram tests:", sum(z[0] for z in tests))
    print("star-functional Gram tests:", sum(z[1] for z in tests))

