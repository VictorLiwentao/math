"""Check the edge counts in Lemma 3.1 for all short routings on small trees.
Usage: python3 check.py (standard library, Python 3.10+).
"""
from itertools import product
from heapq import heapify, heappop, heappush
from collections import deque

if not __debug__:
    raise SystemExit("Please enable assertions")


def prufer(n, word):
    deg = [1]*n
    adj = [[] for _ in deg]
    for v in word:
        deg[v] += 1
    leaves = [v for v in range(n) if deg[v] == 1]
    heapify(leaves)
    for v in word:
        w = heappop(leaves)
        adj[w].append(v)
        adj[v].append(w)
        deg[v] -= 1
        if deg[v] == 1:
            heappush(leaves,v)
    v,w = leaves
    adj[v].append(w)
    adj[w].append(v)
    return adj


def routes(adj, v):
    paths = {v:[v]}
    q = deque([v])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in paths:
                paths[w] = paths[u] + [w]
                q.append(w)
    return paths


def check(adj):
    # Arbitrary token sets including collisions, with capacity equal
    # to the maximum actual destination multiplicity. A finite whole-tree
    # compression would be impossible, so test the exact local identities.
    vs = range(len(adj))
    p = [routes(adj,v) for v in vs]
    d = [[len(p[v][w])-1 for w in vs] for v in vs]
    diam = max(map(max,d))
    edges = [(v,w) for v in vs for w in adj[v]]
    patterns = tests = 0
    for dst in product(vs, repeat=len(adj)):
        paths = [p[v][w] for v,w in enumerate(dst)]
        R = max(map(len,paths))-1
        capacity = max(dst.count(v) for v in vs)
        H = [{e:0 for e in edges} for r in range(diam+1)]
        for route in paths:
            t = route[-1]
            for v,w in zip(route,route[1:]):
                for r in range(d[v][t],diam+1):
                    H[r][v,w] += 1
                for r in range(d[w][t],diam+1):
                    H[r][w,v] -= 1
        for v,w in edges:
            assert H[0][v,w] <= 0
            for r in range(1,diam+1):
                assert H[r-1][w,v] + H[r][v,w] <= 0
                assert H[r][w,v] + H[r][v,w] <= 0
                tests += 2
        for v in vs:
            for r,h in enumerate(H):
                total = sum(h[v,w] for w in adj[v])
                assert total == int(d[v][dst[v]] <= r) - dst.count(v)
                assert total >= -capacity
                if r >= R:
                    assert total == 1 - dst.count(v)
        patterns += 1
    return patterns,tests


if __name__ == '__main__':
    trees = patterns = tests = 0
    for n in range(2,6):
        for word in product(range(n), repeat=n-2):
            a,b = check(prufer(n,word))
            patterns += a
            tests += b
            trees += 1
    print(trees, "labelled trees,", patterns, "routings,", tests, "radius inequalities")



def check_relations():
    """Test the shared nonnegative vector in Section 4 and both rewrites."""
    # Rows are a relation's left and right counts for ONE coordinate.
    # Nonnegativity and identities in Section 4 are coordinatewise.
    endpoints = range(-2,3)
    intervals = [(a,b) for a,b in product(endpoints, repeat=2) if a <= b]
    triples = set()
    count = 0
    for (a,b),(c,d) in product(intervals, repeat=2):
        if max(a,c) > min(b,d):
            continue
        for z in range(a,b+1):
            for y in range(max(a,c),min(b,d)+1):
                assert a <= min(z,y) <= max(z,y) <= b
                count += 1
                # a = left maximum, -b = right maximum. Compress
                # equivalent tests by recording their common reserve.
                for l,r in product(range(3), repeat=2):
                    slack = min(z,y)*l - max(z,y)*r
                    lower = a*l - b*r
                    take = max(0,z-y)*l + max(0,y-z)*r
                    give = max(0,y-z)*l + max(0,z-y)*r
                    assert slack >= lower
                    assert slack + take == z*(l-r)
                    assert slack + give == y*(l-r)
                    triples.add((lower,slack,take,give,z*(l-r),y*(l-r)))
    pairs = 0
    for p,q in product(triples, repeat=2):
        low,slack,take,give,before,after = (i+j for i,j in zip(p,q))
        v = max(0,-low)
        assert v + slack >= 0
        assert v + before - take == v + slack == v + after - give
        pairs += 1
    print(count, 'interval transitions and', pairs, 'two-relation balances')


if __name__ == '__main__':
    check_relations()
