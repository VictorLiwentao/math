"""Exact finite checks for the graph mixing manuscript. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from random import Random


def reversible(p):
    """The product lift in Lemma 2.2, with positive marginal masses."""
    rows = range(len(p))
    cols = range(len(p[0]))
    mu = list(map(sum, p))
    nu = list(map(sum, zip(*p)))
    states = list(product(rows, cols))
    pi = [mu[i] * nu[j] for i, j in states]
    q = [[(mu[a]*p[i][b]/mu[i] + nu[b]*p[a][j]/nu[j])/2
          for a, b in states] for i, j in states]
    assert all(sum(row) == 1 and min(row) >= 0 for row in q)
    assert all(pi[a]*q[a][b] == pi[b]*q[b][a]
               for a in range(len(q)) for b in range(len(q)))
    for r, c in states:
        # Test all pairs of coordinate indicators. By linearity this
        # checks the covariance identity for every scalar test pair.
        f = [int(i == r)-mu[r] for i, j in states]
        qf = [sum(w*z for w, z in zip(row, f)) for row in q]
        value = sum(pi[a]*qf[a] for a, (i, j) in enumerate(states) if j == c)
        assert 2*value == p[r][c]-mu[r]*nu[c]
    return q


def coupling_tests():
    count = 0
    for arr in product(range(4), repeat=6):
        if not sum(arr):
            continue
        p = [[F(t, sum(arr)) for t in block] for block in (arr[:3], arr[3:])]
        if not all(map(sum, p)) or not all(map(sum, zip(*p))):
            continue
        reversible(p)
        count += 1
    return count


def lift_test():
    """One exact regular simple lift. No asymptotic estimate is inferred."""
    q = reversible([[F(3, 8), F(1, 8)], [F(1, 8), F(3, 8)]])
    assert all(sum(row) == 1 for row in q)
    assert all(x == y for row, col in zip(q, zip(*q)) for x, y in zip(row, col))
    rng = Random(31)
    d, m = 32, 65
    vertices = list(product(range(len(q)), range(m)))
    adj = {v: set() for v in vertices}
    for i in range(len(q)):
        for j in range(i, len(q)):
            k = d*q[i][j]
            assert k.denominator == 1 and k % 2 == 0
            shifts = (rng.sample(range(m), int(k)) if i != j
                      else rng.sample(range(1, d+1), int(k/2)))
            for a in range(m):
                for s in shifts:
                    b = (a+s) % m
                    adj[i, a].add((j, b))
                    adj[j, b].add((i, a))
    for v in vertices:
        assert len(adj[v]) == d and v not in adj[v]
        assert all(v in adj[u] for u in adj[v])
        assert all(sum(u[0] == j for u in adj[v]) == d*q[v[0]][j]
                   for j in range(len(q)))
    color, stack, odd = {vertices[0]: 0}, [vertices[0]], False
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if u not in color:
                color[u] = 1-color[v]
                stack.append(u)
            elif color[u] == color[v]:
                odd = True
    assert len(color) == len(vertices) and odd
    return len(vertices)


def ordered_tests():
    """The interval majorant in Lemma 4.1, with common denominator r."""
    count = 0
    n = 4
    for r in (1, 3):
        for v in product((-r, -1, 0, 1, r) if r != 1 else (-1, 0, 1), repeat=n):
            tail = v[1:] + (0,)
            for z in product((-r, 0, r), repeat=n):
                w = [b-a for a, b in zip((0,)+z, z)]
                for l in range(n):
                    a = b = error = 0
                    for h in range(l, n):
                        a += abs(v[h]-tail[h])
                        b += abs(w[h])
                        error += (v[h]-v[l])*w[h]
                        assert abs(error) <= 2 * min(a*r, b*r, a*b)
                        # Inner product of the h-vectors, multiplied by r^2.
                        gram = min(a, r)*min(b, r) + r*max(0, min(a, b)-r)
                        assert gram == min(a*r, b*r, a*b)
                        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    print(f"Checked {coupling_tests()} finite couplings.")
    print(f"Checked a connected, nonbipartite simple lift on {lift_test()} vertices.")
    print(f"Checked {ordered_tests()} ordered interval bounds and kernels.")
