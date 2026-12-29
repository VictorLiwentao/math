"""Exact small-instance checks for the fixed-count cut formula and noise transform.

Run with Python 3.10 or later, using only the standard library.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb

zero, one = F(0), F(1)


def offers(n, masses, replace):
    out = defaultdict(F)
    for d, weight in enumerate(masses):
        if not weight:
            continue
        if replace:
            unit = F(weight, n**d)
            for names in product(range(n), repeat=d):
                out[sum(1 << i for i in set(names))] += unit
        else:
            unit = F(weight, comb(n, d))
            for mask in range(1 << n):
                if mask.bit_count() == d:
                    out[mask] += unit
    ans = {mask: weight / sum(masses) for mask, weight in out.items()}
    assert sum(ans.values()) == one
    return ans


def exhaustive(n, m, law):
    offline, greedy = zero, zero
    for rows in product(law, repeat=m):
        states, used, probability = {0}, 0, one
        for row in rows:
            probability *= law[row]
            # Keep every reachable set of occupied bins, including rejection.
            states = states | {s | (1 << j) for s in states for j in range(n)
                               if row & ~s & (1 << j)}
            free = row & ~used
            used |= free & -free
        offline += probability * max(s.bit_count() for s in states)
        greedy += probability * used.bit_count()
    return offline, greedy


def dot(c, p):
    return sum(x * y for x, y in zip(c, p))


def mix(p, r, t):
    return tuple(a + (b - a) * t for a, b in zip(p, r))


def simplex_min(cuts, m):
    """Average minimum of linear forms on the probability simplex (m <= 3)."""
    if m == 1:
        return min(c[0] for c in cuts)
    if m == 2:
        pts = {zero, one}
        for c, d in product(cuts, repeat=2):
            a, b = c[0] - d[0], c[1] - d[1]
            if a * b < 0:
                pts.add(a / (a - b))
        pts = sorted(pts)
        return sum((v-u) * min(dot(c, (1-(u+v)/2, (u+v)/2)) for c in cuts)
                   for u, v in zip(pts, pts[1:]))
    assert m == 3
    # Clip each plane's minimizing region in the uniform triangle.
    result, mass = zero, zero
    for c in cuts:
        poly = [(one, zero, zero), (zero, one, zero), (zero, zero, one)]
        for d in cuts:
            region = []
            for a, b in zip(poly, poly[1:] + poly[:1]):
                u = dot(c, a) - dot(d, a)
                v = dot(c, b) - dot(d, b)
                if u <= 0:
                    region.append(a)
                if u * v < 0:
                    region.append(mix(a, b, u/(u-v)))
            poly = region
        for j in range(1, len(poly)-1):
            a, b, d = poly[0], poly[j], poly[j+1]
            area = abs((b[0]-a[0])*(d[1]-a[1]) - (b[1]-a[1])*(d[0]-a[0]))
            mass += area
            result += area * (dot(c, a) + dot(c, b) + dot(c, d)) / 3
    assert mass == 1
    return result


def comparisons():
    count = words = 0
    for n in range(1, 5):
        for replace in (True, False):
            dmax = 4 if replace else n
            laws = ([0, 1], [0] * dmax + [1], list(range(1, dmax+2)),
                    [3] + [0] * (dmax-1) + [5])
            for weights in laws:
                law = offers(n, weights, replace)
                hit = [sum((p for mask, p in law.items() if mask >> k), zero)
                       for k in range(n+1)]
                for m in range(1, 4):
                    offline, greedy = exhaustive(n, m, law)
                    cuts = {tuple(m * (hit[k] + F(max(k-j, 0), n-j))
                                  if j < k else m * hit[k] for j in range(m))
                            for k in range(min(n, m-1)+1)}
                    assert simplex_min(cuts, m) == offline
                    dist = [one] + [zero] * n
                    for _ in range(m):
                        dist = [dist[k] * (1-hit[k]) +
                                (dist[k-1]*hit[k-1] if k else zero)
                                for k in range(n+1)]
                    assert sum(dist) == one
                    assert sum(k*p for k, p in enumerate(dist)) == greedy <= offline
                    count += 1
                    words += len(law)**m
    print(f'{count} parameter tests, {words} offer sequences: exact cut and greedy means agree')


def noise():
    tests = 0
    for n in range(1, 41):
        g = [F((j**2 + n) % 13 - 6, 7) for j in range(n)]
        v = [sum(g[:i], zero) for i in range(n+1)]
        for k in range(n+1):
            direct = sum(F(k-j, n-j)*g[j] for j in range(k))
            transformed = v[n] if k == n else sum(
                F(n-k, (n-j)*(n-j-1))*v[j+1] for j in range(k))
            assert transformed == direct
            tests += 1
    print(f'{tests} mesh evaluations: summation by parts agrees exactly')


if __name__ == '__main__':
    comparisons()
    noise()
