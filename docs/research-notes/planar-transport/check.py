"""Test the telescoping map and dipole costs of Lemma 5 with exact arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial


def test(X):
    # Points on the line, with exact breakpoints for beta in [1,2].
    n = len(X)
    m = (n-1).bit_length()
    scales = [F(2)**k for k in range(-2, X[-1].bit_length()+1)]
    net = {}
    centers = []
    for r in reversed(scales):
        for x in X:
            if all(abs(x-y)>=r for y in centers):
                centers.append(x)
        net[r] = tuple(centers)
    assert len(net[scales[-1]]) == 1 and set(net[scales[0]]) == set(X)
    breaks = sorted({F(1), F(2)} | {abs(x-y)/r for x,y in combinations(X,2)
                                    for r in scales if r<abs(x-y)<2*r})
    cost = Counter()
    samples = 0
    for lo,hi in zip(breaks,breaks[1:]):
        beta = (lo+hi)/2
        w = (hi-lo)/(factorial(n)*m)
        for order in permutations(X):
            proj = {}
            for s in scales:
                for x in X:
                    v = next(p for p in order if abs(p-x)<=beta*s)
                    proj[s,x] = min(net[s],key=lambda c: (abs(v-c),c))
                    assert abs(x-proj[s,x]) <= 3*s
            for j in range(m):
                samples += 1
                active = [s for i,s in enumerate(scales) if i % m == j]
                # Pad with one identity level below and one constant level above.
                for x in X:
                    proj[active[0]/2**m,x] = x
                    proj[active[-1]*2**m,x] = net[scales[-1]][0]
                for x,y in combinations(X,2):
                    t = y-x
                    total = 0
                    delta = Counter()
                    for R in active+[active[-1]*2**m]:
                        r = R/2**m
                        u,v = proj[R,x],proj[R,y]
                        a,b = proj[r,x],proj[r,y]
                        delta[a] += 1
                        delta[b] -= 1
                        delta[u] -= 1
                        delta[v] += 1
                        z = abs(a-u)+abs(b-v) if u!=v else abs(a-b)
                        bound = 12*R*(u!=v)+7*r*(a!=b)+7*t*(r<t<=R)+12*R*(R<t)
                        assert z <= bound
                        total += z
                    assert {q:k for q,k in delta.items() if k} == {x:1,y:-1}
                    assert total >= t
                    cost[x,y] += w*total/t
    print(X, samples, "weighted cases. Maximum expected stretch", max(cost.values()))


if __name__=="__main__":
    for X in [(0,1,4),(0,2,3,129),(0,1,5,8,17)]:
        test(X)
