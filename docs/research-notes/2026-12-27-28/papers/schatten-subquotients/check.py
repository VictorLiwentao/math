"""Exact combinatorial checks for the allocation and the rectangles."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil, floor, prod

def test(blocks, r):
    rows = sorted(c for u,c in blocks for _ in range(u))
    k = len(rows)
    if r <= k:
        assert max(Q(r,k) - c for c in rows) <= 0
        return
    left = r
    for i,c in enumerate(rows):
        level = Q(left,k-i)
        if level <= c:
            break
        left -= c
    ds = [min(Q(c),level) for c in rows]
    assert sum(ds)==r and min(ds)>=1
    # The r leading axes, grouped by their base lengths.
    multiplicity = Counter()
    for d,c in zip(ds,rows):
        multiplicity[d] += d
    assert multiplicity == Counter(sorted(d for d,c in zip(ds,rows) for _ in range(c))[:r])
    extra = r - sum(map(floor,ds))
    chosen = Counter()
    for u,c in blocks:
        d = min(Q(c),level)
        D = ceil(d)
        hits = Counter()
        for i in range(u):
            if i % D == 0:
                start = min(i,c-D)
                hits.update(range(start,start+D))
            m = floor(d)
            if extra and m<d:
                extra -= 1
                m += 1
            assert 0 <= start and start+m <= c
            chosen[d] += m
        assert max(hits.values()) <= 2
    assert not extra and chosen==multiplicity

def integer_best(cap, n):
    # exact independent minimization of product_i m_i^m_i, allowing zero
    dp = {0:1}
    for c in cap:
        next_dp = {}
        for t,cost in dp.items():
            for x in range(min(n-t,c)+1):
                y=cost*x**x
                if t+x not in next_dp or y<next_dp[t+x]:
                    next_dp[t+x]=y
        dp=next_dp
    return dp[n]

if __name__ == "__main__":
    trials=0
    B=[(u,c) for c in range(1,6) for u in range(1,c+1)]
    for h in range(1,4):
        for blocks in combinations_with_replacement(B,h):
            for r in range(1,1+sum(u*c for u,c in blocks)):
                test(blocks,r)
                trials+=1
    print(f"{trials} block-list/dimension pairs passed")
    counts=0
    for cap in combinations_with_replacement(range(1,7),4):
        tally=[0]*len(cap)
        for r in range(1,1+sum(cap)):
            i = min((i for i,c in enumerate(cap) if tally[i]<c),key=lambda i: tally[i])
            tally[i]+=1
            assert integer_best(cap,r)==prod(x**x for x in tally)
            counts+=1
    print(f"{counts} separate integer entropy checks passed")
