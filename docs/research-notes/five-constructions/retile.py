"""Integral retiling certificates. A separate small exact search uses only flags."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from board_base import g, tables, flags, order, partitions

def bump(a, b, c):
    for i, v in b.items():
        a[i] = a.get(i, 0) + c*v
        if not a[i]:
            del a[i]

def certify(tiles, n):
    piv = {}
    L = max(1,3*n)**len(tiles)
    for i,t in enumerate(tiles):
        b = dict(t)
        c = {i:Fraction(1)}
        while b:
            u = min(b)
            if u not in piv:
                h = b[u]
                piv[u] = ({k:Fraction(v,h) for k,v in b.items()},
                          {k:v/h for k,v in c.items()})
                break
            h = -b[u]
            bump(b,piv[u][0],h)
            bump(c,piv[u][1],h)
        else:
            m = lcm(*(v.denominator for v in c.values()))
            a = {j:int(m*v) for j,v in c.items()}
            assert a[i] == m and max(map(abs,a.values())) <= L
            # Strip unchanged copies to obtain a smaller test box.
            B = max([m]+[a[j] for j in a if j<i])
            supply = Counter()
            for s in tiles[:i]:
                supply.update({k:B*v for k,v in s.items()})
            supply.update({k:m*v for k,v in t.items()})
            rebuilt = Counter()
            for j in range(i):
                count = B-a.get(j,0)
                assert 0 <= count <= 2*L
                rebuilt.update({k:count*v for k,v in tiles[j].items()})
            assert supply == rebuilt
            yield i,m,B

def direct(tiles,i,limit=3):
    # Literal multiset packing with at most 'limit' baseline copies.
    from functools import cache
    kinds = sorted(set().union(*(set(t) for t in tiles[:i+1])))
    cards = [tuple(t[k] for k in kinds) for t in tiles[:i+1]]
    @cache
    def can(box):
        if not any(box):
            return True
        k = next(k for k,x in enumerate(box) if x)
        for card in cards[:i]:
            if card[k] and all(y<=x for x,y in zip(box,card)):
                if can(tuple(x-y for x,y in zip(box,card))):
                    return True
        return False
    for m in range(1,limit+1):
        box = tuple(limit*sum(c[k] for c in cards[:i])+m*cards[i][k] for k in range(len(kinds)))
        if can(box):
            return True
    return False

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for n in range(7):
        shapes = [s for s in partitions(n) if n < 6 or len(s)<=3]
        cases=boards=ok=brute=0
        maxm=maxb=0
        for a,b,c in product(shapes,repeat=3):
            ts=sorted(tables(a,b,c),key=order)
            tiles = [flags(t,(0,1,2)) for t in ts]
            out = list(certify(tiles,n))
            assert len(out)==g(a,b,c),(a,b,c)
            cases+=1
            boards+=len(ts)
            ok+=len(out)
            for i,m,B in out:
                maxm=max(m,maxm)
                maxb=max(B,maxb)
            if n<=3:
                assert all(B<=3 for i,m,B in out)
                for i in range(len(ts)):
                    assert direct(tiles,i)==any(r==i for r,m,B in out)
                    brute+=1
            if a==b==c==(2,1):
                print('staircase',out)
        print(n,'triples',cases,'boards',boards,'accepted',ok,'max m,B',maxm,maxb,'direct packing tests',brute,flush=True)
