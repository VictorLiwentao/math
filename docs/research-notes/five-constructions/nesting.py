"""Exact check of common down-step labels. kl_base.py supplies the old solver."""
from collections import defaultdict, Counter
from itertools import product
from math import prod
from sympy import Matrix, Symbol
from kl_base import bits, group, tables, typeA


def verify(word, h, show=False):
    w = [int(c)-1 for c in word]
    n = len(w)
    e, mul, down, length, kl = group(h)
    fibers = defaultdict(list)
    lower = {}
    for a in product((0, 1), repeat=n):
        x, D, z = e, 0, []
        for i, (take, s) in enumerate(zip(a, w)):
            if down(x, s):
                D |= 1 << i
            z.append(take * sum(x[s]))
            if take:
                x = mul(x, s)
        fibers[x].append((D,z))
        if length(x) == sum(a):
            sub = {e}
            for take,s in zip(a,w):
                if take:
                    sub |= {mul(y,s) for y in sub}
            lower[x] = sub
    v = x
    assert length(v) == n and set(fibers) == lower[v]
    T, _, _ = tables(w,h)
    selected = defaultdict(set)
    count = Counter()
    total = Counter(words=1, fibers=len(fibers), masks=2**n)
    for x,F in fibers.items():
        def ev(B):
            return Matrix([prod(z[i] for i in bits(B)) for _,z in F])
        Dlist = [D for D,z in F]
        assert len(set(Dlist)) == len(F)
        for d in range(n+1):
            low = [ev(D) for D in Dlist if D.bit_count() < d]
            all_d = [D for D in reversed(range(1 << n)) if D.bit_count() == d]
            raw = [ev(D) for D in all_d]
            mid = []
            for D in Dlist:
                if D.bit_count() != d:
                    continue
                col = Matrix.zeros(len(F),1)
                for B, terms in T[D].items():
                    col += ev(B)*sum(c*Symbol(f't{j}') for j,c in terms.items())
                mid.append(col)
            def labels(prefix):
                piv = Matrix.hstack(*prefix,*raw).to_DM().rref()[1]
                return {all_d[j-len(prefix)] for j in piv if j >= len(prefix)}
            assert labels(low) == {D for D in Dlist if D.bit_count() == d},(word,d)
            kept = labels(low+mid)
            assert kept <= set(Dlist)
            selected[x] |= kept
            if kept:
                count[x,n-length(x)-2*d] = len(kept)
    assert count == kl(v)
    ideals = defaultdict(set)
    for y in fibers:
        for D in selected[y]:
            ideals[D].add(y)
        for x in lower[y]-{y}:
            assert selected[y] <= selected[x]
            total['comparisons'] += 1
            total['strict'] += int(selected[y] < selected[x])
    total['kept'] = sum(map(len,selected.values()))
    if show:
        print(word,[(tuple(i+1 for i in bits(D)),len(S)) for D,S in sorted(ideals.items())])
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    h = typeA(3)
    e, mul, down, _, _ = group(h)
    def words(x,w):
        yield verify(w,h,w in ('12321','2132'))
        for s in range(3):
            if not down(x,s):
                yield from words(mul(x,s),w+str(s+1))
    print('S4',dict(sum(words(e,''),Counter())))
    extra = [('12121',((-2,2),(2,-2))), ('12312',((-2,1,1),(1,-2,1),(1,1,-2))),
             ('121321',((-2,2,1),(2,-2,1),(1,1,-2))),
             ('121321',((-2,2,2),(2,-2,2),(2,2,-2))),
             ('234123',typeA(4))]
    print('other',dict(sum((verify(w,h,True) for w,h in extra),Counter())))
