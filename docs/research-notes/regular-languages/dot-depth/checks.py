"""Exhaustive sanity checks on selected finite powerset monoids. Python 3."""
from itertools import product
from functools import lru_cache

def check(name, M, op):
    n = len(M)
    table = [[M.index(op(a,b)) for b in M] for a in M]
    assert all(table[table[i][j]][k] == table[i][table[j][k]]
               for i,j,k in product(range(n),repeat=3))
    U = range(1<<n)
    sets = [tuple(i for i in range(n) if e>>i&1) for e in U]
    @lru_cache(None)
    def mul(a,b):
        z = 0
        for i in sets[a]:
            for j in sets[b]:
                z |= 1<<table[i][j]
        return z
    idem = [a for a in U if mul(a,a)==a]
    for e in idem:
        # Every element lies in E d E for some idempotent d in E.
        sub = sum(1<<i for i in sets[e] if table[i][i]==i)
        assert mul(mul(e,sub),e)==e
    pairs = 0
    for e,p in product(idem,repeat=2):
        if e|p != p: continue
        f = mul(mul(e,p),e)
        assert e|f == f and f|p == p and mul(e,f)==mul(f,e)==f
        if e==f: continue
        pairs += 1
        # No way back to E in the two-sided ideal order.
        assert all(mul(t,y)!=e for t in {mul(x,f) for x in U} for y in U)
    print(f"{name}   idempotent subsets {len(idem)}   strict enlargements {pairs}")

check('T2',list(product(range(2),repeat=2)),lambda a,b:tuple(b[i] for i in a))
check('C6',list(range(6)),lambda a,b:(a+b)%6)
check('B2+1', ['1','0',*product(range(2),repeat=2)],
      lambda a,b:b if a=='1' else a if b=='1' else
      '0' if '0' in (a,b) or a[1]!=b[0] else (a[0],b[1]))
check('subsets of 3',list(range(8)),lambda a,b:a|b)
