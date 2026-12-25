"""Independent finite comparisons for Section 8. Only uses Python 3."""
from itertools import product, combinations

def relations(n):
    for rows in product(range(1<<n),repeat=n):
        if all(r>>i&1 and all(r|rows[j]==r for j in range(n) if r>>j&1)
               for i,r in enumerate(rows)):
            yield rows

def upsets(order):
    return [u for u in range(1<<len(order))
            if all(r|u==u for i,r in enumerate(order) if u>>i&1)]

def chains(demand, order, b, d):
    # Reachable end patterns for an alternating obstruction of d+1 points.
    cur = demand[1-b]
    for j in range(d):
        more = 0
        for x,row in enumerate(order):
            if cur>>x&1: more |= row
        cur = more & demand[(j+b)%2]
    return cur==0

def check_cubes():
    count=0
    for order in relations(3):
        U=upsets(order)
        for f in product((0,1),repeat=4):
            d=max((f[0]!=f[i])+(f[i]!=f[3]) for i in (1,2))
            realized={sum(f[((s>>i)&1)*2+((t>>i)&1)]<<i for i in range(3))
                      for s,t in product(U,repeat=2)}
            for L,K in product(range(8),repeat=2):
                actual=any(K|u==u and not(L&u) for u in realized)
                assert actual==chains((L,K),order,f[0],d)
                count+=1
    return count

def check_systems():
    count=0
    # Each instance consists of three different rules with singleton guards.
    rules=list(product(range(3),range(2),range(4)))
    for lo,hi in product(relations(2),repeat=2):
        if not all(a|b==a for a,b in zip(lo,hi)): continue
        pre=(None,lo,hi)
        values=list(product([3],upsets(lo),upsets(hi)))
        for constraints in combinations(rules,3):
            actual=any(all(not(x[p]>>a&1) or
                           any(J>>(q-1)&1 and x[q]>>a&1 for q in (1,2))
                           for p,a,J in constraints) for x in values)
            bad=[0]*3
            # Positive height at most 2^2 - 1. Add one root step.
            for _ in range(4):
                new=bad.copy()
                for p,a,J in constraints:
                    if all(bad[q]>>a&1 for q in (1,2) if J>>(q-1)&1):
                        if p==0: new[p]|=1<<a
                        else:
                            for y,r in enumerate(pre[p]):
                                if r>>a&1: new[p]|=1<<y
                bad=new
            assert actual==(bad[0]==0)
            count+=1
    return count

if __name__=='__main__':
    print('truth-table tests',check_cubes())
    print('mixed-rank systems',check_systems())
