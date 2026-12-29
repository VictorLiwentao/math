"""Rectangle certificates for site percolation, using integer arithmetic."""
from math import comb, factorial
from functools import cache
from fractions import Fraction as F
from itertools import product

def polynomial(n, diagonal):
    # A state's zero means vacant. 1 is joined to the left edge.
    # Other positive values name the components within the explored rectangle.
    N=3*n*n
    @cache
    def step(state,b):
        mask=[i for i in range(n) if (b>>i)&1]
        parent=list(range(2*n+3))
        def find(i):
            while parent[i]!=i:
                i=parent[i]
            return i
        def join(i,j):
            i,j=find(i),find(j)
            parent[max(i,j)]=min(i,j)
        for i in mask:
            u=n+2+i
            if i and ((b>>(i-1))&1):
                join(u,u-1)
            for j in range(max(0,i-diagonal),min(n,i+diagonal+1)):
                if state[j]:
                    join(u,state[j])
        colors={1:1}
        out=[0]*n
        for i in mask:
            out[i]=colors.setdefault(find(n+2+i),len(colors)+1)
        if 1 in out:
            return tuple(out)
    # Integer polynomial encoding with a digit wider than 2^N.
    w=N+1
    dp={(1,)*n:1}
    for _ in range(3*n):
        tmp={}
        for state,number in dp.items():
            for b in range(1<<n):
                s=step(state,b)
                if s:
                    tmp[s]=tmp.get(s,0)+(number<<(w*b.bit_count()))
        dp=tmp
    code=sum(dp.values())
    res=[(code>>(k*w))&((1<<w)-1) for k in range(N+1)]
    assert all(0<=v<=comb(N,k) for k,v in enumerate(res))
    step.cache_clear()
    return res

def direct(n,diag):
    N=3*n*n
    out=[0]*(N+1)
    for s in range(1<<N):
        reach={i for i in range(n) if s>>i&1}
        stack=list(reach)
        while stack:
            t=stack.pop()
            i,j=divmod(t,n)
            for di,dj in product(range(-1,2),repeat=2):
                if not diag and di*dj:
                    continue
                a,b=i+di,j+dj
                y=a*n+b
                if 0<=a<3*n and 0<=b<n and s>>y&1 and y not in reach:
                    reach.add(y)
                    stack.append(y)
        if any(x>=N-n for x in reach):
            out[s.bit_count()]+=1
    return out

def lower(c):
    N=len(c)-1
    one=sum(F(v,(N+1)*comb(N,k)) for k,v in enumerate(c))
    two=sum(F(x*y,(2*N+1)*comb(2*N,i+j))
            for i,x in enumerate(c) for j,y in enumerate(c))
    return 25*two-24*one

def wins(c,k,m):
    N=len(c)-1
    return 25*sum(v*k**i*(m-k)**(N-i) for i,v in enumerate(c))>24*m**N

def first(c,m):
    i,j=0,m
    while j-i>1:
        h=(i+j)//2
        if wins(c,h,m):
            j=h
        else:
            i=h
    return j

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    old=None
    for j in range(4):
        n=2**j
        m=2**(j+7)
        c4,c8=[polynomial(n,d) for d in range(2)]
        if n<=2:
            for d,c in enumerate((c4,c8)):
                assert c==direct(n,d)
            print('enumerations verified',2*(1<<(3*n*n)))
        lo,hi=m-first(c8,m),first(c4,m)
        if old:
            l,h=old
            assert 2*l<=lo<=hi<=2*h
        print('n',n,'denominator',m,'dyadic endpoints',lo,hi,'new first wins',
              lo-(2*old[0] if old else 0),(2*old[1] if old else m)-hi,flush=True)
        old=lo,hi
        print('two-replica lower and upper',float(lower(c8)),float(1-lower(c4)),flush=True)
