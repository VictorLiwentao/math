"""Finite independent checks for the six-variable identity. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import product
from math import pi, exp, sin, cos
from cmath import exp as cexp

dirs = ((1,0),(0,1),(-1,0),(0,-1))

def frequencies(x,y):
    def e(i,j,d):
        return 3**(2*((i+j)**2+i)+d)
    return e(x,y,0),e(x,y,1),e(x-1,y,0),e(x,y-1,1)

def options(site):
    x,y = site
    f=frequencies(x,y)
    yield (0,0,0,0)
    for a,b in product(range(4),repeat=2):
        if a!=b:
            yield (f[b]-f[a],1,(x+y)**3,((b-a)%4)-2)

def expand(V):
    # No consistency tests. Every site gets a choice of 13 monomials.
    if not V:
        yield (0,0,0,0)
        return
    A=list(options(V[-1]))
    for k,l,h,r in expand(V[:-1]):
        for a,b,c,d in A:
            yield k+a,l+b,h+c,r+d

def constant_term(V):
    L=defaultdict(list)
    m=len(V)//2
    for k,l,h,r in expand(V[:m]):
        L[k].append((l,h,r))
    out=Counter()
    for k,l,h,r in expand(V[m:]):
        for a,b,c in L.get(-k,()):
            out[l+a,h+b,r+c]+=1
    return out

def cycles(V):
    # Direct unoriented simple cycles, start at least vertex, break reversal.
    ans=Counter()
    def step(path,h):
        x,y=path[-1]
        for a,b in dirs:
            z=(x+a,y+b)
            if z==path[0] and len(path)>=4 and path[1]<path[-1]:
                ans[len(path),h]+=1
            elif z in V and z>path[0] and z not in path:
                step(path+[z],h+sum(z)**3)
    for z in V:
        step([z],sum(z)**3)
    return ans

def verify_loops(w,h):
    V=list(product(range(1,w+1),range(1,h+1)))
    ct=constant_term(V)
    assert ct[0,0,0]==1
    # Exact -1/8 derivative at pi/8, i.e. sum tau*sin(pi*tau/8)/8.
    C=Counter()
    for (l,m,r),v in ct.items():
        assert r%4==0 and ct[l,m,-r]==v
        C[l,m]+=v*r*(0,1,0,-1)[(r//4)%4]
    direct=cycles(set(V))
    assert C==Counter({k:8*v for k,v in direct.items()})
    # A pair of disjoint squares really contributes before differentiation.
    if w>=4 and h>=2:
        assert any(r==8 and l==8 for l,m,r in ct)
    # Independent numerical mean with complex fugacity, on the CT polynomial.
    # Check both the weight and its s derivative.
    s,t=.001,2.6
    for d in (0,1):
        q=0j
        M=len(V)+1
        for j in range(M):
            z=(1+cexp(2j*pi*(j+.5)/M))/t
            for (l,m,r),v in ct.items():
                q+=(-1j*r/8)*v*cexp(1j*r*pi/8)*z**l*exp(-s*m)*(-m)**d/M
        oracle=sum(v*t**(-l)*exp(-s*m)*(-m)**d for (l,m),v in direct.items())
        assert abs(q-oracle)<1e-10*(1+abs(oracle))
    print(f"{w} x {h} : {13**len(V):,} local choices, {sum(ct.values())} zero modes, {sum(direct.values())} single polygons.")

def bridges(n):
    G=defaultdict(list)
    def grow(p):
        x,y=p[-1]
        if len(p)==n+1:
            if max(b for a,b in p)==y:
                G[x,y].append(p)
            return
        for a,b in dirs:
            z=(x+a,y+b)
            if z[1]>0 and z not in p:
                grow(p+[z])
    grow([(0,0)])
    return G

def close(p,q):
    u,d=p[-1]
    n=len(p)-1
    def periodic(a,k):
        i,j=divmod(k,n)
        x,y=a[j]
        return x+i*u,y+i*d
    def row(a,y,best):
        vals=[]
        for k,(x,r) in enumerate(a[:-1]):
            i,j=divmod(y-r,d)
            if not j:
                vals.append((x+i*u,k+i*n))
        return best(vals)
    gap,y,i,j=max((r-l,y,i,j) for y in range(d)
                  for r,i in [row(p,y,max)] for l,j in [row(q,y,min)])
    a=[periodic(p,i+k) for k in range(n+1)]
    b=[(x+gap+1,r) for x,r in (periodic(q,j+k) for k in range(n+1))]
    cycle=a+b[::-1]
    assert len(set(cycle))==len(cycle)
    assert all((r-x,s-y) in dirs for (x,y),(r,s) in zip(cycle,cycle[1:]+cycle[:1]))
    for arc,original,k in ((a,p,i),(b,q,j)):
        steps=[(r-x,s-y) for (x,y),(r,s) in zip(arc,arc[1:])]
        steps=steps[-(k%n):]+steps[:-(k%n)] if k%n else steps
        assert steps==[(r-x,s-y) for (x,y),(r,s) in zip(original,original[1:])]

def verify_pairs():
    total=0
    for n in range(1,8):
        for g in bridges(n).values():
            for p,q in product(g,repeat=2):
                close(p,q)
                total+=1
    print(f"{total:,} bridge pairs through length 7 closed and recovered.")

def verify_kernel():
    # Check continuous sampling on e^(-x) with a vanishing boundary term.
    from math import acos
    def f(x):
        return exp(-x)*(1-acos(-cos(2*pi*x))**2/(8*pi**2))
    m=256
    val=0
    for j in range(1,65):
        left=j/2
        val+=(f(left)+f(left+.5)+sum((4 if i%2 else 2)*f(left+i/(2*m))
                  for i in range(1,m)))/(6*m)
    assert abs(val-1/(exp(1)-1))<1e-11
    print("Single-variable integration check passed on an exponential.")
def verify_unfolding():
    seen=set()
    def orient(path):
        end=len(path)-1
        if not end:
            return (),()
        assert all(b>path[0][1] for a,b in path[1:])
        height,cut=max((path[i][1],i) for i in range(1,end+1))
        span=height-path[0][1]
        tail,rest=orient([(a,-b) for a,b in path[cut:]])
        assert not rest or span>rest[0]
        steps=tuple((a-x,b-y) for (x,y),(a,b) in zip(path[:cut],path[1:]))
        return steps+tail,(span,)+rest
    def visit(p):
        n=len(p)-1
        k=min(range(n+1),key=lambda j:p[j][1])
        x,y=p[k]
        a,A=orient(p[:k+1][::-1])
        b,B=orient([(x,y-1)]+p[k:])
        word=a+b
        assert len(word)==n+1 and (word,A,B) not in seen
        seen.add((word,A,B))
        X=Y=0
        chain=[(0,0)]
        for u,v in word:
            X,Y=X+u,Y+v
            assert Y>0 and (X,Y) not in chain
            chain.append((X,Y))
        assert Y==max(v for u,v in chain)
        i=total=0
        arms=[]
        for spans in (A,B):
            arm=[]
            for j,h in enumerate(spans):
                total+=h
                end=max(idx for idx,(_,v) in enumerate(chain) if v==total)
                arm.extend((u,v*(-1)**j) for u,v in word[i:end])
                i=end
            arms.append(arm)
        assert arms[1][0]==(0,1)
        steps=[(-u,-v) for u,v in arms[0][::-1]]+arms[1][1:]
        assert steps==[(a-x,b-y) for (x,y),(a,b) in zip(p,p[1:])]
        if n<9:
            x,y=p[-1]
            for u,v in dirs:
                q=x+u,y+v
                if q not in p:
                    visit(p+[q])
    visit([(0,0)])
    assert len(seen)==sum([1,4,12,36,100,284,780,2172,5916,16268])
    print(f"{len(seen):,} walks through length 9 unfolded and recovered.")

if __name__=="__main__":
    verify_kernel()
    for w,h in ((2,2),(3,2),(3,3),(4,2),(5,2)):
        verify_loops(w,h)
    verify_pairs()
    verify_unfolding()
