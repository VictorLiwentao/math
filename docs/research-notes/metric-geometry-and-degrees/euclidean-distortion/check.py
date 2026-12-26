"""Exact finite checks for the dyadic localization and walk formulas."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

def flattened(xs, r):
    ball = lambda x,R: sum(abs(x-y)<=R for y in xs)
    core = [x for x in xs if ball(x,10*r) < 2*ball(x,r/100)]
    reps = []
    for x in core:
        if all(abs(z-x)>5*r for z in reps):
            reps.append(x)
    out = {}
    for x in xs:
        out[x] = x
        for z in reps:
            if abs(x-z)<=r/16:
                theta = max(0,32*abs(x-z)/r-1)
                out[x] = z+theta*(x-z)
        assert abs(out[x]-x)<=r/16
    for x,y in combinations(xs,2):
        assert abs(out[x]-out[y])<=3*abs(x-y)
        if abs(x-y)<=r/128 and (x in core or y in core):
            assert out[x]==out[y]
    return out

def localization():
    rng = Random(12026)
    tests = 0
    for j in range(24):
        xs = list(map(F,sorted(set([0,1,2**40]+[rng.randrange(3,40)*2**rng.randrange(30)
                                                 for _ in range(6)]))))
        scales=[F(2)**i for i in range(56)]
        maps=[flattened(xs,r) for r in scales]
        for x,y in combinations(xs,2):
            d=abs(x-y)
            E=sum((g[x]-g[y])**2 for r,g in zip(scales,maps) if d<=r)
            assert E <= (8+10*(len(xs).bit_length()-1))*9*d*d
            for L in [512,701,1000]:
                assert sum(r for r in scales if r<L*d) <= 2*L*d
            tests+=1
    return tests

def walks():
    # A reversible chain with nonuniform mass and both short and long jumps.
    xs=range(4)
    u=[F(0),F(1),F(3),F(10)]
    mass=[F(9),F(10),F(12),F(16)]
    c=[[0,1,1,1],[1,0,2,0],[1,2,0,1],[1,0,1,0]]
    P=[[c[x][y]/mass[x] for y in xs] for x in xs]
    for x in xs:
        P[x][x]=1-sum(P[x])
        assert P[x][x]>=F(1,2)
    def inc(x,y,cut,short):
        def jump(z):
            return u[z]-u[x] if (abs(u[z]-u[x])<=cut)==short else 0
        return jump(y)-sum(P[x][z]*jump(z) for z in xs)
    g=[u[x]+sum(P[x][y]*u[y] for y in xs) for x in xs]
    tests=0
    for cut in (1,2,5,10):
        diff={(x,y,b):inc(x,y,cut,b) for x,y,b in product(xs,xs,[True,False])}
        for x,b in product(xs,[True,False]):
            assert sum(P[x][y]*diff[x,y,b] for y in xs)==0
        for path in product(xs,repeat=6):
            def info(a):
                prob=mass[a[0]]
                val=F()
                for x,y in zip(a,a[1:]):
                    prob*=P[x][y]
                    val+=diff[x,y,True]+diff[x,y,False]
                return prob,val
            p,v=info(path)
            q,w=info(path[::-1])
            assert p==q and v-w==g[path[-1]]-g[path[0]]
            tests+=1
    return tests

def margins():
    assert F(4608,10**6) <= F(1,128)
    assert F(6,512) <= F(1,64)
    assert F(1,768)-F(1,2*10**5)>=F(1,800)
    assert 16*(F(384,10**5)+F(1,100))<F(1,2)
    assert F(1,50)+F(1,128)<F(1,32)
    assert 2*(F(1,3)-F(1,8))-F(6,1000) >= F(3,8)
    # Dyadic times with nonintegral spacing, including missing scales.
    for h in range(1,301):
        end=0
        for j in [0,1,2,3,7,11,12,21]:
            a=F((600+h)*4**j,h)
            m=-(-a.numerator//a.denominator)
            assert m//2>=end and a<=m<=2*a
            end=m

if __name__=="__main__":
    margins()
    print(localization(),"pairwise truncated energy tests passed.")
    print(walks(),"path reversal tests passed.")
    print("Stopping margins, geometric sums and dyadic time checks passed.")
