"""Exact regression checks. Python 3.11+ and SymPy. No large packing searches."""
from itertools import product, combinations
from math import prod, isqrt
from fractions import Fraction as Q
from collections import Counter
import sympy as s

def matrices(vars, f):
    """Degree-by-degree reduction with one chosen divisor per monomial."""
    n=len(vars)
    basis=list(product(range(3),repeat=n))
    eye=s.eye(len(basis))
    reps={a:eye[:,j] for j,a in enumerate(basis)}
    eq=[s.Poly(s.diff(f,x),*vars) for x in vars]
    for d in range(3,2*n+2):
        mons=[a for a in product(range(d+1),repeat=n) if sum(a)==d and a not in reps]
        block=s.zeros(len(mons))
        b=s.zeros(len(mons),len(basis))
        for row,a in enumerate(mons):
            i=next(i for i,x in enumerate(a) if x>=3)
            for t,c in eq[i].terms():
                w=tuple(a[j]+t[j]-3*(j==i) for j in range(n))
                if w in reps: b[row,:]-=c*reps[w].T
                else: block[row,mons.index(w)]+=c
        b=block.inv()*b
        for i,m in enumerate(mons):reps[m]=b[i,:].T
    m=[s.Matrix.hstack(*[reps[tuple(x+(k==j) for k,x in enumerate(a))] for a in basis]) for j in range(n)]
    for x,y in combinations(m,2):assert x*y==y*x
    def ev(poly):
        ans=s.zeros(len(basis))
        for powers,c in s.Poly(poly,*vars).terms():
            ans+=c*prod((x**k for x,k in zip(m,powers)),start=eye)
        return ans.applyfunc(s.cancel)
    for h in eq:assert ev(h.as_expr()).is_zero_matrix
    mon=[prod((x**k for x,k in zip(m,powers)),start=eye) for powers in basis]
    return m,mon,ev

u,v,e,X=s.symbols('u v e X')
def sign(q):
    q=s.cancel(q)
    if not q:return 0
    a,b=s.fraction(q)
    return int(s.sign(s.Poly(a,e).terms()[-1][1]*s.Poly(b,e).terms()[-1][1]))
def variations(a):
    a=[x for x in a if x]
    return sum(x*y<0 for x,y in zip(a,a[1:]))
def signature(mon,p):
    p=p.applyfunc(s.cancel)
    h=s.Matrix(len(mon),len(mon),lambda i,j:s.cancel(s.trace(p*mon[i]*mon[j])))
    assert h==h.T
    a=[sign(q) for q in h.charpoly().all_coeffs()]
    return variations(a)-variations([(-1)**i*x for i,x in enumerate(a)])
def univariate():
    for penalty,expected in [((v*v-2)**2,2),((v-1)**4,1),((v*v+1)**2,0)]:
        f=penalty-e*(2+v)+e**2*(v**4/4-v**2/2)
        (m,),mon,ev=matrices([v],f)
        neg=ev(-f)
        assert signature(mon,neg**2)+signature(mon,neg)==2*expected
        if expected==2:
            a=s.Poly(s.fraction(s.cancel(m.charpoly(X).as_expr()))[0],e).terms()[-1][1]
            assert s.rem(a, X**2-2,X)==0
            for p in [v,-v]:
                # Intersect -F > 0 with each of the two half-lines.
                y=ev(p)
                assert sum(signature(mon,neg**i*y**j) for i in [1,2] for j in [1,2])==4
    print('Infinitesimal signs: two separate wells, a quartic tangency and infeasibility OK')
def sphere():
    # N=2 with redundant boxes removed. F has three real critical points at e=1/8.
    f=(u*u+v*v-1)**2-e*(2-2*v)+e**2*((u**4+v**4)/4-(u*u+v*v)/2)
    (a,b),mon,ev=matrices([u,v],f.subs(e,s.Rational(1,8)))
    pol=b.charpoly(X).as_poly()
    assert pol.degree()==9 and signature(mon,s.eye(9))==3
    neg=ev(-f.subs(e,s.Rational(1,8)))
    assert signature(mon,neg**2)+signature(mon,neg)==4
    # The extra well has v positive and violates t >= 2.
    assert sum(signature(mon,neg**i*(-b)**j) for i in [1,2] for j in [1,2])==4
    # Check regular simplex values, including the tied closest pairs.
    for n in [2,3,4]:
        gram=(n*s.eye(n)-s.ones(n))/(n-1)
        assert gram.rank()==n-1 and gram.is_positive_semidefinite
        t=2-2*gram[0,1]
        assert t==s.Rational(2*n,n-1) and 4<=t*n<=16
    for n in range(2,1001):
        r=1+isqrt(n-1)
        assert 3*n<4*r*r and 16*r*r<=64*n
    print('Cubic reduction: 9-dimensional quotient, three real points, one after the lower window test OK')
    print('Simplex checks N=2,3,4 and 999 grid bounds OK')

def quaternion_matrix(a,b,c,d):
    norm=a*a+b*b+c*c+d*d
    return s.Matrix([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
                     [2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
                     [2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])/norm
def rotations():
    vs=[s.Matrix(z) for z in product([-2,2],repeat=3) if prod(z)>0]
    assert abs(s.Matrix.hstack(*[p-vs[0] for p in vs[1:]]).det())/6==s.Rational(64,3)
    cases=0
    for raw in product([-7,-3,1,6],repeat=4):
        m=quaternion_matrix(*raw)
        for L in [32,64]:
            q=[round(Q(x*L,max(map(abs,raw)))) for x in raw]
            a=quaternion_matrix(*q)
            assert a.T*a==s.eye(3) and a.det()==1 and max(map(abs,q))==L
            assert quaternion_matrix(*(2*x for x in q))==a
            for vertex in vs:
                diff=(a-m)*vertex
                assert diff.dot(diff)*L**2<=192
            cases+=1
    L=s.symbols('L', positive=True)
    assert s.expand(72*(L+16)**3-L*((L+16)**3-(L-8)**3)).is_positive
    print(cases,'rational rotations and the polynomial tail inequality OK')
def trace():
    # One-dimensional analogues. Full occupancy polynomials, including the seam.
    for r in [1,2,3,8]:
        states=[x for x in product([0,1],repeat=r) if sum(x)<=1]
        M=s.Matrix([[X**b[-1] if a[1:]==b[:-1] and sum(a)+b[-1]<=1 else 0 for b in states] for a in states])
        for L in [2*r+1,2*r+2]:
            counts=Counter()
            for y in product([0,1],repeat=L):
                if all(not y[i] or all(not y[(i+j)%L] for j in range(1,r+1)) for i in range(L)):
                    counts[sum(y)]+=1
            assert s.expand(s.trace(M**L))==sum(n*X**k for k,n in counts.items())
    print('Periodic transfer trace equals direct enumeration in 8 one-dimensional tests OK')
if __name__=='__main__':
    univariate()
    sphere()
    rotations()
    trace()
