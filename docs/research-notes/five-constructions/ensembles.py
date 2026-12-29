"""Exact finite tests of the weighted sums, including floors and couplings."""
from fractions import Fraction as F
from math import comb, factorial, prod, log2
from itertools import product, combinations
from collections import Counter


def comp(total,d):
    if d==1:
        yield (total,)
        return
    for i in range(total+1):
        for c in comp(total-i,d-1):
            yield (i,)+c


def multinom(c):
    return factorial(sum(c))//prod(factorial(t) for t in c)


def exponent(r):
    k=r.numerator.bit_length()-r.denominator.bit_length()
    if r< F(2)**k:
        k-=1
    assert F(2)**k<=r<F(2)**(k+1)
    return k


def moment(n,k):
    # Exchangeability groups the ordered lists by their type. Check the
    # mutual-information interpretation by a separate entropy computation.
    D=comb(n,k)
    M=4**n
    words=list(product('01',repeat=n))
    a=[Counter(tuple(x[j] for j in J) for J in combinations(range(n),k)) for x in words]
    def H(nums):
        den=sum(nums)
        return -sum(u/den*log2(u/den) for u in nums if u)
    Z=F(0)
    total=0
    for c in comp(M,len(words)):
        t=Counter()
        for u,row in zip(c,a):
            t.update({y:u*v for y,v in row.items()})
        r=prod(F(M*v,t[y])**(n*v*u) for u,row in zip(c,a) if u for y,v in row.items())
        I=H(t.values())-sum(u/M*H(row.values()) for u,row in zip(c,a))
        assert abs((log2(r.numerator)-log2(r.denominator))/(n*M*D)-I)<1e-11
        Z+=multinom(c)*r
        total+=multinom(c)
    assert total==2**(n*M)
    A=F(exponent(Z/total),n*M*D*k)
    assert 0<=A<=1
    print('n k',n,k,'lists',total,'A',A)


def coupling():
    count=0
    for denominator in range(2,19):
        for i in range(1,denominator+1):
            a=F(i,denominator)
            for l in range(i,denominator+1):
                b=F(l,denominator)
                m=int(b/a)
                t=b/a-m
                law=Counter()
                for r,p in ((m,1-t),(m+1,t)):
                    for j in range(r+1):
                        law[j]+=p*comb(r,j)*a**j*(1-a)**(r-j)
                delta=sum(v*max(0,j-1) for j,v in law.items())
                assert sum(law.values())==1 and sum(j*v for j,v in law.items())==b
                assert delta<=b*(b-a) and 1-law[0]+delta==b
                count+=1
    print('coupled repetition laws',count)
    for m in (1,4,16,64):
        for q in (F(1,3),F(3,4),F(0),F(1)):
            for h in range(m+1):
                s=sum(comb(4*m,i)*q**i*(1-q)**(4*m-i)*comb(i,h)*comb(4*m-i,m-h)
                      for i in range(h,3*m+h+1))/comb(4*m,m)
                assert s==comb(m,h)*q**h*(1-q)**(m-h)
    print('Bernstein elevation passed for m=1,4,16,64')


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def spin(C,N,n,alpha):
    # m=2, including non-symmetric C. Fixing the first sign removes the
    # common simultaneous sign flip without changing the probability law.
    b=[(x,y,s*x,s*y) for s,x,y in product((-1,1),repeat=3)]
    norm=dot(C,C)
    tau=2*n*N*5
    def ell(x):
        return dot(C,x)/norm
    def residual(x):
        return tuple(a-ell(x)*y for a,y in zip(x,C))
    def energy(x):
        r=residual(x)
        return ell(x)-F(n,2)*dot(r,r)
    Z=F(0)
    E=[F(0)]*4
    total=0
    second=F(0)
    for c in comp(N,8):
        B=tuple(F(dot(c,p),N) for p in zip(*b))
        w=multinom(c)*F(2)**int((tau*energy(B))//1)
        Z+=w
        total+=multinom(c)
        for a in range(4):
            E[a]+=w*B[a]
        second+=w*dot(residual(B),residual(B))
    assert total==8**N
    B=tuple(t/Z for t in E)
    R=residual(B)
    A=tuple(x/norm-n*y for x,y in zip(C,R))
    # Reconstruct the corrective sign measure entry by entry.
    correction=tuple(sum(-dot(R,z)*z[i] for z in b)/len(b) for i in range(4))
    mass=sum(abs(dot(R,z)) for z in b)/len(b)
    assert mass**2 <= dot(R,R)
    assert tuple(x+y for x,y in zip(B,correction))==tuple(ell(B)*z for z in C)
    h=max(dot(A,z) for z in b)
    assert dot(A,C)==1
    assert alpha<=h<=ell(B)-n*second/Z+F(N*5,tau)+F(8*n,N)
    assert (ell(B)-alpha)<=0 or (ell(B)-alpha)**2<=dot(R,R)
    print('spin N',N,'lists up to simultaneous flips',total,
          't',round(float(ell(B)),8),'support',round(float(h),8))


def bounds():
    # Conservative rational versions of the scalar inequalities. For
    # concentration use exp(-u) <= 2**(-u) and log_2(e) < 3/2.
    e=lambda j:F(10*j+11,2**j)
    s=lambda j:F(40*j+84,2**j)
    d=lambda j:F(100*(j+1)**2,2**j)
    assert s(22)+e(22)<F(1,1000)
    for j in range(24,257):
        t=F(j+1,2**j)
        assert e(j)+t*(2*j+5)<d(j)/4
        assert d(j+1)<=F(55,100)*d(j) and d(j)>=100*e(j)
        assert 1-2*(j+1)**2 <= -3*j-9
        assert s(j)-s(j+1)==2*e(j)
        assert 3*e(j)+e(j+1)+d(j+1)<=3*d(j)/4
    print('normalized coin bounds j=24..256 and initial shift j=22')
    # An exact finite Hermite-law example checks the signs and recursion,
    # independent of the Gaussian coefficients in the paper.
    ps={1:F(9,10),3:F(7,100),5:F(3,100)}
    for i in range(-20,21):
        x=F(i,20)
        first=ps[1]
        value=lambda y:(2*first-1)*y
        G=sum(p*x**k for k,p in ps.items())
        theta=(1-first)/first
        assert value(x)==(1-theta)*G-sum(p*value(x**k)/first for k,p in ps.items() if k!=1)
    print('tensor-degree identity on 41 correlations for a synthetic law')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in (1,2):
        for k in range(1,n+1):
            moment(n,k)
    coupling()
    bounds()
    for N in (3,6,8):
        spin((F(7,10),)*3+(F(-7,10),),N,4,F(5,7))
        spin((F(1),F(0),F(3,5),F(4,5)),N,4,F(5,6))
