"""Verify normalized one-row comparisons exactly using the q-binomial products."""
from fractions import Fraction as F

def multiply(a,b,N):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N+1)]

def values(xs,w,N):
    v=[F(1)]+[F(0)]*N
    for x in xs:
        v=multiply(v,[w[k]*x**k for k in range(N+1)],N)
    return v

def main():
    N=12
    tests=0
    for q in (F(1,8),F(1,3),F(3,4)):
        for t in (F(1,4),F(2,3),F(5,6),q):
            w=[F(1)]
            for i in range(1,N+1):
                w.append(w[-1]*(1-t*q**(i-1))/(1-q**i))
            for xs in [(1,1,1),(1,2,2),(1,1,2,3),(2,3,4,7,11),(1,2)]:
                Q=values(xs,w,N); h=values([1]*len(xs),w,N)
                S=[sum(h[:i+1]) for i in range(N+1)]
                for d in range(2,N+1):
                    gap=len(xs)*Q[d]*h[d-1]-sum(xs)*Q[d-1]*h[d]
                    assert (gap==0 if len(set(xs))==1 else gap>0)
                    assert S[d-1]**2>=S[d-2]*S[d]
                    tests+=1
    print(f"{tests} exact product comparisons and {tests} partial-sum checks")

if __name__=='__main__':
    main()
