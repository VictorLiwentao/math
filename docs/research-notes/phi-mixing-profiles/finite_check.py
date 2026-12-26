"""Exact local-law checks for the separate six-symbol construction.

Run with Python 3.9+. These checks cover representative parameter choices,
including the extreme allowed weight, and both the dummy and active cases.
They do not prove the general argument.
"""
from fractions import Fraction as Q
from itertools import product

def bern(p):
    assert 0 < p < 1
    return (1-p,p)

def mix(p,f,g):
    return tuple((1-p)*x+p*y for x,y in zip(f,g))

def tensor(f,g):
    return tuple(a*b for a,b in product(f,g))

def tv(f,g):
    return sum(abs(a-b) for a,b in zip(f,g))/2

def check():
    tests=0
    for k,c in product(range(1,10),[Q(1,1000), Q(1,3), Q(1,2), Q(4,7), Q(7,8), Q(999,1000)]):
        a=(1+c)/(1-c)
        D=Q(1,2**(k-1))
        P,F=bern((1+c)/2),bern((1-c)/2)
        for delta in (min(D,1/(2*a)), min(D,1/(2*a))/7):
            r=delta/(1+delta)
            G=bern(F[1]-delta*c)
            assert mix(r,G,P)==F and tv(F,G)==delta*c
            for mu in (P,F,G):
                cases=[(F,F)]
                for j in range(1,k):
                    q=Q(1,2**(k-j))
                    for H in (P,G):
                        cases.extend((mix(q,F,H),other) for other in (F,H))
                for nu,new in cases:
                    assert all(1/a<=u/v<=a for u,v in zip(new,nu))
                    dist=tv(tensor(mu,new),tensor(F,nu))
                    assert dist<=c and (mu!=P or dist==c)
                    tests+=1
    print('Six-symbol law comparisons passed',tests)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    check()
