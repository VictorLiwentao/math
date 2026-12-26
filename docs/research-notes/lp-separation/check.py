#!/usr/bin/env python3
"""Finite checks for the sign comparison, using exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

def check(test):
    if not test:
        raise ArithmeticError("finite check failed")

def flips(m,h):
    return [sum(1<<i for i in I) for I in combinations(range(m),h)]

def chi(s,x):
    return 1-2*((s&x).bit_count()%2)

def eigen(m,h,l):
    return F(sum((-1)**j*comb(l,j)*comb(m-l,h-j)
                 for j in range(min(l,h)+1)),comb(m,h))

count=0
for m in range(2,13,2):
    for h in range(1,m//2+1):
        Z=flips(m,h)
        for s in range(1<<m):
            w=F(sum(chi(s,x) for x in Z),len(Z))
            check(w==eigen(m,h,s.bit_count()))
            if s.bit_count()%2:
                check(abs(w)<=1-F(h,m))
            count+=1
print(count, "one-entry character tests by direct enumeration")

count=0
for d,widths,a in [(3,(4,4),F(1,4)),(3,(4,8),F(1,4)),
                   (2,(2,4,6),F(1,2)),(2,(6,12),F(1,6))]:
    vals=[[(eigen(m,int(m*a),l),l%2) for l in range(m+1)] for m in widths]
    rows=[(prod(w for w,_ in I),sum(j for _,j in I)%2) for I in product(*vals)]
    for S in product(rows,repeat=d):
        w=prod(x for x,_ in S)
        r=sum(y for _,y in S)
        check(a*r*abs(w)<=1-w)
        count+=1
print(count, "array multiplier tests by per-entry subset sizes")

# Two rows, one four-bit column, one flipped bit per row.
# Use the indefinite quadratic form Q(x,y)=x^2-y^2.
N=256
Z=[i+(j<<4) for i,j in product(flips(4,1),repeat=2)]
neg=[15,240]
v=[((17*g+11*g*g)%43-19,(g*g+13*g)%23-10) for g in range(N)]
def cost(g,z,sign):
    x,y=v[g]
    u,w=v[g^z]
    return (x-u)**2+sign*(y-w)**2

actual=F(sum(cost(g,z^r,-1)-cost(g,z,-1)
             for g in range(N) for z in Z for r in neg),N*len(Z))
energy=F(sum(cost(g,z,1) for g in range(N) for z in Z),N*len(Z))
walsh=F(0)
for s in range(N):
    x,y=(F(sum(chi(s,g)*v[g][j] for g in range(N)),N) for j in range(2))
    w=F(sum(chi(s,z) for z in Z),len(Z))
    r=sum(chi(s,a)<0 for a in neg)
    walsh+=4*r*w*(x*x-y*y)
check(actual==walsh and abs(actual)<=8*energy)
print("Direct signed comparison = Walsh sum =", actual)
