"""Exact checks on the V-shaped retract of the sup-norm square. Python >= 3.10."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from itertools import product

# The metric on points (u,|u|) is |u-v|, -1 <= u <= 1.
# Reflection, identity and a *second* idempotent e act as specified by phi.
# Multiplication is the group law when neither factor is e. e is adjoined.
S = [-1, 1, 0]
def mul(x,y):
    return x*y if x*y else x+y

def phi(s,x):
    return x if not s else s*x

def push(n,s):
    m=Counter()
    for x,w in n.items():
        m[phi(s,x)]+=w
    return m

for a,b,c in product(S,repeat=3):
    assert mul(mul(a,b),c)==mul(a,mul(b,c))
    assert phi(mul(a,b),F(2,3))==phi(a,phi(b,F(2,3)))
for s in S:
    assert {mul(s,x) for x in (-1,1)}=={-1,1}

# h_(1/j) uses the right endpoint of the V and the vertical retraction.
# Induction leaves only j+1 possible values. All weights scaled by 2**j.
n=Counter({F(0):1})
for j in range(1,101):
    m=Counter()
    for x,w in n.items():
        y=((j-1)*x+1)/j
        assert abs(y-x)<=F(2,j)
        for s in (-1,1):
            m[phi(s,y)]+=w
    n=m
    assert n=={F(2*i-j,j):comb(j,i) for i in range(j+1)}
    assert all(push(n,s)==n for s in S)
    assert sum(w*x*x for x,w in n.items())==F(2**j,j)

# Coefficient identity in the proof of the moment bound.
for j in range(2,1001):
    assert F(j-1,j)**2/(j-1)+F(1,j*j)==F(1,j)
print('All checks passed. Full binomial law through N=100, coefficients through N=1000.')
