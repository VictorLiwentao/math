"""Check the signed form, its distinguished eigenvector and the local curvature sign."""
from fractions import Fraction as Q
from itertools import product

L = [[Q(1,4),Q(3,4),-1],[Q(3,4),Q(1,4),-1],[-1,-1,2]]
def apply(v):
    return [sum(a*b for a,b in zip(row,v)) for row in L]

assert apply((1,1,1)) == [0,0,0]
assert apply((1,-1,0)) == [Q(-1,2),Q(1,2),0]
for signs in product((-1,1),repeat=3):
    form = sum(a*b for a,b in zip(signs,apply(signs)))
    assert (form == 0) if len(set(signs))==1 else (form > 0)
for k in range(3,18):
    delta = Q(1,2**k)
    h, p = 1-delta/2, delta/4
    assert 1/(2*h)-1/(h+1-p) > 0
print("Cut signs, eigenvalues and the second-variation coefficient verified.")
