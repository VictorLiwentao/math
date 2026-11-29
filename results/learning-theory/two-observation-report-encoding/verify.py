"""Compute the mean of the scalar identifier on all pairs of grid distributions."""
from fractions import Fraction as F
from itertools import product

grid = [(F(i, 6), F(j, 6), F(6-i-j, 6)) for i in range(7) for j in range(7-i)]
for p, q in product(grid, repeat=2):
    sq = sum(v*v for v in q)
    expectation = sum(p[i]*p[j]*(int(i==j)-q[i]-q[j]+sq)
                      for i,j in product(range(3), repeat=2))
    assert expectation == sum((a-b)**2 for a,b in zip(p,q))
    assert (expectation == 0) == (p == q)
print("All two-draw identifier expectations on the denominator-six grid verified.")
