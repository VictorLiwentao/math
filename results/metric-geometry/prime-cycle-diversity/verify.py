"""Rational certificates for the uniform cycle estimates in the proof."""
from fractions import Fraction as F
from math import factorial

# The alternating Taylor bounds on exp(-1) give the following enclosure.
series = lambda m: sum(F((-1)**j, factorial(j)) for j in range(m+1))
lo, hi = F(36787,100000), F(36788,100000)
assert lo < series(9) < series(10) < hi
f = lambda g, q: (1-q**g)/(1+q**g)
assert 2*f(2,hi)-f(1,lo)-f(3,lo) > F(1558,10000)
v7, eps7 = 4*f(1,lo)+f(3,lo), (hi**4+hi**7)/(1-hi**7)
assert v7 < F(2754,1000) and eps7 < F(1925,100000)
error = lambda v, e: v*v*e/(1-v*e)
assert error(F(2754,1000),F(1925,100000)) < F(155,1000)
u9, e9 = 1+6*F(47,100), F(106,100)*F(368,1000)**5
assert u9*e9 < 1 and error(u9,e9) < F(12,100)
assert (1+8*F(47,100))/u9 < F(5,4)
assert F(5,4)**2*F(368,1000) < 1
assert (1+hi**4)/(1-hi**9) < F(106,100)
row = (2*hi**4/(1-hi)+hi**7*(1+(1+hi)/(1-hi)))/(1-hi**7)
assert row < F(63,1000) and (1+hi)/(1-hi) < F(217,100)
assert F(63,1000)*F(217,100) < F(14,100)
assert F(14,86) < F(46,100) < f(1,hi)
print("Cycle error, gap and inverse-matrix bounds verified exactly.")
