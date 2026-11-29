"""Check the two Fourier integrals' ratio and its recurrence."""
from fractions import Fraction
from math import factorial, prod

for d in range(1, 33):
    ratio = Fraction(2**(d+1)*factorial(2*d-1), factorial(d-1)*4**d)
    assert ratio == prod(range(1, 2*d, 2))
print("Integer double-factorial ratios verified through dimension 32.")
