"""Check the exact peak and the analytic error bounds with rational arithmetic."""
from fractions import Fraction as Q
from math import factorial

epsilon = Q(1, 1000)
# A^2/(epsilon^2*pi), using Gamma(7/2)=15 sqrt(pi)/8.
coefficient = Q(1, 4) * Q(2, 3)**7 * Q(15, 8)**2
maximum = Q(1, 2) - epsilon**2 * coefficient/10
assert maximum == Q(97199999, 194400000)
assert maximum < Q(1, 2)

def moment_squared(j):
    # Square of the radial integral, with pi bounded above by 22/7.
    if j % 2 == 0:
        gamma_sq = factorial(j//2)**2
    else:
        n = (j+1)//2
        gamma_sq = Q(factorial(2*n), 4**n*factorial(n))**2 * Q(22, 7)
    return Q(1, 9) * Q(2,3)**j * gamma_sq

upper = {3:Q(242,1000),4:Q(297,1000),5:Q(403,1000),
         6:Q(593,1000),7:Q(939,1000)}
assert all(moment_squared(j) < value**2 for j,value in upper.items())
assert 5*upper[4]+3*upper[6] < 4
assert 20*upper[3]+33*upper[5]+9*upper[7] < 27
# 7/8 <= exp(-1/8) <= 8/9 by elementary exponential bounds.
assert 74*epsilon+86*epsilon**2 < Q(3,8)*Q(7,8)
assert 2*(2*epsilon+epsilon**2) < Q(1,2)*(1-Q(8,9))
print("Exact peak and sufficient derivative and gap estimates verified.")
