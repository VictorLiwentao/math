"""Independent, exact checks of the scalar comparisons in Lemma 2.2.

Run with Python 3. Uses only rational arithmetic after bounding pi.
The analytic argument, including the Fourier inversion, is in paper.pdf.
"""
from fractions import Fraction as F
from math import factorial

def atan(x):
    # For x in (0,1), consecutive partial sums bracket arctan(x).
    u = sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(13))
    return u-x**27/27, u

def gamma_half(j):
    # Gamma(j+1/2) / sqrt(pi)
    return F(factorial(2*j),4**j * factorial(j))

def projection(a):
    # squared inner product against z/|z| divided by squared norm, then by pi
    num = sum(c*gamma_half(i+2) for i,c in enumerate(a))
    den = sum(c*d*factorial(i+j+2)
              for i,c in enumerate(a) for j,d in enumerate(a))
    return num**2/den

def check():
    # Machin's identity
    l,u = atan(F(1,5))
    ll,uu = atan(F(1,239))
    lo,hi = 16*l-4*uu,16*u-4*ll
    assert lo>3 and hi<F(22,7)
    assert 8<lo**2 and 2*(F(9,40)*hi)**2<1
    # Raw integral over (0,1) after dropping exp(-t), times sqrt(pi)
    c = sum(F(4,3+2*i)*a for i,a in enumerate([F(9,4),-3,1]))
    assert c==F(41,35) and c**2<F(49,100)*lo
    assert F(4,9)*(F(5,4)*F(3,2)+(F(5,3)-F(5,4))*F(7,10))<1
    # The three projections in C^2, scaled by 1/pi
    b0,b1,b2 = (projection(a) for a in ([1],[3,-1],[12,-8,1]))
    assert (b0,b1/b0,b2/b0)==(F(9,32),F(1,12),F(3,128))
    a,u = F(3,50),F(47,50)
    assert u**3*b1>a*b0 and u**5*b2>3*u*u*a*b1
    gap = (2*b0+6*u*u*a*b1-F(1,4))*lo-1
    assert gap > F(1,1000)
    print("All comparisons passed. Lower bound on the complex rank-two")
    print("rounding advantage over pi/4 exceeds 1/1000.")

if __name__ == "__main__":
    check()
