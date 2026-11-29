"""Strict unit-ball shattering for exact rational graph points and centers."""
from fractions import Fraction as F
from itertools import product


def circle(parameter, radius):
    denom = 1 + parameter**2
    return (radius*(1-parameter**2)/denom, radius*2*parameter/denom)


def distance_squared(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


if __name__ == "__main__":
    n = 6
    t, u = F(1, 5), F(1, 100)
    den = 1 + t*t + (n+1)*u*u
    r, s, eps = (1-t*t-(n+1)*u*u)/den, 2*t/den, 2*u/den
    assert r*r + s*s + (n+1)*eps*eps == 1
    points = [
        circle(F(i), r) + (0, 0) + tuple(eps*(j == i) for j in range(n))
        for i in range(n)
    ]
    for idx, signs in enumerate(product((-1, 1), repeat=n)):
        center = (0, 0) + circle(F(idx), s) + tuple(eps*k for k in signs)
        for p, sign in zip(points, signs):
            d2 = distance_squared(p, center)
            assert d2 == 1 - 2*eps**2*sign
            assert (d2 < 1) == (sign == 1)
    print("Verified all 384 strict squared-distance comparisons for 64 labelings.")
