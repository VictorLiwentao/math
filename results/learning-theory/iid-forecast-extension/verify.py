"""Verify the interior collision and the expected quadratic loss with rational arithmetic."""
from fractions import Fraction as F
from itertools import product


def moments(joint):
    sign = (1, -1, 0)
    a = sum(w * (F(int(i == 2) + int(j == 2), 2) - F(1, 3))
            for (i, j), w in joint.items())
    b = sum(w * (F(1, 6) + sign[i] * sign[j]) for (i, j), w in joint.items())
    return a, b


pairs = list(product(range(3), repeat=2))
swap = {(0, 1), (1, 0), (2, 2)}
collision = {pair: F(3, 4) / 9 + F(int(pair in swap), 12) for pair in pairs}
assert all(w > 0 for w in collision.values()) and sum(collision.values()) == 1
assert moments(collision) == (0, 0)
for i in range(13):
    for j in range(13 - i):
        p = [F(i, 12), F(j, 12), F(12-i-j, 12)]
        a, b = moments({(k, l): p[k]*p[l] for k, l in pairs})
        assert a == p[2]-F(1, 3) and b == (p[0]-p[1])**2+F(1, 6)
        r = a/b
        for h in [F(1, 7), -F(1, 3)]:
            assert b*(r+h)**2-2*a*(r+h) - (b*r*r-2*a*r) == b*h*h > 0
print("Exact product identities and the dependent collision verified.")
