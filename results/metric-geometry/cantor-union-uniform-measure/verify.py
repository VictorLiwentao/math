"""Check the exact separated-set gluing identity on finite subsets of the line."""
from fractions import Fraction as Q
from itertools import product


def weighting(points, q):
    weights = dict.fromkeys(points, Q(0))
    weights[points[0]] += Q(1, 2)
    weights[points[-1]] += Q(1, 2)
    for a, b in zip(points, points[1:]):
        z = q**(b-a)
        half_gap = (1-z)/(2*(1+z))
        weights[a] += half_gap
        weights[b] += half_gap
    return weights


if __name__ == "__main__":
    for a, b, q in product([(0,), (0, 2), (1, 2, 5)], [(6,), (7, 10, 13)], [Q(1, 2), Q(3, 4)]):
        w = weighting(a, q) | weighting(b, q)
        r = q**(b[0]-a[-1])
        for endpoint in [a[-1], b[0]]:
            w[endpoint] -= r/(1+r)
        assert w == weighting(a+b, q)
        for x in a+b:
            assert sum(m*q**abs(y-x) for y, m in w.items()) == 1
    print("Exact gluing and all potentials verified on 12 separated pairs.")
