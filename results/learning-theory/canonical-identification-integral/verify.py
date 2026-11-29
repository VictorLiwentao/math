"""Enclose an explicit straight-path score improvement using rational power series."""
from fractions import Fraction as F

x, y = F(3,16), F(1,4)
truth = F(1,4)
false_report = truth - F(1,500)


def enclosure(r, s, terms=18):
    # Geometric expansion of the first denominator, with t integrated termwise.
    value = s*y - s*s/2
    for j in range(terms):
        value += s**j * (r*x/(j+1)-r*r*(1-y)/(j+2))
    error = (abs(r*x)+abs(r*r*(1-y))) * s**terms / (1-s)
    return value-error, value+error


assert truth == x/(1-y)
lower, _ = enclosure(false_report,y)
_, upper = enclosure(truth,y)
assert lower > upper
print("A rational lower bound for the false report exceeds the truthful upper bound.")
