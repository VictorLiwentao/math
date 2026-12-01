"""Integrate the exact half-line jet energy and compare the two face constants."""
from fractions import Fraction as F
from math import comb, factorial

def derivative_times_exponential(p):
    # If h=e^(-x)p then h'=e^(-x)(p'-p).
    return [(i + 1) * (p[i + 1] if i + 1 < len(p) else 0) - p[i]
            for i in range(len(p))]

p = [F(1), F(1), F(1, 2)]
energy = 0
for j in range(4):
    energy += comb(3, j) * sum(a * b * F(factorial(i+k), 2**(i+k+1))
                                for i, a in enumerate(p) for k, b in enumerate(p))
    p = derivative_times_exponential(p)
assert energy == 3
# Units of 1/pi^2; 5! omega_5 = 64 pi^2 and 4! omega_4 = 12 pi^2.
defect = F(1, 12) - 2 * energy / 64
assert defect == F(-1, 96)
print(f"Half-line energy {energy}, signed face coefficient {defect} / pi^2.")
