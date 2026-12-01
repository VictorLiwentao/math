"""Check the star weighting with exact rational similarities."""
from fractions import Fraction as Q

if __name__ == "__main__":
    for n in range(1, 18):
        for r in [Q(1, 7), Q(2, 3), Q(17, 18)]:
            weights = [1 - n*r/(1+r)] + [1/(1+r)]*n
            for i in range(n+1):
                row = [1 if j == i else r if 0 in (i, j) else r*r for j in range(n+1)]
                assert sum(z*w for z, w in zip(row, weights)) == 1
            assert sum(weights) == 1 + n*(1-r)/(1+r)
    print("All rows and total masses verified for 51 rational star kernels.")
