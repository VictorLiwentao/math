"""Finite identities in Section 3. Python 3, no packages required."""
from fractions import Fraction as R
from itertools import combinations
from math import comb
from random import Random


def matrix_free_projection(u, block):
    # Symmetrize a vector on subset space by the full symmetric group on block.
    classes = {}
    for i in range(len(u)):
        classes.setdefault((i & ~block, (i & block).bit_count()), []).append(i)
    out = [0]*len(u)
    for c in classes.values():
        v = sum(u[i] for i in c)/len(c)
        for i in c:
            out[i] = v
    return out


def norm2(u, v):
    return sum((x-y)**2 for x,y in zip(u,v))


def projection_check():
    # Five three-site blocks overlapping in one site on an eleven-site chain.
    rng = Random(123)
    B = [7 << (2*j) for j in range(5)]
    for _ in range(4):
        v = [R(rng.randrange(-20,21) if i&1 else 0) for i in range(2048)]
        for b in B[::2]:
            v = matrix_free_projection(v, b)
        w = v[:]
        for b in B[1::2]:
            w = matrix_free_projection(w, b)
        E = sum(norm2(w, matrix_free_projection(w,b)) for b in B)
        assert 0 < E <= 2*norm2(w,v)


def variance_check():
    for n in range(3,11):
        for m in range(n+1):
            for left in range(1,n):
                for right in range(1,n-left+1):
                    totals = []
                    for F in combinations(range(n),m):
                        totals.append(R(sum(x<left for x in F),left)
                                      -R(sum(x>=n-right for x in F),right))
                    assert sum(totals) == 0
                    variance = sum(v*v for v in totals)/comb(n,m)
                    assert variance == (R(m,n)-R(m*(m-1),n*(n-1)))*(R(1,left)+R(1,right))


if __name__ == "__main__":
    projection_check()
    variance_check()
    print("Two-layer estimate and overlap variance identities passed.")
