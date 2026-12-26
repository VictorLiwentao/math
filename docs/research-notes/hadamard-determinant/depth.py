"""Polynomial-space variant of the determinant algorithm. Python 3.10+."""
import sys
from math import comb, gcd, isqrt
from itertools import product
from solve import anchor, dot, primitive


def depth(n):
    if n < 1:
        raise ValueError("positive order required")
    # The recursion is just a stack of at most n prefixes.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 3*n+100))
    h = anchor(n)
    incumbent = 0
    count = 0
    witness = ()
    rows = [(1,)*n]
    basis = [((1,)*n, n)]

    def visit(q):
        nonlocal incumbent, count, witness
        remaining = n - len(rows)
        cap = q*n**remaining
        if cap < incumbent or cap*comb(h, n) < h**n:
            return
        if not remaining:
            if q > incumbent:
                incumbent, count, witness = q, 0, tuple(rows)
            count += 1
            return
        for tail in product((-1,1), repeat=n-1):
            v = (1,) + tail
            w = v
            a, b = n, 1
            for y, d in basis:
                a, b = a*d - b*dot(v,y)**2, b*d
                g = gcd(a,b)
                a, b = a//g, b//g
                t = dot(w,y)
                if t:
                    w = primitive(tuple(d*x-t*z for x,z in zip(w,y)))
            if a == 0:
                continue
            assert a > 0 and q*a % b == 0
            rows.append(v)
            basis.append((w, dot(w,w)))
            visit(q*a//b)
            basis.pop()
            rows.pop()

    visit(n)
    assert count and isqrt(incumbent)**2 == incumbent
    return isqrt(incumbent), count << (2*n-1), witness


if __name__ == '__main__':
    d, count, mat = depth(int(sys.argv[1]))
    print('D', d, 'attainers', count)
    for row in mat:
        print(''.join('+' if x==1 else '-' for x in row))
