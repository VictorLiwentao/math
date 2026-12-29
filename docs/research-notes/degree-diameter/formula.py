#!/usr/bin/env python3
"""Check the degree formula and its integer realization on small inputs.
Only the last check materializes integer blocks, with d=k=1.
"""
from collections import Counter
from routes import literal, brute, moore, pairs, valid


def formula(d, k, directed):
    """Compute the entire F, using the zero-variance filter during products."""
    m = moore(d, k, directed)
    R, C = m+1, (m+1)**(m*d)
    F = Counter()
    for n in range(1, m+1):
        for term, weight in literal(n, d, k, directed).items():
            pos = sum((s//l)*R**i for i, (l, s, q) in enumerate(term) if l)
            F[n*C + pos] += weight
    h = max(F)
    n, code = divmod(h, C)
    rows = [0]*n
    for j in range(n*d):
        code, v = divmod(code, R)
        if v:
            rows[j//d] |= 1 << (v-1)
    assert not code and valid(rows, d, k, directed)
    return F, n, rows


def tiny_integer(directed):
    """Use the shifted integer expression with a power-of-two base > B-1."""
    # d = k = 1, m = 2, C = 9.  B-1 = 3^4 * 9^2.
    R, C, d, k, m = 3, 9, 1, 1, 2
    bits = ((1+m*d*d)**(k*m*m) * (1+k*m**3)**(m*d)).bit_length()
    W = 0
    for n in (1, 2):
        L = max(1, k*len(list(pairs(n, directed))))
        b = 1+L*n*n
        K = C*b**(3*n)
        def j(v):
            return 1+b*v+b*b*v*v
        def u(a):
            return C*b**(3*a)
        # A_n is a single monomial for these parameters.
        exponent = 0
        for i, t in pairs(n, directed):
            exponent += u(i)*j(t+1)
            if not directed:
                exponent += u(t)*j(i+1)
        pol = {C + exponent: 1}
        for a in range(n):
            shift = u(a)*(b**3-1)
            choices = [shift] + [shift+v*R**a-l*j(v)*u(a)
                                 for l in range(1,L+1) for v in range(1,n+1)]
            assert min(choices) >= 0
            acc = Counter()
            for exp, coeff in pol.items():
                for offset in choices:
                    acc[exp+offset] += coeff
            pol = acc
        # Read the desired block of D_n using exact shifts. Low terms are
        # retained when materializing D_n so that carries would be detected.
        D = sum(coeff << (bits*exp) for exp, coeff in pol.items())
        W += ((D >> (bits*K)) % (1 << (bits*C))) << (bits*n*C)
    return W, bits


def check():
    if not __debug__:
        raise RuntimeError("Run this checker with assertions enabled")
    for directed in (False, True):
        for d, k in [(1, 1), (1, 2), (1, 3), (2, 1)]:
            F, n, rows = formula(d, k, directed)
            expected = max(i for i in range(1, moore(d,k,directed)+1)
                           if set(brute(i,d,k,directed)))
            assert n == expected
            print(f"{directed=} {d=} {k=} {n=} degree={max(F)} {rows=}")
            if d == k == 1:
                W, bits = tiny_integer(directed)
                assert W == sum(a << (bits*i) for i, a in F.items())
                assert (W.bit_length()-1)//bits == 23
                assert F == {9: 1, 23: 1}
    print("Eight degree-and-neighbor checks and both packed integer checks passed.")


if __name__ == "__main__":
    check()
