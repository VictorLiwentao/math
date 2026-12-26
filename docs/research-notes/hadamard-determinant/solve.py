"""Exact upper tail of the determinant distribution on sign matrices.
Only integer arithmetic. First row and first column are fixed positive.
"""
from math import comb, gcd
from itertools import product
from collections import defaultdict, Counter
from argparse import ArgumentParser


def anchor(n):
    """A guaranteed Hadamard order between n and 2n."""
    z = 1 << (n - 1).bit_length()
    s = 1
    while s**6 < n << 65:
        s *= 2
    return min(z, s*((n+s-1)//s))


def primitive(v):
    g = gcd(*v)
    if not g:
        return v
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def extend(S, v):
    """Canonical subspace key via primitive rows of reduced echelon form."""
    w = v
    for j, b in S:
        if w[j]:
            w = primitive(tuple(b[j]*x-w[j]*y for x, y in zip(w, b)))
    if not any(w):
        return None
    w = primitive(w)
    j = next(i for i, x in enumerate(w) if x)
    return tuple(sorted([(j, w)] + [
        (i, primitive(tuple(w[j]*x-b[j]*y for x, y in zip(b, w)))) if b[j]
        else (i, b) for i, b in S]))


def orthogonal(S):
    """Primitive orthogonal basis and the vectors' squared lengths."""
    basis = []
    for _, x in S:
        for y, d in basis:
            a = dot(x, y)
            if a:
                x = primitive(tuple(d*i-a*j for i, j in zip(x, y)))
        basis.append((x, dot(x, x)))
    return basis


def layer(n, numerator, denominator):
    """Return all surviving |det| and their labelled counts and witnesses."""
    signs = [(1,) + x for x in product((-1, 1), repeat=n-1)]
    frontier = {(): {1: (1, ())}}
    widths = []
    for i in range(1, n+1):
        factor = denominator * n**(n-i)
        nxt = defaultdict(dict)
        for S, counts in frontier.items():
            basis = orthogonal(S)
            for v in (signs if i > 1 else [(1,) * n]):
                a, b = n, 1
                for y, d in basis:
                    a, b = a*d-b*dot(v, y)**2, b*d
                    g = gcd(a, b)
                    a, b = a//g, b//g
                if a == 0:
                    continue
                U = None
                for q, (count, word) in counts.items():
                    u, r = divmod(q*a, b)
                    assert r == 0
                    if u*factor < numerator:
                        continue
                    if U is None:
                        U = extend(S, v)
                        assert U is not None
                    if u in nxt[U]:
                        c, witness = nxt[U][u]
                        nxt[U][u] = c+count, witness
                    else:
                        nxt[U][u] = count, word+(v,)
        frontier = nxt
        widths.append(sum(map(len, frontier.values())))
        if not frontier:
            break
    hist = Counter()
    witnesses = {}
    from math import isqrt
    for counts in frontier.values():
        for q, (count, witness) in counts.items():
            d = isqrt(q)
            assert d*d == q
            hist[d] += count << (2*n-1)
            witnesses[d] = witness
    return hist, witnesses, widths


def solve(n, adaptive=False):
    if n < 1:
        raise ValueError("positive order required")
    if adaptive:
        den = 1
        while True:
            result = layer(n, n**n, den)
            if result[0]:
                break
            den *= 2
    else:
        h = anchor(n)
        result = layer(n, h**n, comb(h, n))
    hist, witnesses, widths = result
    assert hist
    d = max(hist)
    return d, hist, witnesses[d], widths


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('n', type=int)
    ap.add_argument('--adaptive', action='store_true',
                    help='stop at the first occupied dyadic band')
    args = ap.parse_args()
    d, hist, witness, widths = solve(args.n, args.adaptive)
    print('D', d, 'attainers', hist[d], 'widths', widths)
    print('tail', sorted(hist.items()))
    for row in witness:
        print(''.join('+' if x==1 else '-' for x in row))
