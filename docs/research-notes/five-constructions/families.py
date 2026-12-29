"""Endpoint row spaces, in degree one, computed over the rational function field."""
from itertools import product
from collections import defaultdict
from sympy import Matrix, Symbol, cancel
from kl_base import group, tables, typeA, bits


def rows(word, h):
    w = [int(c)-1 for c in word]
    n = len(w)
    e, mul, down, length, kl = group(h)
    fibers = defaultdict(list)
    words = {}
    for a in product((0, 1), repeat=n):
        x, D, z = e, 0, []
        for i,(on,s) in enumerate(zip(a,w)):
            if down(x,s):
                D |= 1 << i
            z.append(on * sum(x[s]))
            if on:
                x = mul(x,s)
        fibers[x].append((D,z))
        if sum(a) == length(x):
            words[x] = ''.join(str(s+1) for on,s in zip(a,w) if on) or 'e'
    v = x
    assert length(v) == n
    T, _, _ = tables(w,h)
    dim = kl(v)
    lines = defaultdict(list)
    for x,F in fibers.items():
        if not dim.get((x,n-length(x)-2),0):
            continue
        Z = Matrix([z for _,z in F])
        def ev(B):
            if not B:
                return Matrix.ones(len(F),1)
            i, = bits(B)
            return Z[:,i]
        low = [ev(0)]
        for D,z in F:
            if D.bit_count() != 1:
                continue
            col = Matrix.zeros(len(F),1)
            for B, terms in T[D].items():
                col += ev(B)*sum(c*Symbol(f't{j}') for j,c in terms.items())
            low.append(col)
        annihilator = Matrix.hstack(*low).T.nullspace()
        A = Matrix.hstack(*annihilator).T*Z[:,::-1]
        r,piv = A.rref(simplify=cancel)
        assert len(piv) == dim[x,n-length(x)-2]
        lines[tuple(tuple(map(cancel,r.row(i))) for i in range(len(piv)))].append(words[x])
    print(word)
    for key, value in lines.items():
        print(key,' '.join(sorted(value,key=lambda t:(len(t),t))))
    return lines


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    spaces = rows('234123',typeA(4))
    u = (1, 0, 0, 0, -1, 0)
    w = (0, 1, 0, 0, 0, -1)
    v = tuple(a+b for a,b in zip(u,w))
    assert 'e' in spaces[u,w] and '1' in spaces[u,]
    assert '4' in spaces[w,] and '32' in spaces[v,]
    for a,b in ((u,w),(u,v),(w,v)):
        assert Matrix([a,b]).rank() == 2
    rows('121321',((-2,2,2),(2,-2,2),(2,2,-2)))
