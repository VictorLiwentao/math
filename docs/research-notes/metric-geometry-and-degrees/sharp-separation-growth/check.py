"""Exact checks of the heat identities and the hypercube argument. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def heat_test(edges, labels, u, v):
    """Check algebraic identities with exact reversible kernels P_u and P_v.

    We use P=I+G/a and positive powers of P for the two kernels, so they
    commute with G and are self-adjoint. The derivative formulas only require
    these kernels and the tangent vectors G P_u and -G P_v.
    """
    states = range(len(labels))
    alphabet = range(max(labels)+1)
    pairs = list(product(states, repeat=2))
    tags = list(product(alphabet, repeat=2))
    f = [2, -1, 4, 8]
    c = {(x, y): F(0) for x, y in pairs}
    for (x, y), w in zip(((0, 1), (1, 2), (2, 3), (0, 3), (0, 2)), edges):
        c[x, y] = c[y, x] = F(w, abs(f[x]-f[y]))
    m = [sum(c[x, y]*(f[x]-f[y])**2 for y in states) for x in states]
    assert min(m) > 0
    assert sum(m) == sum(c[x, y]*(f[x]-f[y])**2 for x, y in pairs)

    def generator(p):
        return {(x, a): sum(c[x, y]*(p[y, a]-p[x, a]) for y in states)/m[x]
                for x in states for a in alphabet}

    def kernel(k):
        p = {(x, a): F(labels[x] == a) for x in states for a in alphabet}
        for _ in range(k):
            g = generator(p)
            p = {z: p[z]+g[z]/2 for z in p}
        assert min(p.values()) >= 0
        assert all(sum(p[x, a] for a in alphabet) == 1 for x in states)
        return p

    p, q = kernel(u), kernel(v)
    gp, gq = generator(p), generator(q)
    h = {(a, b): F(a*a-b*b, 1+a+b) for a, b in tags}

    def pair(q, p):
        return sum(m[x]*f[x]*q[x, a]*p[x, b]*h[a, b]
                   for x in states for a, b in tags)

    def gradient(q, p, x, y):
        return sum(q[x, a]*(p[x, b]-p[y, b])*h[a, b] for a, b in tags)

    # Antisymmetrized derivative of F. Ordered edges have the factor 1/2.
    derivative = pair(q, gp)-pair(gq, p)
    dual = -sum(c[x, y]*(f[x]-f[y])*(gradient(q, p, x, y)+gradient(p, q, x, y))
                for x, y in pairs)/2
    assert derivative == dual

    def average(p):
        return {(x, a): sum(p[x, b]*h[a, b] for b in alphabet)
                for x in states for a in alphabet}

    U, GU = average(p), average(gp)
    diss = sum(m[x]*(gq[x, a]*U[x, a]**2-2*q[x, a]*U[x, a]*GU[x, a])
               for x in states for a in alphabet)
    direct = sum(c[x, y]*q[x, a]*(U[x, a]-U[y, a])**2
                 for x, y in pairs for a in alphabet)
    assert diss == direct
    assert sum(c[x, y]*gradient(q, p, x, y)**2 for x, y in pairs) <= diss
    return derivative != 0


def cube_test():
    tested = 0
    for k in range(1, 5):
        vertices = range(2**k)
        edges = [(x, x ^ (1 << i)) for x in vertices for i in range(k)]
        for mask in range(1, 1 << len(vertices)):
            m = mask.bit_count()
            inside = sum((mask >> x) & (mask >> y) & 1 for x, y in edges)
            # inside/m <= log_2(m), with no floating point logarithm.
            assert (1 << inside) <= m**m
            tested += 1
    moments = 0
    for h in range(1, 33):
        for j in range(1, h+1):
            moment = sum(comb(h, i)*(2*i-h)**(2*j) for i in range(h+1))
            assert moment*2**j >= 2**h*comb(h, j)*factorial(2*j)
            moments += 1
    return tested, moments


if __name__ == "__main__":
    cases = [heat_test(e, labels, u, v)
             for e in product((1, 4), (0, 2), (1, 5), (0, 3), (0, 6))
             for labels in [(0, 0, 1, 1), (0, 1, 0, 2), (0, 1, 2, 3)]
             for u, v in [(0, 2), (1, 1), (1, 3)]]
    assert len(cases) == 288 and sum(cases) > 100
    print(len(cases), "reversible-kernel identities checked")
    print(sum(cases), "nonzero derivatives")
    sets, moments = cube_test()
    print(sets, "nonempty cube subsets and", moments, "even moments checked")
