"""Finite consistency checks for Sections 2-4. Uses only Python's standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def inverse(a):
    n = len(a)
    b = [[F(v) for v in row] + [F(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for i in range(n):
        assert b[i][i]  # the matrices here are strictly diagonally dominant M-matrices
        b[i] = [v/b[i][i] for v in b[i]]
        for j in range(n):
            if j != i:
                b[j] = [x - b[j][i]*y for x,y in zip(b[j],b[i])]
    return [row[n:] for row in b]


def run(c, lam, g):
    n = len(c)
    V = range(n)
    arcs = [(i,j) for i in V for j in V if c[i][j]]
    d = [lam[i]+sum(c[i]) for i in V]
    inv = inverse([[d[i] if i == j else -c[i][j] for j in V] for i in V])
    R = [[inv[i][j]*lam[j] for j in V] for i in V]
    G = [sum(R[i][j]*g[j] for j in V) for i in V]
    for i in V:
        assert sum(R[i]) == 1
        for j in V:
            assert lam[i]*R[i][j] == lam[j]*R[j][i]
        assert sum(lam[j]*inv[j][i]*d[i] for j in V) == d[i]
    # Confirm the exact factor two, including direct returns to the same leaf.
    edge = sum(c[i][j]*(G[i]-G[j])**2 for i,j in arcs)
    err = sum(lam[i]*(G[i]-g[i])**2 for i in V)
    trace = sum(lam[i]*R[i][j]*(g[i]-g[j])**2 for i in V for j in V)
    assert 2*err + edge == trace
    # A non-gradient antisymmetric increment and the exact signed martingale identity.
    def u(i,j):
        return F((i+1)*(j+1)*(i-j),3) if abs(i-j)<=2 else F(0)
    b = [sum(c[i][j]*u(i,j) for j in V)/d[i] for i in V]
    # Second moment of the signed sum over the stopped path from each initial vertex.
    v = [sum(c[i][j]*u(i,j) for j in V) for i in V]
    mean = [sum(inv[i][j]*v[j] for j in V) for i in V]
    var = [sum(c[i][j]*(u(i,j)**2+2*u(i,j)*mean[j]) for j in V) for i in V]
    second = sum(lam[i]*inv[i][j]*var[j] for i in V for j in V)
    assert 0 <= second <= sum(c[i][j]*u(i,j)**2 for i,j in arcs)
    paths = 0
    for k in range(1,5):
        for path in product(V, repeat=k):
            if not all(c[i][j] for i,j in zip(path,path[1:])):
                continue
            def vals(p):
                mass = F(lam[p[0]]*lam[p[-1]], d[p[-1]])
                z, mart = F(0), -b[p[-1]]
                for i,j in zip(p,p[1:]):
                    mass *= F(c[i][j],d[i])
                    z += u(i,j)
                    mart += u(i,j)-b[i]
                return mass,z,mart
            m,z,fwd = vals(path)
            rev,y,back = vals(path[::-1])
            assert m == rev and z == -y and 2*z == fwd-back
            paths += 1
    # At p=3/2, choose lengths |i-j|^2 so all powers below are rational.
    # The energy check only uses nonnegative lengths, without a triangle inequality.
    e = [sum(c[i][j]*abs(i-j)**3 for j in V) for i in V]
    for h in [1,4,9]:
        budget = 7*h*int(h**0.5)
        wt = [lam[i]+F(e[i],budget) for i in V]
        inv2 = inverse([[wt[i]+sum(c[i]) if i == j else -c[i][j] for j in V] for i in V])
        long = [sum(c[i][j]*(i-j)**2 for j in V if (i-j)**2>h) for i in V]
        for i in V:
            assert sum(inv2[i][j]*e[j] for j in V) <= budget
            assert sum(inv2[i][j]*long[j] for j in V) <= 7*h
    return paths


if __name__ == "__main__":
    graphs = paths = 0
    rng = Random(2627)
    for n in [1,2,3,4]:
        pairs = list(combinations(range(n),2))
        for values in product([0,1,3],repeat=len(pairs)):
            c = [[0]*n for _ in range(n)]
            for (i,j),v in zip(pairs,values):
                c[i][j]=c[j][i]=v
            paths += run(c,[rng.randint(1,4) for _ in range(n)],
                         [rng.randint(-6,6) for _ in range(n)])
            graphs += 1
    print(f"Passed exact checks for {graphs} weighted graphs and {paths} path lists.")
