"""Exact finite checks of tree forms and test covariances. Use Python 3.10+."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")

r = F(1, 16)


def distances(n, code):
    """Decode a Pruefer string and compute all tree distances."""
    d = [[0 if i == j else n for j in range(n)] for i in range(n)]
    remaining = set(range(n))
    for i, a in enumerate(code):
        b = min(remaining - set(code[i:]))
        remaining.remove(b)
        d[a][b] = d[b][a] = 1
    a, b = remaining
    d[a][b] = d[b][a] = 1
    for k, i, j in product(range(n), repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def positive_definite(M):
    """Symmetric matrix test by exact Schur complements."""
    while M:
        pivot = M[0][0]
        if pivot <= 0:
            return False
        M = [[x - u[0] * y / pivot for x, y in zip(u[1:], M[0][1:])]
             for u in M[1:]]
    return True


def tree_tests():
    roots = 0
    comparisons = 0
    stars = 0
    for n in range(2, 6):
        V = range(n)
        for code in product(V, repeat=n-2):
            d = distances(n, code)
            forms = []
            for o in V:
                gram = [[r ** d[i][j] / (1-r*r) if d[o][i] == d[o][j] else F(0)
                         for j in V] for i in V]
                assert positive_definite(gram)
                forms.append(gram)
                roots += 1
                for v in V:
                    a = [int(x == 1) for x in d[v]]
                    # |<a,z>|^2 < 17^2 Q(z) for nonzero z.
                    assert positive_definite(
                        [[17**2 * gram[i][j] - a[i]*a[j] for j in V] for i in V])
                    stars += 1
            for X, Y in product(forms, repeat=2):
                factor = ((1+r)/(1-r))**2
                assert positive_definite(
                    [[factor * X[i][j] - Y[i][j] for j in V] for i in V])
                comparisons += 1
    assert ((1+r)/(1-r))**2 + F(1,8) < F(3,2)
    print(f"Trees: {roots} rootings, {comparisons} ordered comparisons, "
          f"{stars} adjacency tests.")


def cycle_tests():
    # Cycles check the edge-law identities only, without claiming spectral gaps.
    for n in range(3, 22):
        V = range(n)
        def edge(i, j):
            return int((i-j) % n in (1,n-1))
        errors = [[F(edge(i,j), 2*n) - F(1,n*n) for j in V] for i in V]
        beta = sum(abs(x) for row in errors for x in row) / 2
        covariance = sum(errors[i][j] * edge(i,j)/36 for i in V for j in V)
        assert 36*covariance == beta == 1 - F(2,n)
    print("Edge-law covariance and beta on cycles of orders 3 through 21 pass.")


if __name__ == "__main__":
    tree_tests()
    cycle_tests()
