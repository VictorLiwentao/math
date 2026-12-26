"""Rational checks for the weighted energy comparison. Python 3.10+.

The scalar and regular bounds are positive semidefinite comparisons
on the entire tested matrix. The test configuration uses the sup norm.
No finite test establishes the universal embedding theorem.
"""
from fractions import Fraction as F
from itertools import combinations, product


def scale(c, a):
    return [[c * x for x in row] for row in a]


def plus(a, b):
    return [[x + y for x, y in zip(v, w)] for v, w in zip(a, b)]


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(diagonal):
    return [[x if j == i else F(0) for j in range(len(diagonal))]
            for i, x in enumerate(diagonal)]


def inverse(a):
    n = len(a)
    b = [u + v for u, v in zip(a, eye([F(1)] * n))]
    for i in range(n):
        j = next(j for j in range(i, n) if b[j][i])
        b[i], b[j] = b[j], b[i]
        b[i] = [x / b[i][i] for x in b[i]]
        for j in range(n):
            if i != j:
                b[j] = [x - b[j][i] * y for x, y in zip(b[j], b[i])]
    return [row[n:] for row in b]


def psd(a):
    assert a == [list(row) for row in transpose(a)]
    while a:
        p = a[0][0]
        v = a[0][1:]
        if p < 0 or (p == 0 and any(v)):
            return False
        b = [row[1:] for row in a[1:]]
        if p:
            b = [[z - x * y / p for z, y in zip(row, v)] for row, x in zip(b, v)]
        a = b
    return True


def lap(n, weights, absolute=False):
    a = eye([F(0)] * n)
    for (i, j), w in zip(combinations(range(n), 2), weights):
        a[i][i] += w
        a[j][j] += w
        a[i][j] = a[j][i] = w if absolute else -w
    return a


def norm(x):
    return max(abs(c) for c in x)


def verify(x, alpha, beta):
    n = len(x)
    edges = list(combinations(range(n), 2))
    la, lb = lap(n, alpha), lap(n, beta)
    if not psd(plus(la, scale(-1, lb))):
        return 0
    distances = [norm([u-v for u, v in zip(x[i], x[j])]) for i, j in edges]
    assert min(distances) > 0 and max(map(norm, x)) <= 1
    c = sum(w*d for w, d in zip(alpha, distances))
    assert c > 0 and sum(beta) == 1
    pi = [F(0)] * n
    for (i, j), a, b, d in zip(edges, alpha, beta, distances):
        pi[i] += b + a*d/c
        pi[j] += b + a*d/c
    assert sum(pi) == 4 and min(pi) > 0
    D = mul(eye([1/p for p in pi]), la)
    assert max(map(norm, mul(D, x))) <= c
    I = eye([F(1)] * n)
    for eps in (F(1, 2), F(1, 9), F(1, 32)):
        t = 1/(8*eps**2)
        R = inverse(plus(I, scale(t, D)))
        assert all(min(row) >= 0 and sum(row) == 1 for row in R)
        assert mul([pi], R) == [pi]
        rt = transpose(R)
        # R^T Q^T Q R <= 2 epsilon^2 Pi
        assert psd(plus(scale(2*eps**2, eye(pi)), scale(-1, mul(rt, mul(lb, R)))))
        # |Q R| <= |Q| R, so it suffices to test this larger matrix.
        absolute = lap(n, beta, absolute=True)
        assert psd(plus(scale(2, eye(pi)), scale(-1, mul(rt, mul(absolute, R)))))
        residue = plus(I, scale(-1, R))
        assert residue == scale(t, mul(R, D))
        assert sum(p*norm(v)**2 for p, v in zip(pi, mul(residue, x))) <= 4*(t*c)**2
    return 3


def main():
    x = [[F(0), F(0)], [F(1, 127), F(1, 64)], [F(-1), F(1, 3)]]
    tests = 0
    for a in product((F(0), F(1), F(2)), repeat=3):
        if a.count(0) >= 2:
            continue
        for u, v, w in product(range(4), repeat=3):
            if u+v+w == 3:
                tests += verify(x, a, [F(z, 3) for z in (u, v, w)])
    # Large alpha on very short edges, with all beta on a far pair.
    for m in (10, 100, 300):
        h = F(1, 2**m)
        x = [[F(0), F(0)], [h, h], [F(1), F(0)], [F(1), h]]
        a = [1/h, F(0), F(0), F(3), F(0), 1/h]
        b = [F(0), F(0), F(1), F(0), F(0), F(0)]
        assert verify(x, a, b) == 3
        tests += 3
    print(f"Passed {tests} weighted resolvent checks in exact rational arithmetic.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    main()
