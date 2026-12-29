"""Exact small tests for the two matching graphs, Python 3.10+ and SymPy.
Implements the determinantal evaluation, not literal enumeration of matchings.
The reference KL recurrence is used only as a comparator.
"""

from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, prod
import sympy as sy
import sys


def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


def clean(d):
    return {k: v for k, v in d.items() if v}


def add(d, e, c):
    for k, x in e.items():
        a = d.get(k, 0) + x * c
        if a:
            d[k] = a
        else:
            d.pop(k, None)


def kernel(rows, K=None):
    # Integral row reduction. Each nonpivot column gives one free parameter.
    piv = {}
    for row in rows:
        t = clean(row)
        if K:
            t = {j: K.convert(a) for j, a in t.items()}
        while t:
            j = max(t)
            if j not in piv:
                if K:
                    piv[j] = {k: v / t[j] for k, v in t.items()}
                    break
                g = gcd(*t.values())
                piv[j] = t if g == 1 else {k: v // g for k, v in t.items()}
                break
            b = piv[j]
            if K:
                add(t, b, -t[j])
                continue
            g = gcd(t[j], b[j])
            c = t[j] // g
            if b[j] != g:
                t = {k: v * (b[j] // g) for k, v in t.items()}
            add(t, b, -c)
    return piv


def tables(w, h, K=None):
    # h[s][t] = -alpha_t(alpha_s^vee). A decoration is a sorted tuple.
    n, r = len(w), len(h)
    S = sorted(range(1 << n), key=int.bit_count)
    entries = defaultdict(list)
    total = 0
    for A in S[1:]:
        for B in S:
            d = A.bit_count() - B.bit_count()
            if d < 0:
                break
            for m in combinations_with_replacement(range(r), d):
                entries[A].append((B, m, total))
                total += 1

    @cache
    def fall(A, i):
        if not A >> i & 1:
            return {(A | 1 << i, ()): 1}
        f = {(A, (w[i],)): 1}
        for j in range(i):
            if c := h[w[j]][w[i]]:
                add(f, fall(A, j), c)
        return f

    @cache
    def move(A, s):
        f = {}
        for i, t in enumerate(w):
            if t == s:
                add(f, fall(A, i), 1)
        return f

    def equations():
        for A in S:
            for s in range(r):
                out = defaultdict(Counter)
                for (B, m), c in move(A, s).items():
                    for C, p, j in entries[B]:
                        out[C, tuple(sorted(p + m))][j] += c
                for B, m, j in entries[A]:
                    for (C, p), c in move(B, s).items():
                        out[C, tuple(sorted(p + m))][j] -= c
                yield from out.values()

    piv = kernel(equations(), K)
    sol = []
    for j in range(total):
        if j not in piv:
            sol.append({j: K.one if K else 1})
        else:
            t = {}
            for k, c in piv[j].items():
                if k != j:
                    add(t, sol[k], -c if K else Fraction(-c, piv[j][j]))
            sol.append(t)
    # X_s = 1 on evaluation, so decoration can now be forgotten.
    ans = defaultdict(lambda: defaultdict(dict))
    for A, L in entries.items():
        for B, m, j in L:
            if sol[j]:
                add(ans[A][B], sol[j], 1)
    return ans, total, total - len(piv)


def group(h, K=None):
    # Matrices of simple reflections acting on the right of a word matrix.
    # Matrices stored by columns. For a real root, the sign gives the length change.
    r = len(h)
    e = tuple(tuple(int(i == j) for i in range(r)) for j in range(r))
    if K:
        e = tuple(tuple(K(a) for a in col) for col in e)

    @cache
    def mul(x, s):
        return tuple(
            tuple(a + h[s][t] * b for a, b in zip(v, x[s])) for t, v in enumerate(x)
        )

    def down(x, s):
        v = sum(x[s])
        return bool(K.to_sympy(v) < 0) if K else v < 0

    @cache
    def length(x):
        if x == e:
            return 0
        s = next(i for i in range(r) if down(x, i))
        return 1 + length(mul(x, s))

    @cache
    def kl(x):
        if x == e:
            return {(x, 0): 1}
        s = next(i for i in range(r) if down(x, i))
        v = mul(x, s)
        c = Counter()
        for (y, k), a in kl(v).items():
            c[mul(y, s), k] += a
            c[y, k + (-1 if down(y, s) else 1)] += a
            if k == 1 and down(y, s):
                for z, b in kl(y).items():
                    c[z] -= a * b
        return clean(c)

    return e, mul, down, length, kl


def check(word, h, verbose=False, K=None):
    if K:
        h = tuple(tuple(K.convert(c) for c in row) for row in h)
    w = [int(c) - 1 for c in word]
    e, mul, down, length, kl = group(h, K)
    masks = defaultdict(list)
    for a in product((0, 1), repeat=len(w)):
        x, D, z = e, 0, []
        for i, (b, s) in enumerate(zip(a, w)):
            if down(x, s):
                D |= 1 << i
            zi = b * ((K.one if K else 1) + sum(z[j] * h[w[j]][s] for j in range(i)))
            assert zi == b * sum(x[s])
            z.append(zi)
            if b:
                x = mul(x, s)
        masks[x].append(("".join(map(str, a)), D, z))
    v = x
    assert length(v) == len(w)
    T, size, colors = tables(w, h, K)
    if K:
        ring = K.poly_ring(*sy.symbols("t0:" + str(colors + 1)))
        free = sorted({k for L in T.values() for c in L.values() for k in c})
        param = dict(zip(free, ring.gens))
    got = Counter()
    kept = []
    for x, F in masks.items():

        def ev(B):
            return [prod(z[i] for i in bits(B)) for _, _, z in F]

        from sympy.polys.matrices import DomainMatrix

        if K:
            base = DomainMatrix(
                [[K.convert(v) for v in ev(D)] for _, D, _ in F], (len(F), len(F)), K
            )
            assert base.det()
        else:
            base = sy.Matrix.hstack(*(sy.Matrix(ev(D)) for _, D, _ in F))
            assert base.det() != 0
        for d in sorted({D.bit_count() for _, D, _ in F}):
            lower = [ev(D) for _, D, _ in F if D.bit_count() < d]
            cur = [(a, D) for a, D, _ in F if D.bit_count() == d]
            columns = []
            for a, D in cur:
                col = [0] * len(F)
                for B, comb in T[D].items():
                    if K:
                        lin = sum((param[j] * c for j, c in comb.items()), ring.zero)
                    else:
                        lin = sum(c * sy.Symbol("t" + str(j)) for j, c in comb.items())
                    for i, u in enumerate(ev(B)):
                        col[i] += lin * u
                columns.append(col)
            bare = [ev(D) for _, D in cur]
            # Lexicographically first largest independent column set.
            if K:
                # Fraction-free column elimination over the polynomial ring.
                # No division or reduction to floating point is needed here.
                echelon = []
                piv = []
                for i, col in enumerate(lower + columns + bare):
                    z = [ring.one * c for c in col]
                    for j, t in echelon:
                        if z[j]:
                            z = [x * t[j] - y * z[j] for x, y in zip(z, t)]
                    j = next((l for l, x in enumerate(z) if x), None)
                    if j is not None:
                        echelon.append((j, z))
                        piv.append(i)
            else:
                M = sy.Matrix(lower + columns + bare).T
                piv = M.to_DM().rref()[1]
            assert tuple(piv[: len(lower)]) == tuple(range(len(lower)))
            assert len(piv) == len(lower) + len(cur)
            for i, (a, D) in enumerate(cur, len(lower) + len(cur)):
                if i in piv:
                    got[x, len(w) - length(x) - 2 * d] += 1
                    if x == e:
                        kept.append((a, d))
            if verbose and not K and x == e and len(cur) > 1:
                print(
                    "  masks",
                    [a for a, D in cur],
                    "d",
                    d,
                    "lower, routed, bare matrix",
                    M.tolist(),
                    "pivots",
                    piv,
                )
    assert dict(got) == kl(v), (word, got, kl(v))
    print(
        f'{word or "empty":8} slots={size:5} colors={colors:3} endpoints={len(masks):3} masks={2**len(w):3} kept={sum(got.values()):3} identity={kept}',
        flush=True,
    )
    return len(masks), 2 ** len(w), sum(got.values())


def typeA(r):
    return tuple(
        tuple(-2 if s == t else int(abs(s - t) == 1) for t in range(r))
        for s in range(r)
    )


if __name__ == "__main__":
    verbose = "-v" in sys.argv
    tests = [
        (w, typeA(max(map(int, w), default=0)))
        for w in (
            "",
            "1",
            "12",
            "121",
            "132",
            "1232",
            "2132",
            "12321",
            "21323",
            "13231",
        )
    ]
    # Infinite dihedral, affine A2, universal rank 3. No truncation of the groups.
    tests += [
        ("12121", ((-2, 2), (2, -2))),
        ("12312", ((-2, 1, 1), (1, -2, 1), (1, 1, -2))),
        ("12321", ((-2, 2, 2), (2, -2, 2), (2, 2, -2))),
    ]
    if "--long" in sys.argv:
        tests.append(("121321", typeA(3)))
    if "--multiple" in sys.argv:
        tests = [
            ("12312", ((-2, 2, 1), (2, -2, 1), (1, 1, -2))),
            ("12312", ((-2, 2, 2), (2, -2, 2), (2, 2, -2))),
            ("121321", ((-2, 2, 1), (2, -2, 1), (1, 1, -2))),
            ("121321", ((-2, 2, 2), (2, -2, 2), (2, 2, -2))),
            ("234123", typeA(4)),
            ("124321", ((-2, 1, 0, 0), (1, -2, 1, 1), (0, 1, -2, 0), (0, 1, 0, -2))),
        ]
    if "--s4" in sys.argv:
        h = typeA(3)
        e, mul, down, _, _ = group(h)

        def reduced(x, w):
            yield (w, h)
            for s in range(3):
                if not down(x, s):
                    yield from reduced(mul(x, s), w + str(s + 1))

        tests = list(reduced(e, ""))
    totals = [check(w, h, verbose) for w, h in tests]
    if "--golden" in sys.argv:
        K = sy.QQ.algebraic_field((1 + sy.sqrt(5)) / 2)
        for word in ("1212", "12121"):
            totals.append(check(word, ((-2, K.unit), (K.unit, -2)), K=K))
    print(
        "Passed",
        len(totals),
        "words. Endpoint blocks, masks, survivors:",
        *map(sum, zip(*totals)),
    )
