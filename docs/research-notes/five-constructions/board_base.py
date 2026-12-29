#!/usr/bin/env python3
"""Replay the packet and recording rules. Python 3.10+, standard library."""

import os
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import groupby, permutations, product
from math import factorial, prod

cache = lru_cache(None)


@cache
def partitions(n, bound=None):
    if n == 0:
        return ((),)
    return tuple(
        (a,) + tail
        for a in range(min(n, bound or n), 0, -1)
        for tail in partitions(n - a, a)
    )


def content(c):
    return tuple(i + 1 for i, m in enumerate(c) for _ in range(m))


def weight(w, h):
    return tuple(w.count(k) for k in range(1, h + 1))


def trim(c):
    return tuple(c[: next((k + 1 for k in reversed(range(len(c))) if c[k]), 0)])


@cache
def permcontent(c):
    # Generate multiset permutations directly, even when some labels are absent.
    if not sum(c):
        return ((),)
    return tuple(
        (i + 1,) + tail
        for i, m in enumerate(c)
        if m
        for tail in permcontent(c[:i] + (m - 1,) + c[i + 1 :])
    )


def tables(a, b, c):
    """Multisets of triples with these margins, listed exactly once."""
    tab = []
    I = content(a)
    for J in permcontent(b):
        if any(I[t] == I[t + 1] and J[t] > J[t + 1] for t in range(len(I) - 1)):
            continue
        same = [
            t
            for t in range(len(I) - 1)
            if I[t : t + 2] == (I[t],) * 2 and J[t] == J[t + 1]
        ]
        for K in permcontent(c):
            if all(K[t] <= K[t + 1] for t in same):
                tab.append(tuple(zip(I, J, K)))
    return tab


def order(t):
    # With fixed margins, the shift by d times the sum of i is constant.
    d = len(t) + 1
    return (
        (
            sum(i * (d - j) for i, j, k in t),
            sum(i * k for i, j, k in t),
            sum(j * k for i, j, k in t),
        ),
        t,
    )


def replace(t, r, s, z):
    v = t[r]
    return tuple(sorted(t[:r] + (v[:s] + (z,) + v[s + 1 :],) + t[r + 1 :]))


def flags(t, axes):
    return Counter(
        (s, u, replace(t, r, s, u - 1))
        for r, x in enumerate(t)
        for s in axes
        if (u := x[s]) > 1
    )


def recolor(t, h):
    # Every occurrence has its own choice, also within a repeated triple.
    out = Counter()
    if os.getenv("ALL_COLORS") == "1":
        choices = product(range(1, h + 1), repeat=len(t))
    else:
        # Semistandardness of every leading profile permits this shortcut.
        choices = product(*(range(1, i + 1) for i, j, k in t))
    for R in choices:
        row = tuple(sorted((r, i) for r, (i, j, k) in zip(R, t)))
        # Negative indices on the sorted pairs put larger exponent vectors last.
        profile = tuple((-r, -i) for r, i in row)
        new = tuple(sorted((r, j, k) for r, (i, j, k) in zip(R, t)))
        out[(weight(R, h), profile, order(new))] += 1
    return out


def unpack(key):
    mu, profile, (_, H) = key
    P = tuple(
        tuple(-i for _, i in block) for r, block in groupby(profile, lambda z: z[0])
    )
    assert tuple(map(len, P)) == trim(mu)
    return P, H


def ssyt(P):
    return all(tuple(sorted(r)) == r for r in P) and all(
        len(a) >= len(b) and all(x < y for x, y in zip(a, b)) for a, b in zip(P, P[1:])
    )


def bitableau(t):
    return tuple(
        tuple((i, j) for i, j, k in t if k == r)
        for r in range(1, max(z[2] for z in t) + 1)
    )


def ballot(w):
    freq = Counter()
    for j in reversed(w):
        freq[j] += 1
        if j > 1 and freq[j - 1] < freq[j]:
            return False
    return True


def bottom(t):
    return tuple(j for i, j, k in sorted(t, key=lambda z: (z[0], -z[2], z[1])))


def naive(t):
    return tuple(i for i, j, k in sorted(t, key=lambda z: (z[1], -z[2], z[0])))


def rowword(P):
    return tuple(k for r in P[::-1] for k in r)


def merge(d, a, other, p):
    for key, x in other.items():
        v = (d.get(key, 0) + a * x) % p
        if v:
            d[key] = v
        else:
            d.pop(key, None)


def insert(bucket, deck, p, tag=None):
    """A packet is removed whenever p equal tickets are present.
    The first nonempty storage position encountered becomes a new pivot.
    tag, if supplied, follows the same additions as the deck."""
    while deck:
        l = max(deck)
        if l not in bucket:
            bucket[l] = (deck, tag)
            return l
        prev, assoc = bucket[l]
        amount = next(t for t in range(1, p) if (deck[l] + t * prev[l]) % p == 0)
        merge(deck, amount, prev, p)
        if tag is not None:
            merge(tag, amount, assoc, p)
    return None


def solve(a, b, c, p, record=False):
    tbl = sorted(tables(a, b, c), key=order)
    A = {}
    B = {}
    C = {}
    selected = []
    outputs = {}
    for t in tbl:
        if insert(A, flags(t, (0, 1, 2)), p) is None:
            assert ssyt(bitableau(t)) and ballot(bottom(t)) and ballot(naive(t))
            selected.append(t)
        if not record:
            continue
        tag = {t: 1}
        passed = insert(B, flags(t, (1, 2)), p, tag) is None
        assert passed == (ssyt(bitableau(t)) and ballot(bottom(t)))
        if not passed:
            continue
        deck = {}
        for u, r in tag.items():
            merge(deck, r, recolor(u, len(a)), p)
        v = insert(C, deck, p)
        assert v is not None
        P, H = unpack(v)
        assert ssyt(P) and weight(rowword(P), len(a)) == a
        assert (t in selected) == ballot(rowword(P))
        if t in selected:
            assert t == H
        outputs[t] = (P, H)
    return selected, outputs, len(tbl)


# Independent characters via the Frobenius alternant coefficient formula.
@cache
def chi(shape, cycles):
    h = len(shape)
    target = tuple(shape[i] + h - 1 - i for i in range(h))
    coeff = {tuple([0] * h): 1}
    for d in cycles:
        new = Counter()
        for e, y in coeff.items():
            for i in range(h):
                if e[i] + d <= target[i]:
                    new[e[:i] + (e[i] + d,) + e[i + 1 :]] += y
        coeff = new
    total = 0
    for perm in permutations(range(h)):
        sign = (-1) ** sum(x < y for r, x in enumerate(perm) for y in perm[r + 1 :])
        total += sign * coeff.get(tuple(x - y for x, y in zip(target, perm)), 0)
    return total


@cache
def g(a, b, c):
    v = 0
    for cyc in partitions(sum(a)):
        den = prod(j**m * factorial(m) for j, m in Counter(cyc).items())
        v += Fraction(chi(a, cyc) * chi(b, cyc) * chi(c, cyc), den)
    assert v.denominator == 1 and v >= 0
    return int(v)


def primes(n):
    return [i for i in range(n + 1, 3 * n + 7) if all(i % j for j in range(2, i))][:2]


def counts():
    for n in range(1, 7):
        shapes = [s for s in partitions(n) if n <= 4 or len(s) <= 3]
        num = tot = good = 0
        for a, b, c in product(shapes, repeat=3):
            expected = g(a, b, c)
            for p in primes(n):
                ans, _, size = solve(a, b, c, p)
                assert len(ans) == expected, (a, b, c, p, len(ans), expected)
                tot += size
                good += len(ans)
                num += 1
        print(
            f"count n={n}, p={primes(n)}, instances={num}, boards={tot}, accepted={good}",
            flush=True,
        )


@cache
def tableaux(shape, h):
    if not shape:
        return ((),)
    if not h:
        return ()
    rows = []
    for shorter in product(*(range(s, t + 1) for t, s in zip(shape, shape[1:] + (0,)))):
        for T in tableaux(trim(shorter), h - 1):
            rows.append(
                tuple(
                    ((T[i] if i < len(T) else ()) + (h,) * (w - shorter[i]))
                    for i, w in enumerate(shape)
                )
            )
    return tuple(rows)


def compositions(n, h):
    if h == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, h - 1):
            yield (i,) + rest


def recordings():
    for n in range(1, 6):
        h = 3
        shapes = [s for s in partitions(n) if len(s) <= h]
        number = assigned = full = 0
        for b, c in product(shapes, repeat=2):
            for p in primes(n):
                # Complete fibers before the ordinary bottom crystal extension.
                expected = set()
                for mu in shapes:
                    tags = solve(mu, b, c, p)[0]
                    for tag, P in product(tags, tableaux(mu, h)):
                        expected.add((P, tag))
                actual = []
                for a in compositions(n, h):
                    _, images, _ = solve(a, b, c, p, True)
                    number += 1
                    actual.extend(images.values())
                assert set(actual) == expected and len(actual) == len(expected)
                assigned += len(actual)
                full += len(actual) * len(tableaux(b, h))
        print(
            f"recording n={n}, p={primes(n)}, fibers tested={number}, bottom-high inputs={assigned}, implied full inputs={full}",
            flush=True,
        )


def examples():
    for a, b, c in [
        ((2, 2), (2, 2), (2, 2)),
        ((2, 1), (2, 1), (2, 1)),
        ((3, 2, 1),) * 3,
    ]:
        p = primes(sum(a))[0]
        labels, output, size = solve(a, b, c, p, True)
        print(
            "example",
            a,
            b,
            c,
            "p",
            p,
            "boards",
            size,
            "bottom high",
            len(output),
            "naive",
            sum(ballot(naive(t)) for t in output),
            "accepted",
            len(labels),
        )
        for t, (P, H) in output.items():
            if ballot(naive(t)):
                print("  ", t, "=>", P, H, "accepted" if t in labels else "rejected")


if __name__ == "__main__":
    for name in sys.argv[1:] or ["counts", "recordings", "examples"]:
        {"counts": counts, "recordings": recordings, "examples": examples}[name]()
