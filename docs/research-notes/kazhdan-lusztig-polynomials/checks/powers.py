"""Compare all prefix ranks over characteristic zero, before and after powering.

Uses the commutator solver in check.py. The columns here are written in
stalk coordinates before taking a power. An exact integer substitution witnesses each generic lower bound.
"""
from collections import Counter, defaultdict
from itertools import product
from math import prod

import sympy as sp
from random import Random
from check import bits, group, tables, typeA


def compare(word, h):
    w = tuple(int(i) - 1 for i in word)
    e, mul, down, length, _ = group(h)
    masks = defaultdict(list)
    for a in product((0, 1), repeat=len(w)):
        x, defect, values = e, 0, []
        for i, (letter, chosen) in enumerate(zip(w, a)):
            if down(x, letter):
                defect |= 1 << i
            values.append(chosen * sum(x[letter]))
            if chosen:
                x = mul(x, letter)
        masks[x].append((a, defect, values))
    assert length(x) == len(w)
    table, _, _ = tables(w, h)
    stats = Counter(words=1)
    rng = Random(20261213)
    for F in masks.values():
        def col(B):
            return sp.Matrix([prod(z[i] for i in bits(B)) for _, _, z in F])

        basis = sp.Matrix.hstack(*(col(D) for _, D, _ in F))
        dual = basis.inv()
        for d in sorted({D.bit_count() for _, D, _ in F}):
            ids = [i for i, (_, D, _) in enumerate(F) if D.bit_count() == d]
            b = len(ids)
            routed = sp.zeros(len(F), b)
            for j, i in enumerate(ids):
                for B, terms in table[F[i][1]].items():
                    coef = sum(c * sp.Symbol(f't{k}') for k, c in terms.items())
                    routed[:, j] += coef * col(B)
            coords = dual * routed
            for i, (_, D, _) in enumerate(F):
                if D.bit_count() > d:
                    assert coords[i, :] == sp.zeros(1, b)
            A = coords[ids, :]
            # Rank increments of coordinate columns give every prefix rank.
            # A specialized powered rank is a lower bound on the generic
            # powered rank. Im(A^b) is contained in Im(A), even after
            # adding any prefix. Equality of the outer bounds certifies
            # all intermediate generic ranks using exact arithmetic.
            subst = {x: rng.randrange(1, 10**6) for x in sorted(A.free_symbols, key=str)}
            sample = A.xreplace(subst)
            powered = sample**b
            assert (sample*sample).to_DM().rank() == A.to_DM().rank()
            stats['blocks'] += 1
            if b > 1 and A != sp.zeros(b):
                stats['nonzero_multimask_blocks'] += 1
            choices = []
            for positions in (range(len(w)), sorted(range(len(w)), key=w.__getitem__)):
                inds = sorted(range(b), key=lambda i: tuple(F[ids[i]][0][j] for j in positions))
                eye = sp.eye(b)[:, inds]
                def prefix(T):
                    piv = T.row_join(eye).to_DM().rref()[1]
                    return sum(i < b for i in piv), tuple(inds[i-b] for i in piv if i >= b)
                first = prefix(A)
                assert first == prefix(powered), (word, d, first, prefix(powered))
                stats['prefixes'] += b + 1
                choices.append(set(first[1]))
            if choices[0] != choices[1]:
                stats['order_changes'] += 1
    return stats


def s4():
    h = typeA(3)
    e, mul, down, _, _ = group(h)
    def visit(x, s):
        yield s, h
        for i in range(3):
            if not down(x, i):
                yield from visit(mul(x, i), s + str(i+1))
    yield from visit(e, '')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    tests = [*s4(), ('12121', ((-2, 2), (2, -2))),
             ('12312', ((-2, 1, 1), (1, -2, 1), (1, 1, -2))),
             ('121321', ((-2, 2, 1), (2, -2, 1), (1, 1, -2))),
             ('121321', ((-2, 2, 2), (2, -2, 2), (2, 2, -2)))]
    totals = sum((compare(w, h) for w, h in tests), Counter())
    print('Generic image and powered prefix ranks agree in both orders.')
    for key in ('words', 'blocks', 'nonzero_multimask_blocks', 'prefixes', 'order_changes'):
        print(key, totals[key])
