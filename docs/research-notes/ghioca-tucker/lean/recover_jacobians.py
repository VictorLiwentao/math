"""Recover the eight chart certificates for the Jacobian tests at t=0.

All linear solves take place in F_101. After lifting the coefficients,
the remaining discrepancy is 101 times an integer polynomial. It becomes
the last signed summand in each certificate. No Lean source is modified.
"""

from collections import defaultdict
from itertools import combinations

from flint import nmod_mat
from recover_certificates import HERE, c, dense, monomials, signed, sparse

P = 101


def solve(forms, degrees, n, degree):
    """Solve for the last coordinate to the indicated power in this ideal."""
    zeros = dict.fromkeys(c.variables[n:], 0)
    terms = [[(e, int(v)) for e, v in c.Poly(f.subs(zeros), *c.variables[:n]).terms() if v]
             for f in forms]
    indices = {e: i for i, e in enumerate(monomials(n, degree))}
    cols = [(i, e) for i, d in enumerate(degrees) if degree >= d
            for e in monomials(n, degree - d)]
    matrix = nmod_mat(len(indices), len(cols) + 1, P)
    for j, (i, exp) in enumerate(cols):
        for power, coefficient in terms[i]:
            matrix[indices[tuple(a + b for a, b in zip(exp, power))], j] = coefficient
    goal = (0,) * (n - 1) + (degree,)
    matrix[indices[goal], len(cols)] = 1
    echelon, rank = matrix.rref()
    if rank != len(indices):
        raise ArithmeticError("Unexpected rank")
    h = [[] for _ in terms]
    start = 0
    for k in range(rank):
        j = next(j for j in range(start, len(cols)) if echelon[k, j])
        i, power = cols[j]
        start = j + 1
        v = int(echelon[k, len(cols)])
        if v:
            h[i].append((power, v))

    discrepancy = defaultdict(int)
    for poly, row in zip(terms, h, strict=True):
        for a, coeff in poly:
            for b, v in row:
                discrepancy[tuple(i+j for i, j in zip(a, b))] += v*coeff
    discrepancy[goal] -= 1
    if any(v % P for v in discrepancy.values()):
        raise ArithmeticError("Invalid modular identity")
    terms.append([((0,) * n, P)])
    h.append([(e, -v // P) for e, v in sorted(discrepancy.items()) if v])
    return terms, h


def verify(name, f, octic, d, targets):
    forms = c.singular_ideal(f, octic)
    for n, degree in enumerate(targets, 1):
        pairs = list(combinations(range(n), 2))
        selected = [p for p, (_, j) in zip(forms[2:], combinations(range(4), 2), strict=True)
                    if j < n]
        terms, h = solve([f, octic, *selected], [d, 8] + [d + 6]*len(pairs), n, degree)
        names = ['f', 'g'] + [f'd{i}{j}' for i, j in pairs] + ['modulus']
        ids, records = [], []
        for key, poly, row in zip(names, terms, h, strict=True):
            if not row:
                continue
            ids.append(key)
            fields = sparse(poly, 1), sparse(poly, -1), dense(signed(row, 1)), dense(signed(row, -1))
            records.append(f'def {key} : Pair :=\n  ⟨' + ',\n   '.join(fields) + '⟩\n')
        records.append('def witness := [' + ','.join(ids) + ']\n')
        path = HERE / 'DMM' / f'J{name}{n}Data.lean'
        if ''.join(records) not in path.read_text():
            raise ArithmeticError(f'Witness mismatch in {path.name}')
        print(path.name, "matches", flush=True)


if __name__ == '__main__':
    F, B = c.build()
    verify("Normal", c.q, B, 2, [8, 9, 16, 21])
    verify("Curve", F[2], B, 5, [8, 12, 23, 28])
