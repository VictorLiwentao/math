"""Recompute the eight Bézout witnesses and compare the committed Lean constants.

Install ../requirements.txt. This program documents coefficient discovery only.
The Lean proofs reduce each identity independently in the kernel.
"""
from pathlib import Path
from math import lcm
import sys

from flint import fmpz_mat, nmod_mat

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as c


def monomials(n, degree):
    """List homogeneous exponents, with the last pure power first."""
    if n == 1:
        yield (degree,)
        return
    for j in range(degree + 1):
        for tail in monomials(n - 1, degree - j):
            yield (j,) + tail


def certificate(forms, degrees, n, degree):
    # Set coordinates following the nth to zero. Keep the nth homogeneous
    # coordinate until after solving for a multiple of its pure power.
    zero = dict.fromkeys(c.variables[n:], 0)
    polynomials = [c.Poly(f.subs(zero), *c.variables[:n]) for f in forms]
    terms = [[(exp, int(v)) for exp, v in p.terms() if v] for p in polynomials]
    indices = {e: i for i, e in enumerate(monomials(n, degree))}
    rows = [(i, e) for i, d in enumerate(degrees) for e in monomials(n, degree - d)]
    size = len(indices)
    mat = nmod_mat(size, len(rows), 101)
    entries = {}
    for j, (i, exp) in enumerate(rows):
        for power, coefficient in terms[i]:
            pos = indices[tuple(a + b for a, b in zip(exp, power))]
            mat[pos, j] = entries[pos, j] = coefficient
    reduced, rank = mat.rref()
    if rank != size:
        raise ArithmeticError("Unexpected rank")
    pivots = []
    start = 0
    for i in range(rank):
        j = next(j for j in range(start, len(rows)) if reduced[i, j])
        pivots.append(j)
        start = j + 1
    # Lift the original columns to Z. No modular value is used in the
    # final equality. Clear denominators in the exact rational solution.
    positions = {j: i for i, j in enumerate(pivots)}
    mat = fmpz_mat(size, size)
    for (i, j), coefficient in entries.items():
        if j in positions:
            mat[i, positions[j]] = coefficient
    target = fmpz_mat(size, 1)
    target[0, 0] = 1
    solution = mat.solve(target)
    den = lcm(*(int(q.denominator) for q in solution.entries()))
    multipliers = [[] for _ in forms]
    for j, idx in enumerate(pivots):
        i, exp = rows[idx]
        v = int(den * solution[j, 0])
        if v:
            multipliers[i].append((exp, v))
    return terms, multipliers, den


def signed(part, sign):
    return [(tuple(e[:-1]) + (0,) * (4 - len(e)), abs(v))
            for e, v in part if v * sign > 0]


def sparse(part, sign):
    return "[" + ",".join("⟨%d,%d,%d,%d⟩" % (v, *e) for e, v in signed(part, sign)) + "]"


def dense(part, k=0):
    if not part:
        return "nil" if k < 3 else "0"
    if k == 3:
        return str(part[0][1])
    result = "nil"
    for i in reversed(range(1 + max(e[k] for e, _ in part))):
        row = dense([(e, v) for e, v in part if e[k] == i], k+1)
        result = f"(cons {row} {result})"
    return result


def verify(name, forms, degrees, targets):
    source = (HERE / "DMM" / name).read_text()
    for j, target in enumerate(targets, 1):
        terms, multipliers, den = certificate(forms, degrees, j, target)
        records = []
        for letter, f, h in zip("XYZW", terms, multipliers, strict=True):
            fields = (sparse(f, 1), sparse(f, -1), dense(signed(h, 1)), dense(signed(h, -1)))
            records.append(f"def c{j}{letter} : Pair :=\n  ⟨" + ",\n   ".join(fields) + "⟩\n")
        records.append(f"def n{j} : ℕ := {den}\n")
        if "".join(records) not in source:
            raise ArithmeticError(f"Witness mismatch in {name}, chart {j}")
        print(name, j, "matches, denominator digits", len(str(den)), flush=True)


if __name__ == "__main__":
    F, B = c.build()
    verify("ChartData.lean", F, [5]*4, [5, 9, 13, 17])
    verify("OffChartData.lean", [c.q, F[2], B, F[0]], [2, 5, 8, 5], [8, 9, 13, 17])
