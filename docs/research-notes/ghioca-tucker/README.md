# A rational counterexample to the Ghioca–Tucker conjecture in projective three-space

**Wentao Li** · First draft December 13, 2026 · Revised January 2, 2027

[Paper · 12 pages](dmm.pdf) · [LaTeX](dmm.tex) · [Proof audit](verification.md) · [Exact computation](check.py) · [Partial Lean formalization](lean/) · [First draft](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/31cb3c800aca62a8eb99bc660984aa2422ae33ee/problems/372/dmm.pdf)

A quintic endomorphism of projective three-space sends a smooth curve onto a conic in one step. Infinitely many algebraic points on the curve have finite orbits. Can a second polarized map commuting with an iterate give the curve itself a finite orbit?

**Theorem 1.1** gives a negative answer over the rationals. The curve is a complete intersection of degrees five and eight. The proof allows the auxiliary map to ramify along the quadric or move it to a different surface. The branch values of a Gauss map separate the pullback curves that a commuting map would have to identify.

**Theorem 7.1** varies a coefficient of the quintic. The resulting family varies in moduli and has dense preperiodic points even on the geometric generic curve. Its Green rank is one and its relative special dimension is two, with the definition of [DeMarco and Mavraki](https://arxiv.org/abs/2407.10894v2).

Both theorems have written proofs. The [Lean project](lean/) proves the [rational and generic fiber results](lean/DMM/FiberResults.lean), including primeness, density and periodic support. The [common-open theorem](lean/DMM/Theorems.lean#L42) includes variation in moduli and [rank one on parametrized test domains](lean/DMM/AnalyticPowers.lean#L59). The [commuting-map obstruction](lean/DMM/GeometricReduction.lean) still requires elliptic geometry, and the comparison with the global current remains a written step. Neither theorem is fully formalized.

## Relation to other work

The starting construction is due to [Henriksson](https://doi.org/10.5281/zenodo.24961306). [Zhang and Yang](https://hexagonmath.org/2612.02288v2) and [Zhu](https://hexagonmath.org/2612.06240v2) have also given counterexamples. The distinguishing features here are the explicit construction over ℚ in ambient dimension three and density on the geometric generic fiber of a varying family. No priority claim is made. See [the comparison and exact statement](verification.md).

## Reproduce

From this directory, with pdfLaTeX and Python 3.11 or later, run the following commands.

```sh
./build.sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python check.py > actual.log
diff -u checks.log actual.log
```

The script builds the forms from the lifting formula, compares them with [the integer coefficients](equations.txt) and checks the three Macaulay matrices in Table 1. The largest has 11,211 rows and 4,495 columns. See the [recorded output](checks.log). To check the formalized steps, follow the [Lean replay instructions](lean/README.md#replay). The source of each mathematical assertion and the role of AI tools are described in the paper.

## Versions

- [December 13, 2026](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/31cb3c800aca62a8eb99bc660984aa2422ae33ee/problems/372) · Original manuscript, equations and computations.
- [January 2, 2027](dmm.pdf) · Expanded the correspondence and order arguments, detailed generic-fiber density and both rank bounds, added the mixed-form proof and compared newer constructions. Added the partial Lean project.
