# Five constructions in combinatorics, probability and analysis

Research notes for Wentao Li, December 14, 2026. Prepared by ChatGPT (OpenAI). Start with [the PDF](constructions.pdf). The first page links to all five parts. The ranks below follow the December 5 archive, so use the names when comparing different lists.

## Claims and limits

| Archive entry | Where to read | What the argument gives | Limit on a claim of resolution |
|---|---|---|---|
| 421 · Kazhdan–Lusztig | pp. 2–7, Proposition 1.3 and Theorem 1.4 | Compatible ranks across endpoints. For two increasing rows, a path description of the full reduced stalks and their maps. The one-dimensional images realize every edge of a complete graph. | [Shunia](https://hexagonmath.org/pdf/2612.01387) already gives the nested selection in Theorem 1.1. Henriksson also proposed general solutions before the project's earlier draft. The map calculations refine that question. |
| 292 · Kronecker coefficients | pp. 8–10, Theorem 2.1 | The number of boards admitting a finite retiling equals the coefficient for all partition triples. A direct proof starts with the triple Cauchy identity. | The predicate implements a span test. A stricter requirement of no concealed cancellation or a polynomial-time test is unmet. |
| 189 · Binary deletion capacity | pp. 11–14, Theorems 3.1 and 3.3 | A nonnegative rational Bernstein series for capacity per surviving bit with a uniform error, and a coin procedure for that ratio at every bias. | [Zhang and Yang](https://hexagonmath.org/pdf/2612.02064) also give an explicit capacity series and simulate capacity. Their endpoint rate is stronger. The present sampling statement uses extra fair coins. |
| 336 · Square-lattice site threshold | pp. 15–17, Theorem 4.1 and Proposition 4.2 | A two-color prefix series. Its observable combined tail is exactly the fraction of unresolved words. The tail is exponentially small in depth, with unspecified constants. | Exact representation only. No closed form, identification with a familiar constant, or improved numerical estimate. |
| 241 · Real Grothendieck constant | pp. 18–20, Theorem 5.1 and Proposition 5.3 | A rational sequence with an explicit error, asymptotically sharp matrices and an exact rounding procedure using a finite random tensor degree. | Computability and asymptotically optimal rounding have precedents. The sums are impractical. There is no closed form or improved numerical bound. |

These are written proofs of the statements as formulated in the PDF. The draft makes no claim of priority, acceptance by a problem list, or Lean verification. The literature check was targeted and may miss related results. The findings of most interest for further review are the stalk maps in Theorem 1.4, the compatible simulation at both endpoints in Theorem 3.3 and the finite tensor degree in Proposition 5.3.

## Reproduce

The archive includes the source, PDF, check programs and unedited outputs from successful runs. Check the manifest before rebuilding.

```sh
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
sh check.sh
sh build.sh
```

The check scripts used CPython 3.12 and SymPy 1.14.0. The build needs pdfLaTeX, AMS, Latin Modern, microtype, mathtools, geometry, booktabs, xcolor, hyperref and pdfinfo. Two successive local builds produced the same bytes. Different TeX versions can change the PDF. The scripts do not need network access after installing dependencies.

Run a smaller selection with `sh check.sh families paths ensembles`. The full run includes the slower symbolic check of all reduced words of S4. Each test writes to a temporary file, and the runner compares it with the included log. Assertions must be enabled.

| Program | Coverage |
|---|---|
| nesting.py | 71 words and 6,808 comparisons along Bruhat order. A Hecke recurrence provides the reference dimensions. |
| families.py | Two explicit diagrams of degree-one row spaces with exact symbolic arithmetic. |
| paths.py | All 87,376 masks at 19,166 endpoints across the seven two-row words from S4 to S10. Tests the path bijection, cubes, degree counts and interval witnesses. |
| retile.py | 848 ordered partition triples. Exact character comparisons and integer retiling certificates. Literal small packings on 187 boards through size three. |
| ensembles.py | Small embedding moments, repetition laws, Bernstein elevation, numerical constants in the sample bounds and exact small sign ensembles. A synthetic three-term law tests the tensor recurrence. |
| crossings.py | Exact column transfer through height eight, with independent enumeration through height two. |

The programs do not prove the general theorems. In particular the scale of the actual sign grid and the initial positive series level prevents a direct numerical run. The sign tests use reduced sizes. Some diagnostics on tiny cases use floating point, including an entropy comparison. The corresponding averaging and rounding calculations use rational arithmetic.

## Provenance

The reference checkout is [VictorLiwentao/proofatlas-research-notes at 80a4dcf](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems). The test helpers kl_base.py and board_base.py are byte-for-byte copies of problems/421/notes/check.py and problems/292/verify.py at that commit. All six test drivers are in this package. The PDF links to the prior drafts and the relevant primary literature. The proof of the packing rule is independent of the earlier packet manuscript.
