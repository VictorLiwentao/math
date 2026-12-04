# Distance comparisons can shatter arbitrarily many points on a smooth surface

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

On a single smooth surface arbitrarily close to constant negative curvature, classifiers comparing distances to two sites have infinite VC dimension. Compact real-analytic Riemannian manifolds have finite comparison VC dimension.

[Proof (PDF)](halfspace-vc-smooth-surfaces.pdf) · [LaTeX](halfspace-vc-smooth-surfaces.tex) · [Cite](citation.bib)

Original question, Xiongtao Dai and Sara López-Pintado (2021), Section 3, discussion of finite VC dimension before Proposition 3. [Source](https://doi.org/10.1080/01621459.2021.2011298)

The statistical obstruction concerns uniform approximation of the full comparison class. The manuscript also gives a sufficient condition using analytic geometry.

**Significance estimate 76/100.** Identifies a limitation of curvature-based regularity for nearest-site classification and gives an analytic sufficient condition. The obstruction already works on a surface. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/HyperbolicPlaneComparisons.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Strict shattering for smooth perturbations of the hyperbolic plane and flat torus. Compact real-analytic finiteness is in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/Statements/FifthResearchRelease.lean#L124) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/SolvedProblems/HyperbolicPlaneComparisons.lean#L1509) · [Release and verification](../../../docs/research-release-5.md)
