# The real Euclidean-to-power matrix functional need not be geodesically quasiconvex

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Along a geodesic of positive definite matrices, the induced real 2-to-p functional can be higher at the midpoint than at both endpoints for sufficiently small positive p. For p at least one it is log-convex.

[Proof (PDF)](geodesic-induced-quasinorm.pdf) · [LaTeX](geodesic-induced-quasinorm.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

A signed three-vertex quadratic form selects the extremizing vectors. A second-variation calculation then yields a strict counterexample. The intermediate range of exponents is not classified. [Exact formulation (3), Problem 23](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf)

Original question by Stanislav Nagy (2019), mixed induced matrix-norm question, also GeMS 2025 Problem 23. [Original source](https://www.sciencedirect.com/science/article/pii/S0167715219300586)

**Significance estimate 76/100.** Resolves the all-exponent matrix question and proves a stronger positive result in the norm range. The consequence for individual scatter-depth models depends on the model. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/GeodesicInducedNorm.lean). Independent mathematical review and priority confirmation are pending.
