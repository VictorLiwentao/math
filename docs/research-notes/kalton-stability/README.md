# Stable metrics on separable reflexive Banach spaces with sharp distortion three

Wentao Li · First draft December 25, 2026 · Revised December 27, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Citation](citation.bib) · [Lean project](https://github.com/VictorLiwentao/kalton-stable-embeddings) · [Research notes](../)

[Previous manuscript and original credits](https://github.com/VictorLiwentao/math/blob/c6773c12f64c4e964566fd458f604cbb0d9e7ad8/docs/research-notes/kalton-stability/paper.pdf) · [Original BibTeX](original.bib)

[Local formalization](lean/README.md) · [Axiom report](lean/audit.log) · [Nanoda report](lean/nanoda.log)

**Theorem A verified in Lean, December 25, 2026.** Theorem A constructs a stable metric D on every separable reflexive Banach space X, with norm distance divided by three ≤ D ≤ norm distance on all of X. The distortion three is best possible. The identity is a simultaneous coarse and uniform embedding, including on the unit ball.

Kalton’s Problem 6.2 is covered in full. For Problem 6.1 the theorem assumes separability. The paper answers the [ProofAtlas v36, status 12](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json) question ranked 418 in that edition. The number is edition-dependent. Use the mathematical title or the permanent problem ID in target.json. Kalton posed the question in [Problems 6.1 and 6.2, p. 412](https://kaltonmemorial.missouri.edu/assets/docs/qjm2007.pdf#page=20). His Theorem 2.1 goes in the reverse direction. See Section 6 and the [proof map](lean/README.md#proof-map) for the alternate implementation of the same theorem. The two corollaries citing prior literature have written proofs only.

## The two formal statements

* [Kalton.embedding](lean/Kalton/Scalars.lean#L42) gives the embedding on the entire space, for real and complex scalars.
* [Kalton.optimal](lean/Kalton/Sharp.lean#L159) rules out every distortion below three even on the closed unit ball of one real space isomorphic to ℓ².

[Build instructions](lean/README.md#reproduce) · [Kernel replay](lean/replay.log) · [Checksums](lean/SHA256SUMS)

## How to check it

1. **The domain.** The construction starts with a countable dense sequence of X and finite weak-star compact covers of the full dual unit ball. These exist for every separable reflexive space. No approximation property or Schauder basis is assumed. The closed unit ball and bounded sets enter the proof for compactness and stability. The final distance applies to all pairs of points simultaneously.

2. **The moving level.** At a fixed finite level, the second input is seen through finitely many evaluations. That fact alone cannot justify exchanging a minimum with a weak limit. In Lemma 4.1 the norming functionals for the first sequence against the fixed weak limit select one cell at each level. Their weak-star limit belongs to each selected cell. The minimizing rule in Lemma 3.1 forces the representatives to converge in dual norm. This controls evaluations against an arbitrary bounded second sequence even when its minimizing level varies. Each cell selection uses one ultrafilter-large set. Countable completeness is unnecessary.

3. **The metric.** The test in (3.1) is asymmetric. In the triangle proof one needs descendants through a specified point in one ordering and descendants retaining the representative in the other. Both are built into the covers. After symmetrizing, the maximum of a pseudometric and a metric is a metric. Capping it by a path through a fixed point preserves the triangle inequality because the radial cost is 1-Lipschitz. The lower bound survives at every finite stage.

4. **The limit.** A pointwise limit of stable metrics need not be stable. The finite metrics in (2.6) even use the original distance. Instead, put them and the final metric between two stable expressions made from finitely many comparisons. Apply both orders of limits to these same bounds. The width tends to zero by Lemma 2.1. This also covers equality of the limiting bounds and sequences with zero weak radii.

5. **The lower bound.** In (5.1) the last coordinate test takes its large value exactly when its two indices match the chosen basis vectors and are in increasing order. The norm includes the ordinary component norms. The two sequences have norms at most two. On dividing by two, the ordered limits force a ratio of at least three for every stable target.

The target can be any stable metric space. No assertion of a stable equivalent Banach norm, translation invariance, superstability or a general nonseparable embedding is needed. Corollary 5.1 also deals with coarse maps from separable spaces whose image may fail to be separable. Corollary 5.2 concerns comparisons over countable ranges.

## Prior work and scope of the search

* [Kalton (2007)](https://doi.org/10.1093/qmath/ham018), [Baudier (2022), Problem 3](https://arxiv.org/abs/1409.7738) and [Baudier–Lancien, Chapter 11, Problems 31 and 32](https://arxiv.org/abs/2512.00817v1) state the questions.
* [Baudier–Schlumprecht–Zsák](https://arxiv.org/abs/2309.11391) prove an iterated comparison for the original metric (Theorem 13, factor five in v1). This is weaker than constructing one bi-Lipschitz metric with exact equality of the limits. [Baudier–Lancien (2015)](https://arxiv.org/abs/1503.06089) strengthen the embedding in the reverse direction.
* [Ben Yaacov–Berenstein–Ferri](https://arxiv.org/abs/0901.1003) treat translation-invariant metrics in group representations. [Braga–Swift](https://arxiv.org/abs/1704.04468) require a superstable Banach target.
* Searches on December 25, 2026 included combinations of Kalton, reflexive, stable metric spaces, upper stability, cut stability, uniform and coarse embedding in arXiv, Crossref, DataCite, Hexagon and available citation records for Kalton's paper. I found no previous proof of the full statement in those sources. Search coverage is incomplete. This is a research draft, with no external review or priority certification claimed.

## Reproduction

Run twice in the source directory with pdfLaTeX, or use latexmk -pdf paper.tex. References are embedded. The proof is analytic and uses no numerical search or computed table.

The source attributes the investigation to Wentao Li and the proof and drafting to ChatGPT (OpenAI).

