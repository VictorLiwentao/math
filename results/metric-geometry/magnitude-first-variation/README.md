# Ellipsoids are the equality cases in the first-variation bound for magnitude

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Meckes predicted that every Euclidean convex body has small-scale magnitude derivative equal to half its first intrinsic volume. A filled equilateral triangle disproves the conjecture. Exactly the ellipsoids satisfy the proposed equality.

[Proof (PDF)](magnitude-first-variation.pdf) · [LaTeX](magnitude-first-variation.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The gap for the triangle of circumradius one is at least $\pi/(8\sqrt3)-3/16$. Equality in the general projection bound would require all projected first moments to come from one vector and all projected second moments to come from one quadratic form. Those requirements force the support function of an ellipsoid. The energy formula on ellipsoids and the identification of the derivative with signed maximal energy were established earlier. The theorem also settles the planar perimeter question Finch posed in 2026. [Ellipsoid energy](https://arxiv.org/abs/1312.0678) · [Derivative theorem](https://arxiv.org/abs/2610.13958) · [Finch, §7.8](https://arxiv.org/abs/2611.31045)

Original question by Mark W. Meckes (2019), Conjecture 5, published in Mathematika in 2020. [Original source](https://arxiv.org/abs/1904.08923)

**Significance estimate 83/100.** Disproves a seven-year-old conjecture and classifies equality on every Euclidean convex body. The positive ellipsoid case follows from earlier energy formulas. The written proof awaits independent mathematical review and Lean verification. The priority assessment is provisional.

## Formal statement and proof

The derivative identity and positive ellipsoid case have earlier sources. The equality classification and strict triangle witness are the claims under review. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L79) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/MagnitudeFirstVariationClassification.lean#L1709) · [Release and reproduction instructions](../../../docs/research-release-2.md)
