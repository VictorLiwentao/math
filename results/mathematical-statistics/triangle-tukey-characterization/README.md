# The Tukey depth of a uniform triangle determines its distribution

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

The uniform law on any nondegenerate triangle is uniquely determined by its Tukey depth, even among competing probability distributions that may have atoms.

[Proof (PDF)](triangle-tukey-characterization.pdf) · [LaTeX](triangle-tukey-characterization.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

Smooth arcs of the known depth contours determine projection probabilities below a threshold. A local argument recovers the measure across all three vertex regions. The unrecovered boundaries have zero mass. [Earlier contour calculations and characterization results](https://arxiv.org/abs/1809.10925)

Original question by Stanislav Nagy (2019), Problem 1, the uniform-triangle question. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf)

**Significance estimate 82/100.** Settles the named triangle reconstruction problem. It explains why corners in depth contours need not prevent characterization, without assuming smoothness of the competing law. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/TriangleDepthIdentification.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Any competing probability law with the same depths on the plane equals the uniform law. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L52) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/TriangleDepthIdentification.lean#L1219) · [Release and verification](../../../docs/research-release-3.md)
