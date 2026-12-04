# The shortest prediction interval has infinite identifiable elicitation complexity

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Even the shortest interval’s length cannot be recovered from any fixed finite number of one-observation identification equations, including for smooth strongly log-concave densities close to a Gaussian.

[Proof (PDF)](shortest-interval-complexity.pdf) · [LaTeX](shortest-interval-complexity.tex) · [Cite](citation.bib)

A perturbation preserves all identification moments and the old interval’s mass while changing the density difference at its endpoints. The argument applies to any final link. [Prior direct-scoring results](https://arxiv.org/abs/1910.07912)

Original question by Rafael Frongillo and Ian A. Kash (2018), discussion of the smallest prediction interval, also §6 of the Biometrika version. [Original source](https://arxiv.org/abs/1506.07212v2)

**Significance estimate 81/100.** Determines the identifiable complexity in the published question and rules out finite reports even near a normal law. It addresses the one-observation identifiable class. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/ShortestIntervalIdentification.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

No finite family of one-observation identification equations can yield the shortest interval length through a link. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L105) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/ShortestIntervalIdentification.lean#L559) · [Release and verification](../../../docs/research-release-3.md)
