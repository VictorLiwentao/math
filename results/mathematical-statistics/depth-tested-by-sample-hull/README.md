# Depth tested by the convex hull of the same sample

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

For compact support the empirical depth tested by the sample hull converges uniformly to its population counterpart. For Gaussian data the hull expands without a bounded limit, and the same statistic converges uniformly to ordinary Tukey depth with an explicit rate.

[Proof (PDF)](depth-tested-by-sample-hull.pdf) · [LaTeX](depth-tested-by-sample-hull.tex) · [Cite](citation.bib)

Original question, Ilya Molchanov and Stanislav Nagy (2026), Section 7, Figure 6, and Section 8 on data-driven testing bodies. [Source](https://arxiv.org/abs/2610.26108)

The paper gives quantitative joint stability for compact bodies and a different Gaussian limit for a growing random hull. [Original empirical illustration](https://arxiv.org/abs/2610.26108)

**Significance estimate 69/100.** Justifies a same-sample procedure highlighted in the original paper and identifies its limit for an unbounded distribution. The compact-support argument extends the authors’ deterministic estimate. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/SampleHullUniformConsistency.lean). Independent mathematical review and priority confirmation are pending.
