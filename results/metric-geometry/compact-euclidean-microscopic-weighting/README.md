# Microscopic weightings on arbitrary compact Euclidean sets

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

Every compact Euclidean set has a distributional microscopic weighting after transport to fixed coordinates. Convergence is strong in a negative Sobolev norm at linear rate. The limit uniquely maximizes the completed distance energy.

[Proof (PDF)](compact-euclidean-microscopic-weighting.pdf) · [LaTeX](compact-euclidean-microscopic-weighting.tex) · [Cite](citation.bib)

Original question, Emily Roff and Simon Willerton (2026), Section 6.2–6.3, compact-set extension in fixed support coordinates. [Source](https://arxiv.org/abs/2607.05349v2)

**Significance estimate 80/100.** Extends a finite-space and explicit-ball theory to arbitrary compact Euclidean support. Prior work established scalar first variation and finite-data flat limits. Independent mathematical review and priority confirmation are pending.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and proof

Lean verifies the quantitative coercive stability estimate. The Fourier estimates and convergence of the compact-set weightings are in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/MicroscopicStabilityClaim.lean#L13) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/MicroscopicWeightingStability.lean#L9) · [Release and verification](../../../docs/research-release-3.md)
