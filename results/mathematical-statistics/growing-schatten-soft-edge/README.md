# The bulk-to-edge crossover for growing GUE Schatten norms

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

As the real Schatten order grows, the fluctuation law crosses from Gaussian to a function of two Airy processes at order n^(2/3). The manuscript gives the variance scale below the crossover, at it and above it.

[Proof (PDF)](growing-schatten-soft-edge.pdf) · [LaTeX](growing-schatten-soft-edge.tex) · [Cite](citation.bib)

Original question, Shuya Yu (2026), Section 5.4.6, central growing-order variance question. [Source](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf)

**Significance estimate 80/100.** Answers the growing-order variance question by passing classical high-power trace and edge laws through the Schatten norm, with moment control. The spectral laws themselves are classical. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/SchattenEdgeMonotonicity.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Lean checks monotonicity of the edge statistic on summable configurations. The random-matrix limit laws and variance asymptotics are in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L144) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/SchattenEdgeMonotonicity.lean#L12) · [Release and verification](../../../docs/research-release-3.md)
