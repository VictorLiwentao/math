# Sharp fixed-order deviations for GUE Schatten norms

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

For every fixed real Schatten order at least one, matching exponential upper and lower bounds hold from typical fluctuations through relative deviations of order one. Above order two, a single large eigenvalue competes with collective fluctuations.

[Proof (PDF)](gue-schatten-deviation.pdf) · [LaTeX](gue-schatten-deviation.tex) · [Cite](citation.bib)

Original question, Shuya Yu (2026), Sections 5.4.2–5.4.3, equations (5.13) and (5.15). [Source](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf)

**Significance estimate 79/100.** Gives a finite-size relative-deviation exponent throughout the fixed-order range, including the crossover between the two costs. Constants may depend on the order. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/HermitianSchattenScale.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

Lean checks the typical norm scale conditional on deterministic spectral bounds. The deviation probabilities and variance estimates are in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L55) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/HermitianSchattenScale.lean#L61) · [Release and verification](../../../docs/research-release-4.md)
