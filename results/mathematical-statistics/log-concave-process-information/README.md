# An infinite log-concave process with non-Gaussian information fluctuations

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

One log-concave process has absolutely continuous finite projections and information variance asymptotic to a quarter of the number of coordinates along every prefix. A subsequence has a non-Gaussian limit.

[Proof (PDF)](log-concave-process-information.pdf) · [LaTeX](log-concave-process-information.tex) · [Cite](citation.bib)

Original question, Dongbin Li (2023), Conjecture 9, Section 3.3. [Source](https://udspace.udel.edu/items/4670511b-479e-454b-8953-b277f0af7b69)

**Significance estimate 77/100.** Resolves the projectively consistent version separately. The dependent blocks achieve the required variance even between subsequence endpoints. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/LogConcaveProcessInformation.lean). Independent mathematical review and priority confirmation are pending.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and proof

One infinite process has variance slope 1/4 along all prefixes and a non-Gaussian subsequential limit. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/Statements/FifthResearchRelease.lean#L38) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/SolvedProblems/LogConcaveProcessInformation.lean#L18) · [Release and verification](../../../docs/research-release-5.md)
