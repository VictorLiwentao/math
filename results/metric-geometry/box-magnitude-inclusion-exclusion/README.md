# Two boxes disprove asymptotic inclusion-exclusion for magnitude

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

For two face-adjacent Euclidean five-cubes the magnitude inclusion-exclusion error divided by the fourth power of scale tends to −1/(96π²). The error diverges even though both pieces and their union are convex.

[Proof (PDF)](box-magnitude-inclusion-exclusion.pdf) · [LaTeX](box-magnitude-inclusion-exclusion.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Tom Leinster and Mark Meckes (2016), Section 5, Question (5), following Leinster and Willerton (2009). [Source](https://arxiv.org/abs/1606.00095)

**Significance estimate 81/100.** Disproves the proposed asymptotic valuation law in its Euclidean formulation with an explicit leading defect. A face-by-face variational estimate gives the second coefficient for rectangular boxes. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/BoxMagnitudeCut.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The normalized signed defect for the explicit adjacent boxes tends to −1/(96π²). [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L120) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/BoxMagnitudeCut.lean#L25) · [Release and verification](../../../docs/research-release-3.md)
