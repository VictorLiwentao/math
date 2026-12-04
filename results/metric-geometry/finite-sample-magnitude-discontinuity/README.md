# Finite samples can lose magnitude continuity at a singleton

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Finite stars inside one compact convex tractable subset of L1 converge to a singleton, while their magnitudes tend to 3/2. The weighting is explicit at every level.

[Proof (PDF)](finite-sample-magnitude-discontinuity.pdf) · [LaTeX](finite-sample-magnitude-discontinuity.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Sara Kališnik and Davorin Lešnik (2025), Conjecture 5.1, finite-subset clause. [Source](https://arxiv.org/abs/2506.21128v2)

**Significance estimate 79/100.** Disproves the finite-subset assertion at the simplest possible limiting set. Pendyala had already disproved the compact-subset clause. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/FiniteSampleMagnitude.lean). Independent mathematical review and priority confirmation are pending.

The [companion construction](../finite-magnitude-collapse/) addresses the same finite-subset clause at every positive scale.

## Formal statement and proof

The finite stars have limiting magnitude 3/2 at scale one, while their Hausdorff limit has magnitude one. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/Statements/FourthResearchRelease.lean#L34) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/be710db8d819f8795f16094f92f5bd3e6c07eddc/lean/SolvedProblems/FiniteSampleMagnitude.lean#L132) · [Release and verification](../../../docs/research-release-4.md)
