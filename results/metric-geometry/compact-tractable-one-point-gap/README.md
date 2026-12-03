# Every small-scale magnitude limit occurs on a compact L1 space

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Every prescribed real limit greater than one occurs on a countable compact subset of L1 with finite magnitude at every positive scale. Every nonempty finite sample from the same space has limit one.

[Proof (PDF)](compact-tractable-one-point-gap.pdf) · [LaTeX](compact-tractable-one-point-gap.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Sara Kališnik and Davorin Lešnik (2025), Section 3, question following Corollary 3.11 in v2. [Source](https://arxiv.org/abs/2506.21128v2)

**Significance estimate 87/100.** Answers the explicit compact L1 question by determining the entire range of finite limits. It distinguishes finite-sample scaling from scaling the full space.

## Formal statement and verification

The formal proof uses Bernoulli events and private atoms. The paper gives a different witness for the same limit using two grids of intervals. Both include the fixed nonempty finite-sample conclusion.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L29) · [Reference theorem](../../../lean/Statements/CompactTractableMagnitudeGap.lean#L770) · [Lean proof](../../../lean/SolvedProblems/CompactTractableMagnitudeGap.lean) · [Comparator targets](../../../lean/submissions/compact-tractable-one-point-gap/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

Independent mathematical review and priority confirmation are pending.
