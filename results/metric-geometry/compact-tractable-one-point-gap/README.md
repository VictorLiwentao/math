# Every small-scale magnitude limit occurs on a compact L1 space

Wentao Li and GPT-6.2 Astra (OpenAI) · 2026

Every prescribed real limit greater than one occurs on a countable compact subset of L1 with finite magnitude at every positive scale. Every nonempty finite sample from the same space has limit one.

[Proof (PDF)](compact-tractable-one-point-gap.pdf) · [LaTeX](compact-tractable-one-point-gap.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Sara Kališnik and Davorin Lešnik (2025), Section 3, question following Corollary 3.11 in v2. [Source](https://arxiv.org/abs/2506.21128v2)

**Significance estimate 87/100.** Answers the explicit compact L1 question by determining the entire range of finite limits. It distinguishes finite-sample scaling from scaling the full space.

## Formal statement and verification

**Theorem A** is proved in Lean with Bernoulli events and private atoms. It covers every prescribed limit above one and every fixed nonempty finite sample.

**Theorem B** is a written refinement. A dyadic construction on two intervals gives the linear term in the small-scale expansion, with coefficient $1+\sqrt{L-1}$. Run `python3 verify.py` to check the four orthogonal tests in Lemma 3.1 using exact rational arithmetic.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L29) · [Reference theorem](../../../lean/Statements/CompactTractableMagnitudeGap.lean#L770) · [Lean proof](../../../lean/SolvedProblems/CompactTractableMagnitudeGap.lean) · [Comparator targets](../../../lean/submissions/compact-tractable-one-point-gap/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/compact-tractable-one-point-gap/compact-tractable-one-point-gap.pdf) · [December 29, 2026 revision](compact-tractable-one-point-gap.pdf)
