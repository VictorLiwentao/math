# Every small-scale magnitude limit occurs on a compact L1 space

Wentao Li · 2026

Every prescribed real limit greater than one occurs on a countable compact subset of L1 with finite magnitude at every positive scale. Every nonempty finite sample from the same space has limit one.

[Proof (PDF)](compact-tractable-one-point-gap.pdf) · [LaTeX](compact-tractable-one-point-gap.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Sara Kališnik and Davorin Lešnik (2025), Section 3, question following Corollary 3.11 in v2. [Source](https://arxiv.org/abs/2506.21128v2)

**Significance estimate 87/100.** Answers the explicit compact L1 question by determining the entire range of finite limits. It distinguishes finite-sample scaling from scaling the full space.

## Formal statement and verification

Lean proves **Theorems A and B**. The [quantitative theorem](../../../lean/SolvedProblems/CompactDyadicMagnitude.lean#L50) constructs a compact subset of the actual interval L¹ space, gives both bounds at every positive scale and controls the quadratic remainder. Section 5 explains its two Bernoulli families and the shared zero. Sections 2–4 give another construction using markers and private intervals. Run `python3 verify.py` to check its four finite test identities.

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.CompactDyadicMagnitude`. [Lean source](../../../lean/SolvedProblems/CompactDyadicMagnitude.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L29) · [Reference theorem](../../../lean/Statements/CompactTractableMagnitudeGap.lean#L770) · [Lean proof](../../../lean/SolvedProblems/CompactTractableMagnitudeGap.lean) · [Comparator targets](../../../lean/submissions/compact-tractable-one-point-gap/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/compact-tractable-one-point-gap/compact-tractable-one-point-gap.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/metric-geometry/compact-tractable-one-point-gap/compact-tractable-one-point-gap.pdf) · [Revised paper with proof map](compact-tractable-one-point-gap.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
