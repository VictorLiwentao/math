# Radial mixtures under contractions of their centers

Wentao Li · November 2026

Every planar contraction makes a mixture of decreasing radial profiles more concentrated in the majorization order. In any dimension the same holds for configurations joined by a contraction in two extra dimensions. The proof characterizes the set functions for which weighted ball coverage increases.

[Proof (PDF)](radial-mixtures-kneser-poulsen.pdf) · [LaTeX](radial-mixtures-kneser-poulsen.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Gautam Aishwarya, Irfan Alam, Dongbin Li, Sergii Myroshnychenko and Oscar Zatarain-Vera (2022), Question 1, sufficient hypotheses for entropy comparison. [Source](https://arxiv.org/abs/2210.12842)

**Significance estimate 85/100.** Covers all Rényi orders and arbitrary radial noise in the plane, with a geometric criterion in general dimensions. It extends the classical ball-wall formula and complements the all-dimensional Gaussian theorem.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

**Theorems A–C** cover majorization, supermodular ball coverage and the [Sibson comparison](../../../lean/SolvedProblems/Sibson.lean#L44) for every positive order. The proof uses conditional densities indexed by the original input law. At order one [the proof identifies the integral with Mathlib’s KL divergence](../../../lean/SolvedProblems/SibsonKL.lean#L81). The finite-alphabet capacity inequality allows zero prior weights. The zero-order claim assumes both right limits exist. The higher-dimensional finite comparison requires a lifted motion. [Shannon entropy](../../../lean/SolvedProblems/SibsonEntropy.lean#L207) requires integrability of both logarithmic moments.

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.SibsonEntropy`. [Lean source](../../../lean/SolvedProblems/SibsonEntropy.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L102) · [Reference theorem](../../../lean/Statements/RadialMixtureMajorization.lean#L1289) · [Lean proof](../../../lean/SolvedProblems/RadialMixtureMajorization.lean) · [Comparator targets](../../../lean/submissions/radial-mixtures-kneser-poulsen/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/mathematical-statistics/radial-mixtures-kneser-poulsen/radial-mixtures-kneser-poulsen.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/mathematical-statistics/radial-mixtures-kneser-poulsen/radial-mixtures-kneser-poulsen.pdf) · [Revised paper with proof map](radial-mixtures-kneser-poulsen.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
