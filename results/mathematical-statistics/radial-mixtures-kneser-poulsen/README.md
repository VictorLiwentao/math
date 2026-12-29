# Radial mixtures under contractions of their centers

Wentao Li and GPT-6.2 Astra (OpenAI) · November 2026

Every planar contraction makes a mixture of decreasing radial profiles more concentrated in the majorization order. In any dimension the same holds for configurations joined by a contraction in two extra dimensions. The proof characterizes the set functions for which weighted ball coverage increases.

[Proof (PDF)](radial-mixtures-kneser-poulsen.pdf) · [LaTeX](radial-mixtures-kneser-poulsen.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Gautam Aishwarya, Irfan Alam, Dongbin Li, Sergii Myroshnychenko and Oscar Zatarain-Vera (2022), Question 1, sufficient hypotheses for entropy comparison. [Source](https://arxiv.org/abs/2210.12842)

**Significance estimate 85/100.** Covers all Rényi orders and arbitrary radial noise in the plane, with a geometric criterion in general dimensions. It extends the classical ball-wall formula and complements the all-dimensional Gaussian theorem.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

Four Lean targets cover Theorems A and B on majorization and supermodular coverage. Theorem C is a written extension to arbitrary planar input laws and every positive order of Sibson information, including ordinary mutual information even when differential entropies are infinite. Higher-dimensional finite configurations require the stated lifted motion.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L102) · [Reference theorem](../../../lean/Statements/RadialMixtureMajorization.lean#L1289) · [Lean proof](../../../lean/SolvedProblems/RadialMixtureMajorization.lean) · [Comparator targets](../../../lean/submissions/radial-mixtures-kneser-poulsen/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/mathematical-statistics/radial-mixtures-kneser-poulsen/radial-mixtures-kneser-poulsen.pdf) · [December 29, 2026 revision](radial-mixtures-kneser-poulsen.pdf)
