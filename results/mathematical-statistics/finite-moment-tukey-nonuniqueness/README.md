# Halfspace depth does not characterize distributions with finite moments of any prescribed order

Wentao Li and GPT-6.2 Astra (OpenAI) · November 2026

Two different smooth, positive distributions can agree at every point in Tukey depth and have the same finite moments through any prescribed finite order.

[Proof (PDF)](finite-moment-tukey-nonuniqueness.pdf) · [LaTeX](finite-moment-tukey-nonuniqueness.tex) · [Cite](citation.bib)

The construction modifies projected probabilities only for halfplanes that cannot realize a minimum. For each fixed order, the revised construction embeds an entire Hilbert cube of laws in one depth and moment class. Whether one pair can have moments of all orders remains open here. [Earlier infinite-mean examples](https://arxiv.org/abs/1810.09207) · [Earlier exterior Radon construction for one floating body](https://www.dml.cz/bitstream/handle/10338.dmlcz/148144/AplMat_65-2020-3_6.pdf)

Original question by Stanislav Nagy (2019), Problem 1, finite-expectation question. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf)

**Significance estimate 86/100.** Resolves an explicit remaining characterization question after the general conjecture had been disproved. Finite variance and arbitrarily many matching moments still permit exact nonuniqueness.

## Formal statement and verification

The formal theorem compares every depth value and every coordinate moment of total degree at most the chosen order. Its baseline uses three smooth patches and a polynomial tail. The countably many independent perturbations in Theorem B and the triangle construction are written arguments. Run `python3 check_geometry.py` for exact checks of the triangle bound and slack calculations.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L52) · [Reference theorem](../../../lean/Statements/FiniteMomentDepthNonuniqueness.lean#L1487) · [Lean proof](../../../lean/SolvedProblems/FiniteMomentDepthNonuniqueness.lean) · [Comparator targets](../../../lean/submissions/finite-moment-tukey-nonuniqueness/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/mathematical-statistics/finite-moment-tukey-nonuniqueness/finite-moment-tukey-nonuniqueness.pdf) · [December 29, 2026 revision](finite-moment-tukey-nonuniqueness.pdf)
