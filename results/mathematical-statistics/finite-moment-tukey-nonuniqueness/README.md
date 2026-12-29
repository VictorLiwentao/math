# Halfspace depth does not characterize distributions with finite moments of any prescribed order

Wentao Li · November 2026

Two different smooth, positive distributions can agree at every point in Tukey depth and have the same finite moments through any prescribed finite order.

[Proof (PDF)](finite-moment-tukey-nonuniqueness.pdf) · [LaTeX](finite-moment-tukey-nonuniqueness.tex) · [Cite](citation.bib)

The construction modifies projected probabilities only for halfplanes that cannot realize a minimum. For each fixed order, the revised construction embeds an entire Hilbert cube of laws in one depth and moment class. Whether one pair can have moments of all orders remains open here. [Earlier infinite-mean examples](https://arxiv.org/abs/1810.09207) · [Earlier exterior Radon construction for one floating body](https://www.dml.cz/bitstream/handle/10338.dmlcz/148144/AplMat_65-2020-3_6.pdf)

Original question by Stanislav Nagy (2019), Problem 1, finite-expectation question. [Original source](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf)

**Significance estimate 86/100.** Resolves an explicit remaining characterization question after the general conjecture had been disproved. Finite variance and arbitrarily many matching moments still permit exact nonuniqueness.

## Formal statement and verification

Lean verifies **Theorems A and B**. The [family](../../../lean/SolvedProblems/FiniteMomentAll.lean#L49) includes smoothness, positivity, matching mixed moments, the pointwise relative bound and an affine topological embedding into L¹. [Theorem B](../../../lean/SolvedProblems/FiniteMomentTheoremB.lean#L58) realizes it in dimension n + 2 for every nonzero functional and every offset. Its [probability laws](../../../lean/SolvedProblems/FiniteMomentTheoremB.lean#L130) have identical depth at every point. The formal proof controls oblique cuts by localizing the perturbation in the extra coordinates. The paper also gives a direct Fourier construction.

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.FiniteMomentTheoremB`. [Lean source](../../../lean/SolvedProblems/FiniteMomentTheoremB.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L52) · [Reference theorem](../../../lean/Statements/FiniteMomentDepthNonuniqueness.lean#L1487) · [Lean proof](../../../lean/SolvedProblems/FiniteMomentDepthNonuniqueness.lean) · [Comparator targets](../../../lean/submissions/finite-moment-tukey-nonuniqueness/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/mathematical-statistics/finite-moment-tukey-nonuniqueness/finite-moment-tukey-nonuniqueness.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/mathematical-statistics/finite-moment-tukey-nonuniqueness/finite-moment-tukey-nonuniqueness.pdf) · [Revised paper with proof map](finite-moment-tukey-nonuniqueness.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
