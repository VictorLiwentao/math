# The sharp radius for noncentral sections in arbitrary codimension

Wentao Li and GPT-6.2 Astra (OpenAI) · 2026

Every even isotropic log-concave density stays above a dimension-explicit fraction of its peak on the closed ball of radius √3, using its upper semicontinuous representative. This gives a uniform lower bound on the codimension-th root of noncentral section volume, and a cube makes the radius sharp.

[Proof (PDF)](sharp-radius-noncentral-sections.pdf) · [LaTeX](sharp-radius-noncentral-sections.tex) · [Cite](citation.bib)

Original question, Shuya Yu (2026), Section 5.3.3, level-set inclusion (5.3.3). [Source](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf)

**Significance estimate 85/100.** Determines the optimal translation radius simultaneously for all codimensions in a question from convex geometry. The lower-bound constant for the density itself is not optimized.

## Formal statement and verification

The formal package covers the density estimate, the section bound in orthogonal product coordinates, and sharpness of the radius. The absolute density constant is a lower bound. The December 29 revision gives sharp **relative** bounds as a function of distance, with equality for a density with cubical levels and a body formed from two cubes. These refinements are written results.

[Proof of the density theorem](../../../lean/SolvedProblems/SharpRadiusDensity.lean#L12) · [Section estimate](../../../lean/SolvedProblems/SharpRadiusSections.lean#L89) · [Exact checks of the equality examples](check_profiles.py)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L67) · [Reference theorem](../../../lean/Statements/SharpRadiusSections.lean#L1040) · [Lean proof](../../../lean/SolvedProblems/SharpRadiusSections.lean) · [Comparator targets](../../../lean/submissions/sharp-radius-all-sections/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/sharp-radius-noncentral-sections/sharp-radius-noncentral-sections.pdf) · [December 29, 2026 revision](sharp-radius-noncentral-sections.pdf)
