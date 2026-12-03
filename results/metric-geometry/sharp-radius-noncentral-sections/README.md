# The sharp radius for noncentral sections in arbitrary codimension

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

Every even isotropic log-concave density stays above a dimension-explicit fraction of its peak on the closed ball of radius √3, using its upper semicontinuous representative. This gives a uniform lower bound on the codimension-th root of noncentral section volume, and a cube makes the radius sharp.

[Proof (PDF)](sharp-radius-noncentral-sections.pdf) · [LaTeX](sharp-radius-noncentral-sections.tex) · [Cite](citation.bib)

Original question, Shuya Yu (2026), Section 5.3.3, level-set inclusion (5.3.3). [Source](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf)

**Significance estimate 85/100.** Determines the optimal translation radius simultaneously for all codimensions in a question from convex geometry. The lower-bound constant for the density itself is not optimized.

## Formal statement and verification

The formal package covers the density estimate, the section bound in orthogonal product coordinates, and sharpness of the radius. The numerical density constant is a lower bound.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L67) · [Reference theorem](../../../lean/Statements/SharpRadiusSections.lean#L1040) · [Lean proof](../../../lean/SolvedProblems/SharpRadiusSections.lean) · [Comparator targets](../../../lean/submissions/sharp-radius-all-sections/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

Independent mathematical review and priority confirmation are pending.
