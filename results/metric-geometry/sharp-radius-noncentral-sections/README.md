# The sharp radius for noncentral sections in arbitrary codimension

Wentao Li · 2026

Every even isotropic log-concave density stays above a dimension-explicit fraction of its peak on the closed ball of radius √3, using its upper semicontinuous representative. This gives a uniform lower bound on the codimension-th root of noncentral section volume, and a cube makes the radius sharp.

[Proof (PDF)](sharp-radius-noncentral-sections.pdf) · [LaTeX](sharp-radius-noncentral-sections.tex) · [Cite](citation.bib)

Original question, Shuya Yu (2026), Section 5.3.3, level-set inclusion (5.3.3). [Source](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf)

**Significance estimate 85/100.** Determines the optimal translation radius simultaneously for all codimensions in a question from convex geometry. The lower-bound constant for the density itself is not optimized.

## Formal statement and verification

The formal proof covers **both main theorems** in product coordinates. It verifies the [exponential density bound](../../../lean/SolvedProblems/SharpRadialProfiles.lean#L14), the [power bound on section ratios](../../../lean/SolvedProblems/SharpPower.lean#L230), the absolute estimates and failure outside the radius. The [density](../../../lean/SolvedProblems/SharpExpEquality.lean#L68) and [body](../../../lean/SolvedProblems/SharpJoinEquality.lean#L44) each attain the relevant ratio along one fixed direction for the entire interval. To include those examples run `lake build SolvedProblems.SharpExpEquality SolvedProblems.SharpJoinEquality`. [Exact covariance checks](check_profiles.py)

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.SharpPower`. [Lean source](../../../lean/SolvedProblems/SharpPower.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L67) · [Reference theorem](../../../lean/Statements/SharpRadiusSections.lean#L1040) · [Lean proof](../../../lean/SolvedProblems/SharpRadiusSections.lean) · [Comparator targets](../../../lean/submissions/sharp-radius-all-sections/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/sharp-radius-noncentral-sections/sharp-radius-noncentral-sections.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/metric-geometry/sharp-radius-noncentral-sections/sharp-radius-noncentral-sections.pdf) · [Revised paper with proof map](sharp-radius-noncentral-sections.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
