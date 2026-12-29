# Perpendicular rectangles disprove the magnitude Brunn–Minkowski conjecture

Wentao Li · November 2026

Two thin perpendicular Euclidean rectangles violate the conjectured lower bound for the magnitude of their Minkowski average. The construction works for every taxicab-to-Euclidean exponent strictly above one, and also reverses the maximum-diversity inequality.

[Proof (PDF)](madiman-magnitude-brunn-minkowski.pdf) · [LaTeX](madiman-magnitude-brunn-minkowski.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Mokshay Madiman (2021), public statement on p. 12, posed in May 2015 (ref. 38). [Source](https://udspace.udel.edu/items/22f69de5-f2b9-427d-8f4d-de814cbab487)

**Significance estimate 85/100.** Gives counterexamples over the full remaining exponent range of a named geometric conjecture. The Euclidean example uses ordinary rectangles and rational bounds at a fixed scale; an earlier first-variation argument supplies the projection obstruction.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

[Theorem A](../../../lean/SolvedProblems/MadimanExplicit.lean#L14) gives both Euclidean rational bounds. [Theorem B for ℓₚ](../../../lean/SolvedProblems/MadimanExplicit.lean#L65) uses the printed width and scale. The [general strictly convex case](../../../lean/SolvedProblems/MadimanStrict.lean#L98) treats the actual rectangles in any pair of independent unit directions. Section 5.1 explains how four slopes give a positive uniform gap for all signed tests, even when the representing measure of the norm is singular.

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.MadimanStrict`. [Lean source](../../../lean/SolvedProblems/MadimanStrict.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L90) · [Reference theorem](../../../lean/Statements/MadimanAllExponents.lean#L816) · [Lean proof](../../../lean/SolvedProblems/MadimanAllExponents.lean) · [Comparator targets](../../../lean/submissions/madiman-all-exponents/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) · [Revised paper with proof map](madiman-magnitude-brunn-minkowski.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
