# Perpendicular rectangles disprove the magnitude Brunn–Minkowski conjecture

Wentao Li · November 2026

Two thin perpendicular Euclidean rectangles violate the conjectured lower bound for the magnitude of their Minkowski average. The construction works for every taxicab-to-Euclidean exponent strictly above one, and also reverses the maximum-diversity inequality.

[Proof (PDF)](madiman-magnitude-brunn-minkowski.pdf) · [LaTeX](madiman-magnitude-brunn-minkowski.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Mokshay Madiman (2021), public statement on p. 12, posed in May 2015 (ref. 38). [Source](https://udspace.udel.edu/items/22f69de5-f2b9-427d-8f4d-de814cbab487)

**Significance estimate 85/100.** Gives counterexamples over the full remaining exponent range of a named geometric conjecture. The Euclidean example uses ordinary rectangles and rational bounds at a fixed scale; an earlier first-variation argument supplies the projection obstruction.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

[Theorem A](../../../lean/SolvedProblems/MadimanExplicit.lean#L14) gives the two Euclidean rational bounds. [Theorem B for ℓₚ](../../../lean/SolvedProblems/MadimanExplicit.lean#L65) uses the exact printed width and scale for each real 1 < p ≤ 2. Each comparison is against the smaller of the two rectangle values, for both magnitude and maximum diversity. The formal argument uses a four-corner probability in the Euclidean case and two endpoints in the general ℓₚ case. The proof for all strictly convex normed planes remains a written extension. [Check the rational separation](verify.py).

From [the Lean project](../../../lean/), run `lake exe cache get` and `lake build SolvedProblems.MadimanExplicit`. [Lean source](../../../lean/SolvedProblems/MadimanExplicit.lean) · [Scope across all five papers](../../../docs/research-release.md#december-29-revisions)

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L90) · [Reference theorem](../../../lean/Statements/MadimanAllExponents.lean#L816) · [Lean proof](../../../lean/SolvedProblems/MadimanAllExponents.lean) · [Comparator targets](../../../lean/submissions/madiman-all-exponents/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions and credits

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) · [Earlier December 29 edition](https://github.com/VictorLiwentao/math/blob/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) · [Revised paper with proof map](madiman-magnitude-brunn-minkowski.pdf)

The earlier edition credits Wentao Li and GPT-6.2 Astra (OpenAI). OpenAI Codex developed the extra arguments, extended the Lean proof and edited this version.
