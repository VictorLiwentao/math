# Perpendicular rectangles disprove the magnitude Brunn–Minkowski conjecture

Wentao Li and GPT-6.2 Astra (OpenAI) · November 2026

Two thin perpendicular Euclidean rectangles violate the conjectured lower bound for the magnitude of their Minkowski average. The construction works for every taxicab-to-Euclidean exponent strictly above one, and also reverses the maximum-diversity inequality.

[Proof (PDF)](madiman-magnitude-brunn-minkowski.pdf) · [LaTeX](madiman-magnitude-brunn-minkowski.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Mokshay Madiman (2021), public statement on p. 12, posed in May 2015 (ref. 38). [Source](https://udspace.udel.edu/items/22f69de5-f2b9-427d-8f4d-de814cbab487)

**Significance estimate 85/100.** Gives counterexamples over the full remaining exponent range of a named geometric conjecture. The Euclidean example uses ordinary rectangles and rational bounds at a fixed scale; an earlier first-variation argument supplies the projection obstruction.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

The formal package includes the rational Euclidean witness and the full exponent range. It uses a four-corner measure for the rectangle lower bound. The paper uses a segment. The revised written proof gives a single choice of scale and width as functions of $p-1$ and extends the counterexample to every strictly convex normed plane. Lean verifies the rational Euclidean example and existence throughout the conjectured range $1<p\le 2$.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L90) · [Reference theorem](../../../lean/Statements/MadimanAllExponents.lean#L816) · [Lean proof](../../../lean/SolvedProblems/MadimanAllExponents.lean) · [Comparator targets](../../../lean/submissions/madiman-all-exponents/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

## Versions

[Previous manuscript](https://github.com/VictorLiwentao/math/blob/075ca8a0feea50698313596ca29d3b3053bc1b0a/results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) · [December 29, 2026 revision](madiman-magnitude-brunn-minkowski.pdf)
