# Perpendicular rectangles disprove the magnitude Brunn–Minkowski conjecture

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

Two thin perpendicular Euclidean rectangles violate the conjectured lower bound for the magnitude of their Minkowski average. The construction works for every taxicab-to-Euclidean exponent strictly above one, and also reverses the maximum-diversity inequality.

[Proof (PDF)](madiman-magnitude-brunn-minkowski.pdf) · [LaTeX](madiman-magnitude-brunn-minkowski.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Mokshay Madiman (2021), public statement on p. 12, posed in May 2015 (ref. 38). [Source](https://udspace.udel.edu/items/22f69de5-f2b9-427d-8f4d-de814cbab487)

**Significance estimate 85/100.** Gives counterexamples over the full remaining exponent range of a named geometric conjecture. The Euclidean example uses ordinary rectangles and rational bounds at a fixed scale; an earlier first-variation argument supplies the projection obstruction.

[Research report and priority notes](../../../docs/research-notes/information-and-magnitude/)

## Formal statement and verification

The formal package includes the rational Euclidean witness and the full exponent range. It uses a four-corner measure for the rectangle lower bound. The paper uses a segment.

[Short mathlib statement](../../../lean/Statements/DecemberRelease.lean#L90) · [Reference theorem](../../../lean/Statements/MadimanAllExponents.lean#L816) · [Lean proof](../../../lean/SolvedProblems/MadimanAllExponents.lean) · [Comparator targets](../../../lean/submissions/madiman-all-exponents/comparator.json) · [Release record and reproduction](../../../docs/research-release.md)

Independent mathematical review and priority confirmation are pending.
