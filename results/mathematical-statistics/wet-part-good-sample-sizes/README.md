# How often can wet-part bounds for random hulls hold?

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

For one smooth positive planar density, the successful sample sizes have lower natural density zero for every fixed pair of constants. For every nonatomic law the constant-factor bound holds on a set of large lower logarithmic density.

[Proof (PDF)](wet-part-good-sample-sizes.pdf) · [LaTeX](wet-part-good-sample-sizes.tex) · [Cite](citation.bib)

Original question, Imre Bárány, Matthieu Fradelizi, Xavier Goaoc, Alfredo Hubard and Günter Rote (2019), Section 2.4, density of successful sample sizes. [Source](https://doi.org/10.5802/ahl.44)

**Significance estimate 81/100.** Answers the positive-density question and quantifies which weaker density is always available. The underlying concentric-shell idea belongs to the original authors. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/WetHullLogarithmic.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

The reader statement gives the logarithmic-density bound. Companion packages address ordinary lower density and the circle construction. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/Statements/ThirdResearchRelease.lean#L93) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/705afb29fab6528c308c268bf0d1c646026b00f3/lean/SolvedProblems/WetHullLogarithmic.lean#L90) · [Release and verification](../../../docs/research-release-3.md)
