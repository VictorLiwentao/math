# The power loci of Lebesgue automorphisms are complete analytic

Wentao Li and GPT-6.2 Astra (OpenAI) · 2026

For every integer n at least two, deciding existence of an n-th root is complete analytic, already on transformations with n equal-mass ergodic components.

[Proof (PDF)](square-roots-lebesgue-automorphisms.pdf) · [LaTeX](square-roots-lebesgue-automorphisms.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, Jonathan L. F. King (2000), Q1 on Borelness, strengthened by Riley Thornton in 2025 (Problem 43). [Source](https://doi.org/10.4064/cm-84/85-2-521-547)

**Significance estimate 82/100.** This answers King’s 2000 Borelness question and Thornton’s square-root conjecture. JonLuca De Caro previously gave the two-tower reduction for squares. This manuscript treats every power in the full automorphism group. [De Caro’s July 2026 preprint](https://doi.org/10.5281/zenodo.21538921). The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/PowerLociFiniteReduction.lean).

## Formal statement and proof

Lean checks the root–conjugacy equivalence and equal-mass components. Complete analytic complexity is a conclusion of the written proof. [Read the statement](https://github.com/VictorLiwentao/math/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondResearchRelease.lean#L124) · [Open the proof](https://github.com/VictorLiwentao/math/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/PowerLociFiniteReduction.lean#L56) · [Release and reproduction instructions](../../../docs/research-release-2.md)
