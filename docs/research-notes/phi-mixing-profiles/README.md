# Exact profiles of the φ-mixing coefficients

Probability · Wentao Li and ChatGPT (OpenAI) · December 26, 2026

**[Read the paper](profiles.pdf)** · [LaTeX](profiles.tex) · [Proof checks and prior work](CHECKS.md)

Which nonincreasing sequences in [0, 1] occur as the forward φ-coefficients of a strictly stationary process? The proposed characterization is exactly those with limit zero or at least one half. The exclusion of intermediate limits was known. The paper constructs countable-state processes realizing every admissible profile and gives a separate ergodic characterization.

**Original question** · [Bradley (2005), Question 7, p. 125](https://arxiv.org/pdf/math/0511078#page=19)

## Reproduce

```sh
pdflatex -halt-on-error profiles.tex
pdflatex -halt-on-error profiles.tex
python3 verify.py
python3 finite_check.py
```

The finite tests use only the Python standard library. They check examples and intermediate identities. This is a written proof draft with no Lean formalization.

Wentao Li initiated the project. ChatGPT developed the argument and prepared the manuscript and checks.

[All research notes](../../../README.md#other-research-notes)
