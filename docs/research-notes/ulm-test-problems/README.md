# Two test problems for Ulm theory

Reverse mathematics · Wentao Li and ChatGPT (OpenAI) · December 26, 2026

**[Read the paper](torsion.pdf)** · [LaTeX](torsion.tex) · [Proof checks and prior work](CHECKS.md)

Both double cancellation and mutual direct summand imply isomorphism for countable torsion abelian groups. The proposed proof shows that each implication is equivalent over RCA₀ to ATR₀, with or without the restriction to reduced groups. The same argument works at a single fixed prime.

**Original question** · [Friedman (2001), p. 1](https://u.osu.edu/friedman.8/files/2014/01/MetaUlmThy112501-1y3co03.pdf) and [Montalbán, Question 12](https://math.berkeley.edu/~antonio/papers/questionsRM.pdf#page=6)

## Reproduce

```sh
pdflatex -halt-on-error torsion.tex
pdflatex -halt-on-error torsion.tex
```

The checks describe the logical dependencies and the arguments in the base systems. This is a written proof draft with no Lean formalization.

Wentao Li initiated the project. ChatGPT developed the argument and prepared the manuscript and checks.

[All research notes](../../../README.md#other-research-notes)
