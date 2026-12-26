# Banach-valued dependence beyond the alpha–beta dichotomy

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and prior work](CHECKS.md) · [Finite checks](check.py)

**Proposed disproof of [Bradley’s Question 1](https://arxiv.org/pdf/math/0511078#page=4).** A covariance test that pairs bounded random variables in a real Banach space and its dual need not measure either strong mixing or absolute regularity.

Theorem A constructs a continuum of pairwise incomparable dependence coefficients strictly between those two standards, all using separable superreflexive spaces. In fact the comparison order contains all subsets of the integers ordered by inclusion modulo finite differences. Theorem B proves the same result for mixing of strictly stationary real sequences.

The argument adapts [Hamad’s construction](https://hexagonmath.org/2612.02179v2) for graphs of large girth. A graph’s own norm detects its edges. Carefully choosing the degree and the norm parameters makes every other graph’s norm nearly blind to the same dependence.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ with the standard library. The manuscript is a written proof with no Lean formalization.
