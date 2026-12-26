# Arbitrarily slow decay of the modulus of uniform curvature

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

**Proposed negative answer to [Pisier’s Problem 2.3](https://arxiv.org/pdf/0802.0476v5#page=14).** Given any positive function ω tending to zero, a separable uniformly curved Banach space X can have Δ_X(ε)/ω(ε) tending to infinity. Taking ω(ε) = 1/log(e/ε) gives a single example violating every power bound.

The core of the proof is Proposition 1.1. A small family of local tests fits approximately into one Hilbert representation. A sampling argument removes the dependence on the number of rows in a matrix. Testing the resulting norm against neighborhood indicators on a large-girth graph supplies the lower bound.

See also our [paper on Bradley’s question](../bradley/paper.pdf) for the companion adjacency construction and the [renorming paper](../pisier-renorming/paper.pdf) for a separate question of Pisier.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ and the standard library. This is a written proof. No Lean formalization has been performed.
