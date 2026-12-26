# A characterization of Banach spaces preserving mixing on graphs

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

**Proposed answer to [Pisier’s Problem 3.1](https://arxiv.org/pdf/0802.0476v5#page=17).** Which Banach spaces preserve the convergence to zero of the nontrivial norm of a random walk on finite regular graphs?

Theorem A gives two equivalent criteria. The first asks whether Hilbert inner products of bounded vectors can dominate the duality pairing with small average excess for every pair of independent input laws. The second asks whether small strong-mixing coefficients force all bounded vector–functional covariances to be small. Both criteria preserve the existence of a power bound.

Theorem B constructs a **separable nonreflexive** space where the vector-valued norm is bounded by a universal constant times the cube root of the scalar norm. This separates the graph condition from uniform curvature.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ and the standard library. This is a written proof. No Lean formalization has been performed.
