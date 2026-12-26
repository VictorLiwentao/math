# Renorming curved Banach spaces

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

**Proposed affirmative answer to [Pisier’s Problem 2.2](https://arxiv.org/pdf/0802.0476v5#page=14).** Every curved Banach space has a uniformly convex, fully curved norm within any prescribed multiplicative error of its original norm. In particular this holds for every uniformly curved space.

A classical result on sign changes shows that a space failing superreflexivity realizes the entire regular norm of each finite discrete Hilbert transform. This rules out curvature. After a small uniformly convex perturbation, near equality for a matrix T forces its scalar conjugate transpose to nearly recover the input. Iterating gives strict contraction at every scalar scale below one.

See the [companion paper](../pisier-rate/paper.pdf) for Pisier’s separate question on rates of decay.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ with the standard library. This is a written proof. No Lean formalization has been performed.
