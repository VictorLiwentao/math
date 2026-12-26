# Hilbert embeddings for balls of uniformly curved Banach spaces

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

**Proposed affirmative answer to the [question of Fantato and Ferenczi after Remark 5.11](https://arxiv.org/pdf/2612.37423v1#page=25).** The whole closed unit ball of every uniformly curved Banach space admits a uniform embedding into a Hilbert space. The map is 1/2-Hölder, and the proof gives a lower bound for image distances in terms of Pisier’s curvature modulus. The sphere embeds into a Hilbert sphere.

The key step is the choice of vertex measure in Proposition 2.1. The measure keeps a graph resolvent close to the original configuration, even with unbounded edge weights. Uniform curvature bounds the distances across the pairs that the graph is supposed to separate.

Using results of Cheng–Wang–Zhang and Kasparov–Yu, the paper also deduces the strong Novikov conjecture with coefficients **for countable discrete groups admitting coarse embeddings into uniformly curved Banach spaces**. This consequence requires that embedding hypothesis.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ and the standard library. The paper is a written proof. No Lean formalization has been performed.
