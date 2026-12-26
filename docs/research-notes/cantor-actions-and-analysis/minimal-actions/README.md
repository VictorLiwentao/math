# Minimal Cantor systems and clopen type monoids

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit and literature](CHECKS.md) · [Finite checks](check.py)

This paper gives proposed affirmative answers to two existence questions.

- **[Ara, Open Problem 1](https://arxiv.org/pdf/2604.18304v1#page=32).** For every 1 < m < n, Theorem A constructs a minimal (m,n)-dynamical system with an element of exact Leavitt type (m,n). The witness is a subset of the domain.
- **[Rainone, p. 819](https://ems.press/content/serial-article-files/30698#page=29).** A free minimal action of the free group on two generators on a Cantor space can have a clopen type semigroup that fails almost unperforation. Theorem B gives a general realization result. Corollary 1.1 gives examples both with and without invariant probability.

Section 3 builds one minimal homeomorphism by repeatedly subdividing and stacking clopen sets with prescribed values. Section 5 supplies a second generator for the global action. A finite matching argument rules out every fixed point of every nonidentity word.

The [Borel equidecomposition manuscript](../borel-paradoxes/paper.pdf) treats a larger class of partitions. Its action is free and continuous. It makes no claim of minimality.

## Reproduction

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

These checks use Python 3.10+ and the standard library. The manuscript is a written proof with no Lean formalization.
