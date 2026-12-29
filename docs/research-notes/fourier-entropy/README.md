# A sharp harmonic bound for Fourier entropy from pivotal indicators

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper (PDF)](paper.pdf) · [Source](paper.md) · [Problem record](target.json) · [Finite checks](check.py)

This partial result concerns ProofAtlas #277. It bounds spectral entropy by a harmonically weighted sum of the Fourier energies of the pivotal indicators. The sharp coefficient is four in bits. The paper characterizes equality and deduces a bound in terms of pointwise sensitivity. The logarithmic loss in general remains. No priority claim is made.

The [addendum](addendum/potential.pdf) improves the leading coefficient when the harmonic sum is large compared with influence. [Addendum source](addendum/potential.md)

Run `./build.sh` with Pandoc and LaTeX to build the paper. Run `python3 check.py` without optimization to check the inequalities of Theorem 1 and its equality classification for all signs through dimension four. The script uses integer arithmetic, comparing the logarithms in the entropy bound by exponentiating after clearing denominators. The proof in the paper is independent of this check.

## Typeset sources

The Markdown files preserve the working text. The archive PDFs build directly from [paper.tex](paper.tex). The addendum has a [separate source](addendum/potential.tex).
