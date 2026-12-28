# No uniform modulus of continuity under directional nonlocal ellipticity

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/14-directional-nonlocal-ellipticity.md) · [Preprint index](../)

[Fernández-Real and Ros-Oton, equations (3.6.3)–(3.6.5) and Open Question 3.4](https://arxiv.org/abs/2411.12455) allow even measures with annular moment bounds. The construction works at small orders in each fixed dimension at least two, and in sufficiently high dimensions at any fixed order below two. The coefficients are smooth individually. Their derivatives need not have uniform bounds.

## Formalization target

Theorem 1.1 requires a sequence of classical solutions with fixed ellipticity constants and a uniform global bound. Both parameter regimes matter. The kernel is even at each starting point. Lemma 2.1 needs a relative estimate independent of the Riesz product length, and Section 4 must give exact harmonicity with nonnegative rates.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
