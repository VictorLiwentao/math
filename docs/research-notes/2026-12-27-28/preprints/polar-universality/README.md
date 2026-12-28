# The scaling exponent of polar codes is not universal

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/01-polar-scaling-depends-on-the-channel.md) · [Preprint index](../)

The two exponential bounds address the universality question discussed by [Goli, Hassani and Urbanke](https://arxiv.org/abs/1205.2876). The paper leaves the exact exponents undetermined. [Section 7 checker](../../drafts/polar.js) · [Related research](https://github.com/VictorLiwentao/proofatlas-research-notes)

## Formalization target

Theorem 1 covers every fixed error in (0,1) and the three rate conventions. A proof needs the channel inequalities, the interpolation error estimates of Lemma 3, the integer certificate, and the conversion from expected capacity variance to successive cancellation error in Section 6. The integer checks alone cover only the finite inequalities.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
