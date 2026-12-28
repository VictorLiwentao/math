# The sharp dimension bound for measures satisfying linear PDE constraints

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/13-dimension-of-measures-satisfying-linear-pdes.md) · [Preprint index](../)

The target is [Arroyo-Rabasa, De Philippis, Hirsch and Rindler, Conjecture 1.6](https://arxiv.org/abs/1811.01847v2). The conclusion is a lower Hausdorff dimension bound. The paper does not claim endpoint absolute continuity or rectifiability.

## Formalization target

Theorem 1 concerns vector measures with a variable polar. Theorem 2 requires uniformity over compact families of polynomials. The mixed sums in Section 6 must compare two different limiting measures without assuming equivalence or absolute continuity. Include the localization with lower-order terms in Section 7.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
