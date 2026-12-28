# A logarithmic obstruction to pure power-law scaling of polar codes

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/02-failure-of-a-pure-power-law.md) · [Preprint index](../)

The [scaling-law question](https://doi.org/10.1109/ISIT.2010.5513579) concerns the dependence on block length. Theorem 1 gives a fixed-channel obstruction to a constant-factor pure power law along a subsequence. Theorem 2 compares the gap to a weighted sum at earlier depths. The paper does not evaluate the exact exponent.

## Formalization target

Include all three rate conventions. The fixed-channel conclusion in Theorem 1 needs the stationary principle from Dugongue, the return-time argument and the selected-entropy estimate in [the companion paper](../polar-universality/). Theorem 2 alone is insufficient.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
