# A purely 1-unrectifiable space with no nonconstant locally flat functions

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/41-locally-flat-functions.md) · [Preprint index](../)

[Aliaga, Question 2.7](https://arxiv.org/abs/2606.02918) asks whether locally flat functions separate points uniformly. Here every locally flat function is constant on a complete, bounded, connected example. The original draft proves constancy by a least-index choice. The revision uses [Ekeland’s principle](https://doi.org/10.1016/0022-247X(74)90025-0) to prove a quantitative estimate for maps into arbitrary metric spaces.

## Formalization target

Theorem 1.1 needs the exact distance for adjoining one unused coordinate in (3.1), the completeness of the collapsed space, and a Hausdorff-measure argument for arbitrary subsets of the line. Include the slope bound away from the basepoint only. The free-space corollary uses the separate characterization in Aliaga, Gartland, Petitjean and Procházka, Theorem C.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
