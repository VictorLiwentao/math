# Nonuniqueness of finite-entropy solutions of the local Vicsek–BGK equation

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/16-nonuniqueness-for-the-local-vicsek-bgk-equation.md) · [Preprint index](../)

[Merino-Aceituno, Schmeiser and Winter, Remark 2.7](https://doi.org/10.1137/24M1715908) discuss uniqueness for the local model. The proposed example uses a two-dimensional torus, speed one and the full local first moment. It gives a common datum and a short positive interval of nonuniqueness for mild solutions.

## Formalization target

Start with the kernel bounds of Lemmas 4 and 5, including the central region. Track the distinction between a right inverse and a two-sided inverse in Lemma 6. For Theorem 1 include common initial trace, distinct solutions, positivity, mass preservation, uniform integrability and the periodic extension.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
