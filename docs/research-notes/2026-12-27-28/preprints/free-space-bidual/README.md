# When is a Lipschitz-free space over a Banach space complemented in its bidual?

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/37-complementation-in-the-bidual.md) · [Preprint index](../)

[Godefroy, Lancien and Zizler](https://arxiv.org/abs/1207.2958v1) and [Cúth, Kalenda and Kaplický](https://arxiv.org/abs/1703.08384v2) ask about particular free spaces. Theorem 1 gives a projection constant for general real Banach spaces. [Braga and coauthors](https://arxiv.org/abs/2610.18608) obtained the finite-dimensional upper bound. An additive norm decomposition is a different condition.

## Formalization target

Prove both extended-real inequalities in Theorem 1 and attainment in the finite case. Check the diagonal extraction for the lower bound, independence from the representing measure and the restriction argument in Lemma 7, including the nonseparable case. Corollary 2 also uses the complemented subspaces theorem.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
