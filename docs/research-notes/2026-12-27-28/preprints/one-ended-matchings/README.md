# Factor of iid perfect matchings on one-ended Cayley graphs

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/05-perfect-matchings-on-one-ended-cayley-graphs.md) · [Preprint index](../)

[Bowen, Kun and Sabok, Question 1.5](https://arxiv.org/abs/2106.01988) asks for a factor of iid perfect matching on every one-ended Cayley graph. Theorem 2 treats the amenable vertex-transitive case with full automorphism equivariance. The result is measurable. It does not assert a finitary coding radius.

## Formalization target

Treat the bipartite and nonbipartite cases separately. In the second case verify the odd-cut constraints after fractional repair, the conditional edge probabilities in the finite cells and summability of changes at each vertex. Theorem 1 uses the earlier nonamenable theorem.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
