# A real Banach space with distinct Lipschitz and linear numerical indices

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/90c80bbc9d1b7bf2750a71c7b75bba057f93a966/docs/research-notes/2026-12-27-28/preprints/numerical-indices/paper.pdf) · [Original draft](../../drafts/44-lipschitz-and-linear-numerical-indices.md) · [Preprint index](../)

[Wang, Huang and Tan, Problem 4.13 in the preprint](https://arxiv.org/abs/1211.5753) ask whether strict inequality can occur. The complex case already has a two-dimensional example. [Pérez-Hernández](https://arxiv.org/abs/2507.18208) proves equality for separable real spaces and real dual spaces. This example is a nonseparable real space. The proof gives a lower bound of 1/20 for the classical index without computing its exact value.

## Formalization target

Use real scalars throughout. The complex plane represents a two-dimensional real inner product space. Lemma 2.1 requires a Lipschitz section and countable support for the columns of every bounded linear map back to the original space. Proposition 3.1 must cover all norming functionals, including ties. Lemma 4.1 and Theorem 1.1 quantify over operators on the entire sum, including those which mix blocks.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
