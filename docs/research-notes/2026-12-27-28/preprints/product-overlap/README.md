# A linear lower bound for the rescaled squared product overlap of multiqubit states

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/ecbee5262143eb658f9b7f1aafb5f60e26cd10c5/docs/research-notes/2026-12-27-28/preprints/product-overlap/paper.pdf) · [Original draft](../../drafts/48-product-overlaps-of-qubit-states.md) · [Preprint index](../)

[Aubrun and Müller-Hermes, Section 4.1, after Lemma 4.3](https://doi.org/10.5802/aif.3736) ask about a constant numerator for the complex injective norm. Theorem 1.1 rules this out. The random-state upper bound leaves a logarithmic factor in the squared overlap. The complex phase average is essential to this proof.

## Formalization target

First formalize the finite word sums and the orthogonality identity (2.2). Lemma 2.1 constructs a witness from the entire coefficient array. Theorem 1.1 allows unequal dimensions, dimension one, and t = 0. The logarithmic limit in Corollary 3.1 additionally needs the net bound and a probability argument.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
