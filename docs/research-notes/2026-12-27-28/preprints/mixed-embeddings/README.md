# Uniform and coarse embeddings of mixed sequence spaces into Lₚ

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/47-mixed-sequence-spaces-in-lebesgue-spaces.md) · [Preprint index](../)

[Naor and Schechtman, Question 2](https://aif.centre-mersenne.org/item/10.5802/aif.3032.pdf) concerns 2 < p < 4. Section 2 treats that question directly. Theorem 1 classifies uniform and coarse embeddings for all finite Banach exponents. Theorem 2 concerns a nonzero separable block.

## Formalization target

Keep the statement for the specific sign-matrix question distinct from the classification. Check the sparse sign law, both obstruction arguments and both positive embedding constructions. Theorem 2 needs passage from finite subsets to all pairs with uniform constants.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
