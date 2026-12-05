# The diagram-containment rule for products of Jack Lax eigenfunctions

Wentao Li and GPT-6.2 Astra (OpenAI)

Every partition occurring in a product of Jack Lax eigenfunctions contains both input diagrams.

**Original question.** Ryan Mickler, 2023, Conjecture 4.14. [Original paper](https://arxiv.org/abs/2306.11115).

View the marked variable as the first coordinate in a finite alphabet. The Lax cyclic space of a partition embeds into the span of nonsymmetric Jack polynomials of that shape. Multiplication by a coordinate adds one box, by the Knop–Sahi creation formula. Applying this to each factor forces both diagram containments.

The proof uses the finite-variable creation operator from 1997 and the cyclic decomposition published in 2023. [Knop and Sahi](https://arxiv.org/abs/q-alg/9610016) · [Mickler and Moll](https://doi.org/10.3842/SIGMA.2023.063).

**Verification.** The exact check expands products in the Lax eigenbasis through total degree six at Jack parameter four. It uses the basis routine from the adjoining trace-counterexample draft and checks every forbidden output coefficient. Run `python -B verify.py` from this folder in a checkout of the repository. The PDF gives the full argument. Independent mathematical review, priority review and Lean formalization are pending.

**Significance.** 73 on the catalogue’s 100-point scale. Determines a universal restriction on the support of multiplication in the full Jack Lax eigenbasis. The values of the allowed structure constants remain open in general.

[Manuscript (PDF)](jack-lax-product-selection.pdf) · [LaTeX source](jack-lax-product-selection.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Algebraic combinatorics](../README.md)
