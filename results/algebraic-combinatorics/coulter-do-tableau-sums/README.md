# Tableau sums for deformed Jucys–Murphy operators

Wentao Li and GPT-6.2 Astra (OpenAI)

Summing the recursively defined matching vectors over all standard tableaux of one shape gives its Jack class vector in every rank.

**Original question.** Xavier Coulter and Norman Do, 2025, Conjecture 5.7(a), using recursion 5.4(d). [Original paper](https://arxiv.org/abs/2506.04002).

Track the alternating cycle containing the largest pair of labels. On this space the largest matching operator becomes the Jack Lax operator. Its spectral projectors and the Jack Pieri rule give the recursion for the class vectors. A corollary evaluates every decreasingly ordered symmetric polynomial of the matching operators on the identity matching.

Here the tableau vectors are defined by the authors’ interpolation recursion. Their simultaneous-eigenvector proposal and their conjecture about acting on arbitrary class vectors are separate assertions. [Earlier noncommutation result](https://www.trureturing.org/research/coulter-do-2025-deformed-jucys-murphy-noncommutation/).

**Verification.** The check compares the matching recursion with Jack Gram–Schmidt orthogonalization at two rational parameters. It performs 14,384 exact coefficient comparisons through rank five. Run `python -B verify.py` from this folder in a checkout of the repository. The PDF gives the full argument. Independent mathematical review, priority review and Lean formalization are pending.

**Significance.** 68 on the catalogue’s 100-point scale. Identifies the shape sum in every rank and yields an ordered symmetric-function identity on the identity matching. The simultaneous eigenbasis proposed in the same paper fails to exist in general.

[Manuscript (PDF)](coulter-do-tableau-sums.pdf) · [LaTeX source](coulter-do-tableau-sums.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Algebraic combinatorics](../README.md)
