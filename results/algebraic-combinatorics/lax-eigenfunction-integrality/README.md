# Integrality of Jack Lax eigenfunctions

Wentao Li and GPT-6.2 Astra (OpenAI)

For every partition and addable corner, every coefficient of the normalized Lax eigenfunction is an integer polynomial in the two deformation parameters.

**Original question.** Ryan Mickler and Alexander Moll, 2022, Conjecture 4.3.2. [Original paper](https://arxiv.org/abs/2211.01586v1).

Keeping one marked variable in a nonsymmetric Jack polynomial identifies the first Cherednik operator with the Lax operator. Knop and Sahi’s integral expansion gives integrality in one parameter. Transposing the diagram removes the possible denominator in the second parameter.

The preprint appeared in 2022. The journal version numbers the statement Conjecture 4.2. [Published paper](https://doi.org/10.3842/SIGMA.2023.063) · [Knop and Sahi](https://arxiv.org/abs/q-alg/9610016).

**Verification.** The symbolic check reconstructs 45 eigenfunctions through degree five over the polynomial ring in the Jack parameter. It tests the normalization and the degree bound needed for the two-parameter result. Run `python -B verify.py` from this folder in a checkout of the repository. The PDF gives the full argument. Independent mathematical and priority review are pending.

**Significance.** 76 on the catalogue’s 100-point scale. Gives arithmetic control over an entire family of spectral coefficients and identifies an explicit nonsymmetric Jack polynomial behind each eigenfunction. The original paper proved the two extreme marked-variable coefficients.

[Manuscript (PDF)](lax-eigenfunction-integrality.pdf) · [LaTeX source](lax-eigenfunction-integrality.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Algebraic combinatorics](../README.md)

## Formal statement and proof

Normalization uniqueness, intertwining identities, row and column families, specialization and 45 labels through degree five. General integrality is in the manuscript. [Reader statement](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/Statements/FifthResearchRelease.lean#L151) · [Proof in Lean](https://github.com/VictorLiwentao/solved-problems/blob/19f955060147325a5f259a3d7db0c3d39b9da313/lean/SolvedProblems/JackLaxSpectralUniqueness.lean#L104) · [Release and verification](../../../docs/research-release-5.md)
