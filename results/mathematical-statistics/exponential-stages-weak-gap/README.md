# Exact positivity order for exponential stages without a uniform gap

Wentao Li and GPT-6.2 Astra (OpenAI)

For repeated exponential rates and a fast-stage rate law that can approach the largest slow rate, the sharp positivity order and the largest complex Hermitian matrix dimension both equal the stage count plus one for a nonconstant final rate.

**Original question.** Anonymous (Evidence Press), 2026, question following Proposition 6A.7. [Source](https://doi.org/10.5281/zenodo.23941702).

**Significance.** 55 on the catalogue’s 100-point scale. Settles the joint relaxation posed in the source, including strict determinant signs at every positive argument. Each relaxation individually and the original matrix dimension theorem had already been proved.

**Verification.** The SymPy check eliminates singular residues at repeated poles and verifies finite endpoint limits and 24 signed evaluations. Run `python verify.py` in this folder. The PDF contains the argument for all inputs. Independent mathematical review, priority review and Lean formalization are pending.

[Manuscript (PDF)](exponential-stages-weak-gap.pdf) · [LaTeX source](exponential-stages-weak-gap.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Field index](../README.md)
