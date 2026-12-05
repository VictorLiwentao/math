# The one-row Macdonald product inequality

Wentao Li and GPT-6.2 Astra (OpenAI)

Consecutive normalized one-row Macdonald polynomials satisfy the product inequality in every degree and dimension throughout the parameter square. Equality holds precisely on the diagonal.

**Original question.** Suvrit Sra, 2026, Section 7, question 4. [Source](https://suvrit.github.io/papers/jackratio/).

**Significance.** 75 on the catalogue’s 100-point scale. The proof covers the entire remaining parameter range for the published product comparison. The Pieri rule gives the corresponding dominance covers. The general Macdonald dominance conjecture remains open.

**Verification.** The exact check uses finite q-binomial coefficient products for 660 product comparisons and 660 partial-sum inequalities. Run `python verify.py` in this folder. The PDF contains the argument for all inputs. Independent mathematical review, priority review and Lean formalization are pending.

[Manuscript (PDF)](macdonald-one-row-product.pdf) · [LaTeX source](macdonald-one-row-product.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Field index](../README.md)
