# Formal positivity of normalized Jack differences

Wentao Li and GPT-6.2 Astra (OpenAI)

Dominance and weak dominance are characterized by pointwise certificates in the Jack parameter. Each normalized difference has a numerator and denominator with nonnegative real coefficients.

**Original question.** Hong Chen and Siddhartha Sahi, 2024, Conjecture 1, parts 1 and 2. [Source](https://arxiv.org/abs/2403.02490v1).

Chen, Khare and Sahi restated the two results as the CGS and KT Conjectures 1 and 2 in 2025. McSwiggen and Sahi proved the numerical comparisons in 2026. [2025 formulations](https://arxiv.org/abs/2509.19649) · [Numerical theorem](https://arxiv.org/abs/2605.12680) · [Authors’ November 2026 account of the outstanding implication](https://arxiv.org/abs/2403.02490v6).

**Significance.** 72 / 63 on the catalogue’s 100-point scale. The equal-weight result adds a coefficient certificate to the known numerical majorization inequality for all shapes and ranks. The weak-majorization characterization follows by the authors’ reduction.

**Verification.** An independent Jack Gram–Schmidt computation checks 3,648 strict inequalities and equalities, including faces of the orthant. Run `python verify.py` in this folder. The PDF contains the argument for all inputs. Independent mathematical review, priority review and Lean formalization are pending.

[Manuscript (PDF)](jack-formal-positivity.pdf) · [LaTeX source](jack-formal-positivity.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Field index](../README.md)
