# Measuring diversity on arbitrary dissimilarity data

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Can one efficiently measure diversity so that moving objects farther apart always helps, replacing a duplicate with a new object always helps, and small perturbations change the score continuously? Mironov and Prokhorenkova asked this in 2024 and at ICML 2025. The manuscript constructs such a measure for every dissimilarity array in their definition, including arrays that violate the triangle inequality. [Original paper, Appendix A.1](https://proceedings.mlr.press/v267/mironov25a.html)

[Proof (PDF)](axiomatic-diversity.pdf) · [LaTeX](axiomatic-diversity.tex) · [Exact small checks](verify.py) · [Cite](citation.bib)

At each distance threshold, form a conflict graph on the unordered pairs of objects. Two pairs conflict if one can match their endpoints at distances below the threshold. A weighted Lovász theta program assigns a value to this graph. Integrating over thresholds produces the diversity measure. At sufficiently small thresholds the integrand is exactly the sum of the distances between distinct object types. This gives strict improvement in both axioms even when some objects coincide.

For rational input, a deterministic algorithm achieves relative error ε in time polynomial in the input length and the number of precision bits. It uses at most one more program than there are unordered pairs, each with a matrix of order one more than the number of pairs. The manuscript does not establish exact symbolic evaluation or large-scale empirical performance. Ban, Roh, Shun and Lakshman previously gave a Euclidean construction, with exact algorithms in low dimensions and randomized approximation in all Euclidean dimensions. [October 2026 preprint](https://arxiv.org/abs/2610.19570)

**Significance estimate 76/100.** The construction answers the tractability question on the full ICML domain and handles exact duplicates continuously. Its practical value at large sample sizes still depends on solver cost. Independent mathematical review, priority review and Lean verification are pending.
