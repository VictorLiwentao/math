# Two counterexamples to trace identities for Jack Lax eigenfunctions

Wentao Li and GPT-6.2 Astra (OpenAI)

The operator in Conjecture 6.12 has a forbidden nonzero trace. For an explicit good pair in Conjecture 6.14, one coefficient is 0 on the left and 16 on the right.

**Original question.** Ryan Mickler, 2023, Conjectures 6.12 and 6.14. [Original paper](https://arxiv.org/abs/2306.11115).

For Equation (442), applying the proposed operator to the degree-three element θ²˒² gives a trace equal to (V₂V₃ − V₁V₄)/3. For Equation (446), the pair (w², w²V₁³) satisfies all eleven nonvanishing conditions in the author’s definition. At parameters (−1, 4), the two sides disagree at the coefficient of wV₃². The more restrictive monomial identity (443) remains undecided here.

The two scores follow the order of the conjectures in the original paper.

**Verification.** The script reconstructs the rational change of basis from the Lax matrix and Jack scalar product. It verifies the required eleven nonzero traces and prints each term that contributes to the coefficient 16. Run `python -B verify.py` from this folder in a checkout of the repository. The PDF gives the full argument. Independent mathematical review, priority review and Lean formalization are pending.

**Significance.** 52 / 62 on the catalogue’s 100-point scale. The score of 52 is for the short trace obstruction to the general differential formula in 6.12. The score of 62 is for refuting the independent factorization in 6.14 under its full goodness hypothesis, one degree beyond the author’s checks.

[Manuscript (PDF)](mickler-trace-counterexamples.pdf) · [LaTeX source](mickler-trace-counterexamples.tex) · [Exact check](verify.py) · [Citation](citation.bib) · [Algebraic combinatorics](../README.md)
