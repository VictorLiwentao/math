# A counterexample to the Goli–Hassani–Urbanke concavity conjecture

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/03-goli-hassani-urbanke-concavity-conjecture.md) · [Preprint index](../)

[Goli, Hassani and Urbanke, equation (20) and Remark 5](https://arxiv.org/abs/1205.2876) conjectured concavity at all iterations. The counterexample uses three rational inputs at depth 19. The Python listing in the paper and the [original JavaScript certificate](../../drafts/midpoint.js) compute the same integer difference. This does not determine the exact scaling exponent.

## Formalization target

Theorem 1.1 is a strict inequality for the real-valued recursion. Prove both parts of Lemma 2.1 for arbitrary depth and grid denominator, then certify the three integer evaluations and the final inequality by exact arithmetic. A replay of the integer calculation alone omits the error estimate.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
