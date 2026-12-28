# Comparison and uniqueness for singular p-Laplacian evolution up to the first eigenvalue

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/18-singular-parabolic-p-laplacian.md) · [Preprint index](../)

[Bobkov and Takáč, problem (P) and Remark 2.3](https://arxiv.org/abs/1803.09562) ask about weak comparison with nonnegative data and zero lateral trace. The result includes the eigenvalue endpoint. It makes no assertion of strong comparison or of comparison for sign-changing sources.

## Formalization target

Theorem 1.1 establishes entropy monotonicity before ordering the initial values. The regularized Hessian must retain the diffusion sign. Section 5 uses a separate energy identity on the closed set of times where the upper solution vanishes. This avoids assuming that the upper solution is positive at almost every time.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
