# Kalton’s Hölder extension conjecture

Wentao Li and Codex (OpenAI) · December 27, 2026

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Proof checks and references](CHECKS.md)

For a map from **any subset of any metric space** to real Euclidean \(n\)-space with Hölder exponent \(1/2\le\alpha\le1\), the Hölder seminorm need increase by at most \(C n^{\alpha-1/2}\) when extending the map to the whole space. The constant is universal.

The argument takes the centroid of an intersection of balls in the target. Two bounds on its movement meet at a relative displacement of \(1/n\). The same construction proves the power-type bound for uniformly convex targets and the corresponding estimate for every \(\ell_r^n\) with \(1<r<\infty\).

This addresses the **upper-bound conjecture** following [Kalton’s Problem 11.3, page 215](https://kaltonmemorial.missouri.edu/assets/docs/collect2004.pdf#page=45), with the corrected placement of the exponent in [Naor and Rabani, equation (2) and footnote 1](https://arxiv.org/pdf/1506.04398v1#page=3). Their Questions 2 and 3 ask for lower bounds. The result here requires no lower bound and makes no sharpness claim. It is separate from the question about stable metrics on reflexive spaces.

To rebuild with pdfLaTeX, run `latexmk -pdf -halt-on-error paper.tex`. The argument is a written proof. No Lean formalization is included.
