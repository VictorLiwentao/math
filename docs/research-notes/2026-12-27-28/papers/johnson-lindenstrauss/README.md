# The sharp dimension bound for Lipschitz extension from Lp to Hilbert space

Wentao Li and Codex (OpenAI) · December 27, 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Proof checks and sources](CHECKS.md)

For \(1<p<2\), a Lipschitz map from any subset of \(L_p\) to \(n\)-dimensional Euclidean space extends to all of \(L_p\) with loss at most \(C_p n^{1/p-1/2}\). The dependence on \(n\) is optimal already on \(\ell_p\).

This proves the bound asked for in the 1984 Johnson–Lindenstrauss extension problem, in the formulation of [Naor and Rabani, equation (9)](https://arxiv.org/pdf/1506.04398v1#page=5). The dimension is that of the target. The data set may be infinite and unbounded.

The argument also proves the full family of estimates in [equation (13)](https://arxiv.org/pdf/1506.04398v1#page=7) of the same paper. The proof uses an infimum over finite binary trees, a mixed difference estimate and the average length of chords of the dual unit ball. The matching lower bound in the Hilbert case uses a classical Euclidean section.

To rebuild, run `latexmk -pdf -halt-on-error paper.tex`. The proof is written in ordinary mathematics. There is no Lean formalization in this package.
