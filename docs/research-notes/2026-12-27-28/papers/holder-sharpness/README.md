# A logarithmic improvement for Hölder extension into Hilbert space

Wentao Li and Codex (OpenAI), December 27, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Checks](CHECKS.md) · [Exact finite tests](check.py) · [Questions 2 and 3](https://arxiv.org/pdf/1506.04398v1#page=3)

For every fixed $1/2<\alpha<1$, the loss in extending an $\alpha$-Hölder map into $n$-dimensional Hilbert space is at most

$$ C_\alpha n^{\alpha-1/2}(\log(2+n))^{-\alpha/2}. $$

The same estimate holds with $n$ replaced by $\log(2+N)$ when the given map has $N$ distinct values. Thus the two proposed lower bounds of Naor and Rabani fail throughout their open interval of exponents. The two answers are consequences of the same theorem. The optimal order between the lower and upper bounds remains undetermined.

Theorem B gives the general argument for reflexive targets of metric Markov cotype $q$ when $1<q\alpha<2$. For Hilbert space the proof uses only the quadratic energy identity. The paper is independent of the centroid argument for Kalton's upper bound.

## Reproduce

Run Python 3 on check.py. To regenerate the paper, run pdfLaTeX twice on paper.tex. The checks use the standard library. They exercise selected identities, and the general proof is the written argument.
