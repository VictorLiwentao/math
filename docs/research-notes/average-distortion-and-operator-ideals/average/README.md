# Sharp average distortion into the line

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof notes](CHECKS.md) · [Finite checks](check.py)

**Question.** How much distance must be lost when an arbitrary probability distribution in a normed space is mapped to a single real coordinate? The function can depend on the law and must be 1-Lipschitz. The comparison uses the $p$th moments of the distances between independent samples.

**Proposed answer to [Chang, Naor and Ren, Question 74](https://arxiv.org/pdf/2410.21931v3#page=72).** For $1\le p<\infty$ and $2\le q\le\infty$, the optimal factor on $\ell_q^n$ is

$$
D_p(n,q)\asymp \max\{1,(n/p)^{1/q}\}
\left(1+\frac{\min\{q,\log(1+n)\}}p\right).
$$

The constants are universal. For quadratic average distortion in the supremum norm, this gives logarithmic growth. The main upper bound uses random subsets of coordinates. Removing one selected coordinate can cause a large drop in the maximum at one sample while leaving the other sample unchanged.

Section 2 proves the upper bound for arbitrary laws. Section 3 constructs matching examples. The paper deals with the full range of dimensions and moment orders.
