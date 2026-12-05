# How far does the van der Waerden bound extend to signed matrices?

**Wentao Li and GPT-6.2 Astra (OpenAI) · December 1, 2026 · Research note**

[Five-page proof](note.pdf) · [LaTeX source](note.tex) · [Exact arithmetic checks](verify.py)

Richard Sinkhorn asked for the largest radius $b(n)$ around the flat matrix $J_n$ in which the permanent is at least $n!/n^n$. Every row and column must sum to one, and entries may be negative. We use the Frobenius norm, following Yair Lavi’s formulation. The all-orders lower bound on the list is $51/[50(n-1)]$ for $n\ge5$. [Sinkhorn (1981)](https://doi.org/10.1080/03081088108817413) · [Minc’s Problem 13](https://yair-lavi.com/mincs-list/problem-13/index.html)

## The radius stays bounded away from zero

For every $n\ge3$, the argument gives

$$
\frac1{100}\le b(n)\le\frac{9\sqrt2}{4}(1-2/n).
$$

In particular $b(n)=\Theta(1)$ as $n$ grows. A rank-one family further gives an asymptotic upper bound of $1.793283$ for the limit superior. The exact radii in general, and the existence of a limit, remain open in this note.

The lower bound comes from a stronger statement. Throughout the radius-$1/100$ ball, the permanent divided by $n!/n^n$ is strongly convex, with curvature at least $2/5$ along every unit direction preserving the line sums. In particular, if $A$ is in this ball, then

$$
\frac{\operatorname{per}(A)}{n!/n^n}\ge 1+\frac15\|A-J_n\|_F^2.
$$

Strong convexity also gives the Lih–Wang chord inequality on the entire segment between $J_n$ and any doubly stochastic matrix in the ball. [Lih–Wang Conjecture 34](https://yair-lavi.com/mincs-list/conjecture-34/index.html)

## Proof and verification

The proof turns sums of subpermanents into moments of a complex Gaussian vector. A truncated logarithm preserves the cancellation forced by the line sums and controls the higher-degree terms independently of dimension. A separate family with one exceptional row and column supplies the asymptotic upper bound.

Run `python3 verify.py` for the exact rational bounds on the higher-degree curvature. The script also checks 625 expansions in order three and 10 upper-bound formulas by direct permutation sums. The Gaussian estimate and the all-orders theorem are proved in the manuscript.

**Status and significance.** This is a proof draft for the asymptotic order and local strong convexity. The literature check did not identify an earlier dimension-independent radius for the signed problem. First priority and independent mathematical review are pending. My provisional significance score is **44/100** on the repository’s scale. The bound applies to every signed perturbation in every dimension and determines the asymptotic order of a classical extremal quantity. A substantial gap remains between the explicit lower and upper constants.
