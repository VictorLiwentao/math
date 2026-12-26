---
title: A concave potential for the harmonic pivotal bound
author: Wentao Li and ChatGPT (OpenAI)
header-includes:
  - \pdftrailerid{}
  - \pdfinfoomitdate=1
date: December 26, 2026 (addendum)
---

We give an alternative induction that improves the coefficient of the harmonic sum when that sum is large compared to influence. This still leaves a logarithmic loss. We use the notation of *A sharp harmonic bound for Fourier entropy from pivotal indicators* and write $H_e=(\ln 2)H$ for entropy in natural units.

For each coordinate $i$ let
$$
 m_i=\mathbb E\delta_i,\qquad
 \ell_i=\sum_A h_{|A|}\widehat{\delta_i}(A)^2,\qquad
 \Lambda(f)=\sum_i\ell_i .
$$
For $r\ge0$ define $W(r)$ to be the unique $w\ge3$ such that
$$
 w+e^{3-w}=4+2r.
$$
The left side is strictly increasing from four on this half-line and convex, so $W$ is increasing and concave. For $r>0$ it satisfies
$$
 W'(r)(1-e^{3-W(r)})=2.                                             \tag{1}
$$

**Theorem.** Every Boolean sign satisfies
$$
 H_e(f)\ \le\ P(f):=\sum_{i:m_i>0}m_i W(\ell_i/m_i)
 \ \le\ 2\Lambda(f)+4I(f).
$$
In particular, combining this with the sharp bound in bits gives
$$
 H_e(f)\le\min\{(4\ln2)\Lambda(f),\ 2\Lambda(f)+4I(f)\}.
$$
The first term is best possible on a single two-input quadratic factor, while the second has a smaller coefficient of $\Lambda$. The improvement applies when $\Lambda(f)/I(f)>4/(4\ln2-2)$.

## Restriction losses

For a functional $Q$ write $\Delta_jQ(f)$ for its value at $f$ minus the mean of its values on the two restrictions at coordinate $j$. We regard $m_i,\ell_i$ and the summand $P_i$ as zero after deleting $i$. For $i\ne j$ we have
$$
 \Delta_j m_i=0,\qquad
 \Delta_j\ell_i=\sum_{A\ni j}\frac{\widehat{\delta_i}(A)^2}{|A|}.
                                                                    \tag{2}
$$
Indeed $\delta_i$ is simply restricted when fixing $j$. Averaging the squared restricted coefficients puts the mass at $A$ onto $A\setminus\{j\}$, with the harmonic weight differing by $1/|A|$ for $j\in A$. Hence
$$
 \sum_{j\ne i}\Delta_j\ell_i = m_i(1-m_i).                          \tag{3}
$$

The map $(m,\ell)\mapsto mW(\ell/m)$ is concave on $m>0,\ell\ge0$ by the perspective construction, and extends by zero at the origin. Explicitly, the ratio for a convex combination is the weighted average of the ratios with the weights multiplied by their corresponding $m$ and renormalized. Applying Jensen to the two signs of the restriction at $j\ne i$ gives $\Delta_j P_i\ge0$ by (2) and monotonicity. When $0<m_i<1$, we have $\ell_i>0$, and the tangent bound with $r_i=\ell_i/m_i$ gives
$$
 \Delta_j P_i\ge W'(r_i)\Delta_j\ell_i .
$$
This follows by applying the tangent inequality for $W$ at $r_i$ before averaging, so it includes the case where one restriction has zero influence in $i$.

For entropy we use the one-coordinate decomposition in the main note in natural units,
$$
 \Delta_j H_e = e_j+J_j,\qquad
 \sum_j e_j\le H_e(f),\qquad e_j\le h(m_j),\qquad J_j\le 2m_j ,
                                                                    \tag{4}
$$
where $h$ here is binary entropy in nats. The last bound is Shmalo's estimate [1]. For completeness, in the notation of the main note the two-point divergence multiplied by $\ln2$ is
$$
 \Psi(v)=\tfrac12((1+v)\ln(1+v)+(1-v)\ln(1-v))
 \le1-\sqrt{1-v^2}.
$$
On $[0,1)$ the derivative inequality is $\operatorname{arctanh}v\le v/\sqrt{1-v^2}$, which follows on differentiating once more. Both functions are even and continuous at the endpoints. Thus for each pair of masses from coefficients $a,b$, with $w=a^2+b^2>0$, the contribution $w\Psi(2ab/w)$ is at most $w-|a^2-b^2|\le2b^2$. Summing proves the bound in (4).

## Induction

Delete any irrelevant inputs first, which preserves $H_e$ and $P$. The constant case is immediate. The one-variable case has $H_e=0$. Assume that $n\ge2$ inputs are relevant and that the result holds in smaller dimensions.

If some $m_i\ge e^{3-W(r_i)}$, then (4) and $h(m)\le m\ln(1/m)+m$ give
$$
 \Delta_i H_e\le m_i(3+\ln(1/m_i))\le P_i\le \Delta_i P .
$$
The induction hypothesis on the two restrictions proves $H_e(f)\le P(f)$.

Otherwise $0<m_i<e^{3-W(r_i)}\le1$ for every $i$. Equations (1) and (3) now give
$$
 \sum_j\Delta_j P
 \ge P(f)+\sum_i W'(r_i)m_i(1-m_i)
 \ge P(f)+2 I(f).
$$
Meanwhile $\sum_j\Delta_j H_e\le H_e(f)+2 I(f)$ by (4). Applying the induction hypothesis and summing the conditional expectations over $j$ yields
$$
 (n-1)H_e(f)-2I(f)
 \le nH_e(f)-\sum_j\Delta_j H_e
 \le nP(f)-\sum_j\Delta_jP
 \le (n-1)P(f)-2I(f).
$$
This proves the first inequality of the theorem. The second follows from $W(r)\le4+2r$.

## Reference

1. Y. Shmalo, [The one-coordinate step in the Fourier entropy-influence conjecture](https://doi.org/10.5281/zenodo.24144325) (2026), preprint.
