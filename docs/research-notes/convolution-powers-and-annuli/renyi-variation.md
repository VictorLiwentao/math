# An exact first-variation threshold for the entropy of a difference

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

Bang-Xian Han, Guoqing Zhan, Chiyu Zhou and Zhuo-Nan Zhu ask for the sharp increase in order-$p$ Rényi entropy when an independent copy of a log-concave vector is subtracted, for $0<p<1$ in fixed dimension. Their simplex example violates the $n\log 2$ comparison in sufficiently high dimension. The following calculation determines exactly when a convex perturbation of the product exponential gives a violation to first order. [Han and coauthors (2026), Theorem 5 and §VIII-A, equation (61)](https://arxiv.org/abs/2610.15716)

## Theorem

Write $f_0(x)=e^{-\sum_i x_i}$ on the positive orthant of $\mathbb R^n$, zero elsewhere. Take a nonnegative convex Lipschitz function $\phi$ on that orthant. Set $f_t=f_0e^{-t\phi}/Z_t$ for $t\ge0$, with $Z_t$ the normalizing constant, and write $g_t=f_t*\widetilde f_t$ for the difference density. Let
$$
 H(t)=h_p(g_t)-h_p(f_t),\qquad 0<p<1 .
$$

Then $H(0)=n\log 2$, and the following equivalence holds:
$$
 H'(0+)\le0\text{ for every such }\phi
 \quad\Longleftrightarrow\quad (2-p)^n\le2.
$$

In particular, if $(2-p)^n>2$, the sharp fixed-dimensional supremum exceeds $n\log 2$. One can choose $\phi(x)=(\sum_i x_i-T)_+$ for sufficiently large $T$ and then take arbitrarily small $t>0$. In the plane this disproves the one-bit-per-coordinate bound for every $0<p<2-\sqrt2$, including $p=1/2$ where the uniform triangle gives equality in (58) of the source. The converse above concerns the first derivative along the stated perturbations. It gives no global upper bound.

## The first variation

Let $A_\lambda$ have independent exponential coordinates of rate $\lambda$, and write $r=1/(2-p)$. Define $Y$ with independent coordinates, each drawn from the mixture $r\operatorname{Exp}(p)+(1-r)\operatorname{Exp}(2)$ (rates in parentheses). The key identity is
$$
 \frac{1-p}{p}H'(0+)=
 \mathbb E\phi(A_1)+\mathbb E\phi(A_p)-2\mathbb E\phi(Y).
$$

For verification, differentiating the logarithm of the input power integral gives $p(\mathbb E\phi(A_1)-\mathbb E\phi(A_p))$. For the output, first draw a difference $D$ with density proportional to $g_0^p$. Next draw $(X,X')$ conditional on $X-X'=D$ under the original product exponential model. The derivative of the logarithm of the output power integral equals $p(2\mathbb E\phi(A_1)-\mathbb E[\phi(X)+\phi(X')])$ in that two-stage experiment. Before reweighting, $g_0(d)=2^{-n}e^{-\sum |d_i|}$. Reweighting makes each $D_i$ an independent symmetric Laplace variable of rate $p$. Conditionally, $X_i=(D_i)_++S_i$ and $X_i'=(-D_i)_++S_i$, with independent $S_i$ of rate two, independent of $D$. The Laplace transform of $X_i$ is
$$
 \frac{2}{2+s}\left(\frac12+\frac{p}{2(p+s)}\right)
 =r\frac{p}{p+s}+(1-r)\frac{2}{2+s}.
$$
Both $X$ and $X'$ have the asserted law of $Y$. Combining the two derivatives gives the identity. The value at zero follows from direct integration of the two displayed exponential densities.

Here is a domination argument for the differentiation at $p<1$. Work first without $Z_t$. Conditionally on $D=d$ set $B_t(d)=\mathbb E[e^{-t(\phi(X)+\phi(X'))}\mid D=d]$ and $m(d)=\mathbb E[\phi(X)+\phi(X')\mid D=d]$. Jensen gives $1\ge B_t(d)^p\ge e^{-ptm(d)}$ and hence $(1-B_t(d)^p)/t\le p m(d)$. Lipschitz growth and the conditional formula above bound $m(d)$ by $C(1+\sum |d_i|)$, integrable against $g_0^p$. The input and normalization derivatives are dominated in the same way.

## The exact sign criterion

Generate $Y$ as $(V_i E_i)_{i=1}^n$, with independent unit-rate exponentials $E_i$. The vector $V$, independent of $E$, has independent coordinates taking the scale values $1/p$ and $1/2$ with probabilities $r,1-r$. Its mean in each coordinate is $(1+1/p)/2$.

If $r^n\ge1/2$, remove mass exactly $1/2$ from the configuration $V=(1/p,\ldots,1/p)$. The remaining mass is $1/2$ and its normalized law has coordinate means one. Conditioning on $E$ and applying Jensen to that remaining law gives
$$
 2\mathbb E\phi(Y)\ge\mathbb E\phi(A_p)+\mathbb E\phi(A_1),
$$
as claimed. This includes equality of the threshold parameters.

If $r^n<1/2$, take $\phi_T(x)=(\sum x_i-T)_+$. Under $A_p$ its expectation is asymptotic to a positive constant times $T^{n-1}e^{-pT}$ by the gamma tail formula. Under $A_1$ it is of smaller order. The all-slow configuration in $Y$ contributes $r^n\mathbb E\phi_T(A_p)$. A configuration with $1\le k<n$ slow coordinates contributes $O((1+T^{k-1})e^{-pT})$. Indeed, condition on the sum $B$ of the remaining rate-two exponentials. For $B\le T$ integrate the gamma-$k$ tail from $T-B$ and use $\mathbb E e^{pB}<\infty$. For $B>T$ the contribution has rate two with a polynomial factor, by independence and the gamma tail bound. The configuration with $k=0$ has rate two directly. Consequently the first variation divided by $p\mathbb E\phi_T(A_p)/(1-p)$ tends to $1-2r^n>0$. This proves necessity and produces genuine log-concave counterexamples.

## A concrete planar witness

For $n=2$, $p=1/2$, take $T=20$. In the first-variation formula, $r=2/3$. For two exponentials of the same rate $a$, the hinge expectation for their sum is $(T+2/a)e^{-aT}$. With rates $1/2$ and $2$ it is $(8/3)e^{-T/2}-(1/6)e^{-2T}$, by integrating the survival function. Substitution in the identity gives exactly
$$
 H'(0+)=\frac{8}{27}e^{-10}+22e^{-20}-\frac{122}{27}e^{-40}>0.
$$
Thus even the concrete density proportional to $\exp[-x_1-x_2-t(x_1+x_2-20)_+]$ on the quadrant beats the product exponential for all sufficiently small positive $t$. The sign follows already from $22>122/27$.

## Scope and priority

The source's uniform-simplex counterexamples and the one-dimensional comparison already in this repository concern the same extremal question. The criterion above identifies all dimensions and orders permitting a positive *first variation* in this family. The unrestricted constants and the authors' proposed interval of globally valid orders are undetermined by this calculation. Independent review and priority checks remain pending. [Uniform simplex, equation (58)](https://arxiv.org/abs/2610.15716) · [One-dimensional comparison](../../../results/mathematical-statistics/discrete-entropy-of-differences/)
