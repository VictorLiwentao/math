---
title: A sharp harmonic bound for Fourier entropy from pivotal indicators
author: Wentao Li and ChatGPT (OpenAI)
header-includes:
  - \pdftrailerid{}
  - \pdfinfoomitdate=1
date: December 26, 2026 (working draft)
---

The Friedgut–Kalai conjecture asks whether the entropy of the squared Walsh coefficients of a Boolean sign is bounded by a constant times its total influence. We prove an estimate in terms of the Fourier spectra of the events that flipping an input changes the output. The estimate has an optimal coefficient and an exact equality classification. It also gives a short proof of a logarithmic bound in spectral degree and a comparison with pointwise sensitivity. The general conjecture remains open.

## Statement

Take a sign $f:\{-1,1\}^n\to\{-1,1\}$ on the uniform cube. Write $x^{(i)}$ for $x$ with its $i$th sign reversed. Let
$$
 \delta_i(x)=\mathbf 1_{\{f(x)\ne f(x^{(i)})\}},\qquad
 s(x)=\sum_i\delta_i(x),\qquad I(f)=\mathbb E s(x).
$$
Write $\widehat g(A)=\mathbb E[g(x)\prod_{i\in A}x_i]$. The spectral sample $S$ has law $\Pr(S=A)=\widehat f(A)^2$. Let $H(f)$ be its Shannon entropy in **bits** and put $K=|S|$. Thus $\mathbb E K=I(f)$. Write $h_j=\sum_{r=1}^j r^{-1}$ with $h_0=0$, and put $K h_{K-1}=0$ for $K=0$.

**Theorem 1.** We have
$$
 \boxed{\displaystyle H(f)\le 4\sum_i\sum_A h_{|A|}\widehat{\delta_i}(A)^2
 \le 4\mathbb E[K h_{K-1}].}                                      \tag{1}
$$
Equality in the first inequality holds precisely for a character times a constant sign times a product of disjoint two-input factors $(-1)^{z_i z_j}$, where $z_i=(1-x_i)/2$. The empty product is allowed. Each coefficient $4$ in (1) is optimal, as witnessed by a single two-input factor.

**Corollary 2.** With natural logarithms and $0\ln 0=0$,
$$
 H(f)\le 8 I(f)+16\mathbb E[s(x)\ln s(x)].                         \tag{2}
$$

The first bound in (1) is unchanged on multiplying $f$ by any character. In particular it can discard the effect of high spectral degrees coming from that character. Another distinction is visible on the product of $m$ disjoint two-input factors. The spectrum is uniform, $H(f)=2m$, and the pivotal bound is exactly $2m$. In contrast, $K$ is binomial with parameters $2m,1/2$, so the last expression in (1) is of order $m\log(m+1)$.

Kelman, Kindler, Lifshitz, Minzer and Safra [1, Theorem 1.3] previously proved a logarithmic spectral-degree estimate, including a bound for the low-degree part alone. Here the spectral-degree consequence is for the full entropy. Our proof uses the one-coordinate entropy decomposition of González, MacManus and Pereyra [2] and Shmalo [3], as well as the random restriction viewpoint in [4].

## One coordinate

Let $g$ be a Boolean sign on a set $R$ of coordinates and write $U=(U_i)_{i\in R}$ for the membership indicators of its spectral sample. Define
$$
 e_i(g)=H(U_i\mid U_{R\setminus\{i\}}),\qquad
 B(g)=H(g)-\sum_{i\in R}e_i(g).
$$
By the chain rule and conditioning, $B(g)\ge0$. Equality is equivalent to independence of the $U_i$. Indeed, put any chosen coordinate first in the chain rule. When $B(g)=0$ the entropy of that coordinate equals its entropy conditioned on all the others. Thus each coordinate is independent of the rest, which implies mutual independence.

For $i\in R$, let $g_+,g_-$ denote the restrictions at that coordinate. For $A\subset R\setminus\{i\}$ put $a_A=\widehat g(A)$, $b_A=\widehat g(A\cup\{i\})$, $w_A=a_A^2+b_A^2$. The restricted coefficients are $a_A\pm b_A$, and the average of their squares is $w_A$. By taking entropy first on the coordinates other than $i$, we obtain
$$
 H(g)-\tfrac12(H(g_+)+H(g_-))=e_i(g)+J_i(g),
$$
where $J_i(g)$ is the entropy of $(w_A)_A$ minus the mean of the two restricted entropies. We claim
$$
 0\le J_i(g)\le4 p_i(1-p_i),\qquad p_i=\Pr(i\text{ is pivotal for }g).
                                                                    \tag{3}
$$
In fact $J_i(g)=\sum_{A:w_A>0} w_A\psi(2a_A b_A/w_A)$, where
$$
 \psi(v)=\tfrac12((1+v)\log_2(1+v)+(1-v)\log_2(1-v)).
$$
On $[-1,1]$, $0\le\psi(v)\le v^2$. Its power series is
$\sum_{j\ge1} v^{2j}/((2j)(2j-1)\ln2)$, with nonnegative coefficients summing to $\psi(1)=1$. Put $q_A=b_A^2/w_A$ on positive weights. The bound $\psi(v)\le v^2$ gives $J_i(g)\le4\sum_A w_A q_A(1-q_A)$. Jensen's inequality proves (3) since $\sum_A w_A q_A=\sum_A b_A^2=p_i$ by Parseval.

## Integrating random restrictions

Let $R_t$ retain each coordinate independently with probability $t$ and freeze the rest to independent uniform signs. Write $g_t$ for the restricted function and $F(t)=\mathbb E H(g_t)$. This is a polynomial, with $F(0)=F'(0)=0$ since a sign on at most one variable has zero spectral entropy.

Differentiating the product law gives, for $0<t<1$,
$$
 t F'(t)=\mathbb E\sum_{i\in R_t}\big(e_i(g_t)+J_i(g_t)\big).
$$
Indeed each partial derivative of the expectation with separate retention parameters is the expected difference between retaining that input and freezing it. Multiplying by $t$ accounts for the indicator that the input was retained. Subtract $F(t)$, divide by $t^2$, and integrate the derivative of $F(t)/t$. This gives the exact identity
$$
 H(f)=\int_0^1\frac{1}{t^2}\,
 \mathbb E\left[\sum_{i\in R_t}J_i(g_t)-B(g_t)\right]dt .           \tag{4}
$$
The two terms separately vanish for $|R_t|\le1$, so both integrals converge.

Conditional on retaining $i$, the quantity $p_i(g_t)$ is the conditional mean of $\delta_i$ given the frozen coordinates and their values. Its Bernoulli variance averaged over those data satisfies
$$
 \mathbb E[p_i(g_t)(1-p_i(g_t))\mid i\in R_t]
  = \sum_A (1-(1-t)^{|A|})\widehat{\delta_i}(A)^2.                 \tag{5}
$$
Indeed the conditional mean retains the Walsh coefficients supported on frozen inputs. Parseval and $\delta_i^2=\delta_i$ give (5), since $\delta_i$ does not depend on coordinate $i$. Combining (3)–(5) and using
$\int_0^1(1-(1-t)^j)\,dt/t=h_j$ proves the first bound in (1).

For the second, put $d_i f=(f|_{x_i=1}-f|_{x_i=-1})/2$, with $|d_i f|=\delta_i$. Conditional variance cannot increase when taking absolute values, as one sees by comparing two conditionally independent copies. Bound (5) by the corresponding conditional variance for $d_i f$. Its expansion has the same multipliers and squared coefficients $\widehat f(A\cup\{i\})^2$ for $i\notin A$. Integration and summation over $i$ now give $\mathbb E[K h_{K-1}]$.

## Equality

Equality in the first bound forces $B(g)=0$ for every restriction $g$, since each occurs with positive probability for $0<t<1$ and the error terms in (3) and (4) are nonnegative.

Represent $f=(-1)^P$ using the unique multilinear polynomial $P$ over $\mathbb F_2$ in the variables $z_i$. If $\deg P\ge3$, a three-variable restriction has nonzero cubic coefficient. To see this, take three variables in a highest-degree monomial and fix the others where the corresponding nonzero coefficient polynomial evaluates to one. On that face the number of minus signs is odd, by summing $P$ modulo two over the face. Multiplication by any character preserves this oddness. Every Walsh coefficient is thus an odd multiple of $1/4$. Parseval forces exactly one mass $9/16$ and seven masses $1/16$. These do not form a product law, since the odds of any bit depend on whether the other two agree with the exceptional pattern.

Now let $\deg P\le2$, and take the simple graph of its quadratic terms. Two edges incident to the same vertex give a restriction to three vertices with either a path or a triangle as its graph. In either case each bit has spectral marginal $1/2$, since the corresponding difference of $P$ modulo two is a nonconstant affine function. Independence would force uniform spectral masses $1/8$, impossible for squared rational coefficients. This proves that the quadratic edges form a matching.

Conversely, multiplication by a character translates the spectral sample by symmetric difference and only complements selected pivotal indicators. It preserves both sides of the first bound. On disjoint products the entropy and the pivotal sum both add. A single pair factor has four equal spectral masses and each pivotal indicator is the other bit, with nonconstant Fourier mass $1/4$ in degree one. Both bounds in (1) give equality on this example. This proves the classification and sharpness.

## Pointwise sensitivity

Let $L$ act on a function $u$ by $Lu(x)=\sum_i(u(x)-u(x^{(i)}))/2$. Its eigenvalue on a character is its degree, and $Lf=sf$. For $t>0$ put
$$
 v_t=L(1+tL)^{-1}f,\qquad
 M(t)=\langle Lf,v_t\rangle=\mathbb E\frac{K^2}{1+tK}.
$$
We have $\|v_t\|_2^2\le M(t)$ and $\|v_t\|_\infty\le2/t$. The latter follows from $tv_t=f-(1+tL)^{-1}f$, since the resolvent is the average $\int_0^\infty e^{-u}\exp(-utL)\,du$ of stochastic operators. Splitting $\langle sf,v_t\rangle$ according to $s\le1/t$, Cauchy–Schwarz gives
$$
 M(t)\le\sqrt{M(t)\mathbb E[s^2\mathbf1_{s\le1/t}]}+
             \frac2t\mathbb E[s\mathbf1_{s>1/t}].
$$
The square root is at most half the sum of its factors. Thus
$$
 \mathbb E[K\ln(1+K)]=\int_0^1 M(t)\,dt
 \le I(f)+4\mathbb E[s\ln s].
$$
Using $h_{k-1}\le1+\ln(1+k)$ for $k\ge1$ in (1) proves (2).

The harmonic estimate alone leaves room for a logarithmic loss. For the sign which is negative at just one point of the $n$-cube, each $\delta_i$ is supported at one point on $n-1$ inputs. Consequently the pivotal sum in (1) divided by $I(f)$ is $\mathbb E h_Z$ with $Z\sim\mathrm{Binomial}(n-1,1/2)$, tending to infinity. A universal influence estimate requires further control, for instance on the negative term in (4).

## References

1. E. Kelman, G. Kindler, N. Lifshitz, D. Minzer and M. Safra. [Towards a proof of the Fourier–Entropy conjecture?](https://arxiv.org/abs/1911.10579) (2020), Theorem 1.3.
2. M. J. González, P. MacManus and M. C. Pereyra. [Further evidence towards the Fourier entropy-influence conjecture](https://arxiv.org/abs/2606.00246) (2026).
3. Y. Shmalo. [The one-coordinate step in the Fourier entropy-influence conjecture](https://doi.org/10.5281/zenodo.24144325) (2026), preprint.
4. Y. Shmalo. [Fourier entropy along paths of product measures and the structure of extremizers](https://doi.org/10.5281/zenodo.25158343) (2026), Section 3, preprint.
