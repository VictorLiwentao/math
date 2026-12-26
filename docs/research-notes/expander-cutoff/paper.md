---
title: A curvature criterion for cutoff on transitive expanders
author: Wentao Li and ChatGPT (OpenAI)
date: December 25, 2026 (working draft)
---

The cutoff conjecture asks whether every vertex-transitive expander family mixes in a vanishing relative time window [1]. We give a sufficient condition on the limiting mean entropy. The key step is to follow overlapping intervals of one stationary walk. If the time at which information saturates fluctuates, the entropy curve must bend throughout an interval of positive length. The criterion is complementary to the varentropy approach [2].

Consider a sequence of finite connected undirected vertex-transitive graphs of degree at most $D$, with $N=|V|\to\infty$. Let $P$ be the simple random walk transition matrix. Assume $\limsup_N\lambda_2(P)\le\rho$ for some $0<\rho<1$, where $\lambda_2$ is the second-largest eigenvalue. Set $n=\log N$, $K_t=\exp(t(P-I))$. For any vertex $o$, put
$$
 H_N(u)=n^{-1}\mathbb{E}_o[-\log K_{nu}(o,X_{nu})],
 \qquad d_N(u)=\|K_{nu}(o,\cdot)-\pi\|_{\rm TV}.
$$
Here $\pi$ is uniform and $X$ is the walk at rate one. The time parameter $u$ is nonnegative. All logarithms are natural.

**Theorem.** Put
$$
 c=2\sqrt{1-\rho^2}\operatorname{arcosh}(1/\rho),\qquad
 U=\frac{D-2}{D}\log(D-1).
$$
From every subsequence one can extract a further subsequence along which $H_N$ converges locally uniformly to a concave function $H$, and there is a probability $\mu$ supported on $[1/v,1/c]$ where $v=H'(0+)\in[c,U]$, such that
$$
 d_N(u)\to d(u)=\mu((u,\infty)) \qquad (\mu\{u\}=0).
$$
Write $\lambda=-H''$ in the distributional sense, and let $\beta$ be the measure $d(u)(1-d(u))\,du/u$. Then as measures on $(0,\infty)$,
$$
 \boxed{\lambda\ \ge\ c(\mu+\beta),\qquad
        \frac{v-c}{v+c}\,\mu\ \ge\ \beta.}
$$
In particular the graphs have cutoff if for every subsequential limiting entropy $H$, there is **no** nonempty open interval on which $-H''$ dominates a strictly positive constant times Lebesgue measure. This applies when each limiting entropy is piecewise linear or its distributional curvature is singular. This criterion is sufficient, and does not claim necessity. It leaves open the question of cutoff for general vertex-transitive expanders.

For asymptotically Ramanujan $D$-regular graphs take $\rho=2\sqrt{D-1}/D$. Then $c=U$ and the support bound immediately recovers cutoff at $(\log N)/U$, in agreement with the classical Lubetzky–Peres theorem.

For example, if the limiting profile has $d(u)\in[\varepsilon,1-\varepsilon]$ on $(a,b)$, with $0<\varepsilon<1/2$, then
$$
 c\,\varepsilon(1-\varepsilon)\log(b/a)\le(\lambda-c\mu)_{\rm ac}((a,b)).
$$
Here the subscript $\rm ac$ denotes the absolutely continuous part. If $v>c$ the second inequality also gives
$$
 \log\frac{d(a)}{1-d(a)}-\log\frac{d(b)}{1-d(b)}
 \ \ge\ \frac{v+c}{v-c}\log(b/a)
$$
whenever $0<d(b)\le d(a)<1$. Indeed the negative distributional derivative of $\log(d/(1-d))$ is nonnegative and its absolutely continuous density is $-d'/(d(1-d))$ almost everywhere on that interval.

## Proof

Take a stationary continuous-time walk on the entire time axis. For rational $s\le t$ consider
$$
 h_N(s,t)=-n^{-1}\log K_{n(t-s)}(X_{ns},X_{nt}).
$$
Set $C=1+2\log(2D)$. Every such variable is nonnegative, with $\mathbb{P}(h_N>1+x)\le e^{-nx}$ for $x\ge0$, by summing over the $N$ possible endpoints. Extract a joint distributional limit $h$ on the rational pairs. This also gives convergence of the means by uniform integrability. For fixed $t>s$ the Poisson number $k$ of steps is at most $2n(t-s)$ with probability tending to one. The probability of the observed endpoint is at least the probability of that discrete path with precisely $k$ steps, which is at least
$$
 e^{-n(t-s)}(n(t-s))^k/(k! D^k)\ge e^{-Cn(t-s)}.
$$
Consequently $0\le h(s,t)\le\min(1,C(t-s))$ almost surely. Markov composition gives $h(s,r)\le h(s,t)+h(t,r)$.

We need a pathwise lower bound for extending an interval. For any fixed rational $s\le t<r$,
$$
 h(s,r)\ge \min(1,h(s,t)+c(r-t)).
 \tag{1}
$$
Here the constant $c$ comes from an $L^p$ refinement of the spectral estimate. Take $1<p<2$, write $q=2/p-1$, and set
$$
 F_p(a)=a\cosh(q\operatorname{arcosh}(1/a)),\qquad 0<a\le1,\qquad F_p(0)=0.
$$
This is increasing and concave. Indeed with $a=1/\cosh x$ the derivative with respect to $a$ is $\cosh(qx)-q\coth(x)\sinh(qx)$, positive because $\tanh(qx)\le\tanh x$. It is nondecreasing in $x$ since its $x$ derivative is $q\coth x\cosh(qx)(\coth x\tanh(qx)-q)\ge0$ by concavity of $\tanh$ on the positive axis.

For any nonzero subprobability row $w$ evolving under the semigroup in unscaled time $\tau$, put $M=\sum_i w_i^p$, $m_i=w_i^p/M$. Symmetrizing the heat equation and applying Jensen's inequality gives
$$
 \frac{1}{p}\frac{d\log M}{d\tau}
 =-1+\sum_{i,j}P_{ij}\frac{m_i+m_j}{2}\,
 F_p\left(\frac{2\sqrt{m_i m_j}}{m_i+m_j}\right)
 \le -1+ F_p(\langle\sqrt m,P\sqrt m\rangle).
$$
Zero-weight summands are omitted. The symmetrization uses the identity
$(x+y)F_p(2\sqrt{xy}/(x+y))=x^{1/p}y^{1-1/p}+y^{1/p}x^{1-1/p}$.
Fix $\delta>0$ small enough that $\rho+2\delta<1$. For all large $N$ the spectral bound and $\sum_i w_i\le1$ give
$$
 \langle\sqrt m,P\sqrt m\rangle
 \le \rho+\delta+\frac{(\sum_i \sqrt{m_i})^2}{N}
 \le \rho+\delta+\frac{N^{1-p}}{M}.
$$
Thus while $M\ge N^{1-p}/\delta$, it decays at exponential rate at least $(p-1)c_{p,\delta}$, where
$$
 c_{p,\delta}=\frac{p(1-F_p(\rho+2\delta))}{p-1},
 \qquad \lim_{\delta\downarrow0}\lim_{p\downarrow1}c_{p,\delta}=c.
$$
Below that threshold it stays below by monotonicity.

Now condition on $X_{ns}=x$, and partition endpoints $z$ at time $nt$ into finitely many bins according to $-n^{-1}\log K_{n(t-s)}(x,z)$ in $[0,2]$ with mesh $\varepsilon$ (a possible exceptional tail has vanishing mass). For a bin of lower endpoint $a$ take $w(0)$ to be the restriction of the probability row to the bin without renormalization, so $M(0)\le e^{-n(p-1)a}$. The preceding estimate yields
$$
 M(n(r-t))\le N^{1-p}/\delta + e^{-n(p-1)(a+c_{p,\delta}(r-t))}.
$$
The full row at time $nr$ exceeds $e^{-n\alpha}$ on at most $e^{n\alpha}$ points. With $\alpha=\min(1,a+c_{p,\delta}(r-t))-\varepsilon$, Hölder bounds the propagated bin mass there by $(1+1/\delta)^{1/p}e^{-n(p-1)\varepsilon/p}$. Sum over bins, then take $N\to\infty$ and let $\varepsilon\downarrow0$, $p\downarrow1$ and $\delta\downarrow0$ in that order to obtain (1). Time reversal yields the same bound for extending to the left. Thus $h$ is monotone under interval inclusion and $C$-Lipschitz in each endpoint. It extends uniquely to all real pairs. Its law is translation invariant. The fields restricted to disjoint deterministic time intervals, allowing a shared endpoint, are independent by the Markov property and vertex transitivity, first on rational intervals and then by continuity.

For $s<s'<t<t'$ we further have
$$
 h(s,t)+h(s',t')\ge h(s,t')+h(s',t).
 \tag{2}
$$
Indeed writing $D_N$ for the left side minus the right side with $h_N$, one has $\mathbb E e^{-nD_N}=1$. To check, put $A=K_{n(s'-s)}, M=K_{n(t-s')}, F=K_{n(t'-t)}$. Multiplying the four-point path law $N^{-1} A_{ij} M_{jk} F_{k\ell}$ by the exponential replaces it by
$$
 \frac1N \frac{A_{ij}(MF)_{j\ell}}{(AMF)_{i\ell}} (AM)_{ik} F_{k\ell}.
$$
Summing over $j,k$ gives $N^{-1}(AMF)_{i\ell}$. This proves (2) by Markov's inequality and continuity.

Set $H(t-s)=\mathbb{E}h(s,t)$. The deterministic row entropy is nondecreasing (the kernel is doubly stochastic) and bounded by $\log N$, so convergence on rational times to this continuous limit gives locally uniform convergence. Inequality (2) yields concavity of $H$.

We also have $H(u)\le Uu$. Indeed the walk on any $d$-regular graph is the projection of the corresponding walk on the $d$-regular tree, so its entropy cannot be larger. On the tree the position conditioned on its radius $R$ is uniform on a sphere of size at most $d(d-1)^R$. At time $\tau=nu$, $\mathbb E R=(d-2)\tau/d+O(1)$ for $d\ge3$, since the radial drift is $(d-2)/d$ off the origin and each excursion returns with probability $1/(d-1)$. The entropy of $R$ is at most $1+\log(1+\tau)$ by comparison with a geometric law of mean $\tau$. Degrees below $3$ are excluded for all large $N$ by the spectral assumption. Dividing by $n$ gives the bound since $(d-2)\log(d-1)/d$ increases with $d$.

We may improve the pathwise Lipschitz bound to $v=H'(0+)$, which lies between $c$ and $U$. Indeed partition any given interval of length $u$ into $m$ pieces of length $u/m$. By subadditivity $h$ on the whole interval is bounded by the sum of $h$ over the pieces. The sum has mean $mH(u/m)\to vu$ and variance at most $C^2u^2/m$ by independence. Thus $h(s,t)\le v(t-s)$ almost surely, simultaneously on all intervals by continuity. Subadditivity and monotonicity give the improved Lipschitz bound.

Define $B=1/c$, $L=v/c$, $T(s)=\min\{t\ge s:h(s,t)=1\}$ and $Z(s)=T(s)-s$. We have $1/v\le Z(s)\le B$. For $s<s'$, $T(s')\ge T(s)$ by monotonicity. If $s'\le T(s)$ then $h(s',T(s))\ge1-v(s'-s)$, hence $T(s')\le T(s)+L(s'-s)$ by (1). If $s'>T(s)$ the same upper bound follows from $T(s')\le s'+B$, $Z(s)\ge 1/v$, and $s'-s>1/v$. Moreover $T$ is strictly increasing. If $s<s'$ and $T(s)=T(s')=t$, then $h(s',t-\delta)$ tends to $1$ as $\delta\downarrow0$, and leftward extension yields $h(s,t-\delta)=1$ for sufficiently small $\delta>0$, a contradiction. Thus the analogous leftward saturation boundary is $T^{-1}$ and by time reversal it too is $L$-Lipschitz. In particular $1/L\le T'\le L$ almost everywhere. The process $Z$ is stationary. Write $\mu$ for its one-point marginal.

For the TV assertion take $\gamma=(1-\rho)/2$, an eventual spectral gap lower bound. We have
$$
 d_N(u)=\mathbb E[(1-e^{-n(1-h_N(0,u))})_+].
$$
At a rational $u$ this yields $\liminf d_N(u)\ge \mathbb P(Z(0)>u)$. Conversely if $w<u$ is rational, take the part of the probability row at time $nw$ whose entries are at most $N^{-1} e^{n\varepsilon}$. Its deviation from its mass times $\pi$ after the remaining time has $\ell^1$ norm at most $e^{n(\varepsilon/2-\gamma(u-w))}$ by spectral expansion and Cauchy–Schwarz. For $0<\varepsilon<2\gamma(u-w)$, the limsup of $d_N(u)$ is therefore at most $\mathbb P(h(0,w)\le1-\varepsilon)\le\mathbb P(Z(0)>w)$. Monotonicity of TV and approximation by rational times give the assertion at all nonatoms.

**The mixed derivative at saturation.** By (2) the distribution $\chi=\partial_t\partial_s h$ is a positive locally finite measure on $s<t$. We claim that for every nonnegative continuous function $F$ compactly supported there,
$$
 \int F\,d\chi \ \ge\ c\int_{\mathbb R} F(s,T(s))\max(1,T'(s))\,ds.
 \tag{3}
$$
For almost every $s$ the quantity $g(s,t)=-\partial_s h(s,t)$ exists at all rational $t>s$ and is nonincreasing in $t$ by (2). By (1) and its leftward counterpart it is at least $c$ for $t<T(s)$, and it vanishes for $t>T(s)$ by continuity of $T$. The monotone extension from rationals agrees with $-\partial_s h(s,t)$ for almost every $(s,t)$, by the same comparison squeezed at continuity points and Fubini. Hence $\chi$ is obtained by integrating the positive Stieltjes measures $-d_t g(s,t)$ against $ds$, each having an atom of mass at least $c$ at $T(s)$ for almost every $s$. This also justifies directly the positivity and local finiteness assertion. By reversing time one likewise obtains domination by $c\,dt$ on the same graph parametrized by $t\mapsto(T^{-1}(t),t)$. Changing variables with $t=T(s)$ and taking the larger of the two graph densities proves (3).

Denote by $\eta_+,\eta_-$ the finite measures defined for any nonnegative continuous $\phi$ compactly supported on $(0,\infty)$ by
$$
 \int\phi\,d\eta_\pm=\frac1b\,\mathbb E\int_0^b\phi(Z(s))(\pm Z'(s))_+\,ds,
 \qquad b>0.
$$
Stationarity makes them independent of $b$. They coincide by applying the chain rule to an antiderivative of $\phi$ and using stationarity of $Z$. Write $\eta$ for their common value. Taking expectations in (3) gives
$$
 \lambda\ \ge\ c(\mu+\eta),
$$
since $\mathbb E\chi=\partial_t\partial_s H(t-s)$ is $ds\,\lambda(du)$ in coordinates $(s,u=t-s)$, and $\max(1,T')=1+(Z')_+$. For $L>1$, the bounds on $T'$ yield
$$
 \frac{1}{L-1}\eta_+ +\frac{1}{1-1/L}\eta_- \ \le\ \mu
$$
by separating increasing and decreasing parts. Thus $\eta\le (L-1)\mu/(L+1)$, also true for $L=1$ since then $Z'=0$.

**The crossing estimate.** For $\phi$ supported inside $(0,b)$ and $\Phi'=\phi$, absolute continuity gives
$$
 2b\int\phi\,d\eta
 \ \ge\ \mathbb E|\Phi(Z(b))-\Phi(Z(0))|
 \ =\ 2\int_0^b\phi(u)d(u)(1-d(u))\,du.
$$
Indeed $\{Z(0)>u\}$ and $\{Z(b)>u\}$ use only the fields on $[0,u]$ and $[b,b+u]$ respectively, so these events are independent for $u<b$. Integrating the probability that exactly one occurs gives the equality. In particular the absolutely continuous density of $\eta$ is at least $d(u)(1-d(u))/b$ for almost every $u<b$, simultaneously for rational $b>0$. Letting $b\downarrow u$ proves $\eta\ge\beta$ and both claimed measure inequalities.

If $\mu$ is not a point mass, then on a compact subinterval of the interior of the convex hull of its support $d(u)(1-d(u))/u$ is bounded below by a strictly positive constant. This contradicts the stated curvature criterion. Thus under the criterion $\mu$ is a point mass at some $u_*>0$. Monotonicity then puts every fixed TV mixing time at $(u_*+o(1))\log N$ along the extracted subsequence. The usual subsequence principle gives cutoff for the original sequence if the condition holds for every limiting $H$.

## Why these estimates still allow a random saturation time

There is an abstract random field with the regularity, submodularity, independence and expansion estimates used above for which $Z(0)$ is nonconstant. The example concerns only these estimates. It does not realize a graph sequence.

Let $\mathcal P$ be a homogeneous Poisson process of intensity one on the real line. For $s\le t$ set
$$
 A(s,t)=\int_{s<a<b<t}
 \mathbf1_{\{1/4<b-a<1/2\}}\,
 \mathbf1_{\{\mathcal P\cap(a,b)\ne\varnothing\}}\,da\,db,
 \qquad h(s,t)=\min(1,t-s-A(s,t)).
$$
The field is stationary and time reversal invariant, with independence on disjoint intervals. Extending either endpoint by $\delta$ increases $A$ by an amount in $[0,\delta/4]$, proving (1) and its reverse for $c=3/4$, and giving a Lipschitz bound of $1$. The uncapped function $t-s-A(s,t)$ satisfies (2) since its four-term difference integrates the nonnegative integrand over the cross rectangle $(s,s')\times(t,t')$. The cap preserves (2) because the value on the largest interval is the largest of the four values, while that on the smallest is the smallest. Subadditivity follows by letting $s'$ increase to $t$ in (2).

With probability $e^{-1}$ the restriction of $\mathcal P$ to $[0,1]$ is empty, and then $T(0)=1$. With positive probability it contains a point in $(0.45,0.55)$, in which case $A(0,1)>0$ and $T(0)>1$. Any proof of the full cutoff conjecture along this route needs more structure than the path properties used here.


## References

1. J. Salez, [Modern aspects of Markov chains: entropy, curvature and the cutoff phenomenon](https://arxiv.org/abs/2508.21055), 2025, Problem 2.3.
2. J. Salez, [The varentropy criterion is sharp on expanders](https://arxiv.org/abs/2307.10066), 2023.
3. E. Lubetzky and Y. Peres, Cutoff on all Ramanujan graphs, *Geom. Funct. Anal.* 26 (2016), 1190–1216.
4. N. Ozawa, An entropic proof of cutoff on Ramanujan graphs, *Electron. Commun. Probab.* 25 (2020), paper 77.
