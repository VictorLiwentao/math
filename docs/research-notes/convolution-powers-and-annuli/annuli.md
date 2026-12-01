# An annulus immediately below the sphere transition

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

For an attractive–repulsive pair energy, Steven Damelin and Ruiwen Shu ask how the support changes from a ball to a sphere. Their 2025 paper predicts annular support just below the sphere threshold from a local stability calculation. The theorem below concerns the *global* minimizer with both terms acting between pairs of particles. [Damelin and Shu, §1.1](https://arxiv.org/abs/2510.11662v1)

## Theorem

Fix $d\ge2$ and $2<a<4$. Let
$$
 b_* = 3-d+\frac{d-1}{d+a-3}.
$$

Minimize $\frac12\iint W_b(x-y)\,d\mu(x)d\mu(y)$ over probability measures in $\mathbb R^d$, with $W_b(x)=|x|^a/a-|x|^b/b$ and the logarithmic convention at zero exponent. Center the minimizer by its barycenter. For some $\epsilon(a,d)>0$, every $b_*-\epsilon<b<b_*$ has support
$$
\{x:r_-(b)\le |x|\le r_+(b)\},\qquad 0<r_-(b)<r_+(b).
$$
Both radii tend to the radius $R_*$ of the critical sphere as $b\uparrow b_*$. In addition, when $d+a\ge6$, the set of support radii is a single closed interval throughout $2-d<b<b_*$. This last assertion allows its left endpoint to be zero.

## The critical sphere and its contact set

We use the uniqueness up to translation, radiality, compact support and equilibrium inequalities summarized by Damelin and Shu. Frank and Matzke show that the critical minimizer is normalized measure $\sigma_*$ on a sphere, and that a single sphere cannot minimize for $b<b_*$. Proposition 11 in their proof shows that $W_{b_*}*\sigma_*$ is a convex function of the squared radius, allowing positive rescalings of the argument and the function. Its minimum is at $R_*$. [Frank and Matzke, Theorem 1, Remark 3(d), Proposition 11](https://arxiv.org/abs/2307.13769)

We need that this is the *only* minimizing radius. On either side of $R_*$ the potential is real analytic. It cannot be constant on the outside because it grows at infinity. If it were constant on an interior subinterval, its radial Laplacian would vanish throughout $0<r<R_*$. Define the angular mean
$$
 A_\sigma(r,v)=\int_{S^{d-1}}|re_1-v\omega|^\sigma\,d\bar\omega,
$$
where $\bar\omega$ is normalized area. The proposed vanishing would make $A_{a-2}(r,R_*)$ proportional to $A_{b_*-2}(r,R_*)$, with a positive constant, since $\Delta (|x|^u/u)=(d+u-2)|x|^{u-2}$. This is impossible at $r\uparrow R_*$. The first mean has a finite first derivative in $r$ by angular integrability since $d+a-3>1$. The second has first derivative diverging to positive infinity. For this, the standard spherical-mean formula, with $x=(\min(r,v)/\max(r,v))^2$, is
$$
 A_\sigma(r,v)=\max(r,v)^\sigma\sum_{j\ge0} c_j(\sigma)x^j,\qquad
 c_j(\sigma)=\frac{(-\sigma/2)_j((2-d-\sigma)/2)_j}{(d/2)_j j!}.
$$
For $\sigma=b_*-2$ these coefficients are positive, and by the gamma-ratio asymptotic are comparable to $j^{-1-\delta}$ with $\delta=d+b_*-3\in(0,1)$. The derivative series therefore diverges at one. Convexity and the two nonconstancy results imply that the minimizing radius is unique. The angular formula is Lemma 8 of Frank and Matzke.

## All support radii approach the critical radius

Take any $b_k\uparrow b_*$. Work in a compact neighborhood of $b_*$ on which $3-d<b<4-d$, $b<2$, and $b$ has a fixed nonzero sign. Such a neighborhood exists for $2<a<4$ and integer $d\ge2$. Uniformly there $W_b(x)\ge c|x|^a-C$ for constants $c,C>0$. Testing on the fixed sphere bounds the minima above uniformly, by dominated convergence in the spherical angle. The centered minimizers $\mu_k$ therefore have uniformly bounded $a$th moments by Jensen's inequality. Their supports lie in one fixed ball. Indeed, at almost every point of $\mu_k$ the potential equals twice the minimum energy, whereas it is at least $c|x|^a-C$ everywhere by centering and Jensen.

Every weak limit minimizes the critical energy. For the lower bound use the joint lower semicontinuity of $(b,x)\mapsto W_b(x)$, including at collisions, and the uniform lower bound. Testing on $\sigma_*$ gives the reverse bound on the minimum values. By uniqueness and centering the limit is $\sigma_*$ and the minimum values converge. If $x_k$ is a support point where equality in the equilibrium condition holds and $x_k\to x$, the same lower semicontinuity gives $(W_{b_*}*\sigma_*)(x)\le\iint W_{b_*}\,d\sigma_*d\sigma_*$. Thus $|x|=R_*$. Equality points are dense in the support, so their use here also excludes a sequence of arbitrary support points staying a fixed distance from the sphere. This is the support control required for the following argument: weak convergence to a sphere by itself would allow small amounts of mass far away.

## Curvature on a gap

Write $z=r^2$, let $\lambda$ be the law of the support radius, and subtract the equilibrium constant from $W_b*\mu$ to obtain $F$. On a gap in the positive support radii,
$$
 \Delta F(r)=\int\big[(d+a-2)A_{a-2}(r,v)-(d+b-2)A_{b-2}(r,v)\big]d\lambda(v).
$$

We show that the second $z$-derivative of the bracket is strictly negative whenever $r\ne v$ and both $r,v$ are sufficiently close to $R_*$, uniformly for $b$ close to $b_*$. Keep $\delta_b=d+b-3$ in a compact subinterval of $(0,1)$ with upper endpoint $D<1$. For $\sigma=b-2$, uniform gamma-ratio bounds give $c_j(\sigma)\ge c j^{-1-D}$ for $j\ge1$. Inside the source radius two $z$-derivatives multiply the terms by $j(j-1)/z^2$. Outside, they multiply by $(\sigma/2-j)(\sigma/2-j-1)/z^2$. Both factors are nonnegative and bounded below by a constant times $j^2$ for $j\ge2$ since $r$ stays in a compact neighborhood of $R_*>0$. All prefactors from $\max(r,v)^\sigma$ are bounded above and below there. Summing over $(1-x)^{-1}\le j\le 2(1-x)^{-1}$ for $x$ near one gives a lower bound $c'(1-x)^{D-2}$ for the second derivative. For the attractive term the absolute coefficients are $O(j^{-1-(d+a-3)})$, or the series terminates. Since $d+a-3>1$, the twice differentiated series is bounded in absolute value by $C/(1-x)$ on both sides. The negative term dominates because $D<1$ and $d+b-2$ is bounded away from zero.

On each compact subinterval of a gap, differentiation under the radial integral is legitimate by uniform separation from the sources. Thus $\Delta F$ is strictly concave in $z$ on the entire gap near transition. The potential is $C^1$ at all positive radii under consideration, even on a source sphere: its repulsive first derivative is angularly integrable uniformly on compact radial intervals since $b>2-d$. The normalized potential satisfies $F\ge0$ and $F=F'=0$ at the two gap endpoints. The equilibrium inequalities have these pointwise meanings there by continuity (or by first variations using uniform positive-radius shells).

The nonnegative set of $\Delta F$ in the gap is an interval. It must be nonempty and its closure must contain both endpoints. Indeed, on an initial segment where $\Delta F<0$, integrate $(r^{d-1}F')'=r^{d-1}\Delta F$ forward from zero endpoint flux to obtain $F<0$. A terminal negative segment gives the same contradiction by backward integration. These integrations can be made from interior points followed by the limit using $C^1$ regularity. Hence $\Delta F\ge0$ throughout the gap. The endpoint fluxes are zero, forcing $\Delta F\equiv0$, in contradiction with strict concavity. This rules out every gap. The confinement to a thin neighborhood of $R_*$ excludes the origin, and the sharp shell criterion excludes a single radius. The annulus and both radius limits follow.

## A wider interval without gaps when $d+a\ge6$

Take $2-d<b<b_*$, so $d-2<2-b<d$. Each $A_{b-2}(r,v)$ is strictly convex in $z$ away from $r=v$ by the same positive series coefficients on both sides. For $v=0$ it is simply the strictly convex power $z^{(b-2)/2}$. The corresponding attractive mean $A_t$, where $t=a-2\in(0,2)$, is concave on each side when $d+t\ge4$. For $r<v$ the sign of the second derivative is that of
$$
 (-t/2)_2(1-(d+t)/2)_2\,
 {}_2F_1(2-t/2,3-(d+t)/2;2+d/2;x).
$$
The prefactor is nonpositive. For $r>v$ the second derivative is
$$
 (t/2)(t/2-1)z^{t/2-2}
 {}_2F_1(2-t/2,1-(d+t)/2;d/2;x).
$$
Both hypergeometric factors are positive by Euler's integral with the first upper parameter as integration parameter. In the outside formula, equality $2-t/2=d/2$ gives the positive binomial function instead. The case $v=0$ follows from concavity of $z^{t/2}$. The preceding gap argument now applies to every gap with positive endpoints, without any localization near the critical sphere.

An isolated origin would be an atom. It has infinite energy when $b\le0$. When $0<b<2$, the potential of that atom drops from the origin by a positive multiple of $r^b$ to leading order, while all sources separated from zero contribute $O(r^2)$ by rotational symmetry and smoothness. This contradicts the equilibrium minimum. Thus the origin cannot be a separate component, proving the wider assertion.

## Scope and priority

For general $a$ the argument gives no formula for the first $b$ where the inner radius becomes positive. Damelin and Shu pose the full phase-transition question and specifically conjecture an entire annular interval for quartic attraction. The repository already has a separate manuscript on that quartic case. Ruiwen Shu publicly discussed a related near-threshold theorem for Riesz repulsion with prescribed external fields in March 2026. Damelin also lists a preprint with Shu entitled *Annulus-shaped minimizers for interaction energies*. Its scope could overlap this argument, and priority for the pair-energy theorem is unconfirmed. Independent proof review is pending. [March seminar abstract](https://www.mathdept.okstate.edu/announce/?showtalk=1935) · [Damelin's research list](https://www.stevendamelin.com/research.html) · [Earlier quartic manuscript](../../../results/metric-geometry/quartic-aggregation-annulus/)
