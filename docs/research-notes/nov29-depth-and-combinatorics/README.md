# Ten research drafts on depth, convexity and real roots

Wentao Li · November 2026 · Prepared with assistance from OpenAI Codex

## Manuscripts

Scores use the catalogue’s 100-point scale and are conditional on correctness and priority. Each draft links its original question and the argument. Several address different questions from the same paper.

| Proposed result | Score | Scope |
| --- | ---: | --- |
| [A unique Tukey median outside the sample](../../../results/mathematical-statistics/unique-tukey-median-off-sample/) | 81 | Counterexample to GeMS Problem 24 and positive-probability answer to the published existence question. |
| [The sharp norm range for Ball bodies of convex measures](../../../results/metric-geometry/sharp-ball-body-range/) | 79 | Sharp universal norm threshold. Counterexamples above it can have all positive radial moments finite. |
| [Spherical depth can increase away from an elliptical center](../../../results/mathematical-statistics/elliptical-spherical-depth-reversal/) | 75 | Counterexample to GeMS Problem 28 for an analytic density. Full rotational symmetry gives a positive theorem. |
| [All rows of the squared Delannoy triangle have simple negative zeros](../../../results/algebraic-combinatorics/delannoy-square-real-zeros/) | 72 | All degrees of the Delannoy clause of Conjecture 4.1; the Eulerian clause remains open here. |
| [Depth tested by the convex hull of the same sample](../../../results/mathematical-statistics/depth-tested-by-sample-hull/) | 69 | Uniform consistency for a data-dependent procedure, including a Tukey-depth limit for Gaussian samples. |
| [The sharp root interval for the Delannoy transformation](../../../results/algebraic-combinatorics/sharp-delannoy-root-interval/) | 68 | Optimal interval criterion for the authors’ separate preservation question. |
| [Constant curvature characterizes universal convexity of metric depth regions on Hadamard manifolds](../../../results/metric-geometry/metric-depth-curvature/) | 68 | Classification of geodesic convexity for metric depth on Hadamard manifolds. |
| [Sampling and shape derivatives for an entire translative depth contour](../../../results/mathematical-statistics/translative-depth-contour-variation/) | 68 | Uniform fluctuation and shape derivative under the stated regularity and uniqueness hypotheses. |
| [Generic sample simplices meet transversely in their relative interiors](../../../results/metric-geometry/transversality-overlapping-simplices/) | 65 | Generic incidence and constrained-covering lemmas from the unique-median manuscript. |
| [A word formula for the flip number of a monotone factorization](../../../results/algebraic-combinatorics/monotone-factorization-flip-number/) | 54 | Direct prefix-orbit expression for the statistic in Remark 4.10. |

## Recovering a boundary density from simplicial depth

Laketa and Nagy study whether the probabilities of inclusion in random simplices determine the sampling distribution. The following argument recovers a continuously distributed law on a positively curved planar boundary within that class. Identifiability among arbitrary planar laws remains open. Ismailov gives the exact uniform-circle formula and credits an earlier derivation by Jeremy Tan Jie Rui. [Laketa and Nagy (2023)](https://doi.org/10.1002/sam.11618) · [Nagy, Problem 25 (2025)](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf) · [Uniform-circle calculation](https://arxiv.org/abs/2601.02929)

Let a simple closed strictly convex plane curve have two continuous derivatives and everywhere positive curvature. Let three independent boundary points have common continuous arclength density $f$, positive everywhere. Write $D(x)$ for the probability that their triangle contains $x$. For a boundary point $p$ of curvature $\kappa$ and outward unit normal $n$, the proposed recovery formula is

$$
\lim_{t\downarrow0}\frac{D(p-tn)}{t\log(1/t)}=\frac{12}{\kappa}f(p)^2.
$$

Here is the derivation. Place $p$ at the origin with inward normal the vertical axis. That axis meets the curve again at a point $p'$. Parametrize the two arcs from $p$ to $p'$ by their respective arclengths $a,b$. The chord joining the two arcs crosses the vertical axis at height $h(a,b)$. Taylor expansion in arclength gives horizontal coordinates $a(1+o(1))$ and $-b(1+o(1))$ and respective heights $\kappa a^2(1+o(1))/2$ and $\kappa b^2(1+o(1))/2$. Linear interpolation at horizontal coordinate zero then gives $h(a,b)=(\kappa/2)ab(1+o(1))$ uniformly as $\max(a,b)\to0$.

There is a global bound $h(a,b)\ge c ab$ for some $c>0$. Near $p$ on both arcs this follows from the expansion. If one endpoint stays away from $p$, its height is bounded below and its horizontal coordinate is bounded. The interpolation formula then gives a lower bound proportional to the smaller arclength when that arclength is small. When both endpoints stay away from $p$, both heights are bounded below and the interpolated height lies between them. The endpoints themselves have probability zero.

For one prescribed ordering of a pair of draws on opposite arcs, let $I(t)$ be the probability their crossing height is at most $t$. If either arclength exceeds a fixed $\eta>0$, its contribution is $O_\eta(t)$ by the global bound and boundedness of $f$. In the square $(0,\eta)^2$, the area of $ab\le s$ is $s(1+\log(\eta^2/s))$ for $s<\eta^2$. Bounding the density and the relative error in $h/ab$ above and below on this square, then letting $\eta\downarrow0$, shows that $I(t)/(t\log(1/t))\to 2 f(p)^2/\kappa$.

A triangle with vertices on both arcs has exactly two crossing edges almost surely. It contains the query precisely when one of those crossings lies below $t$ and the other above. The expected number below is $6I(t)$, from the three unordered edges and two ordered choices of sides. The probability that both crossings lie below $t$ is $O(t)$. Indeed, condition on the common vertex with arclength $a$. Each other vertex independently meets the necessary bound $b\le t/(ca)$ with probability at most $C\min(1,t/a)$. Integrating its square against the bounded density gives $O(t)$. Chords through the exact query form a null event by conditioning on one endpoint and strict convexity. This proves the limit.

The closure of the positive-depth set is the convex body bounded by the curve. Every interior point is strictly inside the triangle formed by the boundary endpoints of three rays at angles of 120 degrees from it, an event stable under perturbing the vertices. Exterior points have zero depth. Hence the data of $D$ recover the curve, its curvature and then the boundary density. For the uniform unit circle the formula gives $3/\pi^2$, in agreement with the dilogarithm expression cited above.

## Questions checked against earlier work

| Question | Outcome |
| --- | --- |
| Does finite radial integrability suffice for Bobkov's norm? | The [draft](../../../results/metric-geometry/sharp-ball-body-range/) gives the sharp negative result. The distinct problem concerning Dupin floating bodies below concavity parameter −1 remains open here. [Bobkov, Sections 2 and 6](https://www-users.cse.umn.edu/~bobko001/papers/2010_PTRF_Norms.pdf) |
| Must a generic singleton empirical Tukey median be an observation? | The [counterexample and exact certificate](../../../results/mathematical-statistics/unique-tukey-median-off-sample/) exhibit a robust singleton outside the sample. The [incidence draft](../../../results/metric-geometry/transversality-overlapping-simplices/) separately settles the redundant relative-interior constraint. The published three-dimensional example has a segment of maximizers. [Laketa and Nagy, unfinished argument](https://gems.karlin.mff.cuni.cz/pdf/UniqueMedian.pdf) · [Pokorný, Laketa and Nagy, Example 3](https://arxiv.org/abs/2209.11445) |
| Do the rows of the squared Eulerian triangle have all real zeros? | Mao and Wang ask about two different matrices. The [Delannoy proof](../../../results/algebraic-combinatorics/delannoy-square-real-zeros/) uses a two-root recurrence that the Eulerian rows do not satisfy. The Eulerian clause is unresolved here. [Mao and Wang, Conjecture 4.1](https://arxiv.org/abs/2607.01572) |
| Do Coulter and Do's deformed operators commute on the generated orbit? | A prior public counterexample treats the orbit itself. An additional computation here at seven pairs also exhibited noncommutation and supplies no priority claim. [Prior result for Conjecture 5.4(a)](https://www.trureturing.org/research/coulter-do-2025-deformed-jucys-murphy-noncommutation/) |
| Does the sum of the operators intertwine with the Jack Laplace–Beltrami operator? | Counting the two allowed swaps for each pair of standard edges recovers the cut, join and diagonal terms. A public proof of this precise statement predates this session. [Prior result for Coulter–Do Conjecture 5.8](https://www.trureturing.org/research/coulter-do-2025-conjecture-5-8/) |
| Do binomial Eulerian polynomials interlace across degrees? | In Haglund–Zhang's notation, appending a zero makes the first refined polynomial in row $m+1$ the entire binomial polynomial in row $m$. This first polynomial interlaces all refined row members and its multiple by the variable, hence also their nonnegative sum giving the next binomial polynomial. Existing work on binomial-transform Sturm sequences raises a priority issue for the classical specialization, so it has no catalogue entry in this batch. [Haglund and Zhang, Theorem 1.1](https://arxiv.org/abs/1902.01278) · [Liu and Yan](https://doi.org/10.1016/j.aam.2024.102776) |
| Does spatial depth determine a law on a Hilbert space? | González-Sanz and Konen already resolved the full characterization, including infinite dimension. [Their Theorem 1.2](https://arxiv.org/abs/2607.04375) |
| Are the general matroid refined Hodge–Poincaré polynomials real-rooted? | Binder and Vecchi identify refinement zero with the ordinary Chow polynomial. Earlier counterexamples to real-rootedness of Chow polynomials consequently apply immediately. [Binder and Vecchi, Section 1](https://arxiv.org/abs/2609.15946) · [Chow counterexamples](https://arxiv.org/abs/2610.17135) |
