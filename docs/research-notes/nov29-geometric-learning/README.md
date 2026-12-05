# Ten drafts on geometric learning and statistical depth

Wentao Li · November 29, 2026 · Prepared with assistance from OpenAI Codex

Six drafts address different questions in Bhusal, Do, Merkurjev, Miller and Wojtowytsch’s November 2026 paper. The other four concern statistical depth. The scores are editorial estimates of significance conditional on correctness and priority. Independent mathematical review and priority confirmation are pending. The [Lean register](../../../lean/README.md) records a main theorem for 6 and a supporting result for 2 of the 10 catalogue papers linked here. [Geometric learning paper](https://arxiv.org/abs/2611.13337) · [Score scale](../../scores-and-sources.md)

| Score | Proposed result | Scope of the argument |
| ---: | --- | --- |
| 82 | [Infinite VC dimension for unit balls](../../../results/learning-theory/unit-balls-pinched-curvature/) | A single compact metric can be arbitrarily close to flat through any prescribed finite number of derivatives. The radius remains one for all labelings. The construction also gives a pinched negatively curved example. |
| 76 | [On-manifold centers shatter on an almost flat graph](../../../results/learning-theory/graph-centered-ball-shattering/) | Resolves the noiseless variant after Theorem 3.12. Intrinsic dimension stays four as codimension grows. The distance here is ambient Euclidean distance. |
| 76 | [Balls on hyperbolic quotient surfaces](../../../results/metric-geometry/hyperbolic-quotient-ball-capacity/) | The curvature is exactly −1. The radius can grow, and a single complete surface supports unbounded shattering. A genus bound explains why a fixed closed surface behaves differently. |
| 76 | [Distance comparisons on smooth surfaces](../../../results/learning-theory/halfspace-vc-smooth-surfaces/) | Comparing distances to two learned sites gives infinite VC dimension already in intrinsic dimension two. Compact real-analytic metrics give finite VC dimension. |
| 75 | [Simplicial depth recovers every purely atomic law](../../../results/mathematical-statistics/atomic-simplicial-depth-inversion/) | Identification within the whole countably supported class by successive line slices. The reconstruction uses boundary values and independent sampling with replacement. |
| 73 | [Quadratic VC bound for arbitrary flat tori](../../../results/learning-theory/flat-torus-ball-vc-bound/) | Proves the conjecture following Lemma 3.9 with a bound uniform over all lattices and radii. |
| 72 | [Positive Tukey depth for log-concave random elements](../../../results/mathematical-statistics/log-concave-depth-domain/) | An intrinsic necessary and sufficient condition allows dependent coordinates. A full-support example has a bounded measurable linear observation invisible to a support-interior test using only continuous linear observations. |
| 72 | [Search and sampling errors in randomized Tukey depth](../../../results/mathematical-statistics/anchor-bisector-depth-limits/) | Gives the exact sample-anchor limit for Gaussian data. It also rules out an order improvement from deterministic centering of the independent-direction estimator. |
| 66 | [A lower bound for the balls of every norm](../../../results/learning-theory/homothet-vc-lower-bound/) | Resolves the universal lower-bound question after Theorem 3.7; translations and dilations of nonsymmetric convex bodies satisfy it too. |
| 61 | [Ball generalization bounds on near-quadratic charts](../../../results/learning-theory/quadratic-chart-ball-generalization/) | Gives the sufficient chart condition conjectured after Theorem 4.6, with explicit shell and volume constants independent of ambient codimension. |

## Verification and priority

The unit-ball checker verifies exact equal lengths and private neighborhoods for the midpoints of 64 rational segments. The graph checker verifies all 384 strict inequalities across 64 labelings. The atomic inversion checker uses 125 ordered triangles, including collinear and repeated vertices, and recovers five projection laws exactly. Each checker can be run independently with Python 3. The infinite statements are argued in the manuscripts. [Unit segments](../../../results/learning-theory/unit-balls-pinched-curvature/verify.py) · [Graph labelings](../../../results/learning-theory/graph-centered-ball-shattering/verify.py) · [Atomic projections](../../../results/mathematical-statistics/atomic-simplicial-depth-inversion/verify.py)

The November paper already constructs compact metrics with arbitrarily large shattering as the metric varies, and a noncompact example of infinite shattering. Classical degeneration of hyperbolic surfaces to graphs, the graph-minor bound for ball systems, o-minimal VC theory, and earlier random-direction approximation rates are used or credited in the relevant manuscripts. The earlier atomic reconstruction paper states its result under additional conditions. The new argument explicitly covers infinite atomic supports with arbitrary degeneracies; priority for that full formulation still needs independent confirmation. [Bhusal et al.](https://arxiv.org/abs/2611.13337) · [Odaka](https://arxiv.org/abs/1406.7772) · [Graph balls and minors](https://arxiv.org/abs/2001.04517) · [Laskowski](https://doi.org/10.1112/jlms/s2-45.2.377) · [Earlier directional rates](https://arxiv.org/abs/1910.05956) · [Laketa and Nagy](https://doi.org/10.1002/sam.11618)

## An unresolved direction

Bobkov asks whether the restriction on the concavity parameter in his flotation-surface theorem can be removed. This differs from the radial norm question in the previous batch. For a smooth compactly supported planar density, let $q(t)$ be a fixed quantile of $X+tY$, let $c=q(0)$ be a regular quantile, and put $A(c)=\int f(c,y)\,dy>0$ and $m(c)=\int yf(c,y)\,dy/A(c)$. Implicit differentiation of the distribution function gives

$$
q'(0)=m(c),\qquad q''(0)=-\frac{1}{A(c)}\frac{d}{dc}\int (y-m(c))^2 f(c,y)\,dy.
$$

Indeed, differentiating the moving endpoint $q(t)-ty$ twice gives the integral of $(m(c)-y)^2\partial_1 f(c,y)$ plus $A(c)q''(0)$, whose sum must vanish. The derivative of the centering term integrates to zero. Thus an increasing slice variance integral would obstruct convexity of the directional quantile. The reduction supplies neither a counterexample under Bobkov’s convexity hypotheses nor a proof that all the integrals decrease. [Bobkov, Theorem 6.1 and the question following it](https://www-users.cse.umn.edu/~bobko001/papers/2010_PTRF_Norms.pdf)
