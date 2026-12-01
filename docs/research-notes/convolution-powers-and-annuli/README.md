# Entropy of sums and differences, and the transition to a sphere

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

**One proposed disproof addresses a complete published prediction.** In 2025 Zhen Fu and Jiange Li proposed that the uniform cube maximizes the entropy gained by adding an independent copy at all sufficiently small positive Rényi orders. A triangle beats a square at every positive order. Products give the counterexample in every dimension at least two. At order two the exponentiated entropy gains are exactly $5/2$ and $9/4$. The proof uses a single Steiner symmetrization. The model case is simple enough to check by hand. **Significance estimate 68/100** on the scale with 3D Navier–Stokes at 100. It rules out an entire proposed regime. The general optimizer and the separate Shannon conjecture about exponentials remain open. [Manuscript and exact check](../../../results/mathematical-statistics/triangle-cube-entropy-increment/) · [Fu and Li, original proposal after (1.2)](https://arxiv.org/abs/2510.09206v1)

## Further theorems and remaining questions

| Question | What the argument establishes | What remains |
| --- | --- | --- |
| Fu and Li (2025), many-summand reverse Rogozin comparison | For any number of independent real log-concave variables sharing a mode quantile, at fixed input peak densities the entropy of the sum is bounded above by that of a sum of exponentials, for every order from one to infinity. This includes all weighted sums of independent copies with positive weights. [Proof](convolution-powers.md) | Arbitrarily different mode quantiles reduce to an explicit inequality for sums of asymmetric Laplace laws. |
| Han, Zhan, Zhou and Zhu (2026), equation (61) | The product exponential admits a positive first variation under a convex Lipschitz change of potential exactly when $(2-p)^n>2$, for $0<p<1$. In the plane, a single explicit hinge gives a counterexample at order one-half. [Proof](renyi-variation.md) | This gives a lower bound on the sharp global constant. The converse criterion controls first variations alone. |
| Damelin and Shu (2025), §1.1 | For every $d\ge2$ and every pair-attraction exponent $2<a<4$, the global minimizer has full annular support immediately below the sphere threshold. Both boundary radii converge to the critical radius. [Proof](annuli.md) | The general onset of the hole is undetermined. An announced preprint could overlap the theorem. |

The three notes give arguments for the stated theorems and are outside the solved-problem catalogue. All four manuscripts await independent proof and priority review.

## Priority checks

A November 2026 public argument predates this work on the exponential side of Fu and Li's proposed subunit transition and explicitly excludes the cube side. Classical rearrangement inequalities underlie the latter counterexample. For the aggregation model, Shu's March 2026 seminar described annular bifurcation in a prescribed external field, and Damelin lists a related preprint. The cube-projection entropy conjecture of Eskenazis, Nayar and Tkocz has a November 2026 proof, so it cannot supply another new result here. [Earlier exponential submission](https://mathdb.com/p/414472/a-subunit-renyi-threshold-for-exponential-maximal-iid-entrop) · [Wang and Madiman on rearrangements](https://arxiv.org/abs/1307.6018) · [Shu's seminar](https://www.mathdept.okstate.edu/announce/?showtalk=1935) · [Damelin's research list](https://www.stevendamelin.com/research.html) · [Cube-projection preprint](https://arxiv.org/abs/2611.18798)
