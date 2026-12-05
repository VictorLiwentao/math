# Riesz equilibrium, spherical cubature and optimal cities

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

Each linked manuscript contains the statement, a proof, the source question and its scope. The scores estimate mathematical significance conditional on correctness and originality, with three-dimensional Navier–Stokes existence and smoothness at 100. Independent mathematical review and priority confirmation are pending. The [Lean register](../../../lean/README.md) records a supporting result for 5 of the 10 catalogue papers linked here.

| Source question | Result | Score |
| --- | --- | ---: |
| Chafaï, Saff and Womersley (2022), §2.1.3 | At Riesz exponent $d-3$, the support is a ball for confining powers through two and a full annulus above two. [Proof](../../../results/metric-geometry/riesz-ball-annulus/) · [Question](https://arxiv.org/abs/2206.04956) | 75 |
| Damelin and Shu (2025), §1.1 | The full intermediate phase for quartic pair attraction has annular support. [Proof](../../../results/metric-geometry/quartic-aggregation-annulus/) · [Question](https://arxiv.org/abs/2510.11662v1) | 75 |
| Dragnev, Orive, Saff and Wielonsky (2025), Shell Conjecture 3.5 | A supercritical repulsive point charge leaves one central hole in a conducting ball. [Proof](../../../results/metric-geometry/point-charge-shell/) · [Conjecture](https://arxiv.org/abs/2501.01208) | 70 |
| Chafaï (2022), disconnected-support question | For $s<d-5$ in the admissible Riesz range, the outermost sphere is isolated and carries positive mass. This includes the proposed $d-6$ case. [Proof](../../../results/metric-geometry/riesz-isolated-outer-sphere/) · [Question](https://coulomb.sciencesconf.org/data/pages/Chafai.pdf) | 68 |
| Grabner (UP24, 2024), Question 5.1 | On one explicit circle metric, uniform measure minimizes energy at $1/3$ and $2/3$ and loses at $1/2$. [Proof](../../../results/metric-geometry/disconnected-riesz-exponents/) · [Question](https://arxiv.org/abs/2504.04845) | 67 |
| Bender, Bender, Demaine and Fekete (2003), higher-dimensional cities | The optimal unit-volume Manhattan city is unique up to translation and null sets. Mean distance per dimension tends to $2/e^2$. [Proof](../../../results/metric-geometry/optimal-manhattan-city/) · [Research direction](https://erikdemaine.org/papers/MinAvgDistance_JPhysA/) | 64 |
| Matzke (UP24, 2024), Problem 3.1 | The largest charged face determines the integer support dimension. In the logarithmic hypercube example the answer is one. [Proof](../../../results/metric-geometry/riesz-polytope-charge-dimension/) · [Problem](https://arxiv.org/abs/2504.04845) | 64 |
| Marzo (UP24, 2024), Question 6.1 | All interpolation weights are nonnegative with probability at most $e^{-cN}$ for either independent uniform nodes or the harmonic determinantal ensemble. [Proof](../../../results/mathematical-statistics/random-cubature-weight-signs/) · [Question](https://arxiv.org/abs/2504.04845) | 63 |
| Matzke (UP24, 2024), Question 3.1 | The distance-power equilibrium on the Reuleaux triangle has exactly three atoms above a sharp transition and a nonatomic part below it. The corner law also holds at the threshold. [Proof](../../../results/metric-geometry/reuleaux-equilibrium-transition/) · [Question](https://arxiv.org/abs/2504.04845) | 59 |
| Bilyk (UP24, 2024), Problem 4.1 | At a fixed first negative harmonic degree, every minimizer can be forced to have one point or to have more than any prescribed number of points. [Proof](../../../results/metric-geometry/zonal-energy-support-size/) · [Problem](https://arxiv.org/abs/2504.04845) | 53 |

## Connections and priority

The first three proofs use the expansion of a spherical Riesz potential in a region without charge. The point-charge problem uses convexity in the squared radius. For power confinement a Laplacian converts the equilibrium condition into a comparison of radial fluxes. Quartic pair attraction introduces the unknown second moment of the minimizer, requiring a separate argument to exclude support on a ball. The submissions by Damelin and Shu mention work in preparation on annular support in related models. The precise overlap with unpublished work is unknown. [Damelin and Shu](https://arxiv.org/abs/2510.11662) · [Power-confinement background](https://arxiv.org/abs/2405.00120) · [Earlier ring criterion](https://arxiv.org/abs/1610.08441)

The city manuscript answers a higher-dimensional research direction. The cubature paper bounds the probability of the sign event, leaving the magnitude of individual negative weights open. The general zonal examples concern the first negative coefficient alone. Discreteness for the specific non-even frame potential is a separate conjecture with recent partial results. [Park (2026)](https://arxiv.org/abs/2609.32973)

Other candidate problems had public arguments before this batch, including the half-space Coulomb confinement conjecture, the negative-exponent two-point and simplex capacity-ratio conjectures, and Nikolov's positivity conjecture for snake polynomials. [Half-space confinement](https://arxiv.org/abs/2606.20484) · [Capacity ratios](https://www.evidencepress.org/releases/riesz-capacity-ratio-conjectures/) · [Snake polynomial counterexample](https://www.trureturing.org/research/nikolov-2023-snake-polynomial-chebyshev-expansion/)

## Checks

The circle example has a strictly negative third Fourier coefficient. An exact rational certificate bounds it above by $-1/221184+1/10^6<0$; numerical quadrature gives approximately $-0.000004246204$. A second exact check verifies the factorization that rules out the ball in the quartic pair problem. Both checks cover particular steps in the written proofs. [Fourier certificate](../../../results/metric-geometry/disconnected-riesz-exponents/verify.py) · [Polynomial identity](../../../results/metric-geometry/quartic-aggregation-annulus/verify.py)
