# Scope and proof checks

## Target and status

On December 25, 2026 the [ProofAtlas v36 status 12 record](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json) listed this problem as open at rank 437. The [snapshot](target.json) includes the exact entry and the SHA-256 of the ranking file. Its question is

> Determine the exact growth exponent beta in (1, 5/3] of the three-dimensional loop-erased random walk, equivalently the Hausdorff dimension of its scaling limit.

[Shiraishi, Remark 5.2.2](https://arxiv.org/pdf/1604.08091#page=38) asks about computing the exact value of the escape exponent α in dimension three. The identity β = 2 − α is established in that paper. Its Theorem 1.1.1 supplies the dimension conclusion.

The proposed answer specifies β by convergent series with rigorous error control. The terms in Section 7 involve Brownian experiments whose law is recovered without knowing the exponent. Section 6 gives an algorithm in the sense of computable analysis. The proof covers all precisions. There is no claim of a recognizable closed form, a practical implementation, independent acceptance or a change of ProofAtlas status.

## Existing results and the proposed advance

| Source | What it supplies |
| --- | --- |
| [Kozma](https://arxiv.org/abs/math/0508344) and [Shiraishi](https://arxiv.org/abs/1310.1682) | Scaling limit and growth theory. |
| [Sapozhnikov and Shiraishi](https://arxiv.org/abs/1512.04864) | Loop decoration and the mechanism that turns close approaches into hits. |
| [Li and Shiraishi](https://arxiv.org/abs/1807.00541) | Exponential relative error in the dyadic scale index, with unspecified positive constants. Uniform order estimates for escape probabilities in Corollary 1.3. |
| [Cai](https://arxiv.org/abs/2610.22180) | The explicit lower bound β ≥ 3/2. This bound is not used to certify the new series. |
| [Cai, Li and Shiraishi](https://arxiv.org/abs/2610.12047) | Theorem 1.2 gives the uniqueness needed for connected compact sets. Merely invoking the curve version would leave a gap in the compact search. |
| [Cai, Croydon, Li and Shiraishi](https://arxiv.org/abs/2612.24071) | Section 5 supplies the earlier annulus and surviving-prefix arguments adapted with explicit constants here. |

There is a simple reason to limit the novelty claim. Finite lattice escape probabilities are rational and can be evaluated, for example by a finite chain on erasure stacks. Taking ratios in the 2018 dyadic asymptotic shows that some machine approximates β to any requested precision. That observation alone leaves the constants needed by that machine unspecified. The candidate contribution is a specified algorithm with no such inputs, the computable recovery of the trace law, and a pair of variational identities. The 2026 recovery and universality results are preprints used as mathematical inputs.

Targeted searches of arXiv, Crossref, DataCite and Hexagon for loop-erased walks, growth exponents, effective results and computability did not locate this construction. These searches cannot establish priority.

## Points to audit

1. **Surviving prefixes.** The shell sign is chosen from the original starting point, before any visits. An erasure at the end of a visit could later change. The last raw times of first level crossings on the final erasure select a visit whose designated prefix persists. The signed radial levels and their step-size margins are essential.
2. **Order of limits.** Fix all finitely many radii before refining the lattice. Only inequalities for their limiting probabilities are used. The near-miss event employs strict approach and positive distance for the longer segment, so it is open. The open-event inequality bounds its limiting probability from above by any uniform upper bound on the approximations.
3. **Uniqueness and finite tests.** For the true trace law, the error of smoothing loop attachment is uniformly bounded using the near-miss estimate. For any competing candidate, first keep the loop duration window fixed and remove smoothing. This only requires almost sure convergence on finitely many loops. Only then remove the duration cutoff. No regularity estimate is assumed for the competing candidate.
4. **Boundary conventions.** The walk uses open lattice balls. Last interior visits and last visits to the exterior vertex boundary are different. Radii 23 and 129 are used with the suffix tests at 24 and 48. At the terminal ordinary Brownian endpoint use independence and the fact that a Brownian range misses every fixed nonzero point almost surely.
5. **Normalization.** The loop factor includes the last inner vertex. The connector Green function is divided by the diagonal Green function and the conditioning probability. When counting reversed connectors in different tubes, the first-hit truncation discards weight at most a factor of ten. The test suite checks the suffix identity and connector restrictions on small chains.
6. **Termination.** Fix the annulus ratio and take one lattice scale sufficiently large for every subsequent step. Only after iterating take roots and let the tolerance decrease. The implicit constants in Section 5 justify eventual success and never enter a computation. The interval search uses overlapping interiors, so exact equality to a bisection point does not obstruct termination.
7. **Interpretation.** A convergent series with a certified truncation rule should be distinguished from producing actual new digits of the constant. The constants in this proof make the general search impractical. No part of the draft has been formalized in Lean.

## Reproduction

The recorded [output](checks.txt) comes from [check.py](check.py), using Python's standard-library fractions. The reference calculation solves for occupation times on simple stacks independently of the suffix formula. These checks do not prove the analytic estimates or evaluate the series. All LaTeX inputs and the bibliography are included in the source package.
