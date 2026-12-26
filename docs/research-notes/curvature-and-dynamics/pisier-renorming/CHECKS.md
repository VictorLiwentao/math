# Proof audit and literature

## Exact question

[Pisier, pp. 13–14](https://arxiv.org/pdf/0802.0476v5#page=13) gives the finite matrix form of the curvature modulus in (2.2) and asks in Problem 2.2 whether a uniformly curved or even merely curved space can be equivalently renormed to be fully curved. The theorem starts with one strict bound at any positive scalar scale below one and produces a norm with a strict bound at **every** such scale. It works in arbitrary dimension and without separability. The zero space is immediate.

## Dependencies and prior results

- [Wenzel, Theorem 1, (i)–(ii)](https://arxiv.org/pdf/math/9710204#page=2) records the classical James and Schäffer–Sundaresan characterization of superreflexivity by J-convexity. Theorem B is a direct matrix consequence of this classical criterion.
- [Pisier, p. 14](https://arxiv.org/pdf/0802.0476v5#page=14) uses the logarithmic growth obstruction for the Hilbert matrices to deduce superreflexivity from **uniform** curvature. A fixed positive fraction of the regular norm would be insufficient for mere curvature. Theorem B gives equality.
- [Enflo](https://doi.org/10.1007/BF02762802) provides an equivalent uniformly convex norm on a superreflexive space. The proof uses that norm with a small coefficient to retain the original curvature gap.
- [Hamad](https://hexagonmath.org/2612.02179v2) studies the converse in Problem 2.4. The target there is a uniformly convex space with no equivalent curved norm. Our argument assumes curvature at the outset. [Fantato and Ferenczi, Definition 2.2](https://arxiv.org/pdf/2612.37423v1) use the same definitions and discuss power bounds in §5.4. The rate question is independent of the proof given here.

## Main checks

1. The failure of J-convexity is applied with parameter δ/n. Consequently each unweighted cut loses at most δ in total. Every summand of its norming functional is at most one, so none can lose more than δ. The same vectors work for all cuts, allowing any weights and any order of the rows.
2. The multiplier has Fourier coefficient 1/k at integer k ≠ 0 under the negative-exponential convention. Taking absolute values of the compressed entries gives a divergent regular norm lower bound from the normalized constant vector. The matrices are normalized by their actual regular norms.
3. Lemma 3.1 treats varying finite sizes. A norm-one functional for an output direction exists even when that output is zero, since the direction may then be chosen arbitrarily. For arbitrary complex phases the error has the same norm after multiplication by the conjugate phase. This is a scalar conjugate transpose acting on X-valued inputs.
4. The forward weights contain u, the input lengths. The reverse Cauchy–Schwarz estimate needs b = AᵀAu. Replacing u by b is justified by the Euclidean estimate in the first paragraph of Lemma 3.1 and the uniform bound of two on each direction error. No inverse lengths are used.
5. Proposition 3.2 fixes the exponent before taking the limit. There is no requirement of uniformity in the exponent. The strict curvature gap persists under a sufficiently small perturbation even though curvature itself need not be invariant under arbitrary renormings.
6. For a complex space, the rotations of the auxiliary real norm are uniformly equivalent to the original complex norm. Separation in the supremum norm therefore forces separation in every rotated norm, so the common midpoint bound is strict.

## Exact checks

Run `python3 check.py` with assertions enabled. It verifies the sign-cut decomposition for 28,439 eligible rows of length at most seven over five integer values, checks the Hilbert sum identity for sizes 2 through 50, and checks the weighted loss, weight replacement and reverse estimates on 128 rational examples with complex phases. The script does not certify the infinite-dimensional argument.

## Search record

On December 26, 2026 UTC, checks included Pisier’s original formulation, Wenzel’s precise classical criterion, Hamad and Fantato–Ferenczi, and searches of arXiv, Hexagon and DataCite using “fully curved”, “curved”, “Pisier”, “Banach” and “superreflexive”. No earlier answer to Problem 2.2 was located in the sources checked. These searches cannot establish priority.
