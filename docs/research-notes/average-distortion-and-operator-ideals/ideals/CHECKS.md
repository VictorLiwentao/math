# Proof and source checks

## The source and the two conclusions

The [published article](https://doi.org/10.15781/d72xfr59) links to [version 3](https://arxiv.org/pdf/2502.10543v3#page=16). The unitary ideal conjecture is the unnumbered conjecture on pp. 16–17. The authors describe it as potentially accessible with existing techniques. Problem 1.18 is a distinct question on p. 17. It refers back to the normalized map on pp. 14–15.

- Theorem A concerns the entire operator ideal ball, with a Lipschitz forward map and the stated inverse exponent. No dimension enters the estimates.
- Theorem B uses the polar Mazur map. A literal global Lipschitz constant in (1.30) would be infinite by scaling for $p>2$. The paper uses the Lipschitz constant on the unit ball, as in the source discussion following (1.31). The map is defined everywhere and the pullback is unrestricted. The proof also works if the normalizing denominator is replaced by $p$.
- Theorem C gives sufficient radii for the open-ended unconditional basis question. They depend on the smoothness and unconditionality bounds. It does not assert an optimal radius or a universal $1/p$ estimate for that class.

## Proof checks

1. The larger exponent $r=2p$ is used for smoothness of the auxiliary norm. Extending its multipliers on the deleted set proportionally to the sizes on the complement retains the exponent $p$ in the deletion estimate.
2. On a coordinate face the norming functional vanishes on the deleted coordinates by the quadratic upper bound. This also makes the maps compatible with zero padding. The weighted estimates are first proved for strictly positive coordinates.
3. The selection probabilities are squared row lengths of a contraction. The top singular values are compared to the expected sorted restricted squares. Sorting precedes taking expectation. The norm on squares is convex because the lattice norm is exactly 2-convex.
4. The spectral split keeps the two far tails together. A smooth compact cutoff on log ratios has an integrable Fourier transform. The construction never needs a dimension-free bound for triangular truncation. Entries with both eigenvalues zero carry zero weight.
5. For the independent radial proof, dilating an arbitrary matrix doubles both trace expressions consistently. The first-variation bound is one-sided. Only the input $A$ is known to have norm at most one. The small and large norm cases for $B$ are handled separately.

## Comparisons and tests

[Chávez-Domínguez](https://arxiv.org/abs/2305.07169) provides related sphere homeomorphisms. [Ricard](https://doi.org/10.1007/s00020-020-02622-4) treats Lipschitz estimates on balls. The radial proof uses [Ball, Carlen and Lieb](https://doi.org/10.1007/BF01231769) and [Ricard and Xu, Theorem 2](https://arxiv.org/pdf/1405.0431v4#page=2). No claim of priority follows from the search.

Run **python3 check.py**. It checks the fractional top-rank comparison for independent probabilities in quarters through dimension five. Separate tests use mixed two-dimensional eigenbases, including a rational rotation, signed eigenvalues and zero eigenvalues. The spectral tests use even powers 2 through 8. The script does not check arbitrary matrix sizes or arbitrary symmetric norms.
