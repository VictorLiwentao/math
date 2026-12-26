# Proof audit and literature

## Exact question

[Pisier, pp. 13–14, equation (2.2) and Problem 2.3](https://arxiv.org/pdf/0802.0476v5#page=13) reduces the curvature modulus for general regular operators on L² to the supremum over finite matrices. He asks whether convergence of this modulus to zero implies a power bound. The same question appears after Corollary 5.10 in [Fantato and Ferenczi, §5.4](https://arxiv.org/pdf/2612.37423v1#page=25).

Theorem A disproves that implication. In the complex case this gives, by the interpolation estimate underlying Pisier’s characterization (see Fantato and Ferenczi, Theorem 5.9), a uniformly curved space outside the union of the isomorphic subquotients of θ-Hilbertian spaces over all positive interpolation parameters. The proof uses only the easy direction of this characterization. The parallel real construction does not require complex interpolation.

## Prior results and differences in scope

[Hamad](https://hexagonmath.org/2612.02179v2) constructs superreflexive targets for coarse embeddings of large-girth graphs. [Cheng and Wang](https://arxiv.org/abs/2612.22918v2) study a related obstruction to embedding spheres. These results address the failure of uniform curvature for certain superreflexive spaces. Our examples must retain uniform curvature. The weighted local norms are adapted from Hamad. The graph adjacency test is also used in our companion paper on Bradley’s question. The dimension-free estimate in Section 3 depends on a comparison of Hilbert **vectors** across supports. A comparison only of their lengths would not justify the dual approximation there.

The question after Remark 5.11 of Fantato and Ferenczi concerns uniform embeddability of spheres without specified Hölder bounds. It remains outside this proof.

## Main checks

1. **Parameters.** First fix r and δ independently. The matrix bound depends on r alone. The chosen degree depends on δ. Only then are the support cutoff, path cutoff, required girth and finally graph order chosen. Wormald’s fixed-girth limit can be extremely small. Positivity suffices since the spectral failure probability tends to zero for the fixed degree. No growing-girth spectral theorem is used.
2. **Coordinates.** Every local vector lives on the same vertex and depth coordinates. A parent path ends at the root. Rerooting changes only the path between the roots. Extending that path can create many shared coordinates across old components, but two original vertices in distinct components must have distance greater than L. An overlap at equal depth k then requires 2k > L. Summing the cross terms over ordered pairs already includes both conjugates.
3. **Sampling.** The extension on the union works for arbitrary lists with repetitions and arbitrary phases. The minimax argument takes place first on a finite set of real inequalities, followed by compactness. The variance term involves only Hilbert vectors of norm at most one. The scalar sample mean enters linearly, so there is no term depending on its maximum. The functional is selected separately for each input column and works simultaneously against all output tests at that level.
4. **Summation.** Above J the zero-depth pairing realizes the Hilbert tail exactly. The shift by h costs a factor θ⁻ʰ = 2 on squared norms. This estimate applies even when the matrix has more rows than the graph has vertices.
5. **Lower bound.** At most one tested neighbor can be the parent of the star centre. All the others contribute to one and the same depth-one coordinate. The normalized adjacency test subtracts the constant mode. Both the absolute regular norm and the scalar norm meet the required bounds.
6. **Limit.** The finite initial segment has a finite Hilbert distortion constant. The tails have uniformly vanishing additive error as the initial segment grows. Between two successive δ values, use the smaller scale's witness and the larger scale's envelope for ω. Monotonicity of ω is unnecessary.

## Exact checks

Run `python3 check.py`. For a path, star, binary tree and broom on seven vertices the program takes r = 1/16 and 1/32, L = 3, and M = 7. It enumerates every nonempty nested pair of supports, choosing least or greatest roots independently for the two forests. It checks 65,888 relative Gram inequalities and 14,224 star-functional inequalities by fraction-free integer elimination. Positive definiteness covers arbitrary complex coefficients on each tested support. These finite checks cannot certify the general operator, graph existence or limit arguments.

## Search record

On December 26, 2026 UTC, the search included Pisier’s memoir and arXiv version, recent papers on superreflexivity, sphere embeddings and uniform curvature, and metadata searches including Hexagon and GitHub. Queries included “uniformly curved”, “power type”, “Pisier”, and “θ-Hilbertian”. The December 22 Fantato–Ferenczi preprint explicitly asks the question. No earlier answer to Problem 2.3 was located in the material checked. This evidence does not establish priority.
