# Source and proof checks

## Question

[Kwaśniewski, Meyer and Prasad, Theorem 6.2 and Remark 6.3, pp. 36–37](https://arxiv.org/pdf/2502.17190v3#page=36) ask whether (1) and (8) stay equivalent without assumptions on the type monoid. The example satisfies (1) and fails (8). Exactness here is the invariant-open-set condition of Definition 3.5. Minimality makes it automatic. Freeness makes the groupoid principal, so the residual topological freeness requirement holds. The twist is trivial and one takes all compact open bisections. [Proposition 5.28](https://arxiv.org/pdf/2502.17190v3#page=34) transfers the noncomparison to the ordered quotient.

The [earlier note](https://github.com/VictorLiwentao/math/tree/8a20f16a1d3d43f2f473f57c1030d22443231fd8/docs/research-notes/cantor-actions-and-analysis/minimal-actions) supplies the action and the order obstruction. That note did not determine the analytic behavior of its clopen projection. Theorem A in this paper supplies the additional step.

## Proof audit

1. Separation uses the open cone of functions with positive minimum. A separating functional must annihilate the subspace and be positive. Normalizing gives precisely an invariant probability. Adding constants before scaling handles signed summands. Composition multiplies the incoming bounds, so the final finite cover costs a fixed factor regardless of the number of iterations.
2. Shrinking the target handles every group element in the support of the test polynomial, including stabilizers. Only overlapping source pieces with a forbidden relative translation are merged. On these pieces both labels have identical images pointwise. No change in incoming weight is possible.
3. For a diagonal expectation the identity condition is g = st⁻¹. For different columns it is vᵢvⱼ⁻¹ = s⁻¹gt, which the finite exclusions prevent. Right translation leaves the row norm unchanged. Orthogonality of the Fourier columns removes all mixed summands in the row times its adjoint.
4. The Powers partition is chosen after fixing the row and its length k. On its first part all entries of both Gram matrices become their expectations. On the second part the norm of the column is at most 1/√k. This cancels the factor √k in the row estimate.
5. Coordinate projections appear only in the norm proof. Including the unweighted Gram matrix bounds the norm of the compressor independently of the Fourier support. This permits passage from a polynomial to the original positive element.
6. The clopen construction preserves the inequality 2[U] ≰ [U] by an order embedding into a divisible refinement monoid. No cancellation in this monoid is assumed. Disjointification is legitimate for the finite covers because a zero-dimensional compact space has finite clopen partitions subordinate to them.

## Prior results and scope

- [Powers’s partition argument as given by de la Harpe](https://arxiv.org/pdf/math/0509450v1#page=8) proves simplicity for Powers groups. Our proof uses the partition on two operator matrices and derives a single compression.
- [Rørdam and Sierakowski, Definition 4.2 and §5](https://arxiv.org/pdf/1006.1304v3#page=7) distinguish unrestricted paradoxicality from open paradoxicality. The example separates the latter from proper infiniteness of a projection.
- [Gardella, Geffen, Kranz and Naryshkin, Theorem B](https://arxiv.org/pdf/2201.03409v3#page=4) study amenable actions. This note makes no claim about their Conjecture D.
- [Boldrini and Prasad, Theorem 7.4](https://arxiv.org/pdf/2607.01896v2#page=32) use an action with a nontrivial kernel. It misses the residual topological freeness hypothesis. Their §6 constructions have a different conclusion.
- The [September research log](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/cantor-crossed-product-with-finite-type-is-mixed.md) asks for a mixed crossed product, which would require a different example.

Searches on December 26, 2026 UTC covered arXiv, DataCite, Crossref, GitHub and Hexagon using combinations of “pure infiniteness”, “type semigroup”, “dynamical comparison”, “Powers groups”, “minimal actions” and “plain paradoxes”. Some searches were unavailable. No earlier example meeting all of Remark 6.3’s requirements was identified. The search cannot establish priority.

## Reproduction

The finite test checks 2,000 choices of weights and relative labels in an action with stabilizers. It then separates 3,688 nonidentity supports in the free group, checks disjoint translations on truncated words, and checks Fourier cancellation and the final rational margin. These tests do not implement the analytic estimates, infinite construction, or proof of the Powers property for other groups.
