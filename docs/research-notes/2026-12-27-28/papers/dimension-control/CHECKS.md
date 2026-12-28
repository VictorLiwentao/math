# Verification notes

## Problem and literature

The questions use monochromatic chains with steps at most the scale and ambient word diameter of their components. [Revised v4, pp. 2–4](https://arxiv.org/pdf/1008.3868v4#page=3) is the source for the numbering. The group in Corollary 1.1 is fixed before the two constants in the exponential diameter function are chosen. The lower bound works at all sufficiently large scales. The paper does not address Questions 1.5, 2.13 or 3.9, or Weiss's question.

[Brieussel and Zheng](https://arxiv.org/pdf/1510.08040#page=8) introduced the diagonal products we use. Their Theorem 1.1 already gives a short deduction of the qualitative obstruction to finite exponential control, included in Section 4. [Le Coz](https://arxiv.org/abs/2007.04709) studies Poincaré profiles, with different targets. [Grebík et al.](https://arxiv.org/abs/2608.22565) apply two-parameter growth in the Borel setting. Searches for controlled dimension growth, exponential diameter control, lamplighter products, and the earlier paper's citations found no earlier statement of the two-sided theorem or of the exponential lower bound for an asymptotic-dimension-one group in the sources checked. Literature coverage is incomplete.

## Proof audit

* The finite lamps use a quotient by two fixed groups recording the *ordered* product of each type of switch. Their common group upstairs surjects onto SL(3,Z) with finite kernel. The proof uses the standard property (T) theorem and its permanence under finite extensions. Distinct powers of an elementary matrix provide the size lower bound. The constant in the expansion estimate is uniform in the modulus.
* The product argument counts fibers, because projection can identify many points. A single coordinate with small expected displacement is chosen again after each maximum operation. After fewer than half of the coordinates have been used, the support bound still guarantees one such unused coordinate. All operators commute. The final lift only requires an arbitrary preimage of each tuple in the specified word ball.
* Only the projection to the chosen factor matters on the outward trip in the lower bound. No commutation in the full diagonal product is needed. Its finite subgroup is closed under the enlargements, so counting enlarged sets of one color takes place in a finite set. The metric in the projection bound allows shorter ambient paths that leave the cursor interval.
* The reverse estimate has a different constraint. To keep every other factor unchanged, corrections are performed in blocks shorter in diameter than the distance to any other offset. The per-factor travel bound includes both the short return trips and the travel between blocks. The cursor coloring works on the entire group, including all lamp configurations and negative positions.
* The skipped powers of four obey the threshold for the next jump. Only one fixed rescaling is lost even when F has arbitrarily large jumps. In the exponential corollary the choice F(n) = exp(n²) is made once.

## Reproducible checks

The six-page PDF compiled twice without unresolved references, warnings or overfull boxes. Its pages and citation links were inspected. The standard-library script [check.py](check.py) runs small exact checks on two reflecting generators of the dihedral group of order eight. It also tests the product maximum identity with multiplicities. The observed counts were

    Lower schedules 59004
    Upper schedules 1554
    Product maxima 19683

These checks exercise the two schedules, including overlapping cursor intervals and unwanted interactions with other offsets. They cannot test the infinite-scale assertion or provide a proof of uniform expansion.
