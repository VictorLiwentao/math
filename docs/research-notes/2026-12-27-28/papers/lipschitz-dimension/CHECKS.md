# Proof audit

## Scope and sources

The precise target is [Guy C. David, Question 6.4 of arXiv:1908.04421v1](https://arxiv.org/pdf/1908.04421v1#page=28), published in [Fundamenta Mathematicae 253 (2021)](https://doi.org/10.4064/fm776-8-2020). The question uses metric Nagata dimension and the Lipschitz dimension of Cheeger and Kleiner. Both definitions are given in the introduction. The compactness requirement matters.

[David's snowflake theorem](https://arxiv.org/abs/2301.06467) applies to each exponent strictly between zero and one. The construction in this paper concerns the original metric. The [theorem of Cheeger and Kleiner](https://arxiv.org/pdf/1110.2406) gives a sufficient condition for embedding into L₁. Here the embedding is constructed directly. [Davis and Phelps](https://doi.org/10.1090/S0002-9939-1974-0344852-7) give the dentability characterization used for Banach targets. Separating a point from the closed convex hull of the points outside its small ball gives a slice of small diameter. The Euclidean argument after Lemma 6 avoids that input entirely.

The search on December 27, 2026 included arXiv, Crossref, DataCite, Hexagon, OpenCitations and the Semantic Scholar citations of David's paper. I searched for the question, Lipschitz light maps, Nagata dimension one, and Lipschitz dimension. I checked the later papers on [unions and quotients](https://arxiv.org/abs/2212.08707), [slit carpets](https://arxiv.org/abs/2605.27026), [doubling geodesic trees](https://arxiv.org/abs/2609.09110), and [separation modulus](https://arxiv.org/abs/2611.15672). I did not locate a previous answer. Citation databases are incomplete and OpenAlex was rate limited. This is a search record, not proof of priority.

## Points to check in the proof

1. **Inner distances.** The height and transverse coordinates certify the distances in the four-point metrics. A detour outside a cell crosses its boundary at terminals. Replacing such a detour by internal travel between the terminals preserves the intrinsic metric. The single end segments keep the number of cells at a vertex bounded uniformly in the generation.
2. **Compactness and multiplicity.** The finite stopping cover at scale r has terminal separation greater than ηr/2. Distinct interiors can communicate only through terminals. This gives two separated families after inserting terminal collars. The mass estimates count symbolic prefixes, which avoids any requirement that shared corners have unique addresses.
3. **Connected midpoint set.** Horizontal bisections preserve the distance between the two endpoints at every step. Completing the dyadic grid gives an isometric interval of length half the cell size. For each midpoint an increasing route of links to it has length exactly half the pole distance. The two half-slopes are convex averages of full pole slopes. This avoids assuming that the global Lipschitz constant is attained in a vertical direction.
4. **Small slice.** If a cell slope has functional value within δ/2 of the supremum, each of the two half-slopes has value within δ. This holds simultaneously for the whole midpoint interval. One close pair would be insufficient for the Lipschitz dimension conclusion.
5. **Random cut.** The horizontal pair in each active cell is uniform. Pass to a child using the law conditional on the labels already prescribed. The unconditional child law is recovered after averaging those labels. In a parallel segment the copies are active together, with independent internal labels conditional on activity. For the left and right halves the joint midpoint is shared, so the proof uses the event that one half is constant instead of assuming independence.
6. **Constants.** For a point on the middle interval and an arbitrary point the loss is at most 9. Opposite half cells at equal height cost a further factor 4. Moving a point along a pole geodesic costs at most its height difference, giving 2 × 36 + 1 = 73. No optimality is asserted for 73.

## Exact finite checks

[check.py](check.py) uses rational arithmetic to enumerate the 18 weighted local label patterns, including both stem cases. It checks the two horizontal marginal laws, all six link activations, direction, monotonicity on the horizontal interval and the conditional probabilities used in Lemma 8. It computes all shortest paths in one subdivision for both the eight-child rule and an unequal-length rule with four parallel copies per middle segment. [Output](checks.txt) is included.

These checks exercise the local data. The statements about limits, arbitrary choices of Q, arbitrary Banach targets and all pairs of points are proved analytically.
