# Verification and source notes

The requested [problem record](target.json) comes from the [December 23 ProofAtlas edition](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json). It concerns walks rooted at zero in the three-dimensional simple cubic lattice, with all endpoints allowed, all orientations counted, and no other restrictions. The question applies to the full limit. The bridges in the second formula are a proof device. In Lemma 6.1 the comparison with unrestricted walks costs only a subexponential factor.

## What to check first

1. In Proposition 3.1 each emitted label lies inside the address range at its new time. An arrival can be emitted by at most six neighbors including the origin. Reducing modulo seven prevents cancellation across addresses. A surviving vertex has a unique predecessor and its time decreases when followed backwards.
2. The time integral is evaluated before applying the spatial logarithm. The bound on the transition term holds even at noninteger spatial coordinates. Section 4 proves decay for the derivatives needed at every integration stage. It gives no uniform guarantee for exchanging the full outer integral and the phase expansion.
3. In Section 5 the shift of one in the upper weight handles odd lengths. The lower estimate uses two arbitrary bridges of equal length and a Cauchy–Schwarz factor no larger than one. Merely repeating a single bridge would give too few pairs.
4. In Section 6 the error estimate is for the transformed constant L. To enclose the original growth constant one must transform both endpoints. Section 8 supplies bounds that also include finite length truncation. No efficiency claim is made for the scalar extraction with huge exponentials.
5. The two formulas share the sampling and phase argument. They provide complementary bounds, and an error in that shared argument could affect both.

## Finite tests

The Python program enumerates all local choices on four finite induced subgraphs, for time caps one through four. It checks unrestricted terms and two possible bridge heights separately. It uses the actual integer exponents, with no rounding. The 126 surviving terms among 736,368 choices agree by length and height with a separate direct search. The total counts include repeated paths across tests. A further direct enumeration in the unbounded cubic lattice agrees with [Slade, Table 2](https://arxiv.org/pdf/1808.04476#page=4) through length eight. The program also checks polynomial sampling by rational integration, addresses through time 12, and length-weight inequalities through 10,000.

These tests can catch mistakes in the construction. They do not establish convergence or exhaust the full lattice. The general proof is in the paper. Internal AI review checked Sections 1–7, including the tail estimate. No Lean formalization or external review is claimed.

## Relation to prior work

- [Slade, §2.1.2](https://arxiv.org/pdf/1808.04476#page=2) contrasts the unknown exact value on the hypercubic lattices with the [honeycomb evaluation](https://doi.org/10.4007/annals.2012.175.3.14). The source gives no formal class of acceptable expressions. The latter result gives an algebraic number. This manuscript has a narrower type of conclusion.
- [Hammersley and Welsh](https://doi.org/10.1093/qmath/13.1.108) and [Bauerschmidt, Duminil-Copin, Goodman and Slade, §2.1](https://arxiv.org/abs/1206.2092) give the bridge unfolding used in Section 6. Computability from walk counts is classical.
- An earlier square-lattice working note in this project used the same periodic sampling weight and one angle, with a planar turn cancellation. That cancellation does not extend directly to cubic walks. The present argument uses increasing times, one terminal, and two scale inequalities.
- [Zbarsky](https://arxiv.org/abs/1903.04054) and [Henriksson, Theorem 1](https://zenodo.org/records/24968707/files/Walk-Cuts.pdf) treat exact enumeration. Henriksson's December 8 preprint already states the subexponential bit bound discussed in Section 8. Its Proposition 2 uses random phases at all sites for an exponential generating function. It does not give the two scale integrals here. The counting complexity result is prior work.
- Searches included arXiv, Crossref, DataCite, Zenodo and Hexagon for integral representations, exact evaluations, cubic connective constants and subexponential counting. No matching pair of formulas was located. This is a limited search, especially for recent work with minimal metadata.

## Credits

Wentao Li requested the investigation. ChatGPT (OpenAI) developed the arguments, drafted the manuscript, and ran internal checks with AI agents. The byline follows the project's convention.
