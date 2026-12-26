# Proof checks and prior work

## Exact source

Richard C. Bradley's [2005 survey, §1.2, Question 1, p. 110](https://arxiv.org/pdf/math/0511078#page=4) asks whether, for every nonzero real Banach space X, the normalized covariance of bounded simple X-valued variables paired with bounded simple dual-valued variables must be equivalent to α or β. The equivalence is qualitative and uniform over pairs of σ-fields. This is the direct question answered by Theorem A. Theorem B concerns strictly stationary sequences and gives a second, stronger form of separation.

The original question allows the probability space to be fixed. Each finite witness can be realized on the unit interval by splitting it into intervals with the indicated masses. Only simple tests are needed. Restricting all pairs to a common upper bound for the joint density relative to the product law would give a different question, treated in [Bradley's 2001 paper](https://doi.org/10.1216/rmjm/1020171670). For the laws here that ratio is n/d on every edge, at least 2ⁱ in test i.

## Earlier results and scope

- Bradley, Bryc and Janson (1987) and Bradley (2005) describe classical spaces giving the two endpoint classes.
- Samir Hamad's [December 15, 2026 preprint, version 2](https://hexagonmath.org/2612.02179v2) introduces the weighted local norm method used here for superreflexive spaces. That work treats coarse embeddings and nonlinear spectral gaps. It contains no comparison theorem for these dependence coefficients. Its finite Proposition 1.2 is closely relevant. Large girth makes distant vertices separated while adjacent vertices are close, allowing a route to a separation from α. We give an independent, more elementary adjacency representation for this application. We use neither the coarse embedding theorem nor the analytic representation of the radial kernel as an assumption.
- The proposed new result is a whole comparison order of coefficients. A fixed family of edge laws singles out different summands in different spaces. The same construction yields the corresponding order of mixing conditions on strictly stationary real sequences. The paper does not classify all Banach spaces or all dependence coefficients.

## Mathematical dependencies

1. In Lemma 2.2 the last parent steps of an ancestor path along a two-sided line give the shift resolvent. The two shift operators on the line-depth array are contractions. The terms away from the line use exactly the same descendant sets for either root. The use of an infinite ray avoids an endpoint correction.
2. A shortest-path forest for a subset is literally a subforest of the larger one. Contributions within one old component are controlled by changing its root. For vertices from different old components the new cross entries are at most rᴸ/(1−r²). The total loss is at most 1/8 of the Euclidean square norm. The full comparison factor is bounded by (17/15)² + 1/8 < 3/2.
3. The dual Hilbert seminorm over a subset remains controlled after extending test vectors by zero. Selecting one subset per output row and taking their union costs only one factor of 3/2, even for arbitrarily many rows. With h = ⌈log₂ n⌉, the shift of the weighted sum then costs θ to the power −h. The two-row case gives a uniform non-square estimate. James's theorem also applies to every finitely representable space since the inequality passes to limits on two-dimensional subspaces.
4. The high-girth graph uses the fixed-degree asymptotic theorem of Friedman and the fixed-length Poisson law for short cycles of Wormald. At each stage first fix θ and the degree, then the girth bound, then let the order grow. The lower probability for absence of short cycles only needs to be positive at that stage. No uniform asymptotic in the girth bound or degree is used.
5. For a direct Hilbertian sum of blocks the matrix operator norm is the supremum of the block norms. Coefficient domination under finite additions of blocks follows by a basis expansion on the finite-dimensional summand. In the reverse direction the coefficient of the distinguished block is at least 1/72 and the operator norms on *all* other blocks are at most 2⁻ⁱ.
6. A stationary witness observes one endpoint of an edge at time t and the other at time t+i, independently over t and i. A crossing of the gap from time 0 to n occurs in exactly i−n+1 positions if i≥n. The telescoping bound for products only needs to control one pair at each replacement. Monotonicity gives the complementary lower bound. Encoding into the ternary Cantor set is one-to-one and preserves the fields.

## Checks run

- Ran `python3 check.py` using only the standard library. The script enumerates all labelled trees of orders 2–5 by Prüfer strings. It checks 700 rooted forms and 3,412 ordered root comparisons via exact rational Schur complements. It tests 3,412 neighborhood vectors and verifies the edge-law identities on cycles of orders 3–21. The script does not certify the asymptotic or infinite-dimensional results.
- Built the PDF twice with pdfLaTeX, inspected the layout and checked for unresolved references and overflowing boxes.
- Compared the target and its restricted version with the statements on p. 110 of the survey. Checked the finite norm construction against Hamad §§2–3 and the uniform simple-graph model against [Friedman, Corollary 1.4 and discussion](https://arxiv.org/pdf/cs/0405020#page=4).

## Literature search

On December 26, 2026 UTC I checked the 2005 survey, classical references, the recent Hexagon preprint and searches across arXiv, DataCite, Crossref, Hexagon and public GitHub descriptions and READMEs. Search terms included “Bradley” with “Banach”, “superreflexive”, “mixing”, “measures of dependence” and “dependence coefficients”. Recent articles treating Bradley's other questions about Markov chains, spectral conditions and bilateral determinism address different coefficients or hypotheses. I found no earlier answer to the unrestricted Question 1 among the materials located. This is a written proof with internal checks. The search cannot establish priority. No external verification or Lean proof is claimed.
