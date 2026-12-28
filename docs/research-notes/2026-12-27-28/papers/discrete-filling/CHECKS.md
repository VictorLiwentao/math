# Scope and checks

## Source and interpretation

- [Briggs and Wells, arXiv:2602.17859v1](https://arxiv.org/pdf/2602.17859v1) define abstract triangulations and the graph metric in Sections 1 and 2. Question 4.2 on page 9 asks whether the iterated lower limit $D^*$ strictly exceeds $1/8$. Theorem 1 in the present note works for every contraction factor and therefore covers the order of limits they use.
- [He, arXiv:2605.08909v1](https://arxiv.org/pdf/2605.08909v1) proves the upper bound $1/6$. This settles the neighboring Conjecture 4.1. The lower-bound question is distinct.
- [Chen, Li and Zhong](https://arxiv.org/abs/2609.08251), [Tang](https://hexagonmath.org/pdf/2611.00218v2) and the [signed coarea paper](https://hexagonmath.org/pdf/2611.01488) give area estimates for Riemannian fillings. A triangle count alone does not lower-bound the vertex count in arbitrary topology. [Cossarini](https://arxiv.org/abs/2009.02415) counts square cells in another formulation.
- Searches of arXiv, Crossref, and Hexagon for discrete filling, isometric fillings of cycles, and the authors' names on December 27, 2026 did not turn up an earlier affirmative or negative answer to Question 4.2. This is a limited literature check. No priority assertion is made.

## Proof audit

1. A mod-two filling exists by adding the given triangles. Taking a smallest such collection over all graph triangles retains the graph. In particular, a tetrahedral cancellation uses only edges already present. It never changes the distance constraint.
2. The scaled boundary distances are 1-Lipschitz on the given boundary inside the graph. Rounding down the extremal extension preserves the unit edge bound because that bound is an integer. The boundary map is within $2\sqrt 2$ of its exact two-coordinate polygon. Odd winding forces coverage more than 3 units from the boundary even when vertex links are disconnected.
3. Only reference representatives count toward the two triangles per grid square. Points outside the diamond and all duplicates count toward the excess $e$. All images of triangles touching a given excess vertex fit in one square of area four per projection, even if an unbounded number of triangles meet there.
4. The same two narrow strips are counted in each of six additional terms. On representative triangles the maximum of the weighted count is $21/2$. Lower bounds use area of a union. Upper bounds over representative triangles use sums of areas. Over the remaining triangles they use only the union bound by vertex stars.
5. The leading term is uniform in $0<\delta\le1$. There is no exchange of the two lower limits. Ordinary isometric fillings are included.

## Executable checks

Python 3 with its standard library suffices. Run `python3 check.py` in this directory. It checks every one of the $4^7$ local patterns up to signs and translations, grid-square determinants, all mod-two tetrahedron cancellations, and the polygon clipping and final coefficient with rational arithmetic. These tests support the written proof. They do not formalize it in Lean.
