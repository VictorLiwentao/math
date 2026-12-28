# Scope and checks

## The source statements

* A. Naor and Y. Rabani, [On Lipschitz extension from finite subsets, p. 3, Questions 2 and 3](https://arxiv.org/pdf/1506.04398v1#page=3), later published in [Israel Journal of Mathematics](https://doi.org/10.1007/s11856-017-1475-1). The questions ask whether there are lower bounds of order $n^{\alpha-1/2}$ for the target $\ell_2^n$, and $(\log N)^{\alpha-1/2}$ from sets of size at most $N$ to Hilbert space. Both use source $\ell_\infty$ and $1/2<\alpha<1$. Their equation (3) explains why the second lower bound would imply the first.
* Their Theorem 4 gives different lower exponents. The upper bounds here are smaller than the proposed orders by factors going to zero. They still leave room for those established lower bounds. There is no conflict with the conjectured upper estimate in [Kalton, p. 215](https://kaltonmemorial.missouri.edu/assets/docs/collect2004.pdf#page=45).
* In the extension from finite sets, the bound is independent of the dimension of the target. Distances to the distinct prescribed values provide the scalar tests. For unbounded data and arbitrary finite target dimension the same tests can instead be linear functionals.
* The more general theorem uses the precise [definition of metric Markov cotype](https://arxiv.org/pdf/1301.3963v2#page=3) of Mendel and Naor. The proof does not cover their entire range of parameters for other extension questions.

## Analytical review

1. The excursion measure has mass equal to the sum of all leaf weights. It gives each oriented interior edge exactly its specified conductance. Both orientations occur, explaining the factor one half in the squared energy formula.
2. After restriction to short edges the increments are generally no longer gradients. Reversal works for every antisymmetric increment. The mean terms at internal visits cancel exactly, including repeated visits, and the two endpoint means vanish at the leaves.
3. The upper bound on the expected remaining long length holds starting at any vertex. This is essential when conditioning immediately after a long step. No independence assumption is made about subsequent lengths.
4. The Lipschitz scalar tests change with the threshold R. At each threshold one applies a second moment bound only once for the vector of tests, then sums the geometric tail using p below two.
5. Changing the cutoff changes the walk, the leaf weights and the candidate map. What is fixed is the energy with the initially prescribed weights. Each cutoff gives an upper bound for its infimum. Selecting the smallest upper bound is legitimate.
6. The averaging interval has a positive logarithmic length for each fixed p strictly above one. The long and short sums each decay geometrically, with exponents p−1 and 2−p. The short sum also has the multiplier $(\log m)^{(2-p)/2}$. After averaging it costs $(\log m)^{-p/2}$ and taking a qth root gives $(\log m)^{-\alpha/2}$.
7. Convex separation uses all vertex weights, so approximation and regularity hold simultaneously. In the patching step each of the two points belongs to every layer needed for the coefficient comparison. Prescribed points retain their original values.

## Exact checks

Running check.py passed 760 weighted graphs and 54,796 path lists. The tests include disconnected graphs and returns to the starting leaf. Exact rational matrix inversion checks the energy identity and traversal counts for the full stopped walk. Finite path tests check cancellation under reversal, separately from the matrix tests. The last tests check the killing bound for $p=3/2$. These are consistency checks. No Lean proof is included.

## Search for prior work

Checked December 27, 2026. The search included [citing-paper records for Naor and Rabani](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1506.04398/citations?fields=title,year&limit=200), [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1007/s11856-017-1475-1), searches in arXiv, Crossref and Hexagon for their names, Hölder extension, dimension and Hilbert targets, [Naor's monograph](https://arxiv.org/abs/2112.11523), and related recent preprints. [Li's universal power lower bound](https://hexagonmath.org/pdf/2612.04619v1) concerns a different extension modulus. No earlier resolution of these two questions was located. Index coverage, especially for recent manuscripts, is incomplete.
