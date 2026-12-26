# Proof and source checks

## Quantifiers

[Question 74](https://arxiv.org/pdf/2410.21931v3#page=72) asks for the growth rate for the supremum norm, singling out the quadratic case, and for universal factors for every $q>2$. Proposition 73 gives earlier upper and lower bounds. The paper keeps the distribution inside the quantifiers. A different scalar function may be used for each probability law. It treats atoms, infinite moments and zero spread explicitly.

## Points to check

1. The deleted set depends on the first sample. Conditional on the two samples its law is the original thinning conditioned to miss the first sample's top $K$ indices. The conditioning costs at most a factor of two in the integral. This is the step that allows comparison to fixed Lipschitz functions.
2. A coordinate chosen by its rank in the first sample need not be typical there. The median bound is applied to that coordinate of the independent second sample. No independence of coordinates is used in this estimate.
3. When $p\le q$, the terminal rank block can be short. Sum the preceding geometric series separately and retain the smaller bound from the total number of blocks. For $p\ge q$ the dual nets are chosen on blocks of size at most $\lfloor p\rfloor$.
4. The independent Laplace law supplies the lower bound for small moments. For $p\ge q$ the lower estimate is also in the source, equation (345). A Gaussian proof is included. The factor one covers bounded regimes.

## Comparison and reproducibility

Related results include [Spalding-Jamieson](https://arxiv.org/abs/2610.41945) on finite metric spaces and [Li](https://hexagonmath.org/2612.04618v1) on snowflakes. The target and the order of quantifiers matter for this comparison. The source and citation search did not establish priority.

Run **python3 check.py**. It enumerates every subset in the specified finite laws up to dimension five, checks conditional masses, deletion events, the gap estimate at four moments, and binomial lower tails. These are exact finite diagnostics. The general inequalities are proved in the paper.
