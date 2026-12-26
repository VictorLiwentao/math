# Proof and source checks

## Scope

[EMS Press, Remark 105](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=96) asks for a dimension-free ratio with high probability in the Haar model. Theorem A gives a deterministic bound, including dimension one. Theorem B implies the extension lower bound (2.34). We make no claim to the optimal extension exponent for all Hölder parameters.

## Points to check

1. Removing one factor of the density and taking its marginal gives an even log-concave function on the coordinate interval. It can only decrease the mean of the increasing function of absolute value used in the proof. Constant coordinates are treated separately.
2. The density is twice continuously differentiable even at the edge. Its integrated second derivative vanishes. The explicit moment bound controls all the singular factors in the logarithmic derivative.
3. Coarea gives an estimate for each choice of weights. Passing to one body requires a further argument. Section 4 reproduces the finite-direction argument from the [companion paper](https://github.com/VictorLiwentao/math/blob/e4c72a173718a04ca06d25a55bad5225c4bf70c3/docs/research-notes/metric-geometry-and-degrees/separation-modulus/paper.pdf). It uses [Caselles, Chambolle, Moll and Novaga, Theorem 6.3](https://www.numdam.org/item/AIHPC_2008__25_4_803_0.pdf#page=23). The container is enlarged to satisfy the rolling condition simultaneously, and the volume reward is strictly above the Cheeger threshold. Chord lengths give a common inner body before compactness is applied.
4. In the trace proof the image lies in the graph subspace. This is what permits testing the derivative on the columns of the orthogonal involution, each with small supremum norm.

## Prior work and reproducibility

Compare [Li on Conjecture 106](https://hexagonmath.org/2612.04619v1), [Su, Sun and Xiong](https://arxiv.org/abs/2611.16898) and [He](https://doi.org/10.5281/zenodo.25039239). The monograph's note on pp. 233–234 announces other results in Braverman and Naor's *Quantitative Wasserstein rounding*. I could not locate that full manuscript to assess all possible overlap. Priority is uncertain.

Run **python3 check.py**. It integrates polynomial densities on representative lines using rational arithmetic and checks the trace identity on 96 graph-valued matrices in six sizes. The compactness and variational steps are analytic arguments in the paper.
