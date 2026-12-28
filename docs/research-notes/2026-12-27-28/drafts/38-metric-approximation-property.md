# Metric approximation for Lipschitz-free spaces over arbitrary Euclidean subsets

**Wentao Li and Codex (OpenAI) · 27 December 2026**

**Abstract.** The real Lipschitz-free space of every subset of finite-dimensional Euclidean space has the metric approximation property. In particular, the optimal dimension-independent bounded approximation constant is one. For a subset of a finite-dimensional normed space E we obtain the bound given by the largest relative projection constant of a subspace of E. The argument separates on a compact space of secants. At infinitesimal secants the separating functional detects only a field of linear subspaces. Conservation of a vector measure implies that, in measure at small scales, the original set comes close to filling disks in these subspaces. Smoothing along the disks recovers the sharp Euclidean bound.

# 1. Statement and idea

Let M be a pointed metric space with base point o. Write Lip₀(M) for the real-valued Lipschitz functions that vanish at o, normed by their Lipschitz constant. Its dual contains the Lipschitz-free space

```math
 \mathcal F(M)=\overline{\operatorname{span}}\{\delta_x:x\in M\},
 \qquad \delta_x(f)=f(x).
```

A Banach space has the λ-bounded approximation property if its identity is uniformly approximable on each norm-compact set by finite-rank linear maps of norm at most λ. For λ = 1 this is the metric approximation property.

**Theorem 1.** For every positive integer d and every pointed subset M of Euclidean d-space, ℱ(M) has the metric approximation property.

There is no closedness, boundedness, interior or regularity assumption on M. This answers the dimension-independent bounded approximation question recorded in [1–3]. Lancien and Pernecká [4] give bounded approximation for doubling spaces. Their Euclidean subset bound grows with dimension. Pernecká and Smith [5] obtain metric approximation under geometric hypotheses involving retractions from neighborhoods.

For a nonzero finite-dimensional real normed space E put

```math
 \Lambda(E)=\sup_{V\subseteq E}\ \min\{\|P\|:P:E\to V
        \text{ linear},\ P|_V=I_V\},
```

where V runs through linear subspaces. This is finite by comparison with a Euclidean norm. Each minimum is attained by finite-dimensional compactness.

**Theorem 2.** For every pointed subset M of E, the space ℱ(M) has the Λ(E)-bounded approximation property.

Orthogonal projections give Theorem 1. Theorem 2 also gives metric approximation for every subset of every normed plane, since lines admit norm-one projections by Hahn–Banach. Whether one always obtains one for arbitrary ambient norms in higher dimensions is a separate question.

## 1.1. Why tangential smoothing suffices

Fix finitely many points where we want a Lipschitz map with finite-dimensional range to approximate the evaluations. A separating functional can be tested on the normalized differences of that map. There are two contributions. At pairs of distinct points, convergence to the evaluations gives the desired bound immediately. At a limiting pair of coincident points the functional acts on directional derivatives.

The difficult issue is that the directions of short secants can include directions in which the set has very large gaps. We use the finite-point origin of the separating functional. When paired with a fixed vector, its diagonal part is represented both by a vector measure on M and by an integrable vector field on the ambient space. The difference is divergence free. At the singular part of the diagonal measure, this forces the set to fill small disks approximately in every direction that the functional actually uses. We prove the assertion directly by translating a smooth bump.

The approximating maps may have a large global Lipschitz bound during the proof. On the relevant subspaces their derivatives have norm at most one up to an error tending to zero in measure. A projection onto those subspaces lets us use this sharper estimate in the separating functional. Separation then gives genuine finite-rank maps with the asserted global norm bound.

## 1.2. Conventions

Use ‖·‖ for the norm of E and fix an auxiliary Euclidean norm |·| for balls, smoothing and coordinates. Constants in intermediate estimates may depend on E. All measures are finite Borel measures unless otherwise specified. We use Lebesgue measure in the auxiliary coordinates. The choice of base point does not affect the isometry class, by translating evaluations.

The universal property used below is immediate by testing against linear functionals. If H maps M into a Banach space X and is Lipschitz, there is a linear operator from ℱ(M) into X of norm Lip(H) sending each δₓ to H(x)−H(o). We also use that inclusion of a pointed subset induces an isometry of free spaces, by the real-valued Lipschitz extension theorem.

# 2. What a divergence identity implies about holes

In this section let M be compact in E. For a measurable field V of linear subspaces on M and r > 0 set

```math
 b_r(x)=\frac1r\sup\{\operatorname{dist}_{|\cdot|}(x+v,M):
                          v\in V(x),\ |v|\le r\}.
```

The subspaces are given their usual Grassmannian Borel structure, separately for each dimension.

**Lemma 3.** Suppose μ is a finite positive measure on M. Let aⱼ be a countable family in L∞(μ,E) and let Gⱼ be integrable E-valued fields on E such that

```math
 \int_M df(x)[a_j(x)]\,d\mu(x)
       =\int_E df(y)[G_j(y)]\,dy
       \quad(f\in C_c^\infty(E)).
 \tag{1}
```

Set V(x) equal to the linear span of all the aⱼ(x). Then bᵣ tends to zero in μ-measure as r decreases to zero.

**Proof.** Use Borel representatives. The field is measurable by choosing a basis from the first independent vectors in the list. Fix 0 < η < 1. On the absolutely continuous part of μ almost every x is a Lebesgue density point of M. A missing ball of radius ηr inside the ball of radius 2r about x is impossible for all sufficiently small r at such a point.

It remains to treat the singular part. Up to arbitrarily small discarded singular mass, we can work on a compact Lebesgue-null K in the support of μ where the first m fields are continuous and every unit-ball vector of V(x) can be written

```math
 v=\sum_{j=1}^{m}c_j a_j(x),\qquad \sum_j|c_j|\le L
 \quad(x\in K)
 \tag{2}
```

for fixed m and L. Indeed the countable union of these conditions exhausts the domain by finite dimensionality. One may select a basis measurably and bound its inverse, then use Lusin's theorem and inner regularity on a null carrier. The zero subspace requires no vectors.

For fixed 0 < γ < 1 and any positive measure ν, the elementary estimate

```math
 \int_K \frac{\nu(B(x,2r))}{\mu(B(x,\gamma r))}\,d\mu(x)
 \le C(d,\gamma)\,\nu(\{y:\operatorname{dist}(y,K)<2r\})
 \tag{3}
```

holds. Interchange the integrations and cover B(y,2r) by a bounded number of sets of diameter less than γr. For every x in one such set the denominator is at least its μ-mass. Integrating over that set costs at most one. Denominators are positive on the support.

Take a nonnegative smooth function ψ supported in the ball of radius η about zero, equal to one on the ball of radius γ = η/2. Suppose bᵣ(x) > η at some x in K and choose v as in (2) with |v| ≤ 1 and distance from x+rv to M greater than ηr. Translate the test bump from x to x+rv. The difference of its two integrals gives

```math
 \mu(B(x,\gamma r))\le
 \int_0^1\!\!\int_M
 d\psi((y-x)/r-tv)[v]\,d\mu(y)\,dt.
 \tag{4}
```

After expanding v by (2), replace each aⱼ(x) in (4) by aⱼ(y), keeping the argument of ψ fixed. Apply (1) to the function of y given by rψ((y−x)/r−tv). The factor r cancels the derivative scale. All integrands are supported in B(x,2r). Thus the right side of (4) is at most

```math
 C\left[\omega(2r)\mu(B(x,2r))
       +\mu(B(x,2r)\setminus K)
       +\sum_{j=1}^m\int_{B(x,2r)} |G_j|\,dy\right],
```

where ω is a common modulus of continuity on K. We used essential boundedness for the part off K.

Divide by the left side of (4) and integrate over the bad points of K. By (3) the first contribution tends to zero. For the others apply (3) to μ restricted to the complement of K and to the measures with densities |Gⱼ|. Each assigns mass zero to K, so their masses in the shrinking neighborhoods tend to zero. This proves convergence in measure on K and hence on M. ∎

**Lemma 4.** For every element w of ℱ(E) there is an integrable E-valued field G on E such that

```math
 \langle w,f-f(o)\rangle=\int_E df(y)[G(y)]\,dy
 \quad(f\in C_c^\infty(E)).
 \tag{5}
```

**Proof.** For δₓ−δᵧ choose a random intermediate point z uniformly in the Euclidean ball about x of radius |x−y|, assuming the endpoints are distinct. Integrate the tangent vector along the segments from y to z and from z to x and average. The resulting vector measure has variation at most 3|x−y|. It is absolutely continuous since, except at the fixed endpoints, each affine interpolation of a fixed endpoint with z has a density. Its action on df is f(x)−f(y).

Every free-space element is a summable series of scalar multiples of normalized molecules. Indeed the closed absolutely convex hull of these molecules is the unit ball by duality with the Lipschitz norm. Approximate with relative error less than one half and iterate on the residual. Summing the integrable fields from the first paragraph proves (5), using equivalence of the two norms. ∎

# 3. Smoothing in the observed directions

**Lemma 5.** Let M be compact in E, let μ and V be as in Lemma 3, and let X be a real Banach space. For any 1-Lipschitz map H from M to X there are smooth maps Hⱼ on E, each taking values in a finite-dimensional subspace of X, with the following properties.

- Hⱼ converges uniformly to H on M.

- The derivatives of Hⱼ are uniformly bounded on a fixed convex neighborhood of M.

- In μ-measure on M,

```math
 \big(\|dH_j(x)|_{V(x)}\|-1\big)_+\longrightarrow 0.
 \tag{6}
```

All operator norms here are computed using the original norm of E.

**Proof.** First extend H to a Lipschitz map G from E to X with some finite constant C. One elementary construction is to choose a measurable nearest point map π onto M for the auxiliary norm. For x outside M average H(π(y)) against a smooth probability bump with center x and radius half the Euclidean distance from x to M. Use H on M. The resulting extension differs from H(π(x)) by at most a constant times this distance. Two points at separation less than a quarter of the first distance have averaging kernels differing in L₁ by at most a constant times their separation divided by that distance, by the Lipschitz property of the radius and the translation and dilation estimates for a smooth bump. Subtract H(π(x)) in this comparison. For remaining pairs, the two distances to M are bounded by a constant times the separation and comparison to the nearest points suffices. A measurable nearest point can be chosen by successively minimizing coordinates among minimizers, or by the compact-valued measurable selection theorem.

Let Gᵣ be the convolution of G with a smooth probability bump of radius r², for 0 < r < 1. This changes values by O(r²) and retains the Lipschitz bound C. For a fixed linear subspace W define

```math
 H_{r,W}(x)=\int_W G_r(x+rw)\,\varphi_W(w)\,dw ,
```

using a smooth probability kernel in the Euclidean unit ball of W. Use the same radial kernel up to isometry for each dimension, and use Gᵣ for the zero space. These maps are C-Lipschitz and differ from G by O(r), uniformly.

Suppose W is within δ of V(x) in the distance between auxiliary orthogonal projections and has the same dimension. We claim

```math
 \|dH_{r,W}(x)|_{V(x)}\|\le
              1+C_1\big(b_r(x)+\delta+r\big).
 \tag{7}
```

To verify this, fix a linear functional ℓ of norm at most one on X. Extend ℓH to a scalar 1-Lipschitz function h on E in the original norm. At x+rw in the averaging disk,

```math
 |\ell G_r(x+rw)-h(x+rw)|
        \le C_2r\big(b_r(x)+\delta+r\big).
```

Indeed the two original functions agree on M, and every point of the disk is within Euclidean distance r(bᵣ(x)+δ) of M. The W-convolution of h is 1-Lipschitz. For a derivative in a direction in W, differentiate the translated kernel in W. Its L₁ derivative costs at most a dimensional constant divided by r times the length of the direction. Thus the last value estimate bounds the excess in the derivative of the smoothed scalar function on W. Take the supremum over ℓ. For a unit vector of V(x) its orthogonal projection to W differs by O(δ), and the derivative in the error direction is bounded by C times that error. This proves (7).

For fixed δ choose a compact set of μ-complement of mass below δ on which the subspace field is continuous. Use a finite open cover there and a smooth partition of unity with fixed planes W on the pieces, so that every active plane is as in (7). Include an extra piece away from this compact set. We may take the partition on a bounded convex neighborhood of M with bounded derivatives, extending it smoothly where needed. Form the corresponding convex combination of the maps Hᵣ,ᵂ with these variable weights. The terms arising from derivatives of the weights are bounded by r times a constant depending on the fixed partition, because their sum against G is zero. All remaining derivatives are bounded by C. On the compact set (7) controls their restriction to V.

Let δ decrease to zero, choosing r small at each stage. Lemma 3, convergence of the value errors and the preceding bounds give all three assertions except possibly finite-dimensional range. For fixed parameters the ambient convolutions can be approximated in C¹ on the closure of the neighborhood by finite sums of scalar smooth functions times vectors in X. For instance approximate G uniformly on a sufficiently large compact set by a finite-valued Borel map before convolution. The error in each derivative is bounded by its uniform error times the L₁ norm of the derivative of the fixed smoothing kernel. Use errors tending to zero. ∎

# 4. Separation on the compact space of secants

Assume first that M is compact. Put X = ℱ(M) and λ = Λ(E). For the one-point set there is nothing to prove. Use the compact space

```math
 K=\overline{\left\{\left(x,y,\frac{x-y}{\|x-y\|}\right):
                   x,y\in M,\ x\ne y\right\}}\subset M^2\times S_E ,
```

where the unit sphere is for the original norm. Write Δ for the part with x = y. For a smooth finite-dimensional-range map H on E let

```math
 JH(x,y,e)=
 \begin{cases}
 (H(x)-H(y))/\|x-y\|,&x\ne y,\\
 dH(x)[e],&x=y .
 \end{cases}
```

This is continuous on K and its uniform norm is exactly Lip(H restricted to M).

Fix any points x₁,…,xₘ of M and any functionals ℓ₁,…,ℓₘ in X∗. Define

```math
 L(H)=\sum_{\alpha=1}^{m}\ell_\alpha(H(x_\alpha)-H(o)),
 \qquad
 C=\sup_{\|JH\|_\infty\le1}|L(H)|.
```

The supremum is finite by the Lipschitz estimate. We will prove

```math
 \left|\sum_\alpha\ell_\alpha(\delta_{x_\alpha})\right|
                 \le\lambda C.
 \tag{8}
```

The map JH ↦ L(H) is a well-defined bounded linear functional on a subspace of C(K,X). Extend it with norm C by Hahn–Banach. There is a finite positive measure ν on K of mass C such that the extension Φ satisfies

```math
                  |\Phi(b)|\le\int_K\|b\|\,d\nu .
 \tag{9}
```

For example, embed C(K,X) isometrically in the continuous scalar functions on K times the weak-star dual unit ball by evaluation. Extend again, apply scalar Riesz representation and project the variation of the representing measure to K. By density (9) gives a functional on the Bochner space L₁(ν,X).

## 4.1. The directions seen by Φ

Let μ be the projection of ν restricted to Δ onto the first coordinate. For each z in X, (9) yields a field a_z in L∞(μ,E) such that for bounded measurable covector fields b,

```math
 \Phi\big(\mathbf{1}_{\Delta}\, b(x)[e]z\big)
          =\int_M b(x)[a_z(x)]\,d\mu(x).
 \tag{10}
```

Indeed the left side defines a functional on L₁(μ,E∗) of norm at most ‖z‖. In particular z ↦ a_z is a bounded linear map into L∞.

To check (1), apply (10) to df with f smooth and compactly supported. The whole expression Φ(J(fz)) is a finite linear combination of point evaluations of f with coefficients summing to zero. The off-diagonal part also defines a free-space element on E. To see this, represent the scalar functional b ↦ Φ(bz) on L₁(ν) by a bounded density. Integrate the molecules

```math
                     \frac{\delta_x-\delta_y}{\|x-y\|}
```

against this density off Δ. This is a Bochner integral of a bounded strongly measurable map. Subtracting the two free-space elements represents the right side of (10) with b = df. Lemma 4 proves (1).

Take a countable dense set of vectors z in X, which exists by compact metrizability of M and continuity of the evaluations as a map into X. Apply Lemma 3 to the corresponding fields and denote their measurable span by V. Choose measurable linear projections Pₓ from E to V(x) of norm at most λ+ε, where ε > 0 is arbitrary. In fact near a fixed subspace one can transport a minimizing projection by conjugation with linear identifications approaching the identity. Such identifications are obtained from the auxiliary orthogonal projections on the subspaces and their orthogonal complements. A finite cover and the first applicable choice suffice on each Grassmannian.

By (10), for a smooth finite-dimensional-range H we have

```math
 \Phi\big(\mathbf{1}_{\Delta}\,dH(x)[e]\big)
 =\Phi\big(\mathbf{1}_{\Delta}\,dH(x)[P_x e]\big).
 \tag{11}
```

Indeed each field from the dense set is fixed by Pₓ, and by boundedness the same holds in L∞ for every a_z. Expand H in a basis of its range space. This justifies the replacement after applying the functional, without asserting that all limiting secants lie in V.

## 4.2. The sharp bound

Apply Lemma 5 to the isometry x ↦ δₓ from M into X. For the resulting Hⱼ the off-diagonal differences converge in L₁ of ν off Δ to the normalized molecules, by the uniform derivative bound, convexity of the neighborhood and dominated convergence. Thus the absolute value of their limiting contribution to Φ is at most the mass of ν off Δ.

On Δ use (11) and (9). The absolute value is at most

```math
 (\lambda+\varepsilon)\int_M
                \|dH_j(x)|_{V(x)}\|\,d\mu(x).
```

By boundedness and (6) the limsup of the integral is at most μ(M) = ν(Δ). At the same time the values in L(Hⱼ) converge to the desired finite sum. Combining the estimates gives

```math
 \left|\sum_\alpha\ell_\alpha(\delta_{x_\alpha})\right|
 \le \nu(K\setminus\Delta)+(\lambda+\varepsilon)\nu(\Delta)
 \le(\lambda+\varepsilon)C.
```

This also handles C = 0. Let ε decrease to zero to obtain (8).

The tuples of increments at the fixed points for maps with ‖JH‖∞ ≤ λ form a convex symmetric set in the finite product of copies of X. Inequality (8) for all choices of the functionals is exactly the separating-hyperplane criterion for the tuple of evaluations to belong to its norm closure. The induced finite-rank operators therefore approximate the identity on arbitrary finite sets of evaluations with norm at most λ. Density of their linear span and the uniform bound give uniform approximation on compact subsets of X. This proves Theorem 2 for compact M.

# 5. Arbitrary subsets

Passing to the closure preserves the free space isometrically by Lipschitz extension and density. Translate so o = 0. Fix R > 0 and b > 0. Take a scalar cutoff χ equal to one on [0,R], decreasing linearly in the logarithm of the radius to zero at R exp(b), and zero thereafter. The map

```math
                x\longmapsto\chi(\|x\|)\delta_x
```

takes values in the free space over the compact intersection of the closed set with the ball of radius R exp(b). It has Lipschitz constant at most 1+1/b. Indeed at radii 0 < s ≤ t, split the difference using the smaller cutoff on the difference of the evaluations. The remaining term has norm at most

```math
                 s\,\frac{\log(t/s)}{b}\le\frac{t-s}{b}.
```

The case s = 0 is immediate. Apply the compact result to the smaller free space and include it back isometrically. For a fixed finite set of evaluations take R large enough to contain their support, compose the operators and divide by 1+1/b. Letting b tend to infinity gives the approximation on this finite set with norm at most λ. As before this gives approximation on compact sets. This proves Theorem 2 and hence Theorem 1. ∎

# References

1. P. Hájek and R. Medina, [arXiv:2112.03095](https://arxiv.org/abs/2112.03095), introduction. For the version of the question used here see [2].

2. [Dimension-free bounded approximation for Euclidean Lipschitz-free spaces](https://github.com/MColbrook/AIM/blob/main/problems/894-dimension-free-bounded-approximation-for-euclidean-lipschitz-free-spaces.md), problem 894 in M. Colbrook's catalogue. The entry includes the Euclidean quantifiers and links to the original sources.

3. F. Talimdjioski, [Lipschitz-free spaces and approximation properties](https://hdl.handle.net/10197/26871), PhD thesis, University College Dublin, 2024, pp. 5–6. The question about constant one for all norms is also [recorded separately](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q2234).

4. G. Lancien and E. Pernecká, [Approximation properties and Schauder decompositions in Lipschitz-free spaces](https://doi.org/10.1016/j.jfa.2013.02.012), Journal of Functional Analysis 264 (2013), 2323–2334.

5. E. Pernecká and R. J. Smith, [The metric approximation property and Lipschitz-free spaces over subsets of ℝᴺ](https://arxiv.org/abs/1501.07036), Journal of Approximation Theory 199 (2015), 29–44.

Wentao Li initiated the investigation. Codex (OpenAI) developed the argument and wrote the manuscript.
