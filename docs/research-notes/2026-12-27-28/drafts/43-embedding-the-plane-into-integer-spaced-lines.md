# The Lipschitz-free space of the plane does not embed into that of the integer lines

**Wentao Li and Codex (OpenAI) · 27 December 2026**

[Kania and Kąkol](https://arxiv.org/abs/2610.36194) proved in October 2026 that the Lipschitz-free space of the Euclidean plane does not embed linearly and isomorphically into the free space of the union of the horizontal lines at integer heights. We prove more generally that the free space of the unit square cannot embed into a direct sum of an L₁ space and a Banach space with the Schur property. The obstruction comes from isometric copies of the free space of the square which tend weakly to zero on every fixed vector.

# 1. A distinction between the plane and parallel lines

All spaces are real. Write ℱ(M) for the Lipschitz-free space of a pointed metric space M. Thus ℱ(M) is the closed linear span of point evaluations δₓ in the dual of the space of Lipschitz functions vanishing at the base point, with its Lipschitz norm. We use the origin as base point. A base-point-preserving Lipschitz map into a Banach space extends uniquely to a bounded linear operator on ℱ(M) of the same norm. Inclusions of pointed subspaces induce linear isometries by the scalar Lipschitz extension theorem.

**Theorem 1.** Put Q = [0,1]². For every measure space and every Banach space S with the Schur property there is no isomorphic linear embedding

```math
 \mathcal F(Q)\longrightarrow L_1(\mu)\oplus_1 S .
```

In particular we recover Kania and Kąkol’s negative answer to the question in Section 3.5 of Aliaga and Medina. The following embedding is impossible.

```math
 \mathcal F(\mathbb R^2)\ \hookrightarrow\
 \mathcal F(\mathbb R\times\mathbb Z).
```

Both metrics in the second assertion are the restrictions of Euclidean distance. The proof uses two well-separated features of the parallel lines. On each unit interval, free-space vectors are described by integration of functions on that interval. The interactions between the intervals can be encoded on the integer grid. On the square, small reflected copies instead allow every finite transportation problem to be repeated in a way that no operator into a Schur space can detect uniformly.

# 2. Reflected copies

**Lemma 2.** There are linear isometries Tₙ of ℱ(Q) into itself such that Tₙv converges weakly to zero for every v in ℱ(Q).

**Proof.** Divide Q into n² equal squares, with centers forming a set Cₙ. Take h = 1/(10n) and put

```math
 T_n\delta_x=\frac{1}{2h n^2}\sum_{c\in C_n}
   \big(\delta_{c+hx}+\delta_{c-hx}-2\delta_c\big).
```

The map of x on the right vanishes at zero and is 1-Lipschitz by the triangle inequality. It therefore defines a linear contraction. To see the reverse inequality let f on Q vanish at zero and be 1-Lipschitz. Prescribe the real function g by

```math
 g(c+hx)=g(c-hx)=h f(x)\quad(c\in C_n,\ x\in Q).
```

This is consistent at each center. Between opposite copies at one center, use the fact that for x,y in the positive quadrant

```math
 \|x-y\|_2\le\|x+y\|_2 .
```

Between distinct centers the distance between the two copies is at least 1/n−2h√2, greater than the maximal difference 2h√2 of assigned values. Thus g extends with Lipschitz constant one to Q. Subtract its value at the origin. Pairing the resulting function with Tₙδₓ gives f(x), so Tₙ is isometric.

Fix a Lipschitz function g on Q and a point x in Q. If cₙ(z) denotes the center of the cell containing z, integration over z gives

```math
 \langle g,T_n\delta_x\rangle
 =\int_Q
 \frac{g(c_n(z)+hx)+g(c_n(z)-hx)-2g(c_n(z))}{2h}\,dz .
```

At almost every interior point z, Rademacher's theorem gives an affine approximation with error of smaller order than the distance to z. All three arguments in the numerator lie within a fixed multiple of h of z. The affine terms cancel exactly, so the integrand tends to zero. It is bounded by Lip(g) times the norm of x. Dominated convergence proves weak convergence on point evaluations. Density and the uniform operator bound finish the proof. ∎

The reflection is essential to this argument. A translation and dilation of a single copy retains its action on linear functions after rescaling. Averaging the two opposite copies removes that action while preserving all the norms.

# 3. Removing the Schur summand

Suppose there were operators U into L₁ and V into S, with constants 0 < a ≤ b such that

```math
 a\|v\|\le \|Uv\|_1+\|Vv\|\le b\|v\|
 \qquad(v\in\mathcal F(Q)).
```

By Lemma 2 and the Schur property, VTₙv tends to zero in norm for each fixed v. On the unit ball of any fixed finite-dimensional subspace E this convergence is uniform, by compactness and the uniform bound b. Thus, for n sufficiently large depending on E,

```math
 \tfrac a2\|v\|\le\|UT_n v\|_1\le b\|v\|\qquad(v\in E).
```

Take E to be the isometric copy of the free space over a square grid of mesh 1/m in Q. Differences of probability measures on this grid have free-space norm equal to their earthmover distance by finite transport duality. The displayed estimate therefore embeds the planar grid earthmover metrics into L₁ with distortion bounded independently of m. This contradicts the theorem of Naor and Schechtman. The target L₁ may be arbitrary, since on any finite-dimensional image simple-function approximation gives an embedding into a finite-dimensional ℓ₁ space with arbitrarily small extra distortion. This proves the first assertion of Theorem 1.

# 4. The decomposition on parallel lines

Let M = ℝ × ℤ, let G = ℤ² and let I be the collection of horizontal unit intervals with endpoints in G. For a point x on an interval with left endpoint u and right endpoint v write x = u+t(v−u), 0 ≤ t ≤ 1. Set

```math
 A\delta_x=(1-t)\delta_u+t\delta_v\in\mathcal F(G),
 \qquad B\delta_x={\bf1}_{[0,t]}-t{\bf1}_{[0,1]}
```

where the second expression is placed in the corresponding summand of

```math
 Y=\left(\bigoplus_{I} L_1[0,1]\right)_{\ell_1}.
```

These definitions agree at endpoints. The first map is 1-Lipschitz along horizontal lines and vertical integer steps at fixed horizontal coordinate, hence at most √2-Lipschitz on M. The second is 2-Lipschitz along each line. Its norm at a point is 2t(1−t) ≤ 1/2, so the estimate also holds between distinct lines. Thus both operators extend boundedly.

For each interval there is a contraction from its L₁ summand to ℱ(M) sending the indicator of [0,t] to δₓ−δᵤ. On step functions this follows by writing them on a disjoint partition and using that the difference of evaluations at the endpoints of each piece has norm equal to its length. Extend by density and sum the operators to obtain R from Y to ℱ(M) of norm at most one. If J denotes the isometric grid inclusion, then

```math
 JA+RB=I_{\mathcal F(M)} .
```

Consequently the pair (B,A) embeds ℱ(M) into Y ⊕₁ ℱ(G). The space Y is an L₁ space.

For completeness, ℱ(G) has the Schur property. Suppose a weakly null sequence has norms bounded below by a positive constant. At each fixed nonzero lattice point the corresponding coefficient tends to zero, by testing with the indicator of that point. We may therefore pass to a subsequence and approximate its terms with errors tending to zero by finitely supported vectors uⱼ on successive annuli about the origin, with the inner radius of each annulus at least four times the preceding outer radius. Indeed first make the finitely many coefficients on the forbidden inner ball small, then approximate by a finite combination and delete the coefficients in that ball. The deletion on a fixed finite set is a bounded operator.

On the support of each uⱼ take the restriction of a norming 1-Lipschitz function vanishing at zero. Combine these functions on the union of the supports and the origin. For two nonzero points in distinct annuli with radii r ≤ R/4, the value difference is at most R+r while the distance is at least R−r. Thus the combined function is at most 5/3-Lipschitz and extends to the full grid. It pairs with every uⱼ to give its norm, contradicting weak convergence. This proves the Schur assertion.

An embedding from the free space of the plane into ℱ(M) would now restrict to ℱ(Q) and, by composition, give the embedding excluded in Section 3. This completes the proof. ∎

# References and attribution

1. [R. J. Aliaga and R. Medina, Lipschitz extension and Lipschitz-free spaces over nets in normed spaces](https://arxiv.org/abs/2601.03131) (2026), Section 3.5. We use the question recorded in [the open problems catalogue, Q2247](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q2247).

2. A. Naor and G. Schechtman, *Planar earthmover is not in L₁*, SIAM Journal on Computing 37 (2007), 804–826. We use only the divergence of the L₁ distortion with the grid size.

3. [R. J. Aliaga, Isomorphisms between Lipschitz and Lipschitz-free spaces](https://arxiv.org/abs/2612.39652) (2026), for background on the isomorphic classification problem.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
