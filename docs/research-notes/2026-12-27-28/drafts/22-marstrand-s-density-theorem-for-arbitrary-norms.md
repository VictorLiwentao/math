# Marstrand’s density theorem for arbitrary norms in every dimension

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** In any finite-dimensional real normed space, the existence of a positive finite density almost everywhere forces the density exponent to be an integer. At almost every point at least one tangent measure is flat. The proof constructs a matrix field of trace one on a uniform measure by averaging the first variations of radial potentials. The rows give divergence-free measures. On an invariant k-plane the partial trace is k divided by the density exponent. Passing to a tangent with as many invariant directions as possible forces the two traces to agree. Convexity handles the singularities of an arbitrary norm. A compactness argument gives a density gap uniform over all norms in each fixed dimension.

# 1. Statement and proof strategy

Write B_N(x,r) for the open ball of a norm N on ℝⁿ. All measures below are positive Radon measures. The Euclidean scalar product serves only to write derivatives, projections and matrix entries.

**Theorem 1 (density and integrality).** Let s > 0 and μ ≠ 0. Suppose that

```math
 0<\theta(x)=\lim_{r\downarrow0}
 \frac{\mu(B_N(x,r))}{r^s}<\infty
 \quad\text{for }\mu\text{-almost every }x.
```

Then s is an integer. Moreover, at μ-almost every x there are radii rⱼ decreasing to zero and an s-dimensional linear subspace W such that, with D_{x,r}(y) = (y − x)/r,

```math
 \frac{(D_{x,r_j})_\#\mu}{\theta(x)\,r_j^s}
 \ \longrightarrow\
 \frac{\mathcal H^s\!\restriction W}{\mathcal H^s(W\cap B_N(0,1))}
 \quad\text{vaguely}.
```

Here the Hausdorff measure on the right is Euclidean. Its normalization cancels.

Marstrand proved integrality for Euclidean balls [1]. The arbitrary-norm question is recorded by De Lellis [3, Conjecture 10.9]. Del Nin and Merlo proved the planar case [4]. The argument below works in all finite dimensions and requires no regularity or strict convexity of the unit sphere. The conclusion concerning a flat tangent is existential. Uniqueness of tangents and rectifiability would be further assertions.

**Theorem 2 (uniform density gap).** Fix n and a compact subset J of (0,∞) containing no integers. There exists δ = δ(n,J) > 0 such that for every norm N, every s ∈ J and every μ, at μ-almost every point with positive finite lower s-density,

```math
 \limsup_{r\downarrow0}\frac{\mu(B_N(x,r))}{r^s}
 \ \ge\ (1+\delta)
 \liminf_{r\downarrow0}\frac{\mu(B_N(x,r))}{r^s}.
```

**The main idea.** Call a nonzero measure ν s-uniform if ν(B_N(x,r)) = rˢ for all positive r and every x in its support. It suffices to work with a closed family of uniform measures stable under recentering and rescaling. First minimize the dimension of their spans. Then maximize the dimension k of a subspace W of translation invariance. Both choices are among integers.

The first choice allows us to differentiate a radial potential at centers in the support. Its gradient vanishes. Antisymmetry turns this pointwise identity into a divergence equation for a matrix M satisfying

```math
 \operatorname{tr} M=1,\qquad
 \operatorname{tr}(M P_W)=k/s ,
```

where P_W is orthogonal projection on W. A tangent at a differentiation point of M is invariant along every row of M. By maximality each row must already lie in W. This makes the traces equal and gives s = k.

# 2. Uniform measures and reduction of the ambient dimension

All the uniform measures in this section have 0 in their support. For y in the support and t > 0 write

```math
 \nu_{y,t}=t^{-s}(D_{y,t})_\#\nu .
```

We call a family closed if it is closed for vague convergence in the space of positive Radon measures.

**Proposition 3.** Let 𝒞 be a nonempty closed family of s-uniform measures containing ν_{y,t} whenever it contains ν. Then s is an integer and 𝒞 contains a normalized flat s-dimensional measure.

Uniform mass bounds on bounded sets give sequential compactness. No limit is zero since the mass in each centered ball is fixed. Choose ν ∈ 𝒞 with the smallest possible dimension m of the linear span of its support. Write L for this span. Among measures of minimal span dimension choose one with the largest possible dimension k of a subspace of translation invariance. Denote such a subspace by W. From now on all derivatives and matrix operations take place within L, with N restricted to L.

Every limit of recentered rescalings of ν is supported in L and must span L. In particular this holds for each tangent at every support point. Every such limit also inherits invariance under W. These two facts will be used separately.

**Lemma 4 (convex singularities).** Every finite convex function on L is differentiable ν-almost everywhere.

**Proof.** Suppose the set of points with more than one subgradient has positive measure. Restrict to a compact region where the subgradients are uniformly bounded and two of them can be chosen at distance at least a > 0 on a set of positive measure. These restrictions are measurable by the closed graph of the subdifferential and compactness of bounded closed sets.

For each small ε > 0 take a finite cover of the bounded set of possible subgradients by closed balls of radius ε. There is a positive-measure set E on which every subdifferential meets the same two balls with centers p and q, with |p − q| ≥ a − 2ε. For x,y ∈ E, apply monotonicity to a subgradient near p at x and one near q at y, and then exchange the two balls. This gives

```math
 |(p-q)\cdot(x-y)|\le 2\varepsilon |x-y|.
```

At a ν-density point of E take a limit of the centered rescalings along radii tending to zero. Its support lies in the corresponding closed cone with vertex zero. Indeed the rescaled mass outside the cone on each bounded set tends to zero, by differentiation and the uniform ball bound. This argument uses ordinary Euclidean differentiation, since an enclosing Euclidean ball has ν-mass bounded by a constant times the radius to the power s.

Let ε decrease to zero and pass to a subsequence of the measures and the unit normals (p − q)/|p − q|. The limit measure belongs to 𝒞 and is supported in a proper hyperplane of L. This contradicts the choice of m. A finite convex function is differentiable at every point where its subdifferential is a singleton, proving the lemma. ∎

**Lemma 5 (stationarity).** For any smooth nonnegative φ compactly supported in (1,2), all r > 0 and all x in the support of ν,

```math
 \int \varphi(N(x-y)/r)\,\nabla N(x-y)\,d\nu(y)=0 .
 \tag{1}
```

**Proof.** For fixed x, apply Lemma 4 to y ↦ N(x − y). Thus the gradient in (1) exists for ν-almost all y. It can be set to zero elsewhere. Define

```math
 \psi(t)=\int_t^\infty\varphi(u)\,du,\qquad
 F_r(x)=\int \psi(N(x-y)/r)\,d\nu(y).
```

By uniformity F_r is constant on the support of ν. At every fixed x the integrand is differentiable in the center variable for almost every y, with a common Lipschitz bound and with support locally confined to a bounded set. Dominated convergence of the first-order remainders gives differentiability of F_r at x.

If its gradient were nonzero at a support point, differentiability and constancy on the support would put every tangent there in the kernel hyperplane of the derivative. This again contradicts minimality. Differentiating F_r gives (1). ∎

# 3. The two traces

Fix a nonzero φ as in Lemma 5. Set

```math
 C_s=s\int_0^\infty t^s\varphi(t)\,dt,\qquad
 M_r(x)=\frac1{C_s r^{s+1}}
 \int\varphi(N(z)/r)\,\nabla N(z)\otimes z\,d\nu(y),
 \quad z=x-y .
```

The entries of a ⊗ b are aᵢ bⱼ. Thus each row of the integrand points along z. We do not require symmetry of Mᵣ. The matrices are uniformly bounded on the support by equivalence of norms, boundedness of the gradient and the uniform mass bound.

**Lemma 6.** At every x in the support and every r > 0,

```math
 \operatorname{tr}M_r(x)=1,\qquad
 v^{\mathsf T}M_r(x)v=1/s
 \quad(v\in W,\ |v|=1).
 \tag{2}
```

**Proof.** At differentiability points, ∇N(z) · z = N(z) by homogeneity. The pushforward of ν by y ↦ N(x − y) has density s tˢ⁻¹ on (0,∞). Hence the trace numerator is exactly Cₛ rˢ⁺¹.

For the other identity, use invariance of ν under translation in direction v. The integral of (v · z)ψ(N(z)/r) stays constant as y is translated by hv. Differentiate at h = 0, using the same domination as in Lemma 5. The result is

```math
 \int (v\cdot z)(v\cdot\nabla N(z))\varphi(N(z)/r)\,d\nu(y)
 =r\int\psi(N(z)/r)\,d\nu(y).
```

By radial integration, or directly by Fubini using the ball formula, the right hand side is rˢ⁺¹ times the integral of tˢ φ(t). Dividing proves (2). ∎

Choose a sequence r decreasing to zero along which Mᵣ converges weak-star in L∞(ν) to M. This uses separability of L¹(ν) and the uniform entry bounds. Taking an orthonormal basis of W and using (2) gives

```math
 \operatorname{tr}M(x)=1,\qquad
 \operatorname{tr}(M(x)P_W)=k/s
 \quad\text{for }\nu\text{-almost every }x.
 \tag{3}
```

**Lemma 7.** Every row of Mν is divergence-free in L.

**Proof.** Let A be a compactly supported smooth vector field on L. Multiply (1) by A(x), integrate, and exchange x and y in a second copy. The gradient of the norm is odd wherever defined. Fubini applies by Lemma 4 and the local mass bounds. We obtain

```math
 \iint \varphi(N(z)/r)\,
    \nabla N(z)\cdot(A(x)-A(y))\,d\nu(y)\,d\nu(x)=0 .
```

Replace A(x) − A(y) by DA(x)z. The error is bounded by a constant times r² on the support of the kernel, and the contributing x lie in a fixed bounded set for r ≤ 1. After division by Cₛ rˢ⁺¹ the integrated error is O(r). Hence

```math
 \int M_r:DA\,d\nu=O(r),\qquad
 \int M:DA\,d\nu=0 ,
```

where the colon is entrywise matrix contraction and (DA)ᵢⱼ = ∂ⱼAᵢ. This is the asserted row divergence equation. ∎

**Proof of Proposition 3.** Choose a point x satisfying (3) and the differentiation theorem for each entry of M. Pass to a tangent λ of ν there at scales tⱼ. For any bounded ball, the integral of |M(x + tⱼ z) − M(x)| against the rescaled ν tends to zero on that ball by differentiation and the growth bound. Rescaling Lemma 7 and passing to the limit therefore gives

```math
 \operatorname{div}\big(M(x)\lambda\big)=0 .
```

For each row w of M(x), this means that λ is invariant under translation by all multiples of w. Indeed the integral of a translated smooth compactly supported test function has derivative zero along that line. The measure λ belongs to 𝒞, spans L and remains invariant under W. A row outside W would enlarge the invariant subspace, contradicting maximality of k.

It follows that M(x)P_W = M(x). Equation (3) now reads

```math
                  1=k/s.
```

In particular s = k. To identify ν, disintegrate its translation invariance along W. In the orthogonal splitting of L into W and its orthogonal complement, ν is Lebesgue measure along W times a Radon measure σ on the complement. This follows by applying uniqueness of translation-invariant measure on W to restrictions over bounded Borel subsets of the complement.

For u ∈ supp σ, divide the ball formula centered at u by rᵏ. It gives

```math
 1=\int V((v-u)/r)\,d\sigma(v),\qquad
 V(a)=\mathcal H^k\{w\in W:N(w+a)<1\}.
```

Here V is bounded, nonnegative, compactly supported and V(0) > 0. Letting r decrease to zero gives V(0)σ({u}) = 1. This atom accounts for the entire integral at every radius. Since V is positive near zero, there is no other mass. The support passes through zero, so ν is precisely the normalized flat measure on W. ∎

# 4. From densities to uniform measures

We include the centering argument to specify which tangents occur at the original point. It is the usual stability of tangent families under changes of center [2, 3].

**Lemma 8.** Under the hypotheses of Theorem 1, at almost every x the subsequential vague limits on the left side of Theorem 1 form a nonempty closed family of normalized s-uniform measures stable under all the operations in Proposition 3.

**Proof.** Temporarily use the scaling

```math
 \mu_{x,r}=r^{-s}(D_{x,r})_\#\mu
```

without the density factor. At each point of positive finite density the family at small scales is relatively compact by local mass bounds. Its limit set is closed and nonempty. Each limit τ satisfies

```math
 \tau(B_N(0,t))=\theta(x)t^s\qquad(t>0).
```

For this assertion one can sandwich open and closed balls between slightly larger and smaller radii and use continuity of the proposed mass in t. This also shows the limit charges no centered sphere.

We show that almost surely every translate of a limit to a point of its support is another limit at x. Take a countable base of open sets O in the vague topology of positive measures. For each O and positive integer m put

```math
 A_{O,m}=\{x:\mu_{x,r}\notin O\text{ for all }0<r<1/m\}.
```

These sets are measurable, since positive rational radii suffice by continuity. Discard the null set of points that fail to be density points of any of the countably many sets to which they belong.

Take μ_{x,rⱼ} tending to τ, and y ∈ supp τ. Suppose the translate of τ by −y is missing from the limit family at x. There is a basic neighborhood O of this translate with closure disjoint from that family. By relative compactness x belongs to some A_{O,m}. Since x is a density point of this set, one can choose xⱼ ∈ A_{O,m} with

```math
 (x_j-x)/r_j\longrightarrow y .
```

Indeed every fixed neighborhood of y has positive limiting lower mass, while the rescaled complement of A_{O,m} has vanishing mass on bounded sets. For the latter claim use Euclidean differentiation and the finite upper density. But μ_{xⱼ,rⱼ} then tends to the proposed translate, so eventually belongs to O, a contradiction.

Dilation with the prescribed normalization follows by replacing rⱼ with a fixed positive multiple of rⱼ. The ball formula at the origin thus holds with the same constant at every support point of every limit. Dividing the limits by θ(x) proves the lemma. ∎

Apply Proposition 3 to the family at each such x. This proves Theorem 1.

# 5. A gap independent of the norm

**Proof of Theorem 2.** Suppose the assertion fails. There are norms Nⱼ, exponents sⱼ ∈ J and measures μⱼ with a set of positive measure on which the lower density is positive and finite and the ratio of upper to lower density is less than 1 + 1/j. After a linear change of coordinates, by the ellipsoid theorem we may assume

```math
 |z|/\sqrt n\le N_j(z)\le |z|.
```

Pass to a subsequence so that Nⱼ tends locally uniformly to a norm N and sⱼ tends to s ∈ J.

By restricting to a positive-measure subset Eⱼ, we may arrange constants aⱼ, rⱼ > 0 such that at every x ∈ Eⱼ and every 0 < r < rⱼ,

```math
 a_j r^{s_j}\le \mu_j(B_{N_j}(x,r))
 \le (1+1/j)^4 a_j r^{s_j}.
```

Indeed group the lower densities into multiplicative intervals of ratio 1 + 1/j, allow one factor of slack at each end, and take a common small radius from a countable sequence. Open balls make it enough to test rational radii from below.

For each j take a density point xⱼ ∈ Eⱼ and a subsequential limit at radii decreasing to zero,

```math
 \nu_j=\lim_{i\to\infty}\frac{(D_{x_j,t_{ji}})_\#\mu_j}{a_j t_{ji}^{s_j}},\qquad t_{ji}\downarrow0 .
```

The limit has zero in its support. By the same nearby-center and sandwich arguments as in Lemma 8, now choosing nearby centers in Eⱼ, we have at every y ∈ supp νⱼ

```math
 t^{s_j}\le\nu_j(B_{N_j}(y,t))\le (1+1/j)^4 t^{s_j}
 \quad(t>0).
```

The uniform comparability of the norms and compactness of J give uniform bounds on bounded sets. Take a vague limit ν. Given any point of its support, choose converging support points of the νⱼ. Slight enlargements and contractions of the balls absorb both this motion and the local uniform convergence of the norms. It follows that ν is s-uniform for N, with zero in its support by the centered lower bounds.

The family of all normalized s-uniform measures for N with zero in their support is closed by the same argument and stable under recentering and rescaling. Proposition 3 forces s to be integral, contradicting s ∈ J. ∎

# References

1. J. M. Marstrand. The (φ, s) regular subsets of n-space. Transactions of the American Mathematical Society 113 (1964), 369–392.

2. D. Preiss. Geometry of measures in ℝⁿ. Distribution, rectifiability, and densities. Annals of Mathematics 125 (1987), 537–643.

3. C. De Lellis. [Rectifiable Sets, Densities, and Tangent Measures](https://www.math.ias.edu/delellis/sites/math.ias.edu/delellis/files/Delellis_note136_corrected.pdf). Zürich Lectures in Advanced Mathematics, European Mathematical Society (2008). See Conjecture 10.9.

4. G. Del Nin and A. Merlo. [Marstrand's density theorem for arbitrary norms in the plane](https://arxiv.org/abs/2508.15400). Preprint (2025).

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
