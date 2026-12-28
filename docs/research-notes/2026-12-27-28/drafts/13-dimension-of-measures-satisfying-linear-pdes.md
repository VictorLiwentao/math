# The sharp dimension bound for measures satisfying linear PDE constraints

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** A measure satisfying a linear constant-coefficient partial differential equation has lower Hausdorff dimension at least the least codimension of a linear space on which the principal symbol has a common nonzero kernel vector. This proves the dimension conjecture of Arroyo-Rabasa, De Philippis, Hirsch and Rindler. The main estimate is a local correlation bound for positive measures whose Fourier transforms are supported on algebraic cones. In a sequence violating the estimate, the weak limit of the normalized squared densities has a translation direction in its tangents almost everywhere. Averaging the original measure in that direction permits induction on dimension. A mixed sum over cubes transfers the estimate between the two measures without any assumption that one is absolutely continuous with respect to the other.

# 1. The dimension bound

Let U be open in ℝᵈ and let 𝒜 be a real, linear, constant-coefficient differential operator acting on measures with values in a finite-dimensional Euclidean space V. Its order is m ≥ 1 and its principal symbol is A, with the convention

```math
 \mathcal A=\sum_{|\alpha|\le m} A_\alpha\partial^\alpha,
 \qquad A(\xi)=\sum_{|\alpha|=m} A_\alpha\xi^\alpha .
```

Put

```math
 \begin{aligned}
 k&=\max\{\dim H:H\le\mathbb R^d,\quad
           \exists a\in V\setminus\{0\},\quad
           A(\xi)a=0\ \text{for all }\xi\in H\},\\
 \ell_{\mathcal A}^*&=d-k .
 \end{aligned}
```

Here H ranges over linear subspaces, including the zero space. This is the threshold of [1, equation (1.8)], with the value d in the elliptic case.

**Theorem 1.** If μ is a V-valued Radon measure on U and 𝒜μ = 0 in distributions, then

```math
                 \dim_H\mu\ge\ell_{\mathcal A}^* .
```

Precisely, |μ| is absolutely continuous with respect to Hausdorff t-measure for every 0 ≤ t < d − k. We make no assertion about absolute continuity at the endpoint.

This answers [1, Conjecture 1.6]. The formulation allows arbitrary order, lower-order terms, variable polar vector and arbitrary rank of the principal symbol. In the homogeneous problem the threshold is sharp. If H and a realize the maximum, the measure given by a times Lebesgue measure on the orthogonal complement of H solves the equation. Its Fourier transform is supported on H and is a constant vector times a measure there.

For example, the scalar operator with symbol ξ₁³ + ξ₂³ + ξ₃³ in three variables gives dimension at least two. Its zero set contains lines and no plane. Indeed a plane, after permuting coordinates, would give an identity x³ + y³ + (ax + by)³ = 0, impossible by the pure and mixed coefficients. This example in [1] illustrates the distinction between the maximum dimension of a linear space contained in the characteristic set and the dimension of that set.

## 1.1. The new estimate

For a cube Q let c_Q be its center and h_Q its side length. Use half-open cubes unless otherwise specified. For a positive measure ν write

```math
 W_\nu(Q)=\int\left(1+\frac{|x-c_Q|}{h_Q}\right)^{-M}\,d\nu(x),
 \qquad M>3d+4 .
 \tag{1}
```

Use ℬ_B(Q) for the subdivision of Q into Bᵈ equal cubes, with B a positive power of two or one. The exponent M will be fixed in each dimension. Whenever a finite weighted mass is assumed, the measure is tempered and its Fourier transform is understood distributionally.

**Theorem 2 (local correlation bound).** Let 𝒫 be a compact family, in the coefficient topology, of real homogeneous polynomials of a fixed positive degree in d variables. Assume no zero set contains a linear space of dimension greater than k, where 0 ≤ k ≤ d. For every ε > 0 there is C depending only on the displayed data, M and ε, such that

```math
 \sum_{Q'\in\mathcal B_B(Q)} W_\nu(Q')^2
 \le C B^{-(d-k)+\varepsilon} W_\nu(Q)^2
 \tag{2}
```

whenever ν is positive with finite weighted mass and the support of its Fourier transform lies in the zero set of some P ∈ 𝒫.

In particular, the scalar conclusion only uses support in the cone. Higher normal derivatives of distributions on that cone are allowed.

## 1.2. Why two measures appear

At a typical point of |μ|, rescaling freezes its polar a. Every suitably normalized limit ν of the rescaled total variation then has Fourier support in the zero set of the polynomial |A(ξ)a|². A single finite-scale estimate with enough slack transfers from such limits to all sufficiently small scales about the original point. Thus Theorem 2 implies Theorem 1.

The proof of Theorem 2 is by induction on d. If (2) fails, select scales at which the worst possible squared mass sets a record relative to the desired power. Pass to a limit ν of the measures and a second limit η of their normalized squares after smoothing at the selected scales. The record property gives, for some s < d − k, with an explicit term for mass escaping to infinity,

```math
                    W_\nu(Q)+h_Q^M\gtrsim h_Q^{s/2}\sqrt{\eta(Q)}.
 \tag{3}
```

A Fourier argument gives a translation direction for tangents of η at almost every point. This symmetry can be used even when ν and η are mutually singular. On a cube where η is nearly invariant along v, group its children in thin columns parallel to v. Within a column, η spreads over order B children. For ν we estimate the total weight in each column by averaging along v and using the induction hypothesis in the hyperplane perpendicular to v. Cauchy–Schwarz now gives an upper estimate on

```math
                 \sum_{Q'}W_\nu(Q')\sqrt{\eta(Q')}.
```

Iterating this estimate yields faster decay than (3) permits. The two issues are obtaining a direction near singular points of an algebraic cone and using a different direction in different cubes. We deal with them in Sections 2 and 4–6 respectively.

# 2. A direction in limits of squared functions

Write Dₓ,ᵣ(y) = (y − x)/r. Say a positive Radon measure η has property (T) if at η-almost every x there is a single unit vector v such that for every R > 0, each sequence

```math
                  b_i(D_{x,r_i})_\#\eta,\qquad
                  b_i>0,\quad r_i\downarrow0
```

with uniformly bounded mass on the open ball B(0,R) has all its local vague limits λ there satisfying v · ∇λ = 0 in the ball. Equivalently the limit is invariant under translation along v as long as the translating sets stay inside the ball throughout the motion. This follows by differentiation of translated test functions. The vector can depend on x, and the assertion is local.

We use three elementary facts.

**(i) Change of measure.** If η has (T), every positive measure absolutely continuous with respect to η has (T). At almost every point for the latter measure the relative density is positive and finite. Along the indicated rescalings this also bounds the rescaled η on the ball in question, and differentiation on balls shows that the two rescaled measures differ locally by a constant factor up to an error tending to zero in variation.

**(ii) Countable sums and approximation.** A locally finite countable sum of measures with (T) has (T). Apply differentiation to each summand relative to the sum. At almost every point some summand has strictly positive density, and the preceding comparison works there. Consequently finite measures with (T) are closed under total variation convergence. The limit is absolutely continuous with respect to a summable positive combination of the approximants.

**(iii) Divergence.** Suppose J is a vector Radon measure with distributional divergence a locally finite signed measure, and one coordinate Jᵢ is η. Then η has (T). Indeed differentiate all components and the total variation of the divergence with respect to η. At almost every x the rescalings of J along a sequence converging for η to λ converge to wλ, where w = dJ/dη at x and wᵢ = 1. Singular parts disappear by differentiation. The divergence of the rescaled vector measure has an extra factor r and hence converges to zero. Thus w · ∇λ = 0. Testing against translates of a smooth compactly supported function gives translation invariance in direction w.

The following lemma does not require homogeneity of the polynomial.

**Lemma 3 (algebraic frequency sets).** Let fⱼ be bounded in L²(ℝᵈ) and let Pⱼ be nonzero real polynomials of degrees bounded by m₀. Suppose the Fourier transform of fⱼ is supported within a fixed finite distance H of the real zero set of Pⱼ. Every vague limit of |fⱼ|² dx has (T).

**Proof.** Use induction on m₀. A nonzero constant polynomial has empty zero set, giving the base case. Pass to a subsequence on which the indicated vague limit exists. Let Sⱼ be the union of the real zero sets of all nonconstant derivatives of Pⱼ of positive order. Empty unions are allowed, with distance to them infinite.

**Step 1. Frequencies far from Sⱼ.** First suppose throughout the Fourier support that the distance to Sⱼ tends uniformly to infinity. We explain the limiting behavior of Pⱼ on every bounded window about such frequencies. For any choice of frequencies ξⱼ in the support, normalize the polynomial in u

```math
                 P_j(\xi_j+u)
```

by the Euclidean norm of its coefficient vector. Pass to a convergent subsequence of the normalized polynomials. Its limit Q is nonzero. Since there is a root within H of ξⱼ, Q has a root and is nonconstant. If Q has degree b ≥ 2, a derivative of order b − 1 is nonconstant affine. The corresponding derivatives of the normalized polynomials then take opposite signs at two fixed points for all large j. A zero between those points contradicts the distance to Sⱼ. Thus Q is affine with nonzero gradient.

Split the Fourier support into at most d measurable pieces. In piece i the absolute value of ∂ᵢPⱼ is largest among the first partials, resolving ties by the least index. For large j the gradient cannot vanish on the support by the preceding compactness argument. On piece i set

```math
       B_j(\xi)=\frac{\nabla P_j(\xi)}{\partial_i P_j(\xi)},
       \qquad q_j(\xi)=\frac{P_j(\xi)}{\partial_i P_j(\xi)}.
```

These multipliers are bounded uniformly along the sequence, with (Bⱼ)ᵢ = 1. Moreover, for each fixed R,

```math
 \sup_{\substack{\xi,\xi-h\text{ in piece }i\\ |h|\le R}}
 |B_j(\xi)\cdot h-q_j(\xi)+q_j(\xi-h)|\longrightarrow0 .
 \tag{4}
```

For both assertions one may argue by contradiction, extracting normalized translates as above and a converging subsequence of bounded h. For the affine limit the selected partial is nonzero, constant on the window, and (4) is exact.

Let uⱼ be the inverse Fourier transform of the restriction to piece i, and use the Fourier convention with phase −ix · ξ. Define the complex vector density

```math
                    J_j=\overline{u_j}\,B_j(D)u_j ,
```

where the multiplier is applied only on the piece. The densities are bounded in L¹ and their ith coordinate is |uⱼ|². We claim that

```math
 \operatorname{div}J_j
 - i_{\mathbb C}\big(
 \overline{u_j}\,q_j(D)u_j-u_j\overline{q_j(D)u_j}\big)
                      \longrightarrow0
 \quad\text{in distributions},
 \tag{5}
```

where i with subscript ℂ denotes the imaginary unit. Indeed the Fourier transform of the difference at h is, up to a fixed factor, the integral of

```math
 \big(B_j(\xi)\cdot h-q_j(\xi)+q_j(\xi-h)\big)
 \widehat u_j(\xi)\overline{\widehat u_j(\xi-h)} .
```

By (4) and Cauchy–Schwarz this tends to zero at every h and is bounded by a constant times 1 + |h|. Integration against a Schwartz function proves (5).

The product term in (5) is bounded in L¹. Extracting vague limits gives a vector measure, on taking real parts, whose divergence is a measure and whose coordinate indexed by i is the limit of |uⱼ|² dx. Fact (iii) proves (T) for each such limit. The square of the sum of the pieces is bounded by d times the sum of the squares of their moduli. Facts (i) and (ii) prove the claim for the far frequencies.

**Step 2. Removing the distance hypothesis.** Push the finite frequency measures |f̂ⱼ|² dξ forward by distance to Sⱼ and extract a limit on the compact interval [0,∞]. Given ε > 0 choose a large finite continuity point R such that the limiting mass strictly between R and infinity, excluding infinity, is below ε². Taking continuity points tending to infinity sufficiently slowly yields Rⱼ tending to infinity with

```math
       \limsup_j\int_{R<\operatorname{dist}(\xi,S_j)<R_j}
                     |\widehat f_j(\xi)|^2\,d\xi\le\varepsilon^2 .
```

This follows by first using each fixed upper continuity point and then taking a diagonal sequence.

Discard the indicated frequencies. Split those at distance at most R according to one derivative whose zero set is within R, in a fixed order. There are a bounded number of pieces and the induction hypothesis applies to each. For indices where that derivative is absent use the zero function with a nonzero constant polynomial. Frequencies at distance at least Rⱼ obey Step 1. Extract simultaneous limits of the squared functions in the pieces and of the squared modulus of their sum. By pointwise domination and facts (i) and (ii), this last limit has (T).

Plancherel and Cauchy–Schwarz bound the L¹ error between the original squared modulus and the squared modulus of the retained sum by O(ε) in the limit superior. Thus the original vague limit is within O(ε) in total variation of a measure with (T). Letting ε tend to zero and applying fact (ii) completes the induction. ∎

# 3. Weighted masses and subdivision

We collect estimates that will also handle loss of mass at infinity in the limiting arguments. The constants below may depend on d and M. Unless specified otherwise cubes in a subdivision are parallel to their parent.

For a cube Q, a subdivision factor B and a positive ν one has

```math
 \begin{aligned}
 \sum_{C\in\mathcal B_B(Q)} W_\nu(C)&\le C_0 W_\nu(Q),\\
 \sum_{C\in\mathcal B_B(Q)} W_\nu(C)^2
 &\le C_0\left(\sum_F \nu(F)^2+
                B^{d-2M}W_\nu(Q)^2\right).
 \end{aligned}
 \tag{6}
```

In the second line F runs over the grid of side h_Q/B inside the concentric triple 3Q. To see this, translate and dilate to the unit cube Q₀ centered at zero. Outside 3Q₀ each child weight kernel is bounded by a constant times B⁻ᴹ times the parent kernel. Inside 3Q₀ the vector of weights is bounded by discrete convolution of the vector of cell masses with a constant times the summable kernel (1 + |j|)⁻ᴹ on ℤᵈ. The sum and squared sum estimates follow from the ℓ¹ and ℓ² convolution inequalities and the positive lower bound of the parent kernel on 3Q₀.

When W measured at Q₀ is bounded by one, subsequential vague limits exist by local compactness. We use the following explicit tail estimate. If νⱼ tends vaguely to ν and the masses at Q₀ are at most one, then for every fixed cube C,

```math
         W_\nu(Q_0)\le1,\qquad
         \limsup_j W_{\nu_j}(C)\le W_\nu(C)+h_C^M .
 \tag{7}
```

The ratio of the two weight kernels tends to h_Cᴹ at infinity. Cutting off on a large ball proves (7). This convergence of the measures also holds on Schwartz tests by rapid decay. In particular, if Pⱼ tends to P in the compact family and the Fourier support of each νⱼ is in the zero set of Pⱼ, the limit has Fourier support in the zero set of P. Any compact test supported off that set eventually misses the zero sets of Pⱼ.

Let Eⱼ be the supremum of the left side of (2) on Q₀ with B = 2ʲ over admissible ν with W at Q₀ equal to one. Here and below the admissible class consists of the positive measures in Theorem 2 for the whole family. Homogeneity of the cones makes this the same normalized supremum on any translated and dilated cube with the same orientation. In particular the estimate on each child can be iterated. We take the standard coordinate orientation for now. Rotated cubes can be included by adjoining all orthogonal changes of coordinates to the compact family, which preserves the hypotheses.

We have E₀ = 1 and Eⱼ ≤ C₀² by (6). The case k = d of Theorem 2 follows at once. We prove the other cases by induction on d. In dimension zero the only required bound is the trivial constant estimate on a point. In the rest of the proof put

```math
                          p=d-k>0.
```

# 4. Averaging along a direction

Assume Theorem 2 in dimension d − 1, allowing the exponent M − 1 in (1). The choice of M ensures this exponent remains in the permitted range. We first give a bound uniform over directions.

**Lemma 4.** For every δ > 0, if ν is admissible and invariant along a unit vector v, then

```math
              \sum_{C\in\mathcal B_B(Q_0)} W_\nu(C)^2
                 \lesssim_\delta B^{-p+\delta} W_\nu(Q_0)^2.
 \tag{8}
```

**Proof.** Write ν as the product of line measure along v and a positive measure σ in its orthogonal complement. This follows from uniqueness of translation-invariant measure on the line, applied over bounded transverse sets. The Fourier transform is the product of a point mass at zero in the line frequency with the Fourier transform of σ, up to normalization. Thus σ has Fourier support in the restriction of the cone to the orthogonal complement.

These restricted polynomials in orthonormal coordinates constitute a compact family. Their zero sets contain no space of dimension greater than k. If k = d − 1 we just use (6) in the transverse space, including the case of identically vanishing restrictions.

Integrating the kernel in (1) along the line gives, for h = h_C and π the orthogonal projection,

```math
                W_\nu(C)\asymp h\int
                  (1+|z-\pi c_C|/h)^{-(M-1)}\,d\sigma(z).
```

Group the projected centers into a grid of side 1/B. At most O(B) centers fall in any one transverse cell, since the original centers are 1/B-separated in a bounded cube. The weight at any of the projected centers is comparable to the transverse weight at its cell center. Cover the projected unit cube by boundedly many unit grid cubes. Applying the lower-dimensional estimate to their subdivisions gives the factor

```math
                B\,B^{-2}\,B^{-(d-1-k)+\delta}=B^{-p+\delta}.
```

The finitely many transverse parent weights are bounded by a constant times W at Q₀. This proves (8), with the point case read directly. ∎

**Lemma 5.** The same estimate (8), with a possibly different constant depending on δ, holds for the measures

```math
              \widetilde\nu_v=\int_{\mathbb R}
                    (\tau_{tv})_\#\nu\,\tfrac12 e^{-|t|}\,dt ,
 \tag{9}
```

where τ denotes translation. On the right of (8) one may use the original W at Q₀.

**Proof.** The measure in (9) is admissible. Its Fourier transform is multiplied by a smooth multiplier, or one can simply test the translates against Schwartz functions with Fourier supports away from the cone. The exponential tail gives

```math
           W_{\widetilde\nu_v}(Q_0)\lesssim W_\nu(Q_0),\qquad
           |\partial_v\widetilde\nu_v|\le\widetilde\nu_v .
 \tag{10}
```

The second inequality is an inequality of measures and follows by differentiating the line kernel. The first uses the bound (1 + |t|)ᴹ for the change in the weight under translation.

Fix a sufficiently large dyadic integer b. By Lemma 4 with loss δ/4 and (7), every admissible measure λ with W at Q₀ equal to one and with |∂ᵥλ| ≤ κλ for some unit v satisfies

```math
                      \sum_{C\in\mathcal B_b(Q_0)} W_\lambda(C)^2
                             \le b^{-p+\delta/2}
 \tag{11}
```

provided κ is sufficiently small. Indeed, if this fails along κ tending to zero, extract limits of λ, the unit vectors and the polynomials. The limit measure is invariant along the limiting direction, by testing the derivative bound on compact sets. The limit superior in (11) is then at most

```math
                          2 C_{\delta/4} b^{-p+\delta/4}
                              +2 b^{d-2M},
```

strictly smaller than the proposed bound by the initial choice of b.

After rescaling a cube of side h to unit size the derivative bound in (10) has constant h. Thus (11) applies in all sufficiently small cubes, uniformly. Use (6) for the finitely many initial dyadic steps, then iterate (11) in blocks of factor b and use (6) once for the remaining factor less than b. This gives (8) with the allowed loss δ and proves Lemma 5. ∎

For a cube Q of side h, choose a unit v and a grid of side h/B in its orthogonal complement, using any fixed orthonormal frame there. Group the children C by the transverse grid cell containing the projection of c_C. Call the resulting groups columns, indexed by a. Use a single column in dimension one.

**Lemma 6 (column bound).** With these conventions,

```math
 \sum_a\left(\sum_{C\text{ in }a} W_\nu(C)\right)^2
         \lesssim_\delta B^{1-p+\delta} W_\nu(Q)^2 .
 \tag{12}
```

This bound holds for every admissible ν and is uniform in the chosen direction and grid.

**Proof.** Work at unit scale with Q = Q₀. For each nonempty column take a point z in its transverse grid cell, in the orthogonal complement. Consider the B points z + (j/B)v with 0 ≤ j < B. These points lie in a bounded region. Use the transverse cell centers for z, so all the chosen points over all columns form a separated grid of mesh 1/B. For each such point y let F_y be a cube of side 1/B centered there.

For every y in the list for a fixed column,

```math
             \sum_{C\text{ in }a} W_\nu(C)
                   \lesssim B\, W_{\widetilde\nu_v}(F_y).
 \tag{13}
```

Indeed for each C the vector y − c_C differs by O(1/B) from t_C v for a bounded t_C. For |t − t_C| ≤ 1/B the kernel at y evaluated at x + tv is at least a fixed multiple of the kernel at c_C evaluated at x. The intervals about the t_C have bounded overlap by separation of the child centers and the transverse width of the column. Integrating and using the exponential kernel on this bounded range proves (13).

Square and average (13) over the B choices, and sum over a. The result is bounded by a constant times B times the sum of the squared weights of the F_y for the averaged measure. Snap their centers to the nearest cells of the ordinary grid of side 1/B. The weights change by a bounded factor and the multiplicities are bounded by separation. Apply Lemma 5 in boundedly many translated unit cubes, whose original parent weights are comparable to the one at Q₀. This gives (12). ∎

We will also use the bounds on any cube Q of side h ≤ 1 for the augmented weights

```math
                            V(Q)=W_\nu(Q)+h^M .
 \tag{14}
```

Both the first inequality of (6) and (12) hold with V in place of W. For the extra term in (12) there are O(Bᵈ⁻¹) columns of at most O(B) children each, giving a squared sum of order at most Bᵈ⁺¹⁻²ᴹ h²ᴹ, which suffices. This small addition accounts for the possible tail in (7).

# 5. Detecting a direction in finite subdivisions

Fix a finite positive measure η with property (T). Take a dyadic integer B ≥ 2 and a number D > 1. A cube Q of positive η-mass is good if for some choice of direction and transverse grid the columns of its B-subdivision satisfy

```math
                  \sum_a\max_{C\text{ in }a}\eta(C)
                        \le \frac{C_d D}{B}\eta(Q).
 \tag{15}
```

The constant C_d will be fixed below. The maximum is over nonempty columns and the cubes are half-open.

**Lemma 7.** For η-almost every x, all sufficiently small cubes Q containing x with positive η-mass and

```math
                       \eta(KQ)\le D\eta(Q)
 \tag{16}
```

are good. Here K = 20(d + 1), and KQ is the concentric open dilate.

**Proof.** Fix a point of property (T) with direction v. Suppose there is a sequence of counterexamples with side lengths tending to zero. Translate each cube center to zero, dilate to unit size and divide by η(Q). The images of x lie in the closed unit cube. Pass to a subsequence on which they converge. If instead we center at x, the rescalings have mass at most D on the ball of radius K/3 by (16). Take a local vague limit there. By (T) its directional derivative along v vanishes. Translating back by the converging offsets gives a local limit λ in the cube-centered coordinates on the ball of radius K/4 with the same property and mass at most D. The closed children of Q₀ are compactly contained in this region. In each column pick one whose λ-mass on its closure is largest. Translate its closure 0, 2√d/B, 4√d/B, … units along v, stopping after a total displacement of at most one. The translates in that column are disjoint and each has the same mass as the original. There are at least B/(2√d) translates. The overlap over columns is bounded by a constant depending only on d, since the transverse projection of each closed child stays within √d/B of the cell of its projected center. The total λ-mass of the region is at most D. This proves the bound C_d D/(2B) for the sum of the maxima on the closed children, for a sufficiently large C_d.

Use the same direction and grid relative to the centered unit cubes throughout. The upper bound on closed sets gives (15) for the sequence eventually, a contradiction. ∎

# 6. Contradiction at a record scale

**Proof of Theorem 2.** Suppose (2) fails. If necessary enlarge the family by rotations as in Section 3. There is 0 < s < p for which 2ˢʲ Eⱼ is unbounded. Take increasing record indices j tending to infinity, so

```math
                      E_{j-i}/E_j\le 2^{si}
                       \qquad(0\le i\le j).
 \tag{17}
```

At each such j choose an admissible positive νⱼ with weight one at Q₀ and squared sum at least Eⱼ/2. Pass to a subsequence with vague limit ν and converging polynomials. The limit is admissible by (7), allowing the zero measure.

**Constructing the second measure.** Let φ be a nonnegative smooth compactly supported function at least one on the ball of radius 2√d. Let χ be a Schwartz function with compact Fourier support and modulus bounded below by one on the closed triple of Q₀. Such functions are obtained by dilating an inverse transform nonzero at zero. With r = 2⁻ʲ set

```math
       \varphi_r(z)=r^{-d}\varphi(z/r),\qquad
       f_j=\frac{\chi\,(\varphi_r*\nu_j)}{\sqrt{r^{-d}E_j}}.
 \tag{18}
```

For a cube Q of side h = 2⁻ⁱ, 0 ≤ i ≤ j, we have

```math
 \begin{aligned}
 \int_Q|\varphi_r*\nu_j|^2\,dx
 &\lesssim r^{-d}
         \sum_{C\in\mathcal B_{h/r}(Q)}W_{\nu_j}(C)^2\\
 &\le r^{-d} E_{j-i} W_{\nu_j}(Q)^2 .
 \end{aligned}
 \tag{19}
```

The first line uses the pointwise bound by a constant times r⁻ᵈ W on the cell of side r containing the point. The second line uses translation and dilation. On translated unit cubes the parent weight grows at most as (1 + |c_Q|)ᴹ. Thus rapid decay of χ gives a uniform L² bound for the fⱼ on all of ℝᵈ.

On a grid cube F of side r inside 3Q₀ the convolution is at least r⁻ᵈ νⱼ(F) throughout F. The second estimate in (6) and the lower bound Eⱼ/2 for the chosen squared sum give

```math
           \int_{3Q_0}|f_j|^2\,dx
              \gtrsim \frac{\sum_F\nu_j(F)^2}{E_j}
              \gtrsim 1
```

for large record indices. Indeed r²ᴹ⁻ᵈ is negligible compared to Eⱼ by the record choice. Consequently along a subsequence

```math
                            |f_j|^2\,dx\longrightarrow\eta
```

vaguely for a nonzero finite measure η. The Fourier support in (18) lies within a fixed distance of the zero set of the corresponding polynomial. Convolution with φᵣ does not enlarge it, and multiplication by χ enlarges it only by a bounded set. Lemma 3 therefore gives property (T).

Combining (17)–(19) and (7) shows for every dyadic side h ≤ 1 and every cube Q of that side that

```math
                    \eta(Q)\lesssim h^{-s} V(Q)^2,
                    \qquad V(Q)=W_\nu(Q)+h^M .
 \tag{20}
```

For boundary mass, cover the closed cube by interiors of a bounded number of translates of the same size. Apply the lower semicontinuity inequality for mass of open sets, using the bounds on those translates. The translated weights are bounded by a constant times V(Q).

**The mixed sum.** Define

```math
                           T(Q)=V(Q)\sqrt{\eta(Q)} .
```

For any cube of side at most one, (6) and (14) give

```math
                \sum_{C\in\mathcal B_B(Q)}T(C)\le C_1 T(Q).
 \tag{21}
```

For a good cube, use the columns witnessing (15) and apply Cauchy–Schwarz across columns. By Lemma 6 and (14),

```math
 \begin{aligned}
 \sum_C T(C)
 &\le
 \left(\sum_a\Big(\sum_{C\text{ in }a} V(C)\Big)^2\right)^{1/2}
 \left(\sum_a\max_{C\text{ in }a}\eta(C)\right)^{1/2}\\
 &\le C_\delta\sqrt D\, B^{-(p-\delta)/2} T(Q).
 \end{aligned}
 \tag{22}
```

It is important here that the averaged measure in Section 4 is only used to estimate columns. The measure ν in T(Q) stays the same through all generations, including when the direction changes.

**Iteration on many good cubes.** Choose small δ, τ > 0 such that

```math
                            (p-\delta)(1-\tau)>s .
```

Fix a unit cube Q* with η(Q*) > 0. At each level of its B-adic subdivision the sum of η(Q) over the cubes failing (16) is at most C(K,d)η(ℝᵈ)/D, since the enlarged cubes have bounded overlap. Choose D so large that this is less than τη(Q*)/4. Next choose the dyadic B so large that, with

```math
                 q=C_\delta\sqrt D\,B^{-(p-\delta)/2},
```

we have q < 1 and

```math
                       2\max(1,C_1)\,q^{1-\tau}<B^{-s/2}.
 \tag{23}
```

By Lemma 7, for these fixed choices the mass of cubes satisfying (16) but failing (15) tends to zero with the level, by dominated convergence. Cubes of zero mass can be ignored. Thus for every sufficiently large n, a union of level-n cells of mass at least η(Q*)/2 has at most τn bad ancestors among its first n levels. Indeed the integrated number of bad levels is at most τη(Q*)n/2 and we apply Markov's inequality.

Sum T over these selected cells. For any prescribed good and bad pattern of length n, (21) and (22) bound the sum over that pattern by the product of the corresponding n factors times T(Q*), by successive summation. There are at most 2ⁿ patterns. Thus the selected sum is at most

```math
                      \big(2\max(1,C_1)q^{1-\tau}\big)^n T(Q^*).
```

On the other hand (20) gives T(C) bounded below by a fixed positive multiple of B⁻ⁿˢ⁄² η(C) at level n. The selected sum is therefore at least a constant times B⁻ⁿˢ⁄² η(Q*). This contradicts (23), proving Theorem 2. ∎

# 7. Passing to a vector measure

**Proof of Theorem 1.** We can assume p = d − k > 0. On a relatively compact open subset of U let λ be the restriction of |μ| to this subset, extended by zero. Write a(x) for the polar of μ. At λ-almost every interior point x the polar has norm one and is a differentiation value relative to λ.

Consider any sequence of cubes Qᵢ containing such a point in the support of λ, with sides hᵢ decreasing to zero. Normalize the rescalings about their centers by the positive parent weights,

```math
             \lambda_i=
                \frac{(D_{c_{Q_i},h_i})_\#\lambda}{W_\lambda(Q_i)} .
```

Their weights at Q₀ are one. Extract a vague limit ν. The corresponding vector measures, formed from the restricted μ with exactly the same normalizations, converge to a(x)ν. Indeed on a fixed rescaled ball the error is bounded by

```math
             \frac{1}{W_\lambda(Q_i)}
             \int_{B(x,C h_i)}|a(y)-a(x)|\,d\lambda(y)=o(1).
```

For fixed C the denominator controls the mass in this ball by (1), up to a constant. No doubling hypothesis is needed.

The rescaled vector measures solve the rescaled equation on every fixed bounded open set eventually. The original restriction is immaterial there because x is interior. After multiplying by hᵢᵐ, a term of order j < m has coefficient hᵢᵐ⁻ʲ, so passing to the limit gives

```math
                  \sum_{|\alpha|=m}
                   A_\alpha a(x)\partial^\alpha\nu=0 .
```

The measure ν is tempered by (7). Taking Fourier transforms gives support in the zero set of Pₐ(ξ) = |A(ξ)a|² with a = a(x). These polynomials for |a| = 1 form a compact family of the required kind, by the definition of k.

Fix 0 < t < t′ < p. For all sufficiently large fixed dyadic B we have, at λ-almost every x and for every sufficiently small cube Q containing x,

```math
           \sum_{C\in\mathcal B_B(Q)}W_\lambda(C)^2
                       \le B^{-t'} W_\lambda(Q)^2 .
 \tag{24}
```

Otherwise take a violating sequence as above. With ε chosen so that p − ε > t′, Theorem 2 and (7) bound the limit superior of the normalized left hand side by

```math
                          2 C_\varepsilon B^{-p+\varepsilon}
                               +2 B^{d-2M}< B^{-t'}
```

for the chosen large B, giving a contradiction.

For completeness fix a unit cube and use its B-adic subdivision. Let Eₙ be the set of points where (24) holds on all cells along the point's branch from level n onward. These measurable sets cover almost all the mass in the unit cube. Summing over the cells meeting Eₙ and iterating (24) gives for j ≥ n

```math
       \sum_{C\text{ at level }j}
                   \lambda(C\cap E_n)^2 \le C_n B^{-jt'} .
```

Here λ(C) is at most a dimensional constant depending also on M times its weight. At level j, pairs at distance at most B⁻ʲ belong to cells with a bounded number of possible relative offsets. The inequality 2ab ≤ a² + b² bounds their product mass for the restriction to Eₙ by a constant times the last display. Summing these estimates against Bʲᵗ shows that the restriction has finite t-energy.

In particular its t-potential is finite almost everywhere. On the sets where that potential is bounded by an integer L, the mass of a ball of radius r centered there is at most Lrᵗ. Covering by balls gives absolute continuity with respect to Hausdorff t-measure. Countably many Eₙ, unit cubes and relatively compact open subsets exhaust the assertion. Since t < p was arbitrary, Theorem 1 follows. ∎

# 8. Relation to earlier bounds

Arroyo-Rabasa, De Philippis, Hirsch and Rindler [1] identified the subspace threshold and proved it in particular for first-order systems and scalar operators of order two. The literature also includes results on Alberti representations and PDE constraints [2] and scale-invariant estimates on thin sets for first-order systems [3]. The proof here uses no constant-rank or ellipticity assumption. The loss in the scalar estimate (2) is compatible with the dimension assertion, which takes a supremum over exponents. Removing the loss or obtaining endpoint absolute continuity for the vector problem would require additional estimates.

# References

1. A. Arroyo-Rabasa, G. De Philippis, J. Hirsch and F. Rindler. [Dimensional estimates and rectifiability for measures satisfying linear PDE constraints](https://doi.org/10.1007/s00039-019-00497-1). Geometric and Functional Analysis 29 (2019), 639–658. [Preprint](https://arxiv.org/abs/1811.01847v2). See equation (1.8) and Conjecture 1.6.

2. D. Bate and S. Weigt. [Alberti representations, rectifiability of metric spaces and higher integrability of measures satisfying a PDE](https://arxiv.org/abs/2501.02948). See Theorem 2.7 and Corollary 2.9.

3. G. De Philippis, L. Gennaioli, A. Pigati and F. Rindler. [Scale-invariant bounds on thin sets for measures satisfying a first-order PDE and the anisotropic Michael–Simon inequality](https://arxiv.org/abs/2609.34573). See Theorem 1.3.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
