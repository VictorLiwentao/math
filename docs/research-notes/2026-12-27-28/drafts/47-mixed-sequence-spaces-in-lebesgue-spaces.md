# Uniform and coarse embeddings of mixed sequence spaces into Lₚ

**Wentao Li and Codex (OpenAI) · 28 December 2026**

We classify the uniform and coarse embeddings of a mixed sequence space into a single Lebesgue space for all finite Banach exponents. In particular, neither embedding of ℓ₂(ℓ₁) into Lₚ exists when 2 < p < 4. This answers Question 2 of Naor and Schechtman. Two different phenomena determine the classification. On a rectangular sign cube, a single application of noise controls every row gradient at once. For inner exponent above two, smoothing on many copies of a block makes the costs of independent block displacements asymptotically additive. The latter observation also characterizes uniform and coarse embeddability of vector-valued sequence spaces with outer exponent above two.

# 1. The classification

All exponents are finite and at least one. For a Banach space X write ℓᵣ(X) for sequences with finite norm

```math
 \|(x_i)\|_{\ell_r(X)}
    =\left(\sum_i\|x_i\|_X^r\right)^{1/r}.
```

We use Lₚ on the unit interval. The obstructions work for arbitrary Lₚ targets. All scalar estimates are written over the reals. A complex Lₚ embeds real-linearly and isometrically in a real Lₚ by averaging suitably normalized real parts over the circle. Complex source spaces contain their real versions, and the positive constructions below also work for complex scalars.

For a map F define ω(t) as the supremum of image distances for pairs at distance at most t, and ρ(t) as the infimum for pairs at distance at least t. In both questions ω(t) must be finite for finite t. A uniform embedding has ω(t) → 0 at zero and ρ(t) > 0 for every t > 0. A coarse embedding has ρ(t) → ∞ at infinity. On a normed domain subdivision gives ω(t) ≤ (1 + t)ω(1).

**Theorem 1.** Set P = max{2,p}. For ℓᵣ(ℓₛ) the following are equivalent.

1. There is a uniform embedding into Lₚ.

2. There is a coarse embedding into Lₚ.

3. One of the following alternatives holds.

```math
 \boxed{
 \begin{array}{ll}
 1\le s\le2 & r\le sP/2,\\[2pt]
 2<s<\infty & r=s\le p .
 \end{array}}
 \tag{1}
```

In the positive cases one map has both properties.

In particular, ℓ₂(ℓ₁) embeds precisely for p ≥ 4. Naor and Schechtman [1] proved the negative result for p ≤ 2 and constructed the embeddings for p ≥ 4. They asked about the whole intervening interval and raised the general mixed-exponent question. Section 2 gives a direct answer to their Question 2. It can be read independently of the argument for inner exponents above two.

Here is a consequence of the second argument. We use “comparable” to mean bounds in both directions by fixed positive multiples, uniform over all pairs.

**Theorem 2.** Let X be a nonzero separable Banach space, u > 2 and 2 ≤ p < ∞. There is a uniform embedding of ℓᵤ(X) into Lₚ if and only if there is a coarse one. Both conditions are equivalent to the existence of a map J from X to Lₚ satisfying

```math
 \|Jx-Jy\|_p\asymp\|x-y\|_X^{u/p}.
 \tag{2}
```

In particular u ≤ p is necessary. The conclusion concerns all distances in X, even if the hypothesis controls large distances only. As a further application, when s > 2 the only possible positive exponent α for a map ℓₛ → Lₚ, for p ≥ 2, with image distances comparable to the α-th power of source distances is α = s/p. Such a map exists exactly when s ≤ p. Compare the upper bound on the exponent obtained from metric Xₚ inequalities [2].

# 2. One row versus sparse changes

On the cube of n by m sign matrices let x be uniform and let Rᵢ reverse every entry in row i. Independently let ξ have independent sign entries, each equal to minus one with probability 1/(2m). Products of sign matrices in this section are entrywise.

**Lemma 3.** For 2 ≤ p < ∞ and every Lₚ-valued map f on this cube,

```math
 \frac1n\sum_{i=1}^n\mathbb E\|f(R_i x)-f(x)\|_p^p
 \le C_p\left(1+\frac{m^{p/2}}{n}\right)
          \mathbb E\|f(x\xi)-f(x)\|_p^p .
 \tag{3}
```

**Proof.** It suffices to prove the scalar inequality and integrate. For a coordinate a write Dₐg(x) for the difference obtained by reversing that sign. We first record the row estimate

```math
 \mathbb E|g(R_i x)-g(x)|^p
 \le C_p\mathbb E\left(\sum_{a\in i}|D_a g(x)|^2\right)^{p/2}.
 \tag{4}
```

Fix the other rows. Put h = g ∘ Rᵢ − g. The odd power transform Φ(h) = sgn(h)|h|ᵖᐟ² has mean zero by reversal. Apply the variance inequality on the row cube to Φ(h). This inequality follows by expanding in sign monomials, since each nonconstant term is counted at least once by the sum of squared differences divided by four. The estimate

```math
 |\Phi(b)-\Phi(c)|^2
 \le C_p|b-c|^2\big(|b|^{p-2}+|c|^{p-2}\big)
```

and invariance under each flip give

```math
 \mathbb E|h|^p
 \le C_p\mathbb E\left[|h|^{p-2}\sum_{a\in i}|D_a h|^2\right].
```

Hölder and the triangle inequality for the gradient of h give (4), with the case p = 2 immediate.

Now put g(x) = 𝔼 f(xξ) and λ = 1 − 1/m. At fixed x the functions

```math
 \frac{\xi_a-\lambda}{\sqrt{1-\lambda^2}}
```

are orthonormal in the noise variable. Conditioning on one sign gives

```math
 D_a g(x)=\frac{-2\lambda}{1-\lambda^2}
 \mathbb E_\xi[(\xi_a-\lambda)(f(x\xi)-f(x))].
```

Consequently Bessel's inequality gives a bound for all rows together,

```math
 \sum_a|D_a g(x)|^2
 \le 4m\,\mathbb E_\xi|f(x\xi)-f(x)|^2 .
 \tag{5}
```

Summing (4) over the rows costs at most the p/2 power of the full squared gradient because p ≥ 2. Apply (5) and Jensen. The remainder f − g has p-th moment bounded by the noise moment by Jensen, and the same holds after any row reversal. Dividing by n proves (3). □

**The obstruction.** Suppose r > sp/2, with p ≥ 2. Take n equal to the ceiling of m to the power p/2. Apply (3) to f(x) = F(ax), viewing the sign matrix as an element of ℓᵣ(ℓₛ). Each row reversal moves the input by 2am¹ᐟˢ. The sparse move has length

```math
 D=2a\left(\sum_{i=1}^n B_i^{r/s}\right)^{1/r},
 \qquad B_i\sim\operatorname{Bin}(m,1/(2m)).
```

All fixed positive moments of the counts are bounded uniformly in m, by the exponential moment bound. Thus for every fixed b > 0,

```math
 (\mathbb E D^b)^{1/b}\le C_{b,r,s} a n^{1/r}.
 \tag{6}
```

Indeed, take the b/r power of the average of the row terms and use Jensen on the expectation if b ≤ r, or on the row average if b ≥ r.

For a uniform embedding, take a = m⁻¹ᐟˢ. The left side of (3) is at least ρ(2)ᵖ. The right tends to zero by (6), continuity of ω at zero and its linear growth, using for instance the moment 2p. For a coarse embedding, take a = n⁻¹ᐟʳ. The right side stays bounded while the row distance tends to infinity. Both are contradictions.

For r = 2 and s = 1 the two competing lengths, before rescaling, are 2m and a quantity of order at most mᵖᐟ⁴ in every fixed moment. This is the source of the threshold four.

# 3. A smoothing lemma for repeated blocks

Suppose now that s > 2 and p ≥ 2. Fix a finite number b of groups. Group i has m copies of a fixed finite-dimensional real normed space Vᵢ. Give it the ℓₛ sum norm, and combine the b groups by any fixed ℓᵣ norm. Denote the resulting space by Zₘ. A vector v in Vᵢ placed in its j-th copy is written v[i,j]. The following lemma explains why the way increments are grouped becomes invisible in the output.

**Lemma 4.** Let Fₘ from Zₘ into Lₚ have common upper and lower controls ω, ρ as in Section 1. In the uniform case put B = 0. In the coarse case one can take B = 3ω(1). There are maps gₘ, averaging measures μₘ on Zₘ, and numbers

```math
 d_{i,m}(v)^p =
 \frac1m\sum_{j=1}^m\int\|g_m(x+v[i,j])-g_m(x)\|_p^p\,d\mu_m(x)
 \tag{7}
```

with the following properties.

* The supremum in x of the distance from gₘ(x) to Fₘ(x) is at most B + o(1).

* For a fixed finite list of pairs (iₗ,vₗ) take independent uniform indices Jₗ in {1,…,m}, allowing repetitions. Then

```math
 \mathbb E_J\int
 \left\|g_m\left(x+\sum_{\ell=1}^k v_\ell[i_\ell,J_\ell]\right)
             -g_m(x)\right\|_p^p\,d\mu_m(x)
   =\sum_{\ell=1}^k d_{i_\ell,m}(v_\ell)^p+o(1).
 \tag{8}
```

All limits are for fixed groups, vectors and list length. The error in the first assertion is paid at the two endpoints of the entire displacement when (8) is compared to Fₘ.

**Smoothing.** We may suppose the target is a scalar function space Lₚ(Ω) with σ-finite measure. Indeed in the uniform case each image is separable. In the coarse case first replace Fₘ by its values at a countable net, using a Borel choice of a point within distance one. This changes it by at most ω(1) and gives separable range. Countably many scalar functions suffice to obtain a common σ-finite support for these ranges. Write fₘ for the resulting measurable maps. In the coarse case their increments at distance t are bounded by ω(2+t).

Fix Euclidean coordinates on each Vᵢ. Take independent standard Gaussians in all scalar coordinates of Zₘ, forming G, and set

```math
 \sigma=m^{-\gamma},\quad 1/s<\gamma<1/2,\qquad
 g_m(x)=\mathbb E f_m(x+\sigma G).
```

The Zₘ norm of the noise tends to zero in every fixed finite moment. In fact its moment norms are at most a fixed multiple of σm¹ᐟˢ by the estimate for averages used in (6). In the uniform case this proves the first assertion by the modulus bound. For a coarse map use its original values directly in the comparison. The net point chosen near x + σG is at most 1 + ‖σG‖ from x, so linear growth gives the asserted B.

Take μₘ uniform on the Euclidean coordinate cube of radius m in each direction. Translation by a fixed number of fixed block vectors changes this law in total variation by O(1/m), uniformly over the selected copies. We will use this only for integrands whose Ω-integrals are uniformly bounded, or with pointwise-in-x estimates given below. In particular, moving the origin of an increment of fixed size changes its averaged p-th moment by o(1).

We suppress m and use the scalar representative g(x,z), z in Ω. Differentiating the Gaussian convolution and applying Bessel's inequality in the noise variable gives

```math
 \begin{aligned}
 \nabla_x g(x,z)
    &=\sigma^{-1}\mathbb E[G(f(x+\sigma G,z)-f(x,z))],\\
 \sup_x\left(\int_\Omega |\nabla_x g(x,z)|_2^p\,dz\right)^{1/p}
    &\le C/\sigma=o(\sqrt m).
 \end{aligned}
 \tag{9}
```

For the second line use p ≥ 2 and the uniform bound on noise increments. The gradients are classical for almost every z. For example, the linear growth bound in Lₚ gives absolute integrability of the scalar representatives against a wider Gaussian for almost every z, which also justifies differentiation on each compact x-set. All fixed block increments of g have bounded Lₚ norm uniformly in x and m.

**The square average.** Fix i and v. Write vⱼ = v[i,j], Dⱼg(x,z) = g(x+vⱼ,z) − g(x,z), and

```math
 H(x,z)=\left(\frac1m\sum_{j=1}^m |D_jg(x,z)|^2\right)^{1/2}.
```

The main step is

```math
 \int H^p\,d\mu_m\,dz=o(1).
 \tag{10}
```

We have a uniform bound for H in Lₚ(Ω) at each x by the increment bound. The chain rule and (9) give

```math
 |\nabla H|_2\le
 \left(\frac1m\sum_j|\nabla D_jg|_2^2\right)^{1/2},\qquad
 \sup_x\|\ |\nabla H|_2\ \|_{L_p(\Omega)}\le 2C/\sigma
```

where gradients of the norm are taken almost everywhere. Equivalently one may regularize the square root by adding a positive constant inside it and then pass to the limit.

For any scalar field h smooth along the indicated segments, put

```math
 A(h)=\frac1m\sum_j\iint\int_0^1
     |\partial_{v_j}h(x+t v_j,z)|^2\,dt\,d\mu_m(x)\,dz .
```

If the L₂(Ω) norms of its Euclidean gradients are bounded uniformly in x by M, then

```math
 A(h)\le C_v M^2/m .
 \tag{11}
```

Indeed replace the translated averaging cube by the original cube in each summand, at cost at most Oᵥ(M²/m) after averaging, by total variation. On the common cube the sum of the squared directional derivatives is at most |v|₂² times the squared Euclidean gradient because the vectors occupy disjoint blocks. The same proof works for almost everywhere defined gradients with essential bounds.

Apply (11) first to h = Hᵖᐟ². Hölder in Ω and the preceding bounds give M ≤ C′/σ, so A(h) tends to zero. In particular if a segment is bad, meaning that H somewhere along it drops below half its starting value, then

```math
 \frac1m\sum_j\iint_{\mathrm{bad}(j)} H(x,z)^p\,d\mu_m(x)\,dz
 \le (1-2^{-p/2})^{-2} A(H^{p/2})=o(1).
 \tag{12}
```

This follows by integrating the derivative up to the drop and using Cauchy–Schwarz. The locally Lipschitz functions here are absolutely continuous on the segments. For p = 2 one gets (10) directly from (11) for g.

For p > 2 write the integral in (10) as the average over j of the integrals of Hᵖ⁻²|Dⱼg|². The bad segments contribute o(1) by Hölder, (12) and the bounded average p-th moment of Dⱼg. On every good segment,

```math
 H(x,z)^{p-2}|D_jg(x,z)|^2
 \le 2^{p-2}\int_0^1
   H(x+t v_j,z)^{p-2}|\partial_{v_j}g(x+t v_j,z)|^2\,dt .
```

Average as in (11). The sum of the integrands at a common base is bounded by |v|₂² Hᵖ⁻²|∇g|₂². Its integral in Ω is Oᵥ(σ⁻²) uniformly in x by Hölder and (9), which also bounds each translation error after multiplication by Oᵥ(1/m). The result is Oᵥ(1/(mσ²)) = o(1). This proves (10).

The distinction between the two kinds of segments is useful. A derivative bound at the starting point alone need not control a finite jump. On a bad segment the square average itself has to change, and its derivative has the same bound as the one available for g.

**Adding the costs.** Telescope the displacement in (8), writing Aₗ for the scalar increment at step ℓ. The integral of each |Aₗ|ᵖ, including expectation in the indices, is its term in (7) up to o(1) by translation. It suffices to show that all ordered cross terms |Aₗ|ᵖ⁻¹|Aₕ| with ℓ ≠ h have integral o(1). Indeed for fixed k the absolute difference between the p-th power of the absolute value of the sum and the sum of the absolute p-th powers is bounded by a constant times the sum of these cross terms, by isolating a largest summand and using the mean value theorem.

For the earlier of two increments translate the base to its endpoint. The earlier increment is now the negative of a jump in the reverse direction. The later jump starts at this base plus only the intervening increments. The translation costs o(1) since Hölder bounds the Ω-integral of the product uniformly. Conditional on the intervening indices the two tested indices are independent, also when both belong to the same group. Thus the two factors can be averaged separately at fixed x,z.

By Jensen, the index average of the factor bearing exponent p − 1 is bounded in the conjugate space of exponent p/(p − 1). The average of the other factor is bounded by its square average H, now possibly for a reversed vector or at a translated base. Its Lₚ norm tends to zero by (10) and the uniform bound in x. Hölder proves the cross-term claim and (8). □

# 4. The obstruction above two

Take b = N scalar groups, so a single displacement of size a in any group has input norm a. Consider two experiments.

* Choose one group uniformly and make N jumps of size a at independently chosen coordinates of that group.

* Make one jump of size a at a uniformly chosen coordinate in each of the N groups.

In both experiments (8) gives the same p-th moment up to o(1), namely the sum over i of dᵢ,ₘ(a)ᵖ. In the first experiment collisions occur with probability at most N(N − 1)/(2m) and contribute o(1) for fixed N,a. The respective input distances outside collisions are

```math
 D_1=aN^{1/s},\qquad D_2=aN^{1/r}.
```

Taking m to infinity first, the triangle inequality at the endpoints gives

```math
 \rho(\max(D_1,D_2))\le \omega(\min(D_1,D_2))+4B .
 \tag{13}
```

If r ≠ s the ratio of these distances tends to infinity with N. In the uniform case normalize the larger distance to one and use B = 0. In the coarse case normalize the smaller to one. Both conclusions contradict (13).

It remains to require s ≤ p. In one scalar group compare a single jump with k independent jumps of size a. By (8), after passing to the limit in m,

```math
 k^{1/p}(\rho(a)-2B)_+
       \le \omega(ak^{1/s})+2B .
 \tag{14}
```

Choose a with ρ(a) > 2B. Linear growth of ω forces s ≤ p. In the uniform case we also have the opposite comparison

```math
 \rho(ak^{1/s})\le k^{1/p}\omega(a).
```

For a map with image distances comparable to the α-th power these bounds imply α = s/p. Such a map is a uniform embedding whenever α > 0.

# 5. Recovering a power of the metric of a block

We prove Theorem 2. First suppose there is a uniform or coarse embedding of ℓᵤ(X) into Lₚ. Fix a finite subset A of X containing zero. Apply Lemma 4 with s = u and a single group of copies of the real span of A. Choose R with ρ(R) > 2B. Choose a > 0 so small that a‖x − y‖ ≤ R for all x,y in A.

For every nonzero difference v of points of A choose

```math
 k(v)=\left\lceil\left(\frac{R}{a\|v\|}\right)^u\right\rceil .
```

The displacement given by k(v) distinct copies of av has norm in [R,2R]. As in (14), collisions among independent choices have vanishing probability, and (8) gives

```math
 \begin{aligned}
 \rho(R)-2B-o(1)
    &\le k(v)^{1/p}d_{1,m}(av)\\
    &\le \omega(2R)+2B+o(1).
 \end{aligned}
 \tag{15}
```

These finitely many estimates hold simultaneously for large m. They are estimates of distances in a single Lₚ. In fact send x in A to the function

```math
 (z,j)\longmapsto a^{-u/p}
       \big[g_m(z+(ax)[1,j])-g_m(z)\big]
```

on the averaging cube times the uniform index set, with values in the original Lₚ. Translating z by the displacement for y shows that the distance to the image of y differs from the corresponding rescaled d in (15) by o(1) for fixed A and a. Since k(v) is within a factor two of the power inside the ceiling, this proves (2) on A with constants independent of A.

For completeness, pass from finite subsets to a single map without a compactness assumption on the target. Enumerate a dense sequence starting at zero, and use these maps on its first n points. Denote their scalar representatives by hᵢⁿ, using zero outside the first n indices and at the origin. Take positive weights wᵢ with

```math
 \sum_i w_i(1+\|x_i\|^u)<\infty .
```

Put Wₙ = ∑ᵢ wᵢ|hᵢⁿ|ᵖ and push the measure with density Wₙ forward by the map

```math
 z\longmapsto\left(\frac{h_i^n(z)}{W_n(z)^{1/p}}\right)_{i\ge1}
 \ \in\ \prod_{i\ge1}[-w_i^{-1/p},w_i^{-1/p}],
```

taken as zero where Wₙ vanishes. These are measures of bounded mass on a compact metric product. Against the pushed measure the p-th power of a coordinate difference integrates to the original p-th power of the distance. Take a weakly convergent subsequence. Coordinate differences are continuous and bounded for each pair, so the limit realizes (2) on the dense sequence. A finite Borel measure on this compact metric product can be realized, after normalization, as a distribution on the unit interval. Extend by continuity to X.

Conversely, translate J to vanish at zero and apply it in each coordinate. Taking the ℓₚ sum of the target spaces gives an Lₚ, and the resulting distances are comparable to the u/p power of the ℓᵤ(X) distances. This proves both embeddings. Finally a nonconstant map on a line cannot have an upper Hölder exponent greater than one, by subdivision. □

# 6. The embeddings and target exponents below two

We finish the proof of Theorem 1. Recall the following standard constructions from Schoenberg's theory [3].

* For 1 ≤ t ≤ 2 there is a map of Lₜ to Hilbert space taking each distance d to dᵗᐟ².

* On a separable Hilbert space a power dᵝ, with 0 < β ≤ 1, is again a Hilbert distance.

* A separable real Hilbert space embeds linearly and isometrically in every Lₚ by normalized Gaussian linear forms.

For the first assertion at t < 2, use the scalar identity

```math
 |a-b|^t=c_t\int_{\mathbb R}|e^{iua}-e^{iub}|^2
                            |u|^{-1-t}\,du .
```

It follows by scaling, since the integral for unit distance is positive and finite. Integrate in the original variable and subtract the image of zero. At t = 2 use the identity. The same integral with exponent 2β, after Gaussian linear forms and normalization, gives the second assertion for β < 1.

For p < 2 any proposed map into Lₚ therefore gives one of the same kind into Hilbert space. Apply the obstructions already proved with target exponent two. This gives precisely the necessary conditions in (1) for all p.

For sufficiency, if r ≤ s ≤ 2, map each ℓₛ row to Hilbert space with distance power s/2, then apply the Hilbert power r/s. The Hilbert sum over rows realizes the distance power r/2 of the source. Use Gaussian linear forms in the target.

If s ≤ 2 and s < r ≤ sp/2, the row map with distance power s/2 may instead be followed by the Hilbert power 2r/(sp). Embed the resulting Hilbert space into Lₚ and take the ℓₚ sum over rows. The image distance is the r/p power of the original distance. Here p > 2 follows from the inequalities.

Finally, if r = s > 2 and p ≥ s, flatten all coordinates into one ℓₛ sequence. Apply the Hilbert power s/p to each scalar, embed the result into Lₚ, and sum in ℓₚ. All maps used in sums may be chosen to send zero to zero. This also gives the claimed positive snowflake example. □

# References

1. A. Naor and G. Schechtman, [Pythagorean powers of hypercubes](https://doi.org/10.5802/aif.3032), Annales de l’Institut Fourier 66 (2016), 1093–1116. See [Section 3, Proposition 3.1 and Question 2](https://aif.centre-mersenne.org/item/10.5802/aif.3032.pdf).

2. A. Naor, [Discrete Riesz transforms and sharp metric Xₚ inequalities](https://doi.org/10.4007/annals.2016.184.3.9), Annals of Mathematics 184 (2016), 991–1021.

3. I. J. Schoenberg, [Metric spaces and positive definite functions](https://doi.org/10.2307/1989894), Transactions of the American Mathematical Society 44 (1938), 522–536.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proofs and wrote the manuscript.
