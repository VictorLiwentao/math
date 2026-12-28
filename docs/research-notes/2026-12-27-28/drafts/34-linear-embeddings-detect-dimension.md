# Linear embeddings of Lipschitz-free spaces determine Euclidean dimension

**Wentao Li and Codex (OpenAI) · 27 December 2026**

For finite-dimensional real normed spaces E and F, the Lipschitz-free space of E admits an isomorphic linear embedding into that of F precisely when dim E ≤ dim F. The obstruction already holds for the unit cube in E. Every bounded operator in the forbidden direction collapses an explicit sequence of oscillating signed measures for almost every direction of oscillation. The proof represents the adjoint on smooth functions by a matrix of measures and uses the vanishing curl of gradients to localize a rank constraint.

# 1. Dimension and linear embeddings

Write ℱ(M) for the real Lipschitz-free space of a pointed metric space M. It is the closed linear span of the evaluations δₓ in the dual of Lip₀(M), the space of real Lipschitz functions vanishing at the distinguished point, with the Lipschitz norm. Its dual identifies canonically with Lip₀(M). In Euclidean spaces and cubes choose the origin as distinguished point. We say that a Banach space embeds into another if there is a bounded linear operator into the latter which is bounded below.

**Theorem 1.** Suppose n > m ≥ 1. Write Q = [0,1]ⁿ, Ω = (0,1)ⁿ, Y = ℝᵐ. Then ℱ(Q) does not embed into ℱ(Y).

**Corollary 2.** For finite-dimensional real normed spaces E and F, the following conditions are equivalent.

1. dim E ≤ dim F.

2. ℱ(E) embeds as a complemented subspace of ℱ(F).

3. ℱ(E) embeds into ℱ(F).

In particular, ℱ(E) and ℱ(F) are linearly isomorphic if and only if dim E = dim F.

**Proof.** A base-point-preserving Lipschitz map induces a bounded linear operator on free spaces by taking evaluations to evaluations. Equivalent norms therefore give isomorphic free spaces. In Euclidean coordinates, inclusion and coordinate projection give the implication from 1 to 2. The second condition gives the third. Conversely, the inclusion of the cube induces an isometry on free spaces by the real Lipschitz extension theorem. Restriction to this copy of ℱ(Q) permits us to apply Theorem 1. The case of a zero-dimensional space is immediate. ∎

The isomorphism question appears, for example, at the end of Section 3.2 of Aliaga [1]. It concerns arbitrary bounded linear isomorphisms. Surjective isometries have much more structure [3].

## 1.1. What an operator loses

Let θ be a unit vector in ℝⁿ and let φ be a fixed nonzero, nonnegative smooth function compactly supported in Ω. For a positive integer k put

```math
 v_{k,\theta}(f)=\int_\Omega\varphi(x)\cos(k\theta\cdot x)
                      \,\partial_\theta f(x)\,dx ,
 \qquad f\in\operatorname{Lip}_0(Q).
```

Integration by parts identifies this functional with the signed measure of density −∂θ(φ cos(kθ·x)). In particular it belongs to ℱ(Q), since a finite signed measure on the compact cube acts by integrating the continuous free-space-valued map x ↦ δₓ. We have

```math
 \begin{aligned}
 \|v_{k,\theta}\|&\le \int_\Omega\varphi\,dx,\\
 \|v_{k,\theta}\|&\ge \int_\Omega\varphi(x)\cos^2(k\theta\cdot x)\,dx
 \longrightarrow \tfrac12\int_\Omega\varphi\,dx .
 \end{aligned}
```

The lower estimate follows by testing on sin(kθ·x)/k. The Riemann–Lebesgue lemma also shows that for each θ the sequence is weakly null.

**Theorem 3.** Write vₖ(θ) for the measure defined above. For every bounded linear operator

```math
 T:\mathcal F(Q)\longrightarrow\mathcal F(Y),
 \qquad n>m,
```

one has ‖Tvₖ(θ)‖ → 0 for surface-almost every θ. The exceptional set can be chosen independently of φ.

Theorem 1 follows at once. The main point is the quantifier over all test functions in the norm of Tvₖ(θ). A norming function on Y can change with k. We extract a limit of its gradient after multiplication by the oscillation on Q. To retain the dimension bound, we have to localize that limit in both variables before integrating out the Y variable. Multiplication by cutoffs on Y makes this possible.

# 2. A representation on smooth inputs

Let P be the adjoint of T. For any Lipschitz function u on Y write Pu for P applied to u−u(0). We need the representation only for smooth compactly supported inputs. This avoids choosing representatives of gradients on sets of Lebesgue measure zero.

**Lemma 4.** There are a finite positive Radon measure ρ on Ω × Y and a bounded measurable n by m matrix A such that

```math
 \int_\Omega a(x)\cdot\nabla Pu(x)\,dx
  =\int_{\Omega\times Y} a(x)\cdot A(x,y)\nabla u(y)\,d\rho(x,y)
```

for smooth compactly supported vector fields a on Ω and smooth compactly supported real functions u on Y. The Ω marginal of ρ is bounded by a constant times Lebesgue measure.

**Proof.** Let H be the subspace of C₀(Y,ℝᵐ) consisting of the gradients of the indicated u, with the sup norm. By Rademacher's theorem the assignment

```math
 B_i:\nabla u\longmapsto \partial_i Pu
```

defines a linear map into L∞(Ω) with norm at most ‖T‖. On simple H-valued functions of x, apply Bᵢ to the value on each piece and integrate over that piece. The resulting scalar functional has absolute value at most

```math
 \|T\|\int_\Omega\|h(x,\cdot)\|_\infty\,dx .
```

By Hahn–Banach it extends with this bound to the Bochner space L₁(Ω, C₀(Y,ℝᵐ)). Restrict the extension to C₀(Ω × Y,ℝᵐ). Since Ω has volume one, it is bounded in the uniform norm. Riesz representation gives a row of m finite signed measures. The bound implies that the Ω marginal of the variation of each entry is dominated by ‖T‖ dx. Indeed, for a nonnegative compactly supported continuous scalar weight w(x), test the entry against w(x) times arbitrary continuous compactly supported functions of (x,y) bounded by one and take the supremum.

Use the sum of all entrywise variations as ρ and their signed Radon–Nikodym densities as the entries of A. The formula follows by testing the original functional on tensors aᵢ(x)∇u(y), approximating the scalar factor by simple functions in L₁. ∎

**Lemma 5.** For every nonzero z in ℱ(Y) there is a smooth compactly supported u with u(0) = 0, Lip(u) ≤ C and z(u) ≥ ‖z‖/2. Here C is independent of z.

**Proof.** Take a 1-Lipschitz function g vanishing at zero with z(g) > 3‖z‖/4. Smooth by convolution at scale 1/j and subtract the value at zero. Multiply by a smooth cutoff equal to one on the ball of radius j and zero outside the ball of radius 2j, with gradient bounded by C₀/j. Since the smoothed and normalized function has magnitude at most |y|, the products have uniformly bounded Lipschitz norm. They converge pointwise to g. By density of finite linear combinations of evaluations, their pairings against z converge to z(g). ∎

# 3. A local constraint from commuting derivatives

For any unit direction θ, any r perpendicular to θ, any real test function a smooth and compactly supported in Ω, and any Lipschitz function U on Q, one has

```math
 \begin{aligned}
 k\int_\Omega a\cos(k\theta\cdot x)\,\partial_r U\,dx
 &=\int_\Omega \sin(k\theta\cdot x)
 \big((\partial_r a)\partial_\theta U
             -(\partial_\theta a)\partial_r U\big)\,dx .
 \end{aligned}
```

This is the distributional equality of the mixed derivatives in directions r and θ, tested against a(x) sin(kθ·x). Consequently, for any uniformly Lipschitz family Uₖ the integral on the left without the factor k tends to zero. In a limit tested against the oscillations, only the component of the gradient parallel to θ can remain.

**Proof of Theorem 3.** At each (x,y) the range of A(x,y) is a proper linear subspace of ℝⁿ. By Fubini's theorem, for surface-almost every unit vector θ,

```math
 \theta\notin\operatorname{range} A(x,y)
 \qquad\text{for }\rho\text{-almost every }(x,y).
```

The incidence relation is measurable by the rank test for an augmented matrix. Fix such a direction.

Suppose, along a subsequence, that ‖Tvₖ(θ)‖ stays bounded away from zero. Lemma 5 gives smooth compactly supported uₖ vanishing at zero with uniformly bounded Lipschitz norms and

```math
 v_{k,\theta}(Pu_k)\ge c>0.
```

By Arzelà–Ascoli and a diagonal argument, we may suppose uₖ converge uniformly on compact sets to u. Passing to a further subsequence gives

```math
 b_k(x,y)=\cos(k\theta\cdot x)\nabla u_k(y)
 \ \overset{*}{\rightharpoonup}\ b(x,y)
 \quad\text{in } L_\infty(\rho;\mathbb R^m).
```

This is possible since the fields are uniformly bounded and L₁(ρ) is separable. The limit need not factor into a function of x and a function of y.

Take any smooth compactly supported ψ on Y and let Uₖ = P(ψuₖ). For this fixed ψ the Uₖ have uniformly bounded Lipschitz norms. Apply the mixed derivative identity and Lemma 4. For every r perpendicular to θ we obtain

```math
 \begin{aligned}
 o(1)
 &=\int a(x)\psi(y)\,r\cdot A(x,y)b_k(x,y)\,d\rho\\
 &\quad+\int a(x)\cos(k\theta\cdot x)\,
      r\cdot A(x,y)\nabla\psi(y)\,u_k(y)\,d\rho .
 \end{aligned}
```

In the second integral, replacing uₖ by u costs o(1) by local uniform convergence. The remaining coefficient of the cosine, integrated in y, gives a finite signed measure in x absolutely continuous with respect to Lebesgue measure by Lemma 4. The Riemann–Lebesgue lemma makes this integral tend to zero. In the first integral use weak-star convergence. We conclude that

```math
 \int a(x)\psi(y)\, r\cdot A(x,y)b(x,y)\,d\rho=0 .
```

Products of smooth compactly supported tests determine finite measures on the product. Using a basis of the perpendicular space, we deduce that Ab is parallel to θ almost everywhere. But Ab also belongs pointwise to the range of A. By the choice of θ the intersection of this range with the line spanned by θ is zero.

Finally Lemma 4 without a cutoff gives

```math
 v_{k,\theta}(Pu_k)=\int\varphi(x)\,\theta\cdot A(x,y)b_k(x,y)\,d\rho
 \longrightarrow\int\varphi(x)\,\theta\cdot A(x,y)b(x,y)\,d\rho=0 .
```

This contradicts the choice of uₖ and proves the theorem. ∎

# 4. Consequences

**Corollary 6.** Let n ≥ 2 and let S be a Banach space with the Schur property, meaning that every weakly null sequence in S converges to zero in norm. For any countable collection of pointed subsets Mⱼ of Euclidean spaces of dimension at most n−1, there is no embedding

```math
 \mathcal F([0,1]^n)\ \hookrightarrow\
 S\oplus_1\left(\bigoplus_j\mathcal F(M_j)\right)_{\ell_1}.
```

**Proof.** Include each Mⱼ isometrically into ℝⁿ⁻¹, translating the base point to zero. For each coordinate operator Theorem 3 gives norm convergence to zero on the same vₖ(θ) for almost every θ. Choose θ outside the countable union of exceptional sets. The S coordinate also tends to zero in norm by weak nullity.

For clarity, a weakly null sequence in an ℓ₁ sum whose coordinates converge in norm to zero must converge in norm. Otherwise pass to a subsequence of norms at least ε and choose successive disjoint finite coordinate blocks so that each subsequence element has norm less than ε/4 off its own block. This uses convergence on every finite head and small tails for each fixed vector. On each block choose a norm-one functional attaining the norm of the corresponding block vector. Together they form a single bounded functional on the sum taking values at least ε/2 on the subsequence, a contradiction. Apply this observation to the images of vₖ(θ). ∎

**Corollary 7.** If n > m, there is no weak-star continuous bounded linear surjection from Lip₀(ℝᵐ) onto Lip₀(ℝⁿ) for the canonical free-space preduals.

**Proof.** Any such operator is the adjoint of a bounded operator in the opposite direction between the free spaces. The open mapping theorem would make the latter operator bounded below, contrary to Corollary 2. ∎

The continuity hypothesis here matters. Lemma 5 tests a vector in a free space by smooth functions. It gives no such norming assertion for an arbitrary element of the full dual of Lip₀. Consequently this proof does not classify abstract Banach space isomorphisms between the dual Lipschitz spaces.

# References and version history

1. [R. J. Aliaga, Lipschitz-free spaces and purely 1-unrectifiable metric spaces](https://arxiv.org/abs/2606.02918) (2026), end of Section 3.2. See also [Q1744 in the open problems catalogue](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q1744).

2. [R. J. Aliaga, Isomorphisms between Lipschitz and Lipschitz-free spaces](https://arxiv.org/abs/2612.39652) (2026), for background on Banach space isomorphisms in this setting.

3. [L. Sun and Y. Sun, Geometric rigidity of Lipschitz-free spaces over Banach spaces](https://arxiv.org/abs/2612.20322) (2026), on the classification for surjective linear isometries.

This paper supersedes the [first argument for complemented embeddings](35-dimension-as-an-isomorphic-invariant.md). Theorem 3 replaces the factorization through the range projection by a test involving a single operator.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
