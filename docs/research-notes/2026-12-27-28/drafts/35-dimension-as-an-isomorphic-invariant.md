# Euclidean dimension is an isomorphic invariant of Lipschitz-free spaces

**Wentao Li and Codex (OpenAI) · 27 December 2026**

The Lipschitz-free spaces of two finite-dimensional real normed spaces are linearly isomorphic if and only if the underlying dimensions agree. More precisely, if n > m, even the free space of the n-dimensional unit cube does not embed complementably into the free space of Euclidean m-space. We recover the dimension by localizing a proposed factorization of the identity on Lipschitz functions. On the diagonal, preservation of gradients forces a matrix to be scalar. The factorization bounds its rank by m, while the identity requires a nonzero contribution in dimension n.

# 1. The dimension theorem

Let ℱ(M) denote the real Lipschitz-free space of a pointed metric space M. It is the closed span of the point evaluations δₓ in the dual of the space Lip₀(M) of Lipschitz functions vanishing at the base point, equipped with the Lipschitz norm. We take the origin as base point in Euclidean spaces and cubes. All isomorphisms and embeddings of Banach spaces below are bounded linear ones with bounded inverse on their range.

**Theorem 1.** Let n and m be positive integers. Put Q = [0,1]ⁿ and Y = ℝᵐ. If there are bounded linear maps

```math
 T:\mathcal F(Q)\longrightarrow\mathcal F(Y),\qquad
 S:\mathcal F(Y)\longrightarrow\mathcal F(Q),
 \qquad ST=I,
```

then n ≤ m.

**Corollary 2.** For finite-dimensional real normed spaces E and F, the space ℱ(E) embeds as a complemented subspace of ℱ(F) precisely when dim E ≤ dim F. In particular the isomorphism type of ℱ(E) determines dim E.

Indeed equivalent norms induce isomorphisms of free spaces. Coordinate inclusion and coordinate projection give complemented embeddings for increasing dimensions. In the other direction the cube is a Lipschitz retract of its ambient Euclidean space by coordinate clipping. Composing the corresponding maps on free spaces with a proposed complemented embedding gives the factorization in Theorem 1. The zero-dimensional case is immediate.

This answers the question on Euclidean dimensions recorded in Section 3.2 of Aliaga [1]. The distinction here concerns linear isomorphism with arbitrary finite distortion. The conclusion for the dual spaces in our proof concerns factorizations by weak-star continuous maps.

## 1.1. Where the dimension enters

Suppose that ST = I. Put P = T* and R = S*. Then

```math
 P:\operatorname{Lip}_0(Y)\longrightarrow\operatorname{Lip}_0(Q),
 \qquad R:\operatorname{Lip}_0(Q)\longrightarrow\operatorname{Lip}_0(Y),
 \qquad PR=I .
```

The adjoints are weak-star continuous. On norm-bounded sets the weak-star topology is pointwise convergence, by density of the span of point evaluations. When applying P to a function that need not vanish at zero, we first subtract its value there.

We will represent the derivative of P by an n by m matrix of measures in a variable y. We then represent the derivative of R in the reverse direction, in a variable z in Q. The subtlety is that the first system of measures can be singular, while the usual derivative of Rf is only defined Lebesgue-almost everywhere. Section 3 constructs the second system with respect to the exact measure needed for composing the operators.

The product is a matrix measure on triples (x,y,z). To isolate x = z we test against plane waves on Q, remove the corresponding phase at x and average the frequencies. To retain information about y, we insert an arbitrary smooth multiplier in the middle of the factorization. The derivative falling on this multiplier disappears in the high-frequency limit. All the other terms arise from the gradient of a scalar function. This forces each localized diagonal matrix to preserve every direction, before averaging in y. That order of the two operations is essential, since an average of rank-deficient matrices can have full rank.

# 2. Bounded operators on continuous vector fields

We record the kernel observation used twice in the proof. The notation C₀ on a locally compact space refers to continuity and vanishing at infinity.

**Lemma 3.** Let (D,ν) be a finite standard Borel measure space and let Z be a locally compact separable metric space. For a subspace H of C₀(Z;ℝᵈ) and a bounded operator

```math
 B:H\longrightarrow L_\infty(\nu;\mathbb R^b)
```

there is a measurable family of b by d matrix measures Mᵤ on Z, with essentially uniformly bounded total variation, such that

```math
 (Bh)(u)=\int_Z M_u(dz)\,h(z)
 \quad\text{for almost every }u,\quad h\in H.
```

**Proof.** For one output coordinate form the functional on simple H-valued functions given by integrating the value of B on each piece over that piece. Its absolute value is bounded by the operator norm times the L₁ norm of the simple function, where H has the sup norm. Extend by Hahn–Banach to the Bochner space L₁(ν; C₀(Z;ℝᵈ)).

For any fixed continuous field h, pairing the extension with scalar L₁ functions times h gives an L∞ function of norm at most the norm of the extension times the sup norm of h. On a countable dense rational vector subspace of C₀ we may choose representatives which are linear and satisfy these bounds simultaneously off one null set. Extend there by continuity. The Riesz representation theorem gives a vector measure at each such point. Its integrals against continuous fields are measurable, hence so are its evaluations on Borel sets by approximation and a monotone class argument. The same construction for the other output coordinates proves the lemma. ∎

Let Ω = (0,1)ⁿ. Write dx for Lebesgue measure on Ω. The Lipschitz norm of a smooth function on Y is the sup norm of its gradient, and the analogous identity holds on Q for functions smooth on a neighborhood of Q. By Rademacher's theorem and Lemma 3 applied on the subspace of gradients of compactly supported smooth functions, there is a kernel K such that

```math
 \nabla(Pu)(x)=\int_Y K_x(dy)\,\nabla u(y)
 \qquad (u\in C_c^\infty(Y)).
```

Indeed the map sending the gradient of u to the gradient of Pu is well-defined and bounded into L∞(Ω;ℝⁿ). This representation extends to every smooth Lipschitz u on Y. Subtract u(0), then multiply by smooth cutoffs equal to one on balls of radius j, zero outside balls of radius 2j, with gradient bounded by C/j. The gradients stay uniformly bounded and converge pointwise. The kernel integrals converge by dominated convergence, also against tests in x. The outputs under P converge pointwise by weak-star continuity and are uniformly Lipschitz, so their derivatives converge distributionally to the required derivative.

Let ρ be the positive measure on Ω × Y given by integrating the sum of the total variations of the entries of Kₓ against dx. This measure is finite. Write A(x,y) for the matrix density of dx Kₓ(dy) with respect to ρ, and σ for the Y marginal of ρ. Thus A is an essentially bounded n by m matrix. The total variation kernels used here are measurable, for instance by taking suprema over finite partitions from a countable generating algebra and using regularity.

# 3. Composing the kernels at singular points

Let f be smooth on a neighborhood of Q and zero at the origin. Put v = Rf, which is Lipschitz on Y. Let vⱼ be ordinary smooth mollifications on Y at scales tending to zero, normalized to vanish at zero. Then

```math
 v_j\longrightarrow v\quad\text{uniformly},\qquad
 \|\nabla v_j\|_\infty\le\|R\|\,\|\nabla f\|_\infty .
```

Uniform convergence on this unbounded domain follows from the Lipschitz estimate. For fixed j the map from ∇f to ∇vⱼ is linear, with the displayed bound into L∞(σ;ℝᵐ). Passing to a common subsequence we obtain a bounded linear map B on these gradients such that

```math
 \nabla v_j\longrightarrow B(\nabla f)
 \quad\text{weak-star in }L_\infty(\sigma;\mathbb R^m)
```

for every such f. Indeed the space of gradients is separable in the sup norm and L₁(σ) is separable. Use a diagonal subsequence on a countable dense collection and then the uniform operator bound.

By Lemma 3, for a measurable m by n matrix kernel L of essentially uniformly bounded variation,

```math
 B(\nabla f)(y)=\int_Q L_y(dz)\,\nabla f(z).
```

We use this weak limit relative to σ throughout. It need not coincide on a Lebesgue-null set charged by σ with any preassigned representative of the Lebesgue gradient.

**Lemma 4.** For ψ smooth and compactly supported on Y, or ψ identically one, and any smooth scalar test φ compactly supported in Ω,

```math
 \begin{aligned}
 \int_\Omega\varphi(x)\nabla P(\psi Rf)(x)\,dx
 &=\int_{\Omega\times Y}\varphi(x)A(x,y)
 \left[\psi(y)\int_Q L_y(dz)\nabla f(z)\right]\,d\rho\\
 &\quad+\int_{\Omega\times Y}\varphi(x)A(x,y)
          \nabla\psi(y)\,Rf(y)\,d\rho .
 \end{aligned}
```

**Proof.** First apply the representation in Section 2 to ψvⱼ and use the product rule. On the left, ψvⱼ converge pointwise with uniformly bounded Lipschitz constants. Thus the derivatives after applying P converge distributionally. The term with ∇ψ passes to the limit by uniform convergence. For the term with ∇vⱼ, integrate φ(x)A(x,y)ψ(y) over x by projecting this matrix measure onto Y. The projection has bounded density relative to σ, hence is a valid L₁(σ) test for the weak-star limit. This proves the identity. ∎

We will use complex exponentials for convenience, extending these real identities by linearity. No values of the gradient of Rf on exceptional sets need to be specified.

# 4. The diagonal rank obstruction

Define the n by n matrix

```math
 D(x,y)=A(x,y)L_y(\{x\}).
```

It is measurable since singleton evaluation at a varying point can be obtained by integrating continuous functions of the distance to that point and taking a bounded limit. In particular its rank is at most m almost everywhere for ρ.

**Lemma 5.** The matrix D is a scalar multiple of the identity at ρ-almost every (x,y), and

```math
 \int_{\Omega\times Y}\varphi(x) D(x,y)\,d\rho(x,y)
 =I_n\int_\Omega\varphi(x)\,dx
 \qquad(\varphi\in C_c^\infty(\Omega)).
```

**Proof.** Use the finite positive measure on Ω × Y × Q given by

```math
 d\rho(x,y)\sum_{\alpha,\beta}|(L_y)_{\alpha\beta}|(dz).
```

For almost every direction vector θ in the open unit ball of ℝⁿ, the set where z ≠ x and θ·(z−x) belongs to 2πℤ has zero measure for this measure. This is Fubini's theorem, since each fixed pair with z ≠ x gives only countably many affine hyperplanes in θ. Fix one such nonzero θ. For positive integers k take

```math
 f_k(z)=\frac{\exp(ik\theta\cdot z)-1}{ik},
 \qquad \nabla f_k(z)=e^{ik\theta\cdot z}\theta .
```

The fₖ converge uniformly to zero with uniformly bounded Lipschitz norms. Thus Rfₖ converge pointwise to zero, uniformly on compact subsets of Y.

In Lemma 4 replace φ by φ(x) exp(−ikθ·x). The last integral tends to zero because ∇ψ has compact support or vanishes. In the first integral the oscillation is exp(ikθ·(z−x)). Its Cesàro averages tend to zero off the diagonal almost everywhere for the preceding finite measure, and equal one on the diagonal. By dominated convergence, with Uₖ = P(ψ Rfₖ),

```math
 \begin{aligned}
 &\lim_{N\to\infty}\frac1N
 \sum_{k=1}^N\int_\Omega\varphi(x)e^{-ik\theta\cdot x}
                        \nabla U_k(x)\,dx\\
 &\hspace{12mm}=\int_{\Omega\times Y}\varphi(x)\psi(y)
                         D(x,y)\theta\,d\rho .
 \end{aligned}
```

For ψ equal to one, Uₖ = fₖ since PR = I. The left side in that case is θ times the integral of φ. Taking a basis of admissible θ gives the asserted matrix integral.

For arbitrary compactly supported ψ, the left-hand limit is parallel to θ. Here is the differential constraint giving this fact. The Uₖ have uniformly bounded Lipschitz constants for fixed ψ. If b is perpendicular to θ, write ∂ᵦ for the directional derivative along b, and use the commuting distributional derivatives

```math
 \partial_\theta\partial_b U_k=\partial_b\partial_\theta U_k .
```

Testing against φ(x) exp(−ikθ·x) gives

```math
 \begin{aligned}
 ik|\theta|^2\int \varphi e^{-ik\theta\cdot x}\partial_b U_k\,dx
 &=\int e^{-ik\theta\cdot x}
 \big((\partial_\theta\varphi)\partial_b U_k
        -(\partial_b\varphi)\partial_\theta U_k\big)\,dx .
 \end{aligned}
```

The right side is bounded independently of k. Thus the perpendicular component vanishes even before averaging. We have proved

```math
 \int \varphi(x)\psi(y)\, b^{\mathsf T}D(x,y)\theta\,d\rho=0
 \qquad(b\perp\theta).
```

Products of smooth compactly supported tests determine finite measures on Ω × Y. Consequently D(x,y)θ is parallel to θ almost everywhere. Take a countable dense subset of the admissible directions and intersect their full-measure sets. Continuity in the direction shows that almost every D preserves every line. A real linear map with this property is scalar, as one sees by using coordinate vectors and their pairwise sums. ∎

If n > m, every such scalar matrix of rank at most m must be zero. This contradicts the integral identity for any nonnegative nonzero test φ. The proof of Theorem 1 is complete. ∎

# 5. Scope and references

A complemented embedding supplies both operators in Theorem 1. An arbitrary embedding with uncomplemented range need not supply S. Likewise an abstract isomorphism of the two dual Lipschitz spaces need not have the weak-star continuity used in Sections 2–4. The question about linear isomorphism of the free spaces requires neither of these stronger conclusions.

1. [R. J. Aliaga, Lipschitz-free spaces and purely 1-unrectifiable metric spaces](https://arxiv.org/abs/2606.02918) (2026), end of Section 3.2. The Euclidean isomorphism question is also recorded in [the open problems catalogue, Q1744](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q1744).

2. [R. J. Aliaga, Isomorphisms between Lipschitz and Lipschitz-free spaces](https://arxiv.org/abs/2612.39652) (2026), for background on linear isomorphisms and complemented subspaces.

3. [L. Sun and Y. Sun, Geometric rigidity of Lipschitz-free spaces over Banach spaces](https://arxiv.org/abs/2612.20322) (2026), on the related question for surjective linear isometries.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
