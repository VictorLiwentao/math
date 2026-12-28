# Sharp relaxation times for zero-range processes with concave rates

**Wentao Li and Codex (OpenAI) · 27 December 2026**

We determine the relaxation time of zero-range processes with logarithmic and slowly saturating rates, uniformly over the number of sites and particles. For the family of Hernández-Romero, Jara and Valentim, the inverse gap is comparable to the one-particle relaxation time multiplied by (1+ρ) to the power α, where ρ is the density. This proves their Conjecture 2.2 on the cycle. We give a criterion for general concave rates on arbitrary finite symmetric networks.

# 1. Statement

Let P be a symmetric irreducible stochastic matrix on n ≥ 2 sites and let λ be the smallest positive eigenvalue of I−P. There are k ≥ 1 particles, with ρ = k/n. A site containing r particles sends one particle to a P-neighbor at total rate g(r), where g(0) = 0. Thus the generator is

```math
 \mathcal L_k f(\eta)=\sum_{i,j}g(\eta_i)P_{ij}
 \big(f(\eta-e_i+e_j)-f(\eta)\big).
```

Write gap(P,k) for the smallest positive eigenvalue of the negative generator. For the family

```math
 g_\alpha(r)=\int_0^r(1+x)^{-\alpha}\,dx
```

the value at α = 1 is log(1+r), and the rates are bounded for α > 1.

**Theorem 1.** For each fixed 0 ≤ α ≤ 2, uniformly in P and k,

```math
 \operatorname{gap}(P,k)\asymp_\alpha \lambda(1+\rho)^{-\alpha}.
```

For the nearest-neighbor cycle, each direction chosen with probability 1/2, λ = 1−cos(2π/n). Hence for 1 ≤ α < 2 and all n ≥ 3, k ≥ 1, the relaxation time in Conjecture 2.2 satisfies

```math
 W_\alpha(n,k)\asymp_\alpha n^2(1+k/n)^\alpha .
```

Here is the general criterion. Let D(r) = g(r+1)−g(r) be positive and nonincreasing on the nonnegative integers. Assume that for a constant b > 0 and every integer r ≥ 1,

```math
 D(2r)\ge bD(r), \qquad r^2D(r)\ge b g(r).
```

**Theorem 2.** With R = ⌈ρ⌉, under these assumptions,

```math
 \operatorname{gap}(P,k)\asymp_b \lambda D(R).
```

Theorem 1 follows since D(r) is comparable to (1+r) raised to −α and g(r) is bounded by a constant depending on α times r² D(r) for r ≥ 1 in the stated range, as is seen by integration. In particular at α = 2 the rate is r/(1+r).

The problem in the lower bound on the gap is that the smallest rate increment over all possible heights can be far below D(R). We differentiate a complete-graph eigenfunction by adding one particle. Removing the spatial average of this derivative leaves a killing term D at the occupied height. Where this term is small, the process itself has a drift out of the region of large heights. An exponential test function with a slowly increasing slope combines these bounds.

# 2. Deleting and adding one particle

Put w(0) = 1 and w(r) = 1/(g(1)⋯g(r)). The reversible law on the k-particle sector is

```math
 \pi_k(\eta)=Z_k^{-1}\prod_i w(\eta_i),
 \qquad \sum_i\eta_i=k .
```

Write aₖ = Zₖ₋₁/Zₖ. By deleting a particle at i we get both the identity E[g(ηᵢ)] = aₖ under πₖ and the comparison formula of Hermon and Salez

```math
 \mathcal E_{P,k}(f,f)=
 \frac{a_k}{2}\mathbb E_{\pi_{k-1}}
     \sum_{i,j}P_{ij}\big(F_i-F_j\big)^2,
 \qquad F_i(\xi)=f(\xi+e_i).
```

Indeed the weight πₖ(ξ+eᵢ) times g(ξᵢ+1) equals aₖ πₖ₋₁(ξ). The one-particle Poincaré inequality applied at each ξ compares this form from below to λ times the form for the uniform kernel J with entries 1/n. It suffices to prove a gap of at least c D(R) for J. Throughout the proof positive constants c and C may depend on b alone.

Take a nonconstant eigenfunction f of the k-particle process for J, with eigenvalue −γ. In Sections 2 and 3 write L for the generator of the process on k−1 particles with this same kernel. For k = 1 this is the zero generator on the empty configuration. Write

```math
 \bar F=\frac1n\sum_i F_i,\qquad G_i=F_i-\bar F.
```

The generator at ξ+eᵢ has the rates at ξ together with an extra departure rate D(ξᵢ) at site i. Thus

```math
 -\gamma F_i=L F_i-D(\xi_i)G_i.
```

Multiply by Gᵢ, sum over i, and integrate under πₖ₋₁. The spatial averages drop out, giving

```math
 \gamma\sum_i\mathbb E G_i^2
 =\sum_i\left[\mathcal E_{J,k-1}(G_i,G_i)
              +\mathbb E D(\xi_i)G_i^2\right].
```

The left-hand sum of squares is positive since its vanishing would make f constant along every one-particle move. The desired estimate now follows from a one-site bound with killing.

# 3. A bound uniform in the site and the particle count

**Lemma 3.** For any site i and any function h of the k−1 particle configuration,

```math
 \mathcal E_{J,k-1}(h,h)+\mathbb E D(\xi_i)h^2
 \ge cD(R)\mathbb E h^2.
```

**Proof.** At height r = ξᵢ the downward rate d and upward rate u obey

```math
 d=\frac{n-1}{n}g(r),\qquad
 u=\frac1n\sum_{j\ne i}g(\xi_j)
 \le\frac{n-1}{n}g(2R).
```

For the last inequality use concavity, interpolating linearly, and (k−1)/(n−1) ≤ 2R. In particular u ≤ C R² D(R). For r ≥ 5R we have the stronger drift bound

```math
 d-u\ge \tfrac12(g(5R)-g(2R))
 \ge c R D(R),
```

by summing increments and using the doubling assumption three times.

Define a positive function W of r by W(0) = 1 and logarithmic increments

```math
 s_r=\log\frac{W(r+1)}{W(r)}
 =\frac{\theta}{R}\min\{1,\max\{0,(r-3R)/R\}\},
 \qquad s_{-1}=0,
```

where 0 < θ ≤ 1 will be chosen small. Direct calculation gives

```math
 -\frac{LW}{W}=
 (d-u)(1-e^{-s_{r-1}})
 -u\big(e^{s_r}-1-(1-e^{-s_{r-1}})\big).
```

The first term is nonnegative everywhere since its second factor vanishes at small r. The bracket is at most C(θ+θ²)/R² by the slope bound on s. For r < 5R the killing rate is at least cD(R). Thus choosing θ small makes D(r)−LW/W at least cD(R) there. At r ≥ 5R both slopes equal θ/R. The first term is then at least cθD(R), while the second has absolute value at most Cθ²D(R) because the linear terms in the bracket cancel. A single sufficiently small positive θ works throughout.

For any positive W, reversibility gives

```math
 \mathcal E_{J,k-1}(h,h)\ge
 \mathbb E\left[-\frac{LW}{W}h^2\right].
```

Indeed subtracting the right side leaves the Dirichlet sum of squared differences of h/W with each conductance multiplied by the product of W at its two endpoints. Combining this identity with the pointwise bound proves the lemma. ∎

Substitution in the eigenfunction identity of Section 2 proves the lower bound for the gap in Theorem 2.

# 4. Fluctuations on a pair of sites

Let X = η₁, Y = η₂ under πₖ. Given X+Y = m, the conditional mass at X = j is proportional to w(j)w(m−j). Denote this law by μₘ and its variance by Vₘ.

**Lemma 4.** For every m ≥ 1,

```math
 V_m\ge c\,g(m)/D(m).
```

**Proof.** Put Lₘ = √(g(m)/D(m)). Monotonicity and the second rate assumption give

```math
 \sqrt m\le L_m\le m/\sqrt b.
```

The law is symmetric about m/2, and its successive mass ratio is

```math
 \frac{\mu_m(j+1)}{\mu_m(j)}
 =\frac{g(m-j)}{g(j+1)}.
```

It therefore has a mode at the center. When both arguments lie in [m/4,3m/4] and m ≥ 16, the logarithm of this ratio has absolute value at most

```math
 C(1+|j-m/2|)\frac{D(m)}{g(m)} .
```

Indeed g on that range is bounded below by a constant times g(m) by concavity, and each increment is at most CD(m) by doubling. Summing the logarithms over a sufficiently short constant multiple of Lₘ steps away from a mode costs a bounded amount. Thus for Lₘ sufficiently large at least cLₘ lattice points have mass comparable to the maximum. The maximum is at most C/Lₘ, so at least half the mass lies outside a smaller interval of radius c′Lₘ around the mean. This proves the bound for large Lₘ.

For bounded Lₘ the variance is uniformly positive. If m is odd the mean is a half-integer. For even m ≥ 2 the two neighbors of the central mode each have mass at least half that at the mode, by concavity of g. This completes the proof. ∎

We next show

```math
 \operatorname{Var}_{\pi_k}X\ge c\,a_k/D(R).
```

For ρ ≤ 1 this follows immediately by conditioning on the pair sum and applying Lemma 4, since D(m) ≤ D(1) for m ≥ 1 and E g(X+Y) ≥ E g(X) = aₖ. For larger densities we record an elementary second-moment bound.

The conditional law μₘ places at least as much mass in each central interval as the uniform law on {0,…,m}, by symmetry and unimodality. Its variance is at most the uniform variance m(m+2)/12. Equivalently, using the common mean m/2,

```math
 \mathbb E[X(X-1)\mid X+Y=m]
 \le 2\mathbb E[XY\mid X+Y=m].
```

Exchangeability and the fixed total imply Cov(X,Y) = −Var(X)/(n−1). Hence E X² ≤ 2ρ²+ρ and E(X+Y)² ≤ 8ρ²+4ρ. As E(X+Y) = 2ρ, for ρ ≥ 1 the probability of X+Y ≥ ρ is bounded below by a positive constant by Paley–Zygmund. On that event m ≥ R, so Lemma 4 gives conditional variance at least c g(R)/D(R). Jensen gives g(R) ≥ aₖ. This proves the asserted variance estimate.

# 5. Testing the first eigenmode

Take a real one-particle eigenvector v for λ, orthogonal to constants and normalized to Euclidean norm one. With f(η) = Σᵢ vᵢηᵢ, the deletion identity and exchangeability give

```math
 \mathcal E_{P,k}(f,f)=a_k\lambda,\qquad
 \operatorname{Var}_{\pi_k}f=\frac{n}{n-1}\operatorname{Var}_{\pi_k}X.
```

The variance estimate in Section 4 bounds the Rayleigh quotient by CλD(R). This proves the matching upper bound and completes both theorems. ∎

# References and attribution

1. [F. Hernández-Romero, M. Jara and F. J. da Silva Valentim, Relaxation time for a parametric family of zero-range processes](https://doi.org/10.1007/s40324-025-00389-5) (2025), Conjecture 2.2. We use the cyclic model and quantifiers recorded in [the open problems catalogue, Q1894](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/probability-stochastic-processes-part-1.md#q1894).

2. [J. Hermon and J. Salez, A version of Aldous’ spectral-gap conjecture for the zero range process](https://arxiv.org/abs/1808.00325), Annals of Applied Probability 29 (2019), 2217–2229. Theorem 2 gives the one-particle comparison used in Section 2.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
