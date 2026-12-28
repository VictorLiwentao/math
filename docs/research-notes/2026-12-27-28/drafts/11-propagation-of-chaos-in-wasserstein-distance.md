# Initial Wasserstein chaos need not propagate at the sharp path-space rate

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We give a counterexample to the initial transport question following Corollary 2.7 of Lacker [1]. [Kaiwen Jin’s earlier manuscript](https://github.com/yuiyuiui/AI4MResearch/tree/main/papers/initial-wasserstein-bounds-path-space) of 27 December 2026 also gives a negative answer. For a one-dimensional linear mean-field diffusion, the squared quadratic transport cost of every k-particle initial marginal from the product law is bounded by a fixed multiple of (k/n)². The one-particle initial marginal is exactly the reference law, which is absolutely continuous and satisfies a quadratic transport inequality. Nevertheless the one-particle path law violates the rate. Observing just the initial and final positions suffices. The construction uses a rare initial population with two features. One part of it identifies the population, while a different part changes the empirical mean. At time zero these two parts are rarely sampled together. The dynamics transmit their dependence to each individual trajectory.

# 1. A linear counterexample

Use the time interval [0,3]. Take independent standard real Brownian motions, independent also of the exchangeable initial vector. Consider the particle system

```math
dX_t^{i,n}=\frac1{n-1}\sum_{j\ne i}X_t^{j,n}\,dt+dB_t^i,
\qquad 1\le i\le n,\quad n\ge2 .
\tag{1}
```

This has zero individual drift and pair interaction b(t,x,y) = y(t), globally Lipschitz in the stopped paths. Given a reference initial probability μ₀ with mean m, the nonlinear limit has law μ on continuous paths, where

```math
Y_t=Y_0+(e^t-1)m+B_t,\qquad
Y_0\sim\mu_0,\quad Y_0\ \text{independent of}\ B.
\tag{2}
```

Indeed the drift of the limit is its mean, equal to exp(t)m. For the first k particles write P(n,k) for their path law and P₀(n,k) for its initial projection. We use superscripts for the pair (n,k) in displays. Use the Euclidean norm on initial vectors and the supremum in time of the Euclidean norm for path vectors, without dividing either norm by √k. Denote the corresponding quadratic Wasserstein distances by W₂ and W₂,₃ respectively.

**Theorem 1.** There is a fixed absolutely continuous probability μ₀ on the line satisfying

```math
W_2^2(\nu,\mu_0)\le C\,H(\nu\mid\mu_0)
\quad\text{for all }\nu\in\mathcal P_2(\mathbb R),
\tag{3}
```

and a sequence of exchangeable initial laws with P₀(n,1) = μ₀ for every n, such that

```math
\sup_{n\ge2}\ \max_{1\le k\le n}
 \frac{n^2}{k^2} W_2^2(P_0^{n,k},\mu_0^{\otimes k})<\infty ,
\tag{4}
```

but

```math
\sup_{n\ge2} n^2 W_{2,3}^2(P^{n,1},\mu)=\infty .
\tag{5}
```

The divergence in (5) already holds for the two-time projections to times zero and three, in the maximum norm on pairs.

Lacker [1] obtained the sharp path estimate from an initial hierarchy in relative entropy and asked about replacing the initial hypothesis by its Wasserstein analogue. Theorem 1 rules out that replacement in the Lipschitz setting. Lei [2] proved a positive result for one-time marginals with bounded interactions. Our interaction is unbounded and our test uses two times. The theorem leaves the one-time question for unbounded interactions separate.

## Why the initial estimates can miss a drift

The population law is a mixture of two product measures. A rare component occurs with probability p. Within that component a fraction of order q of the mass is moved to a small region near the top of the support, and another fraction of order q is moved to distance 1/q to the left. The second move changes the mean by order one. We compensate for both moves in the common component so that the first marginal stays exactly fixed.

For k initial positions there are two estimates to prove. First, removing the bounded move costs only order p k²q² in squared distance. The extra factor kq comes from cancellation against the common component unless the other k−1 coordinates reveal the component. Second, after that removal the rare unbounded move has a low density cost at small k. At large k the allowed bound has already grown enough for a direct coupling. We arrange p q² of order 1/n².

For a single trajectory, by contrast, an initial position near the top of the support can occur in the rare population with probability of order pq, and the subsequent displacement then has a different mean. A gap between pq and pq² is enough if the reference law has sufficiently little mass near the identifying region. We next construct one such law that satisfies (3) at all scales.

# 2. One reference law at every scale

We first prove the transport estimate used for a bounded random variable with a very uneven density. Write U for a uniform random variable on (0,1).

**Lemma 2.** Suppose g is strictly decreasing, takes values in [0,2], is locally absolutely continuous on (0,1), and satisfies |g′(v)| ≤ 3/v almost everywhere. Then the law of g(U) satisfies (3) with an absolute constant.

**Proof.** Pull a law of finite entropy back through g and write f for its density on (0,1). Its entropy equals

```math
H=\int_0^1(f\log f-f+1)\,dv .
```

If V has density f, then F(V) is uniform for F(v) = ∫₀ᵛ f. It suffices to bound the cost of the coupling (g(V),g(F(V))). The derivative and range bounds give

```math
|g(v)-g(F(v))|\le 6\min\{1,|F(v)-v|/v\}
```

at all relevant v. For F(v) ≥ v/2 this follows by integration, and for F(v) < v/2 it follows from the range.

The integral of f on the set where f > 2 is at most C H, since u log u − u + 1 bounds a positive multiple of u there. Its contribution to the cost is at most 4C H. On the remaining set use f ≤ 2 in the cost integral. Write

```math
a=(f-1)\mathbf 1_{\{f\le2\}},\qquad
b=(f-1)\mathbf 1_{\{f>2\}} .
```

Then the integral of a² is at most C H by the quadratic lower bound on the entropy integrand on [0,2]. The nonnegative function b has integral at most C H. Consequently the remaining cost is at most a constant times

```math
\int_0^1\left(\frac1v\int_0^v a(s)\,ds\right)^2dv
+\int_0^1\min\{1,(C H/v)^2\}\,dv
\le 4\int_0^1 a^2+2C H .
```

The first estimate is Hardy's inequality, obtained by integrating the square of the primitive against 1/v² by parts and applying Cauchy–Schwarz. The boundary term at zero vanishes since the square of the primitive divided by v is bounded by the integral of a² on (0,v). This proves the lemma. ∎

For each integer j ≥ 1 set

```math
h_j=2^{4j},\qquad
n_j=\lceil\exp(h_j^6)\rceil,\qquad
\delta_j=h_j/n_j^2,\qquad \ell_j=2^{-j}.
\tag{6}
```

Let u₊ denote the positive part of u. Define

```math
g(v)=1-v+\sum_{j\ge1}\ell_j
             \min\{1,(2-v/\delta_j)_+\},\quad 0<v<1 .
\tag{7}
```

The intervals [δⱼ,2δⱼ] are disjoint. On such an interval the extra slope has absolute value ℓⱼ/δⱼ ≤ 2/v. Elsewhere the derivative equals −1, apart from endpoints. Only finitely many summands are active on any compact subinterval. The hypotheses of Lemma 2 hold. Also the inverse of g is 1-Lipschitz since the linear part decreases at speed one and every other term is nonincreasing. In particular g(U) has an absolutely continuous law.

For an independent standard normal Z set

```math
\mu_0=\mathcal L\big(g(U)-Z_+\big),\qquad
m=\int x\,\mu_0(dx).
\tag{8}
```

This law is absolutely continuous and has finite moments of every order. It satisfies (3). Indeed the normal law satisfies the quadratic transport inequality of Talagrand [3]. The inequality tensorizes with the larger constant, by first coupling the first coordinate and then the conditional second coordinate to its independent reference and using the chain rule of entropy. It passes through a Lipschitz map with the additional factor of the squared Lipschitz constant, by lifting the density through the map and pushing a coupling forward. Apply these facts to the law of (g(U),Z) and the √2-Lipschitz map (x,z) ↦ x − z₊.

## Two features of the law

Put cⱼ = g(δⱼ). Because g(δⱼ) − g(2δⱼ) ≥ ℓⱼ and Z₊ is nonnegative with an atom of mass one half at zero, we have

```math
\frac{\delta_j}{2}
\le\mu_0([c_j,2])\le\delta_j,\qquad
\mu_0([c_j-\ell_j/2,\infty))\le2\delta_j .
\tag{9}
```

On the other side of the distribution,

```math
\mu_0([-h-1,-h])\ge \exp(-C h^2),\qquad h\ge2 .
\tag{10}
```

Indeed, conditional on g(U) = x in [0,2], it suffices to take Z in [h+x,h+x+1]. Finally μ₀([0,2]) ≥ 1/2. These elementary estimates will control all the changes of measure.

# 3. A pair of compensating product laws

Fix a sufficiently large j. In this section omit its subscript on h, n, δ, ℓ and c. Define

```math
q=h^{-1},\qquad p=\frac{h^2}{8 n^2},\qquad
p q=\frac{\delta}{8},\qquad p q^2=\frac{1}{8n^2}.
\tag{11}
```

Write η, τ and ξ for μ₀ conditioned respectively on [0,2], [c,2] and [−h−1,−h]. Set

```math
D=\tau-\eta,\qquad F=\xi-\eta,\qquad
a_1=q,\qquad a_0=-\frac{p q}{1-p}.
```

We will use the following four probabilities, with s equal to zero or one,

```math
\rho_s=\mu_0+a_s(D+F),\qquad
\nu_s=\mu_0+a_s F .
\tag{12}
```

For s = 1 the largest subtraction is 2qη, whose density relative to μ₀ is at most 4q. For s = 0 the negative part of the change is dominated by |a₀|(τ+ξ). Its density is bounded by

```math
\frac{\delta}{8(1-p)}\left(\frac2\delta+\exp(C h^2)\right)<1
```

for large j, by (6), (9) and (10). Each measure in (12) has mass one. All have densities relative to μ₀. Also (1−p)a₀ + p a₁ = 0.

Choose a Bernoulli random variable S of parameter p. Given S, draw the initial n-vector independently from ρₛ in each coordinate. Thus its k-marginal and a comparison law are

```math
P_k=(1-p)\rho_0^{\otimes k}+p\rho_1^{\otimes k},\qquad
V_k=(1-p)\nu_0^{\otimes k}+p\nu_1^{\otimes k}.
\tag{13}
```

In particular P₁ = V₁ = μ₀ exactly. At all n outside this subsequence take independent initial coordinates with law μ₀, including at the finitely many omitted indices.

## Removing the bounded move

**Lemma 3.** For all 1 ≤ k ≤ n,

```math
W_2^2(P_k,V_k)\le C p k^2 q^2 .
\tag{14}
```

**Proof.** Pass from Vₖ to Pₖ by changing one coordinate at a time within the mixture. Just before step i, the first i−1 factors in component s have law ρₛ and all later factors have law νₛ. In that component the other k−1 coordinates have law

```math
R_{i,s}=\rho_s^{\otimes(i-1)}\otimes\nu_s^{\otimes(k-i)}.
```

Their joint marginal Rᵢ = (1−p)Rᵢ,₀ + pRᵢ,₁ is unchanged at this step. With coordinate i written first, the signed difference of the new and old laws of the full vector is exactly

```math
p q\,D\otimes(R_{i,1}-R_{i,0}) .
\tag{15}
```

This follows because the change in component s is aₛD and the two mixing coefficients times aₛ are opposite.

Keep the other coordinates fixed. Conditional on their values, couple the old and new laws of coordinate i by keeping the common part and coupling the two residual probabilities. Both residuals are supported on [0,2] by (15). To see the cost explicitly, the conditional signed difference is D times pq times the density of Rᵢ,₁ − Rᵢ,₀ with respect to Rᵢ. Write TV for the supremum over measurable sets of the absolute probability difference. The averaged probability of a move is at most

```math
2p q\,\mathrm{TV}(R_{i,1},R_{i,0})\le C p q\, k q .
```

The first inequality uses TV(τ,η) ≤ 1. The second follows by coupling the factors, since (12) gives TV distances at most Cq between the two choices in each factor. The calculation includes k = 1, when the other-coordinate laws coincide.

The squared cost per move is at most four. Glue these k couplings in their given order. Each coordinate changes at most once, so the squared Euclidean cost of the endpoint coupling is the sum of the squared costs of the steps. This proves (14). ∎

## Removing the unbounded move

**Lemma 4.** For all 1 ≤ k ≤ n,

```math
W_2^2(V_k,\mu_0^{\otimes k})\le C k^2/n^2 .
\tag{16}
```

**Proof.** For k ≥ h³ couple each component separately to the product reference. A change aₛF moves at most |aₛ| mass between [0,2] and [−h−1,−h]. Use the common part coupling in each coordinate. The resulting bound is

```math
k(h+3)^2\big((1-p)|a_0|+p|a_1|\big)
=2kpq(h+3)^2\le C k h^3/n^2\le C k^2/n^2 .
```

For k ≤ h³ write f = dF/dμ₀. This function has mean zero, and (10) gives

```math
\int f^2\,d\mu_0\le\exp(C h^2).
```

In the product expansion of the density of Vₖ minus one, a subset of r distinct coordinates contributes the product of f over those coordinates times

```math
\beta_r=(1-p)a_0^r+p a_1^r .
```

Here β₁ = 0 and |βᵣ| ≤ 2p qʳ for r ≥ 2. Distinct products are orthogonal by centering and independence. Consequently

```math
\begin{aligned}
\chi^2(V_k\mid\mu_0^{\otimes k})
&\le 4p^2(1+q^2\exp(C h^2))^k\\
&\le 4p^2\exp(C' h^5)\le n^{-2}.
\end{aligned}
\tag{17}
```

For the last inequality recall that log n ≥ h⁶ and p = h²/(8n²). Relative entropy is bounded by the chi-squared divergence by the inequality log u ≤ u−1. Apply the tensorized version of (3) to get (16). ∎

Combining (14), (16) and (11) by the triangle inequality gives (4) simultaneously at every level of the initial hierarchy. The distinction between the two moves is important. Applying the density argument to τ would introduce a factor of order 1/δ in a second moment.

# 4. Two observations of one particle

On S = 1 the distribution of one initial position is ρ₁. The definitions give

```math
\rho_1([c,2])\ge q/2,\qquad
m_1:=\int x\,\rho_1(dx)=m-1+O(1/h),\qquad
\int x^2\,\rho_1(dx)\le C h .
\tag{18}
```

Indeed the added mass qτ lies in [c,2], and the subtraction 2qη removes at most 4qδ there. The mean of ξ is between −h−1 and −h, while η and τ are bounded. Thus the second move shifts the mean by −1 up to a vanishing error.

Write M₀ for the empirical mean at time zero. Conditional on S = 1 and on the first coordinate starting in [c,2], the remaining n−1 initial coordinates are still independent with law ρ₁. By (18) their contribution to M₀ has variance at most C h/n. The conditioned first coordinate is bounded. It follows that

```math
M_0-m\longrightarrow -1
\quad\text{in conditional probability as }j\to\infty .
\tag{19}
```

For clarity the relevant dynamics can be computed exactly. The drift matrix in (1) has eigenvalue 1 in the constant direction and −1/(n−1) on its orthogonal complement. Put rₙ = exp(−3/(n−1)). By solving the linear equation,

```math
X_3^{1,n}-X_0^{1,n}
=(e^3-r_n)M_0+(r_n-1)X_0^{1,n}+G_n,
\tag{20}
```

where Gₙ is a centered normal independent of the initial data and S, of variance

```math
\frac1n\int_0^3 e^{2u}\,du+
\left(1-\frac1n\right)\int_0^3e^{-2u/(n-1)}\,du
\longrightarrow 3 .
```

Use the event on a path x given by

```math
A_j=\{x(0)\ge c,\quad x(3)-x(0)-(e^3-1)m\le-10\}.
```

Under the conditioning in (19) the centered displacement in this event converges in law to a normal of mean −(exp(3)−1) and variance three. Its probability of being at most −10 is strictly greater than one half. For all sufficiently large j we obtain

```math
P^{n,1}(A_j)\ge p\,(q/2)\,(1/2)=\delta/32 .
\tag{21}
```

For the reference path law, let r = ℓ/4 and enlarge the event by distance r in the maximum norm on the two observations. A path in this enlargement has initial position at least c−r and centered displacement at most −10+2r ≤ −9. Under (2) the centered displacement is normal of variance three and independent of the starting point. By (9) and the Gaussian tail bound,

```math
\mu(A_j^{\,r})\le 2\delta\exp(-81/6)<\delta/64 .
\tag{22}
```

In any coupling at least δ/64 probability must therefore move distance at least r. This proves, for a numerical constant c₀ > 0,

```math
n^2 W_{2,3}^2(P^{n,1},\mu)
\ge c_0 n^2\delta\ell^2
=c_0 h_j\ell_j^2=c_0\,2^{2j}\longrightarrow\infty .
```

The same calculation uses only the two-time cost. This proves Theorem 1. ∎

# References

[1] Daniel Lacker. [Hierarchies, entropy, and quantitative propagation of chaos for mean field diffusions](https://doi.org/10.2140/pmp.2023.4.377). Probability and Mathematical Physics 4 (2023), 377–432. See Corollary 2.7 and the question following it in the [author version](https://arxiv.org/abs/2105.02983v2).

[2] Yuhao Lei. [Sharp Wasserstein propagation of chaos from correlated initial data](https://github.com/yuhaolei-ctrl/Sharp-W2-to-W2-Propagation-of-Chaos/blob/main/paper/sharp_wasserstein_chaos.tex). 2026. Theorem 2.1 and the discussion of paths and unbounded interactions.

[3] Michel Talagrand. [Transportation cost for Gaussian and other product measures](https://doi.org/10.1007/BF02249265). Geometric and Functional Analysis 6 (1996), 587–600.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the counterexample, proved the estimates and wrote the manuscript.
