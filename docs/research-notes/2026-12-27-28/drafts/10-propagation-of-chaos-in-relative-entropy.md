# Sharp uniform-in-time propagation of chaos without a small-interaction condition

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We prove the sharp uniform-in-time bound of order (k/n)² for the forward relative entropy of k particles in a displacement-dissipative mean-field diffusion with additive nondegenerate noise. No smallness condition relates the interaction strength to the rate of dissipation. [Kaiwen Jin’s manuscript](https://github.com/yuiyuiui/AI4MResearch/tree/main/papers/sharp-propagation-of-chaos-convex-interactions) of 27 December 2026 gives the sharp rate for convex interactions. Here the drift may also depend nonlinearly on the empirical law. For pair interactions we need only Lipschitz regularity, strong displacement dissipation and a finite fourth moment of the independent initial law. The main estimate bounds the drift seen by k tagged particles. Resampling an unobserved noise changes the random field by order 1/n. A coupling on the last unit of time shows that the tagged positions can detect this change only to order √k/n. Multiplying the two estimates before summing the n contributions yields the required cancellation.

# 1. The sharp rate with strong interactions

Let Y¹,…,Yⁿ be particles in Euclidean d-space driven by independent standard Brownian motions. They start independently from a common law μ₀, independently of the motions. For σ > 0 consider

```math
\begin{aligned}
dY_t^i&=V(m_t^n,Y_t^i)\,dt+\sqrt{2}\sigma\,dB_t^i,
& m_t^n&=\frac1n\sum_{j=1}^n\delta_{Y_t^j},\\
dX_t&=V(\mu_t,X_t)\,dt+\sqrt{2}\sigma\,dB_t,
& \mu_t&=\mathcal L(X_t),\quad X_0\sim\mu_0.
\end{aligned}
\tag{1}
```

Write πᵏₜ for the joint law of the first k particles and νₜ for their common one-particle law. Both depend on n. We use ordinary Euclidean distance on products, with no normalization by k. Write H for relative entropy with the law being tested in the first argument.

**Theorem 1.** Suppose μ₀ has finite fourth moment. Assume V satisfies the Lipschitz and dissipation bounds (3)–(4) below and the measure regularity (5)–(6). Then for all n ≥ 1 and 1 ≤ k ≤ n,

```math
\sup_{t\ge0}\left[
H(\pi_t^k\mid\mu_t^{\otimes k})+
W_2^2(\pi_t^k,\mu_t^{\otimes k})
\right]\le C\frac{k^2}{n^2}.
\tag{2}
```

The constant may depend on the coefficients, dimension, noise intensity and initial fourth moment. It is independent of the observation time and both particle counts.

Here are the precise assumptions. The drift is a vector-valued function on probability measures of finite second moment and points of Euclidean space. For some finite L,

```math
|V(m,x)-V(m',x')|
\le L\big(|x-x'|+W_1(m,m')\big).
\tag{3}
```

For some λ > 0 and every pair of square-integrable random vectors U and Z on a common probability space,

```math
\mathbb E\big[(U-Z)\cdot
(V(\mathcal L(U),U)-V(\mathcal L(Z),Z))\big]
\le-\lambda\mathbb E|U-Z|^2 .
\tag{4}
```

For the dependence on the measure we assume a measurable normalized first variation F with F(m,x,0) = 0 and

```math
V(m',x)-V(m,x)
=\int_0^1\int F((1-r)m+rm',x,y)\,(m'-m)(dy)\,dr .
\tag{5}
```

Uniformly in x and the laws, we require

```math
\begin{aligned}
\operatorname{Lip}_y F(m,x,\cdot)&\le L,\\
\operatorname{Lip}_y\big(F(m,x,\cdot)-F(m',x,\cdot)\big)
&\le L W_1(m,m').
\end{aligned}
\tag{6}
```

We can enlarge L at will. There is no upper bound on L/λ.

**Corollary 2.** Theorem 2.8 of Arnese and Lacker [1, v1] holds under parts (1) and (2) of their Assumption (UiT) alone. This answers the small-interaction question in Section 2.3 of that paper.

Indeed their initial transport inequality gives subgaussian tails and hence a fourth moment. Their monotonicity hypothesis is exactly (4). Their smoothness class gives (3), (5) and (6). To make this comparison explicit, use the flat derivative with the sign chosen for (5). Integrate along a mixture segment and bound the change in its last spatial variable by the bound on the first Wasserstein derivative. To obtain the second line of (6), apply the same calculation to the first Wasserstein derivative with its point arguments fixed. Its flat derivative in the law has Lipschitz constant in the new point bounded by the supremum norm of the second Wasserstein derivative. Pairing with the difference of measures by coupling therefore gives

```math
\sup_{x,y}|D_m V(m,x,y)-D_m V(m',x,y)|
\le \sup\|D_m^2 V\|\,W_1(m,m').
```

Integrate in the first derivative's point variable along a line segment to obtain (6). The bounded first spatial derivative gives the remaining part of (3). These arguments use only the first two measure derivatives in the regularity assumption of [1].

**Corollary 3.** For a pairwise drift

```math
V(m,x)=\int \phi(x,y)\,m(dy)
```

with globally Lipschitz φ for which V satisfies (4), the conclusion holds. In particular it holds for

```math
V(m,x)=-\nabla U(x)-\int\nabla W(x-y)\,m(dy),
\quad
D^2U\ge\lambda I,\quad D^2W\ge0,
\tag{7}
```

when W is even and both gradients are Lipschitz. The strength of the convex interaction in (7) is arbitrary.

For a pairwise drift take F(m,x,y) = φ(x,y) − φ(x,0). For (7), apply the monotonicity of the confinement gradient. The remaining term on the left of (4), using coupled points (X,Z) and an independent copy (X′,Z′), is

```math
-\frac12\mathbb E\left[
\big((X-X')-(Z-Z')\big)\cdot
\big(\nabla W(X-X')-\nabla W(Z-Z')\big)\right]\le0.
```

The empirical normalization in (1) includes the diagonal. It is zero for the interaction in (7).

## Why a one-particle calculation matters

A bound of order one on the entropy of all n particles generally gives only order k/n by subadditivity. The sharper square rate was developed in the entropy hierarchy approach of Lacker [2], Lacker and Le Flem [3] and Arnese and Lacker [1]. The uniform-time estimate in [1] requires a small interaction. The arbitrary-strength convex result for equilibrium Gibbs laws in Ren and Wang [4] leaves the evolution from an independent initial law to be controlled.

We estimate a conditional drift directly, without absorbing a term at the next level of a hierarchy. Put A = (Y¹ₜ,…,Yᵏₜ). The central estimate is

```math
\left\|\mathbb E[V(m_t^n,Y_t^i)\mid A]
        -V(\nu_t,Y_t^i)\right\|_{L^2}
       \le C\frac{\sqrt k}{n},\qquad i\le k .
\tag{8}
```

The reference law here is the actual one-particle marginal. Taking k = 1 first yields a drift error of order 1/n for this law. Displacement dissipation then bounds its Wasserstein distance to the nonlinear limit by the same order. This is why no smallness assumption enters when we replace νₜ by μₜ in the general estimate.

The proof of (8) has two parts. First we remove correlations between the observation A and the random field evaluated at the observed position. This step uses no differentiability. Second we estimate the bias of the mean field at a fixed point by a two-variable resampling argument. Only the second step uses (5)–(6). For pair interactions that bias is identically zero.

# 2. How much can one noise change?

For a configuration z let m(z) be its empirical probability and write bᵢ(z) = V(m(z),zᵢ). Two consequences of the assumptions will be used repeatedly. Coupling empirical laws by matching labels, then applying (4) to a uniform label, gives

```math
\begin{aligned}
|b_i(z)-b_i(z')|&\le L|z_i-z'_i|+\frac L n\sum_j |z_j-z'_j|,\\
(z-z')\cdot(b(z)-b(z'))&\le-\lambda |z-z'|^2 .
\end{aligned}
\tag{9}
```

Also, for each fixed probability m,

```math
(x-y)\cdot(V(m,x)-V(m,y))\le-\lambda|x-y|^2 .
\tag{10}
```

To see this, take a coupling that is diagonal with law m with probability 1−ε, and equal to (x,y) with probability ε. Divide (4) by ε and send ε to zero using (3).

These bounds give global strong solutions by the usual Lipschitz construction, using iteration in the law for the second equation of (1). Their second moments per particle are bounded uniformly in time. Indeed, in Itô's formula for the squared length use (9) against the zero configuration and absorb the inner product with the constant drift at zero into half the quadratic decay. Divide by n and use exchangeability. For the limit use (4) against the constant zero random variable. On each finite interval all conditional drifts below are therefore square integrable in space and time.

Fix t and put all the randomness of particle j in one independent input ξⱼ, its initial state and its Brownian path up to t. Write Yᵢ(ξ) for its endpoint as a function of the vector of inputs. Since the noise is additive the integral equations make sense for arbitrary continuous driving paths.

For two versions of one input j, define a nonnegative cost Rⱼ as follows. Partition [0,t] backwards from t into intervals of length one, using a possibly shorter first interval at zero. Write Iₗ = [aₗ,bₗ] for the interval ending at t−ℓ. Omit zero-length intervals. For some fixed c with 0 < c < λ put

```math
R_j=e^{-ct}|\xi_j(0)-\xi'_j(0)|
+\sqrt{2}\sigma\sum_{\ell\ge0}e^{-c\ell}
\sup_{s\in I_\ell}
\left|(B^j_s-B^j_{a_\ell})-({B'}^j_s-{B'}^j_{a_\ell})\right|.
\tag{11}
```

Here ξⱼ(0) denotes the initial state. For independent versions the fourth moment of Rⱼ is bounded uniformly, by the Brownian maximal inequality and the summable weights. The same bound applies to any pair with the specified marginals.

**Lemma 4.** If inputs differ only at j then

```math
|Y_i(\xi)-Y_i(\xi')|
\le C(\mathbf 1_{\{i=j\}}+n^{-1})R_j .
\tag{12}
```

The same bound holds at the start of the last time interval using the same Rⱼ and an enlarged constant.

**Proof.** Consider first two solutions driven by identical noises for a duration r, starting with differences dᵢ in the coordinates. Write dᵢ(s) for the evolving difference, with either fixed orientation. Suppose

```math
|d_j|\le A,\qquad |d_i|\le A/n \quad (i\ne j).
```

The total Euclidean norm after s units is at most 2A exp(−λs) by (9). For the vector off j, denote its norm by r₋(s). First compare configurations that agree at j, using the second inequality in (9). Then account for changing coordinate j alone by the first inequality. This gives

```math
r_-'(s)\le-\lambda r_-(s)+\frac{L}{\sqrt n}|d_j(s)|,\qquad
r_-(s)\le C A(1+s)e^{-\lambda s}/\sqrt n .
```

Norm inequalities at zero follow by regularization or the upper right derivative. In particular the sum of the coordinate lengths is at most C A(1+s) exp(−λs). For i different from j, (10) and (3) now give

```math
\frac{d}{ds}|d_i(s)|\le-\lambda |d_i(s)|+
\frac{L}{n}\sum_h |d_h(s)| .
```

Integration gives the off-diagonal bound C A(1+r²) exp(−λr)/n. This is where using the full dissipativity first avoids a restriction on L.

Change the initial state alone and then replace the increments of noise j on one interval at a time. On the changed interval the paths start equally for an increment replacement. If A is the size of the changed noise increment in supremum norm including the diffusion coefficient, (9) and Grönwall first bound the sum of the coordinate differences by C A, and next each individual difference off j by C A/n. Beyond that interval the noise increments agree. Apply the preceding decay estimate, absorbing the polynomial in the slower exponential of (11), and sum. Stopping at the start of the last interval changes each of the earlier exponential weights by at most a fixed factor. ∎

We use the following elementary fact about drift controls. Suppose a process solves a Lipschitz diffusion equation with an additional adapted drift u and Brownian coefficient √2 σ. The entropy of its endpoint law relative to the uncontrolled endpoint law with the same initial distribution is at most

```math
\frac1{4\sigma^2}\mathbb E\int |u_s|^2\,ds .
\tag{13}
```

The same assertion applies to a designated output of a system driven in only some coordinates when the control is in those coordinates, and the uncontrolled output is uniquely determined by the initial data and Brownian inputs. To verify this for bounded energy, change measure so that the Brownian motion plus the integrated control divided by √2 σ is Brownian. The exponential martingale has conditional mean one at the initial time, so the initial distribution is unchanged. The relative entropy of the original measure with respect to the changed one is the right side of (13). Project to the output by data processing. For finite expected energy, stop the control when its energy reaches a deterministic bound and continue without control. The outputs so obtained agree with the original up to the stopping event, whose probability tends to zero. Lower semicontinuity proves (13).

# 3. What can the observed positions detect?

Fix t > 0 and 1 ≤ k ≤ n. Condition on the outside inputs e = (ξₖ₊₁,…,ξₙ), leaving the first k inputs random. Write Pₑ for the resulting probability law of A. We take the version obtained by solving the integral equations with the specified outside paths. For j > k let e⁽ʲ⁾ be the environment after replacing input j by another one. The cost Rⱼ depends only on the two outside inputs compared.

**Lemma 5.** For any such pair of environments,

```math
H(P_e\mid P_{e^{(j)}})\le C\frac{k}{n^2}R_j^2 .
\tag{14}
```

**Proof.** Start a second system with the changed environment and exactly the same observed inputs. Couple in this way until s = max(0,t−1). Denote the second system by Y′ and put dₗ = Y′ˡₛ − Yˡₛ. By Lemma 4 the sum of the lengths of all dₗ is at most C Rⱼ. Each of the first k lengths is at most C Rⱼ/n. Moreover these first k differences vanish if s = 0.

From s to t prescribe the observed coordinates of the second system by

```math
{Y'}_r^l=Y_r^l+\frac{t-r}{t-s}\,d_l,\qquad l\le k .
```

Evolve its other coordinates by their integral equations in the changed environment with these observed paths. This construction is adapted in the randomness of the first k inputs. The sum of the lengths of the differences throughout this interval is at most C Rⱼ. Indeed the prescribed differences have this bound in sum. The other differences have initial sum at most C Rⱼ, total noise perturbation at most Rⱼ in supremum norm, and total drift discrepancy bounded by 2L times the sum of all differences by (9). Apply Grönwall on an interval of length at most one.

The control in observed coordinate l of the second system is therefore

```math
u_r^l=b_l(Y_r)-b_l(Y'_r)-\frac{d_l}{t-s},
\qquad |u_r^l|\le C R_j/n .
```

Here t−s equals one whenever the numerator of the last term can be nonzero. The controlled endpoint in these coordinates has law Pₑ. With the control removed it would have the law from the changed environment. Formula (13) gives (14). The fixed paths need no stochastic calculus since only the observed Brownian motions enter the change of measure. ∎

We will use (14) through a weighted total variation estimate. For any two laws P and Q and any real test h,

```math
\left|\int h\,d(P-Q)\right|
\le \sqrt{H(P\mid Q)}
\left(2\int |h|^2\,d(P+Q)\right)^{1/2}.
\tag{15}
```

Factor the density difference as a difference times a sum of square roots relative to P+Q. Apply Cauchy–Schwarz and the bound on the integral of the squared difference of the roots by relative entropy. The latter follows by integrating the scalar inequality −log x ≥ 2(1−√x) under P.

## Decoupling a field at a random point

Use the random field and its pointwise mean

```math
G(\xi,x)=V(m_t^n(\xi),x),\qquad g_0(x)=\mathbb E G(\xi,x).
```

In this subsection superscript (j) on an input array means replacement of j alone by an independent copy. The same notation applies to an array in which some different inputs have already been changed. The two estimates on G used here are

```math
\operatorname{Lip}_xG\le L,\qquad
\sup_x |G(\xi,x)-G(\xi^{(j)},x)|\le C R_j/n .
\tag{16}
```

The second follows from (3) and (12) by averaging over the labels. Its uniformity in x is essential.

**Lemma 6.** For i ≤ k,

```math
\left\|\mathbb E[G(\xi,Y_i(\xi))\mid A]-g_0(Y_i(\xi))\right\|_2
\le C\sqrt{k}/n .
\tag{17}
```

**Proof.** Introduce an independent copy ζ of the entire input array. We will replace ξ by ζ inside G, keeping the evaluation point Yᵢ(ξ) unchanged in the final comparison.

First replace the observed inputs. Let S consist of the first k indices other than i. Write ξˢ for the array using ζ on S. There is a small dependence issue here. A concentration estimate at a fixed x cannot simply be used with x equal to the observed position. To separate these variables take a third independent array θ and let Z be the endpoint of particle i using θ on S and ξ elsewhere.

The conditional Efron–Stein inequality gives

```math
\mathbb E |Y_i(\xi)-Z|^2
   \le\sum_{j\in S}\mathbb E |Y_i(\xi)-Y_i(\xi^{(j)})|^2
   \le C k/n^2 .
```

Indeed, conditional on the inputs off S the left side before averaging is twice the conditional variance. The inequality is the tensorization of variance for the independent inputs in S, applied componentwise. Now condition on the inputs off S and on θ. The point Z is fixed, and the fields G(ξ,Z) and G(ξˢ,Z) are identically distributed independent copies conditionally. Another application of the same inequality, this time with (16), yields

```math
\mathbb E |G(\xi,Z)-G(\xi^S,Z)|^2\le C k/n^2 .
```

Move the evaluation point back to Yᵢ(ξ) in both fields by Lipschitz continuity. Changing the remaining input i inside the field costs at most C/n in the second-moment norm by (16). Thus changing all k observed inputs inside G costs at most C√k/n in that norm, with the original random argument in place.

Next replace the outside inputs, in increasing order. Fix one real component of the field. For j > k let Δⱼ(x) be the field component using ζ up to index j−1 and ξ thereafter, minus the component using ζ up to index j and ξ thereafter. Conditional on e and ζ, this difference is a fixed function of x. It changes sign under the swap ξⱼ ↔ ζⱼ. For any bounded real test f of the observed endpoint, conditioning and then averaging with the swapped expression gives the exact identity

```math
\mathbb E\big[f(A)\Delta_j(A_i)\big]
=\frac12\mathbb E\int f(a)\Delta_j(a_i)
                      \,(P_e-P_{e^{(j)}})(da) .
\tag{18}
```

In the second law only input j is changed in the actual particle system. The partially replaced arrays occur solely in the field difference.

Use (15), (14) and (16). The absolute value of (18) is bounded by

```math
C\frac{\sqrt{k}}{n^2}
\mathbb E\left[R_j^2
  \left(\int f^2\,d(P_e+P_{e^{(j)}})\right)^{1/2}\right]
\le C\frac{\sqrt{k}}{n^2}\|f(A)\|_2 .
```

The last step uses Cauchy–Schwarz, the uniform fourth moment in (11) and the fact that both random laws average to the same endpoint law. Summing costs at most C√k/n times the test norm. The wholly replaced field G(ζ,·) is independent of A. Its conditional mean when evaluated at Aᵢ is g₀(Aᵢ). Combining the two replacements and using duality in the space of square-integrable tests proves (17). ∎

# 4. The bias of a nonlinear drift

For a pair interaction g₀(x) equals V(νₜ,x) by exchangeability. For a nonlinear drift the correct comparison uses the effect of replacing an input on the first variation of V. An estimate using the distance of the empirical measure to νₜ directly would lose the required dimension-independent exponent.

**Lemma 7.** Under (5)–(6),

```math
\sup_x |g_0(x)-V(\nu_t,x)|\le C/n .
\tag{19}
```

**Proof.** Fix x and a mixture parameter r between zero and one. Write

```math
D(\xi,y)=F((1-r)\nu_t+r m_t^n(\xi),x,y) .
```

The second bound of (6), Lemma 4 and the coupling matching labels imply

```math
\operatorname{Lip}_y\big(D(\xi,\cdot)-D(\xi^{(j)},\cdot)\big)
\le C R_j/n .
\tag{20}
```

By the normalization and the first bound of (6) all terms below are integrable. By (5) and exchangeability, the difference in (19) before taking lengths is the integral over r of

```math
\mathbb E\left[D(\xi,Y_1(\xi))-D(\zeta,Y_1(\xi))\right],
```

where ζ is again an independent copy. Indeed the expectation of the second term integrates the field against the nonrandom law νₜ, while the first integrates it against the empirical measure.

Replace the field inputs one at a time from 1 to n and denote the successive differences by ΔⱼD, with the same ordering and sign as in (18). Swapping ξⱼ and ζⱼ now gives

```math
\mathbb E\,\Delta_j D(Y_1(\xi))
=\frac12\mathbb E\left[\Delta_jD(Y_1(\xi))
                 -\Delta_jD(Y_1(\xi^{(j)}))\right] .
```

By (20) for the partially replaced field and (12) for the actual position, the length of this vector is at most

```math
\frac C n\left(\mathbf 1_{\{j=1\}}+\frac1n\right)
\mathbb E R_j^2 .
```

Summing in j and integrating in r proves (19). ∎

Lemmas 6 and 7 give (8). We used the fourth moment only in the last estimate of Lemma 6. The bound at t = 0 also follows by the same argument with endpoint laws independent of the outside environment.

# 5. From the observed drift to the entropy bound

Define a drift in kd dimensions by conditional expectation,

```math
\bar b_{k,t,i}(A)=\mathbb E[V(m_t^n,Y_t^i)\mid A],\qquad 1\le i\le k .
```

Use a jointly measurable version obtained by disintegrating also in time on finite intervals. All estimates on the drift are needed only almost everywhere in time. By the mimicking theorem of Brunick and Shreve [5, Corollary 3.7], there exists a weak solution

```math
d\bar Y_t=\bar b_{k,t}(\bar Y_t)\,dt+\sqrt{2}\sigma\,d\bar B_t,
\qquad \mathcal L(\bar Y_t)=\pi_t^k
\tag{21}
```

on any given finite interval starting at zero. Indeed the original k coordinates have integrable drift and constant covariance, and the projection in that theorem conditions on the current vector of positions. We use only the one-time laws of this weak solution. In particular we do not identify its path law with that of the tagged particles.

## First compare the one-particle laws

For k = 1 solve the limiting equation on the same space as (21), with the same starting point and Brownian motion. Write h(t) for the expectation of the squared distance between these processes. Split the drift difference into the error in (8) with k = 1 and the difference between V(νₜ,Ȳₜ) and V(μₜ,Xₜ). The two random variables have exactly the laws used in those two drift arguments. By (4) and Cauchy–Schwarz,

```math
\frac12 h'(t)\le-\lambda h(t)+\frac C n\sqrt{h(t)},\qquad h(0)=0 .
```

Young's inequality and integration yield

```math
W_2(\nu_t,\mu_t)\le C/n .
\tag{22}
```

Estimating the law error in the drift by its Lipschitz constant before applying dissipation would instead have required small interaction.

## Next compare k-particle laws

Put vₜ(z) = (V(μₜ,zᵢ))ᵢ for the product drift. Equations (3), (8) and (22) imply, with the unnormalized product norm,

```math
\mathbb E|e_t|^2\le C k^2/n^2,\qquad
e_t=\bar b_{k,t}(\bar Y_t)-v_t(\bar Y_t) .
\tag{23}
```

Indeed each squared coordinate error is at most C(k+1)/n² in expectation. Couple (21) synchronously, with the same initial vector, to the product diffusion driven by vₜ. Its marginals are the required product laws by independence of the initial coordinates and Brownian motions. Using (10) in each coordinate and (23) in the same squared-distance calculation gives

```math
W_2^2(\pi_t^k,\mu_t^{\otimes k})\le C k^2/n^2 .
\tag{24}
```

## Convert the bound to entropy on a short interval

For t ≤ 1, (13) and (23), with v as reference and e as control, give (2) directly together with (24). For t > 1 put s = t−1. Sample w, conditionally on Ȳₛ, from an optimal coupling of its law with the product limit at s. This uses a fresh independent seed, so the future Brownian increments remain Brownian relative to the enlarged filtration. On [s,t] set

```math
Z_r=\bar Y_r+(t-r)(w-\bar Y_s).
```

This process starts with the product law at s and ends with the tagged law at t. Its extra drift relative to v is

```math
u_r=e_r+v_r(\bar Y_r)-v_r(Z_r)-(w-\bar Y_s).
```

By Lipschitz continuity in the spatial variable, (23) and (24),

```math
\mathbb E\int_s^t |u_r|^2\,dr
\le C\left(\int_s^t\mathbb E|e_r|^2\,dr+
             \mathbb E|w-\bar Y_s|^2\right)
\le C k^2/n^2 .
```

The uncontrolled process started with this same law at s ends with the product limit at t. Apply (13) to finish the proof of Theorem 1. ∎

# 6. The exponent is optimal

A linear example as in [3] makes the dependence on k visible. In dimension one use

```math
V(m,x)=-a x-b\left(x-\int y\,m(dy)\right),\quad a,b>0,
\qquad \mu_0=N(0,v),\quad v=\sigma^2/(a+b) .
```

The limit stays at μ₀. Orthogonal decomposition in particle space gives Ornstein–Uhlenbeck motions with decay a+b on the orthogonal complement of the constant vector and a in the constant direction. The former retain variance v and the latter has variance

```math
v+(\sigma^2/a-v)(1-e^{-2at}) .
```

Consequently the covariance of the first k positions divided by v has eigenvalues 1 with multiplicity k−1 and 1+cₜ k/n with cₜ = (b/a)(1−exp(−2at)). Their relative entropy against the product is

```math
\frac12\left(c_t k/n-\log(1+c_t k/n)\right) .
```

At any fixed positive time this is bounded below by a positive constant times (k/n)² throughout 1 ≤ k ≤ n. In this example b/a can be arbitrarily large.

# References

[1] Manuel Arnese and Daniel Lacker. [Sharp propagation of chaos for mean field Langevin dynamics, control, and games](https://arxiv.org/abs/2603.10988v1). 2026. Assumption (UiT), Theorem 2.8 and the discussion in Section 2.3.

[2] Daniel Lacker. [Hierarchies, entropy, and quantitative propagation of chaos for mean field diffusions](https://doi.org/10.2140/pmp.2023.4.377). Probability and Mathematical Physics 4 (2023), 377–432.

[3] Daniel Lacker and Luc Le Flem. [Sharp uniform-in-time propagation of chaos](https://doi.org/10.1007/s00440-023-01192-x). Probability Theory and Related Fields 187 (2023), 443–480.

[4] Zhenjie Ren and Songbo Wang. [Size of chaos for Gibbs measures of mean field interacting diffusions](https://doi.org/10.1007/s00440-025-01435-z). Probability Theory and Related Fields, published online 2025. See Proposition 5 in [the author version](https://arxiv.org/abs/2411.14236v3).

[5] Gerard Brunick and Steven Shreve. [Mimicking an Itô process by a solution of a stochastic differential equation](https://arxiv.org/abs/1011.0111). Annals of Applied Probability 23 (2013), 1584–1628. Corollary 3.7.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
