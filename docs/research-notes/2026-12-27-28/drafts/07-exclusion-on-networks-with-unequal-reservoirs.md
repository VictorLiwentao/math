# Cutoff for exclusion with unequal reservoirs on arbitrary networks

**Wentao Li and Codex (OpenAI) · 27 December 2026**

For symmetric exclusion on an arbitrary finite network with Bernoulli reservoirs whose densities stay bounded away from zero and one, we prove that the total variation mixing window is at most a constant times the inverse of the lowest eigenvalue of the killed one-particle walk. In particular, the product condition is necessary and sufficient for cutoff, as conjectured by Hong-Quan Tran. The reservoirs may have different densities. The main difficulty is to obtain a variance estimate from a deterministic start without any lower bound on the rates of exchange or refresh at individual sites.

# 1. The product condition

Let V be a finite connected network. An unordered pair {i,j} exchanges its two occupation bits at rate cᵢⱼ = cⱼᵢ ≥ 0. Independently, site i replaces its bit by a Bernoulli bit of mean qᵢ at rate κᵢ ≥ 0. We suppose that some κᵢ is positive and that δ ≤ qᵢ ≤ 1−δ at every active reservoir, for a fixed δ > 0. Write Pₜ for the semigroup, π for the stationary law and d(t) for the maximum total variation distance to π over deterministic starts. Put

```math
 (Lw)_i=\kappa_i w_i+\sum_j c_{ij}(w_i-w_j),\qquad
 \lambda=\min\operatorname{spec}(L)>0,\qquad
 t_\varepsilon=\inf\{t:d(t)\le\varepsilon\}.
```

**Theorem 1.** For every 0 < γ < 1 there are positive constants C and c depending only on δ and γ such that

```math
 d(t_\gamma+s)\le C e^{-c\lambda s}\qquad(s\ge0).
```

Consequently, along any sequence of such networks, worst-case total variation cutoff holds if and only if λ times the mixing time at one fixed level tends to infinity. In that case the same holds at every fixed level.

In the equal-density case the stationary law is a product and the product criterion is due to Salez. With unequal densities the stationary law need not be a product. We will use two separate properties of the process. Exchanges preserve real stability of the generating polynomial, which controls variances under the law at a single time. Independent randomness supplied by the reservoirs gives a second, local control by product measures. At a deterministic start some sites have not yet received any reservoir randomness. Handling those sites is the main part of the proof.

## 1.1. A variance estimate suffices

Let

```math
 p(t)=e^{-tL}{\bf1}, \qquad S(t)=\sum_i p_i(t)^2.
```

In the graphical construction trace each site backward through swaps, stopping at its first refresh. Write A for the set of sites whose paths reach time zero. Its law is exclusion from the full configuration with zero-valued reservoirs, and Pr(i ∈ A) = pᵢ(t). The difference of the means from the full and empty starts is also p(t).

**Theorem 2.** For a deterministic initial state, let μ denote its law at time t. For every 0 ≤ F ≤ 1 and s ≥ 0,

```math
 \operatorname{Var}_{\mu}(P_s F)
 \le C_\delta\left(e^{-c_\delta\lambda s}+\sqrt{S(t)}\right).
```

We prove this in Sections 2–6. Here is how it gives Theorem 1. The law at time t from a deterministic start, and π by passage to the limit, have nonpositive pair covariances by real stability. The linear statistic with coefficients pᵢ(t) has variance at most S(t) under all three laws. Its two extreme means differ by S(t), hence one differs from the stationary mean by at least S(t)/2. Chebyshev's inequality gives

```math
 d(t)\ge 1-C/S(t).
```

In particular, at the mixing time of level γ we have S ≤ C/(1−γ). At time s/2 thereafter, symmetry of L gives S(t) ≤ C exp(−λs)/(1−γ). Theorem 2 applies to μ at this time. It also gives the bound with the second term omitted for π by taking t to infinity.

Two probability measures at distance at most γ share a submeasure of mass at least 1−γ. Integrating squared deviations from their two means over this submeasure yields

```math
 |\mu f-\pi f|^2
 \le \frac{2}{1-\gamma}
 \left(\operatorname{Var}_{\mu}f+\operatorname{Var}_{\pi}f\right).
```

Apply this to the image of F under the semigroup for the remaining time s/2 and take the supremum. This gives the claimed exponential bound. Conversely a linear statistic given by a lowest eigenvector of L, centered at stationarity, is a semigroup eigenfunction. Normalizing its sup norm to one yields d(t) ≥ exp(−λt)/2. If λ times one mixing time stayed bounded along a subsequence, this inequality would separate it by a fixed ratio from the mixing time at a sufficiently small fixed level, precluding cutoff. ∎

## 1.2. The proof of Theorem 2

We first prove exponential variance decay for every product start with biases bounded away from the endpoints. In that case a pathwise comparison of bit flips to exchanges gives the correct spectral parameter λ even on very inhomogeneous graphs.

It remains to transfer this estimate to μ. Imagine undoing a small amount of independent bit noise at every site of μ, then adding the noise back. The inverse kernel has negative entries. We prove that a large portion of the resulting signed joint law can be used as a positive measure. Its conditional first and second moments suffice to compare variances. The restriction depends on two random subsets of sites. Their exceptional probability is controlled by the squared survival probabilities S(t), even when the expected number of surviving paths is large.

# 2. Stability and a comparison on paths

For a law on bit strings its generating polynomial is the expectation of the product of the variables at the occupied sites. A multiaffine real polynomial is stable if it does not vanish when every variable has positive imaginary part. We use the following facts from Borcea, Brändén and Liggett.

* Products of independent Bernoulli laws are stable. Partial symmetrization in any two variables, specialization to real numbers and differentiation preserve stability, allowing the zero polynomial.

* A stable multiaffine polynomial f satisfies the Rayleigh inequalities at all real arguments.

* A stable generating polynomial with nonnegative coefficients has a stable homogeneous extension, obtained by adding one homogenizing variable. Polarizing that variable preserves stability.

In formulas the second assertion is

```math
 f_i f_j-f f_{ij}\ge0\qquad(i\ne j),
```

where subscripts denote derivatives. No sign condition on the evaluation point is needed. In particular, a stable probability law has nonpositive pair covariances. Stability is preserved by the exclusion process. Indeed each edge semigroup is a partial symmetrization, and each refresh semigroup can be realized by a partial swap with a fresh independent bit followed by discarding that register. Use the finite-dimensional product formula and closure under limits.

Write xⁱ for the result of flipping bit i, and xⁱʲ for the result of exchanging bits i and j. For a function g on the cube set Δᵢg(x) = g(xⁱ)−g(x).

**Lemma 3.** For every stable probability law ξ,

```math
 \operatorname{Var}_\xi g\le\sum_i \mathbb E_\xi(\Delta_i g)^2.
```

**Proof.** Homogenize and polarize to get a stable law on sets X of a fixed size k, with the original law as a projection. Extend g to ignore dummy coordinates. We show that the variance is at most the expected sum over i ∈ X of the squared changes on deleting i.

For the homogeneous law put mᵢ = Pr(i ∈ X) and let Σ be the covariance matrix of the indicator vector of X. Then Σ ≤ diag(m) in the positive semidefinite order. Indeed the generating polynomial is log-concave at the all-ones vector. To see this directly, its restriction to any real line through that vector has only real roots, by homogeneity and stability in the positive direction. Taking the Hessian of its logarithm gives the stated matrix inequality.

Reveal a uniformly random element I of X. The variance of the conditional mean of g is

```math
 \frac1k\sum_{i:m_i>0}
 \frac{\operatorname{Cov}(g,{\bf1}_{i\in X})^2}{m_i}
 \le \frac1k\operatorname{Var}g
```

by the matrix inequality and Cauchy–Schwarz. Given I, the rest is stable of size k−1. Induction bounds the remaining conditional variance by the expected deletion sum excluding I, which averages to (k−1)/k times the full sum. Rearranging proves the assertion for k > 1. For k = 1 compare g to its value at the empty set. The case k = 0 is immediate. ∎

**Lemma 4.** Let ξ be any mixture of product measures with all biases in [a,1−a], for some 0 < a < 1/2. Then

```math
 \lambda\sum_i\mathbb E_\xi(\Delta_i g)^2
 \le C_a\left[
 \sum_{i<j} c_{ij}\mathbb E_\xi(g(x^{ij})-g(x))^2
 +\sum_i\kappa_i\mathbb E_\xi(\Delta_i g)^2\right].
```

**Proof.** By linearity and independent randomization of the biases, it suffices to prove the assertion for a product with just two possible biases, a and 1−a. Call them the two types. Let bᵢ be the L² norm of Δᵢg, and let ℓᵢⱼ be the L² norm of the change under the corresponding swap.

For every simple path from i to j we claim

```math
 b_i\le C_a\left(b_j+\sum_{e\ {\rm on\ path}}\ell_e\right).
```

First take two successive vertices u,v of the initial type along the path. All intermediate vertices have the other type. Exchange the endpoints by adjacent swaps going along the subpath and back, omitting the final edge of the outward trip on the way back. At every prefix of this word the permuted product differs in type at at most two sites. Its density relative to the initial product is therefore bounded by a constant depending only on a.

To flip u, perform this exchange, flip v, and undo the exchange. After the flip the density bound still costs only one additional changed coordinate. At the middle of the word the exchange of u and v preserves the original product exactly. The triangle inequality therefore gives

```math
 b_u\le b_v+C_a\sum_{e\in[u,v]}\ell_e.
```

The coefficient of bᵥ is exactly one. Sum these inequalities along the successive vertices of the initial type. On the final stretch to j, all vertices after the last initial-type vertex have the other type. Move the bit to j by adjacent swaps, flip there and reverse the swaps. The same density bound holds at all stages, with a constant factor now allowed on bⱼ. This proves the claim.

Define wᵢ as the minimum of bⱼ plus path length from i to j, over all j, with edge lengths ℓ. Then bᵢ ≤ Cₐ wᵢ, wᵢ ≤ bᵢ and |wᵢ−wⱼ| ≤ ℓᵢⱼ on each edge. Applying the Rayleigh inequality for L to w proves the lemma. ∎

**Proposition 5.** For a product initial law ξ with biases in [a,1−a], where 0 < a ≤ δ and a < 1/2,

```math
 \operatorname{Var}_{\xi}(P_sF)\le e^{-c_a\lambda s}
 \qquad (0\le F\le1).
```

**Proof.** At every later time the law is stable. Conditional on the swap and refresh history, each site receives a bit from a distinct initial or reservoir register. Thus the law is also a mixture as in Lemma 4. For 0 ≤ u ≤ s differentiate

```math
 V(u)=\operatorname{Var}_{\xi P_u}(P_{s-u}F).
```

The derivative is the expected sum of the squared jumps of the current test function times their rates. Each refresh gives at least δ times the squared change on flipping the site, multiplied by the refresh rate. The two lemmas give V′ ≥ cₐλV. Since V(s) ≤ 1 this proves the proposition. ∎

# 3. Conditioning on a large random set

Here we prove an estimate for any random set A with stable generating polynomial f. We will use it for the surviving paths at time t. Let pᵢ = Pr(i ∈ A), S = Σᵢ pᵢ². For a subset D of the ground set let y(D) have coordinates −u on D and 1 elsewhere, with u > 0 small. Say that y is admissible if f(y) > 0 and all the coefficients of f(y+z) in z are nonnegative. At an admissible point put

```math
 r_i=\frac{f_i}{f},\quad
 M_{ij}=r_i r_j-\frac{f_{ij}}f,\quad
 B=\sum_i r_i^2 .
```

Write B(D) for this value at y(D), setting it to infinity if the point is inadmissible. All entries of M are nonnegative, including Mᵢᵢ = rᵢ², and Mᵢⱼ ≤ rᵢrⱼ. Increasing the coordinates preserves admissibility and decreases each rᵢ because ∂ⱼrᵢ = −Mᵢⱼ. Thus B(D) is increasing under inclusion.

**Lemma 6.** Fix 0 < ρ < 1. One can choose u > 0 depending only on ρ so that, if D includes each site independently with probability 1−ρ, then for 0 < b ≤ 10⁻⁴,

```math
 \Pr\{B(D)>b\}\le C_\rho S/b.
```

Moreover, at any D with B(D) ≤ 10⁻⁴, adding or removing site j keeps the point admissible and changes B by at most C B(D) rⱼ(y(D)).

**Proof.** For a decrease of coordinate j by d ≥ 0, as long as drⱼ < 1 we have the exact update

```math
 r_i^{\,\rm new}=r_i+\frac{d M_{ij}}{1-dr_j}.
```

Admissibility persists. In fact for any mixed partial of f not involving j, its derivative in j is at most rⱼ times that partial. This follows by successive Rayleigh inequalities on the translated polynomial and its derivatives. If a denominator vanishes, first evaluate at a small positive translation and take a limit. Thus all the translated coefficients remain nonnegative. For d ≤ 2 and B ≤ 10⁻⁴, the formula yields

```math
 0\le B^{\rm new}-B\le 3d\sum_i r_i M_{ij}\le 3d B r_j .
```

The reverse move is bounded by applying the same estimate from the smaller set, where the rᵢ are smaller. This proves the last assertion.

To prove the first statement, let T = log(1/ρ). Choose 0 < u < 1 so that q₀ = (1+u)ρ²−u > 0. Start all coordinates at q₀ and let each unselected coordinate follow the same deterministic curve

```math
 q'(s)=2(q(s)+u),\qquad q(0)=q_0,\qquad q(T)=1.
```

Independently, at rate one each unselected coordinate becomes selected and moves permanently to −u. At time T the selected set has the required distribution.

Initially rᵢ ≤ pᵢ/q₀. To see this, homogenize f with a single additional variable. Evaluating the original variables at q₀ and the extra one at 1 gives the same logarithmic derivatives in the original variables, after multiplying by q₀, as evaluating the original variables at 1 and the extra one at 1/q₀. The mixed Rayleigh inequality with the extra variable shows that this last derivative is at most pᵢ. Equivalently one can polarize the extra variable before applying Rayleigh.

Stop upon B reaching or exceeding b, stopping immediately if the initial value is already that large. Before stopping, the continuous drift of B is

```math
 -4(q+u)\sum_{j\ {\rm unselected}}\sum_i r_i M_{ij}.
```

The jumps contribute at most three times the same sum multiplied by q+u, by the preceding update with d = q+u. The stopped process is a nonnegative supermartingale, including the jump at which it stops. The probability of stopping by T is at most S/(q₀² b). This proves the lemma. ∎

The negative argument −u in this lemma matters. Conditioning only on avoiding D would correspond to zero. A small excursion past zero is what permits the inverse noise operation in the next section.

# 4. Signed observations of the terminal configuration

From here on fix t > 0, μ and A as in Section 1. In Lemma 6 take ρ = δ/16, and fix the corresponding u and B. We call a set small if B on that set is at most 10⁻⁴. This refers to the logarithmic derivatives alone. Such a set may contain almost all the sites.

An observation of value e ∈ {0,1} at site i gives weight 1 if the bit is e, and weight wᵢ otherwise. We allow −β ≤ wᵢ ≤ 1, for a sufficiently small β > 0 depending only on δ. Unobserved coordinates have weight 1. We use distinct coordinates for the observations and write W for the product of their weights. Denote the sites observed as ones and zeros by D₁ and D₀, respectively.

**Lemma 7.** If both observation sets are small, then μ(W) > 0. At every unobserved coordinate i,

```math
 \frac{\delta}{2}\le\frac{\mu(X_iW)}{\mu(W)}
                  \le1-\frac{\delta}{2}.
```

The statement continues to hold for arbitrary product initial biases in [0,1] with the same network, rates and allowed reservoir range.

**Proof.** We give the monotonicity argument explicitly, as some of the weights can be negative. First approximate the process by a finite sequence of partial swaps, using a separate fresh bit for every reservoir operation. The no-refresh set is determined by the swap network and is independent of all input biases.

For any chosen input bit, the joint generating polynomial of the terminal bits together with the complement of that input bit is stable. Initially the factor for that input and its complement is a nonnegative linear form in two variables. The rest follows by partial symmetrizations and discarding unused registers. Real weights on any subset of terminal bits are allowed when applying the two-variable Rayleigh inequality on the remaining coordinates. Indeed weighting and summing out a bit is a real specialization up to a real scalar, or a derivative for a zero constant weight.

We proceed by induction on the number of observations, simultaneously for all input biases in the stated ranges. The unobserved means at step zero are bounded by considering all initial bits zero with reservoir bias δ, or the complementary case. At a site i the lower bound is δ(1−pᵢ), which suffices whenever B of the empty set is small. If the empty set is not small the lemma has no instances.

Given the conditional bounds at one step, adding one observation multiplies the mass by at least δ/2−β. Thus the required denominators at the next step are positive. At fixed observations the unobserved mean increases with each input bias. Indeed at an interior bias its derivative is the weighted covariance with the input divided by the Bernoulli variance of that input. The covariance is nonnegative by Rayleigh with its complement. Endpoints follow by continuity.

Among the observations, favoring a one at another site decreases the unobserved mean, by the Rayleigh inequality for two terminal bits. More explicitly, if the weight for zero is w and for one is 1, the ratio for the remaining mean is increasing in w. Interchanging the two weights reverses the monotonicity. These conclusions hold along the whole parameter intervals by the positivity just proved. Therefore a lower bound is obtained by dropping the observations of zeros, taking w = −β at every observed one, and choosing all initial bits zero and all reservoir biases δ.

In this last process, conditional on the no-refresh set A, all other sites have independent Bernoulli bits of mean δ. Let d = δ−β(1−δ), and choose β so small that β < δ/8 and β/d ≤ u. The weighted mass and the conditional mean at i are

```math
 d^{|D_1|} f(y),\qquad \delta(1-r_i(y)),
 \qquad y_j=\begin{cases}
 -\beta/d&j\in D_1,\\
 1&j\notin D_1 .
 \end{cases}
```

Here f is the generating polynomial of A. The ratio formula uses yᵢ = 1. By monotonicity from the point used to define B(D₁), rᵢ(y) ≤ 1/100. Complementation gives the upper bound.

We finish by justifying the finite approximation. For a fixed small set in the limit, the translated coefficients at y(D) need not all be strictly positive. At the evaluation used in the proof choose β/d strictly less than u. The polynomial and first derivatives converge there and the limiting polynomial is positive. There are only finitely many subsets at a fixed network size. Hence for all sufficiently fine approximations the last ratio at every relevant subset is at least δ/2, and likewise for the complement. The induction for those subsets uses only these ratios, positivity and Rayleigh. Passing to the limit proves the lemma. ∎

# 5. Removing a little independent noise

Let K be the two-by-two channel that flips a bit with probability a, and let Q be its product on all sites. Choose a > 0 small enough that a < δ/8 and a/(1−a) < β. Define a signed row vector and signed conditional weights by

```math
 \nu=\mu Q^{-1}, \qquad R_y(z)=\frac{\nu(z)Q(z,y)}{\mu(y)}.
```

The law μ has full support for t > 0 by irreducibility. Each Rᵧ sums to one. No assertion of positivity is made on the whole cube.

For strings z,y and e ∈ {0,1}, let Dₑ(z,y) consist of sites where at least one of the two strings equals e. Put

```math
 B_e(z,y)=B(D_e(z,y)),\quad
 \mathcal C_b(y)=\{z:\max_e B_e(z,y)\le b\}.
```

In what follows b is less than a sufficiently small absolute constant. In particular we require 20b ≤ 10⁻⁴ and that adding one site to a set with B ≤ 8b multiplies the upper bound by at most 3/2. Lemma 6 allows these choices.

**Lemma 8.** The following two statements hold.

**(i)** The weights ν(z) on the set where both Bₑ(z,z) ≤ 8b are nonnegative and sum to at most one. Moreover

```math
 \sum_y\mu(y)\sum_{z\in\mathcal C_b(y)}R_y(z)
 \ge 1-C_\delta S(t)/b.
```

**(ii)** Fix y with both Bₑ(y,y) ≤ 4b. On the compatible set at threshold 8b the weights Rᵧ(z) are nonnegative. Put m equal to the first moment of Rᵧ, using the full signed sum. For any submeasure W of the restriction to that set, and every unit vector v,

```math
 \begin{aligned}
 &W({\bf1})\le 1,\qquad
 \sum_z W(z)\langle v,z-m\rangle^2\le C,\\
 &\left|\sum_z W(z)\langle v,z-m\rangle\right|
 \le C\sqrt{1-W({\bf1})}.
 \end{aligned}
```

**Proof of part 1.** The inverse single-bit channel has diagonal entry (1−a)/(1−2a) and off-diagonal entry −a/(1−2a). Thus each exposed bit of z corresponds to one of the signed observations in Lemma 7 times a positive scalar. For a prefix of z with both observation sets small, the next bit has formal probability of one equal to (m′−a)/(1−2a), where m′ is the conditional mean of the next actual bit in Lemma 7. Both outcomes have probability at least δ/4.

Reveal z in a fixed order, stopping on leaving the permitted sets. All relevant prefix masses are positive and the two child masses sum to the parent. The mass of all successful leaves is therefore at most one. This proves the first assertion.

For the lower bound generate each y bit by applying K to the corresponding z bit as soon as the latter is revealed. Stop when one of the two union sets has B > b. Before stopping, the probability of adding the next index to either specified union set is at most 1−ρ, since both strings take the opposite bit with probability at least (δ/4)(1−a). For each union separately, by coupling the successive indicator choices with independent uniforms, its stopped set is dominated by an independent subset of inclusion probability 1−ρ. We count the index that triggers stopping. Monotonicity and Lemma 6 bound the failure probability by C S(t)/b. Every successful leaf has exactly its claimed joint weight. ∎

**Proof of part 2.** For a vector h with sufficiently small sup norm define the signed exponential moment

```math
 Z(h)=\sum_z R_y(z)e^{\langle h,z\rangle}.
```

We claim it is positive and dominates the same sum over any selection of compatible leaves, with coefficients in [0,1]. To see this, compute the mass of any prefix after tilting. At a fixed prefix site the weight on the actual bit is the inverse-channel column for the specified z bit times a positive factor. At each unexposed site i it is the column indexed by yᵢ of

```math
 K^{-1}\operatorname{diag}(1,e^{h_i})K .
```

At hᵢ = 0 this matrix is the identity. For all sufficiently small |hᵢ| the column is a positive scalar times an observation of yᵢ with opposite weight in [−β,1]. Every prefix leading to a compatible leaf has its two observation sets contained in the corresponding unions. Either possible next bit adds at most one index to either set. Thus Lemma 7 gives positive prefix masses and positive masses for both children at every such split. This proves the claim by summing the resulting tree, including the empty prefix. In particular the formal probability for either value at any one coordinate under the full tilt lies in [0,1], by exposing that coordinate first.

The generating polynomial of ν is stable. Indeed the inverse channel replaces a variable x by

```math
 \frac{(1-a)x-a}{1-a-ax}
```

and multiplies by the corresponding linear denominator divided by 1−2a. The fractional linear map preserves the upper half-plane because its determinant is positive. Multiplication of the weights by Q(z,y) and by the exponential tilt preserves stability as well. By Rayleigh, the off-diagonal entries of the Hessian of log Z are nonpositive. The diagonal entries are at most 1/4. Consequently for a nonnegative unit vector v and either sign of r, with |r| ≤ r₀ for a fixed r₀ > 0 depending only on δ,

```math
 \sum_z W(z)e^{r\langle v,z-m\rangle}
 \le Z(rv)e^{-r\langle v,m\rangle}
 \le e^{r^2/8}.
```

At r = 0 this gives the mass bound. Adding the inequalities at ±r₀ bounds the second moment, using cosh x ≥ 1+x²/2. For the first moment use exp x ≥ 1+x and take |r| = r₀ times the square root of the missing mass, or pass to zero if the mass is one. A general unit vector is the difference of its positive and negative parts. This proves the two bounds. ∎

# 6. Transfer of variance

Let f = PₛF and H = Qf, so H(z) is the mean of f after adding independent bit noise to z. Let θ be the piecewise linear function equal to one up to 1, decreasing linearly to zero at 2 and then zero. Define

```math
 J(z,y)=\theta(B_0(z,y)/b)\,\theta(B_1(z,y)/b),\qquad
 W_y(z)=R_y(z)J(z,y).
```

These are nonnegative weights of mass ψ(y) ≤ 1 by Lemma 8. If J is zero for all z we take Wᵧ = 0. Also

```math
 \mathbb E_\mu[1-\psi]\le C_\delta S(t)/b .
```

The total conditional squared error satisfies

```math
 \begin{aligned}
 \mathbb E_\mu\sum_z W_y(z)(H(z)-f(y))^2
 &\le\sum_{z:\ \max_e B_e(z,z)\le 2b}
       \nu(z)\operatorname{Var}_{Q(z,\cdot)} f\\
 &\le e^{-c_\delta\lambda s}.
 \end{aligned}
```

Indeed Q(z,·) is an interior product law and the displayed ν weights sum to at most one. This is where Proposition 5 enters.

Set g(y) equal to the integral of H against Wᵧ. By Cauchy–Schwarz, with E(y) denoting the inner sum of squared errors on the left above,

```math
 |g(y)-f(y)|^2\le 2E(y)+2(1-\psi(y)).
```

To apply Lemma 3 we need to control the sum of squared flip differences of g. The point is to do so without paying once per coordinate for the missing mass.

**Lemma 9.** For every y,

```math
 \sum_i(\Delta_i g(y))^2\le C_\delta\big(E(y)+1-\psi(y)+b\big).
```

**Proof.** If g and all its neighbors vanish there is nothing to prove. Otherwise the two sets of y alone have B ≤ 4b by Lemma 6. The same lemma shows that all z with J(z,y) or any J(z,yⁱ) positive lie in the common set at threshold 8b. On it the Rᵧ weights are nonnegative with total at most one.

Write

```math
 \ell_i(z)=\frac{Q(z,y^i)}{Q(z,y)},\qquad
 d_i=\frac{\mu(y^i)}{\mu(y)}=\sum_z R_y(z)\ell_i(z).
```

The last sum is over the full cube. The function ℓᵢ depends affinely on zᵢ and takes the two values a/(1−a) and (1−a)/a. The formal one-bit probabilities in Lemma 8 show that dᵢ lies between these same values. Hence ℓᵢ/dᵢ−1 is a bounded coefficient times zᵢ−mᵢ. We have the exact identity

```math
 \begin{aligned}
 \Delta_i g(y)
 &=\sum_z W_y(z)H(z)(\ell_i(z)/d_i-1)\\
 &\quad+\sum_z R_y(z)H(z)\frac{\ell_i(z)}{d_i}
                  (J(z,y^i)-J(z,y)).
 \end{aligned}
```

For the first line split H as H−f(y) plus f(y). The squared Euclidean norm of the vector formed from H−f(y) is at most C E(y), by duality against unit vectors, Cauchy–Schwarz and the second-moment estimate of Lemma 8. The other vector has squared norm at most C(1−ψ(y)) by the first-moment estimate there.

For the second line observe that, on the common compatible set,

```math
 \sum_i |J(z,y^i)-J(z,y)|^2\le C b.
```

Indeed changing yᵢ adds or removes at most that index from each union. By Lemma 6 the change of each cutoff factor is bounded by a constant times the corresponding rᵢ, using B ≤ 8b and the Lipschitz constant 1/b. The two sums of squared rᵢ are each at most 8b. Applying the triangle inequality in Euclidean norm with the nonnegative Rᵧ weights on this common set finishes the proof. ∎

By Lemma 3 for μ, Lemma 9 and the two integrated error estimates,

```math
 \operatorname{Var}_\mu f
 \le 2\operatorname{Var}_\mu g +2\mathbb E_\mu(f-g)^2
 \le C_\delta\left(e^{-c_\delta\lambda s}+S(t)/b+b\right).
```

For small S(t) take b = √S(t). Otherwise increase the constant and use the trivial variance bound. This proves Theorem 2, and with it Theorem 1. ∎

# References and attribution

1. [J. Borcea, P. Brändén and T. M. Liggett, Negative dependence and the geometry of polynomials](https://arxiv.org/abs/0707.2340), Journal of the American Mathematical Society 22 (2009), 521–567. We use the real stability results on Rayleigh inequalities, symmetric homogenization and partial symmetrizations.

2. [J. Salez, Universality of cutoff for exclusion with reservoirs](https://doi.org/10.1214/22-AOP1600), Annals of Probability (2023), [arXiv:2201.03463](https://arxiv.org/abs/2201.03463). The equal-density process and the role of the killed one-particle walk are treated there.

3. [H.-Q. Tran, arXiv:2211.14687](https://arxiv.org/abs/2211.14687), for the nonreversible process on a segment.

4. [H.-Q. Tran, Cutoff phenomenon for some interacting particle systems](https://www.unige.ch/~tranh/these-version-240521.pdf#page=21), doctoral thesis (2024), Chapter 2, Conjecture 3. We use the formulation of the product condition recorded in [the open problems catalogue, Q1286](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/probability-stochastic-processes-part-1.md#q1286).

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
