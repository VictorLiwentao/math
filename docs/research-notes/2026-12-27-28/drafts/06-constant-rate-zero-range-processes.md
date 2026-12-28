# Cutoff for the constant-rate zero-range process on lattice tori and boxes

**Wentao Li and Codex (OpenAI) · 27 December 2026**

At fixed positive density, the symmetric constant-rate zero-range process on a growing lattice torus exhibits total variation cutoff in every dimension at least two. We determine the location, including the leading constant. The same theorem holds on a box with reflecting boundary. In three or more dimensions, a pile containing all the particles dissolves on the full mixing time scale. In two dimensions a macroscopic density wave survives the disappearance of the pile. Its decay adds a second term of the same order.

# 1. The theorem

Let V be the discrete d-dimensional torus of side L or the box of side L, with N = Lᵈ, where d ≥ 2 is fixed. The jump kernel P chooses uniformly from the 2d coordinate directions. A step out of the box stays put. Write Δ = P − I, let J be averaging over V, and put

```math
 G=\int_0^\infty(e^{s\Delta}-J)\,ds,\quad
 g=\max_x G_{xx},\quad \lambda=\operatorname{gap}(-\Delta).
```

There are m particles. At each occupied site a rate-one clock sends one particle according to P, irrespective of the number there. The state η records the occupancy counts. The invariant probability π is uniform on the weak compositions of m into N parts, by symmetry of each move and its reverse. The mixing time is the first time when total variation distance from π is at most ε from every starting state.

**Theorem.** Suppose ρ = m/N tends to a limit in (0,∞). For every fixed 0 < ε < 1,

```math
\begin{aligned}
 t_{\rm mix}(\varepsilon)&=(1+o(1))(T+B),\\
 T&=Ng\left(\rho+\tfrac12\rho^2\right),&
 B&=\frac{(1+\rho)^2}{2\lambda}\log N .
\end{aligned}
```

The lower bound holds starting with all particles at a single vertex maximizing the diagonal of G. One may take any vertex on a torus and any corner of a box.

This gives the fixed-density extension asked for by [Merle and Salez, §1](https://arxiv.org/pdf/1804.04608#page=6) and treats the lattice and torus question in [Salez, Problem 2.6](https://arxiv.org/pdf/2508.21055). Particle growth matters. For example, one particle on the torus does not exhibit cutoff.

**Proof strategy.** Counting occupied sites does not directly identify the rate at which a pile loses mass, since a departing particle can return. Instead we compare the Green potential of the entire configuration with a deterministic nonlinear diffusion. A cancellation in an exponential moment makes the comparison accurate even from a point mass. The deterministic Green energy then determines T. Restarting the comparison in shorter windows gives control of particle counts on small boxes. On this set a sharp entropy inequality identifies the second time B. The two-dimensional lower bound uses the slowest spatial mode of the same deterministic solution.

# 2. Estimates for the lattice

We use counting measure for spatial sums. Constants may depend on d and a compact subinterval of (0,∞) containing all densities under consideration. The estimates needed below are

```math
 \lambda\asymp L^{-2},\quad
 g\asymp 1+\mathbf{1}_{d=2}\log L,\quad
 \sum_y|G_{xy}|\le C L^2,\quad G_{xy}\ge-C L^2/N.
```

Indeed the torus frequencies are 2πk/L and the reflecting frequencies are πk/L in each coordinate. In the latter case the eigenvectors are products of cosines evaluated at half-integers, with indices 0 ≤ k < L. The eigenvalues of −Δ are the averages of one minus the cosine of each frequency. The squared normalized eigenvectors are bounded by 2ᵈ/N. Thus after time L² the absolute heat kernel difference from 1/N is at most C exp(−ct/L²)/N, by summing a Gaussian series. Before that time use row norm at most two for the difference and lower bound −1/N entrywise. Summing inverse eigenvalues gives the stated upper bound on g, and averaging the diagonal gives the lower bound.

The return probability on the reflecting path at vertex j is the sum of the return probability on the cycle of size 2L and its kernel at distance min(2j+1,2L−2j−1), by folding. That kernel decreases with distance. Its successive differences obey a linear system with nonnegative off-diagonal entries and start nonnegative. The product formula for the heat kernel therefore proves maximality at corners, also after integration.

In particular, if S = Ng, then L² = o(S), T is comparable to S, and B is comparable to S in dimension two and o(S) in higher dimensions.

# 3. Comparing potentials

Write a(z) = z/(1+z). Let z solve

```math
 z'=\Delta a(z),\qquad z(0)=\eta(0),
```

with the function applied coordinatewise. The system preserves order, nonnegativity and mass, by the comparison principle for cooperative ordinary differential equations. Write uₓ = 1 if ηₓ > 0 and zero otherwise, and cₓ = a(zₓ). A bar denotes spatial average.

**Lemma 1.** Over an interval of length t ≥ 1, from any starting configuration, for every fixed A > 0 the following estimate holds with probability at least 1 − N raised to −A, for all sufficiently large N.

```math
 \sup_{0\le s\le t}\|G(\eta(s)-z(s))\|_\infty
 \le C_A\left[g\left(\sqrt{t\log N}+\log N\right)+t/N\right].
```

**Proof.** Set

```math
 H=G(\eta-z)+\int_0^s(\bar c-\bar u)\,dr .
```

The final scalar is added at every site. Then ΔH = z − η, and the drift of H is c − u. For a move x to y its jump at w is Dʷₓᵧ = G(w,y) − G(w,x). Positive semidefiniteness gives |Dʷₓᵧ| ≤ 2g, and the spatial Dirichlet identity gives

```math
 \sum_{xy}P_{xy}(D^w_{xy})^2=2G_{ww}\le 2g .
```

Let bₓ = G(x,x). Fix a real θ of either sign with |θ|g ≤ 1/4. Use the positive function

```math
 A_\theta=\sum_x W_x f_x,\qquad f_x=e^{\theta H_x},\qquad
 W_x=\eta_x+z_x+2+\Delta b_x-\theta b_xz_x .
```

The weights are comparable to 1 + ηₓ + zₓ. To see this, set Rₓᵧ = bₓ + bᵧ − 2G(x,y). For x ≠ y this is at least one since −Δ has norm at most two, and it is at most 2d on neighboring sites by the Dirichlet principle, using the edge alone. Now

```math
 \sum_y P_{xy} R_{xy}=2(1-1/N)+\Delta b_x .
```

The probability of a proposed step leaving its site is at least one half. The two corrections to W handle the variation of the Green diagonal near a reflecting boundary.

For completeness, let ℒ denote drift including explicit time derivatives. Define the nonnegative convexity remainder

```math
 R_f(x,y)=f_y-f_x-\theta f_x(H_y-H_x),\qquad
 Q=\sum_{xy}P_{xy}(2-u_x-c_x)R_f(x,y).
```

Expansion of the jump generator gives

```math
\begin{aligned}
 {\mathcal L}A_\theta={}&
 \sum_x f_x\Delta(u+c)_x
 +\theta\sum_x f_x(\eta_x+z_x+2+\Delta b_x)(c_x-u_x)\\
 &-\theta\sum_x f_x b_x\Delta c_x\\
 &+\theta\sum_{xy}u_xP_{xy}
   \big(f_yD^y_{xy}-f_xD^x_{xy}\big)
 +O(\theta^2g^2 A_\theta).
\end{aligned}
```

Indeed the drift of W is Δ(u+c) − θbΔc. The term −θbz in W times the drift of f contributes only to the error. The last displayed sum is the linear part of the jump cross term. Quadratic remainders in each exponential are bounded by a constant times θ²f times the squared jump, and obey the claimed bound by the Dirichlet identity.

By symmetry the first sum is the sum of (u+c−2)Δf. It equals

```math
 \theta\sum_x f_x(u_x+c_x-2)(z_x-\eta_x)-Q .
```

Replacing fᵧ by fₓ in the cross term leaves the multiplier 2(1−1/N)+Δbₓ. The terms without b cancel apart from a term bounded by C|θ| Aθ/N, by the scalar identity

```math
 (u+c-2)(z-\eta)+(\eta+z+2)(c-u)+2u=0 .
```

Here ηu = η and (1+z)c = z. The remaining diagonal contribution is θ times the sum of f(cΔb−bΔc). Expanding both Laplacians and exchanging x and y in one summand bounds it, together with the error from replacing fᵧ by fₓ, by

```math
 C|\theta|g\sum_{xy}P_{xy}|f_x-f_y|
 \le Q+C'\theta^2g^2 A_\theta .
```

For the inequality, orient each edge from its higher f endpoint x. Then (fₓ−fᵧ)² ≤ 2fₓ times the remainder R_f(x,y), as follows by setting r = fᵧ/fₓ and using r−1−log r ≥ (1−r)²/2. Apply Young's inequality with 2−uₓ−cₓ ≥ 1/(1+zₓ). This proves

```math
 {\mathcal L} A_\theta\le C(\theta^2g^2+|\theta|/N) A_\theta .
```

After multiplication by the corresponding decaying exponential the process is a nonnegative supermartingale starting at O(N). Apply the maximal inequality for both signs with magnitude min(1/4, √(log N/t))/g. The bound on H passes to its centered version at cost two, proving the lemma.

# 4. When the pile disappears

For any deterministic solution with mean ρ let w = 1+z, v = 1/w, F = Gz, E = ⟨z,Gz⟩ and M = max F. Direct differentiation gives

```math
 \dot F=v-\bar v,\qquad
 \dot E=2N-2N(1+\rho)\bar v,\qquad
 0\le E\le mM,\qquad M^2\le gE .
```

The last inequality follows from Cauchy–Schwarz in the positive form G. At a maximizing vertex ΔF = ρ − z ≤ 0, so v ≤ 1/(1+ρ) ≤ average v. Hence M is nonincreasing. We also have F ≥ −CL².

The equation for w is homogeneous. For b ≥ 1, the function b w(t/b²) solves the same equation as w and starts above it. Consequently

```math
 w(t)\le\sqrt{t/s}\, w(s)\quad(0<s\le t),\qquad
 \int_0^t v_x(s)\,ds\le 2t v_x(t).
```

**Lemma 2.** Uniformly over initial data of mass m, for every fixed δ > 0 the deterministic density converges uniformly to ρ by time T + δS and stays uniformly close thereafter. From a single maximally placed pile, at time T − δS for sufficiently small fixed δ the value of M is bounded below by a positive multiple of S.

**Proof.** Write D(t) for the integral of the spatial average of v. Then

```math
 D(t)=\frac{t}{1+\rho}+\frac{E(0)-E(t)}{2N(1+\rho)}.
```

Suppose M(t) ≥ εS for some fixed ε > 0 and t = O(S). Choose K tending to infinity with KL² = o(S). The part of z(t) at sites of height at most K contributes at most CKL² to the potential, in supremum norm. The remainder has its potential maximum on its support by the maximum principle. Thus some site of height above K has potential at least M(t) − o(S). Its integrated v is o(S) by the scaling inequality. At this site the equation for F gives M(t) ≤ M(0) − D(t) + o(S). Inserting the energy bounds yields

```math
 t\le (1+\rho)M(0)-\frac{M(0)^2}{2Ng}
              -(1+\rho/2)M(t)+o(S).
```

The first two terms together are at most T, since 0 ≤ M(0) ≤ mg. Hence M(T) = o(S), uniformly. With all particles initially at a vertex of maximal diagonal, M(0) = mg and E(0) = m²g. At this vertex F(t) ≥ mg − D(t) ≥ (T−t)/(1+ρ), giving the lower bound.

On a time interval of length δS/2 starting at T, the potential is uniformly o(S). The average of v at every site is therefore at least 1/(1+ρ) − o(1). Apply the scaling inequality with time restarted at T. The density at the end of that interval is uniformly bounded.

From then on the equation for z is a time-dependent symmetric heat equation, since each edge has conductance Pₓᵧ divided by (1+zₓ)(1+zᵧ). The conductances remain uniformly comparable to the original ones. This gives uniform convergence in any additional time much larger than L². Here are details to avoid a logarithmic loss in dimension two. For 1 ≤ r ≤ L² the unperturbed kernel estimate and spectral calculus give

```math
 \|h\|_2^2\le C r^{-d/2}\|h\|_1^2+
 r\langle h,-\Delta h\rangle .
```

Indeed, split the quadratic form of the identity into that of the time-r kernel and that of its complement. For a probability density evolving by the time-dependent generator, its squared norm Y decays at rate at least a constant times the Dirichlet form. While Y ≥ 2C/N choose r = (2C/Y)^{2/d} to obtain −Y′ ≥ c Y^{1+2/d}. This gives Y ≤ C′/N after L² time, including for the reversed schedule. Thus a final interval of length L² maps the counting two-norm to the supremum norm with bound C/√N. Before this interval the centered two-norm decreases exponentially at rate at least c/L² from O(√N), by the gap inequality. This proves Lemma 2.

# 5. Local density after dissolution

Fix a small constant α > 0 and set R = Nᵅ. Consider any collection of axis-parallel boxes with side lengths between R and 4R, with integer rounding allowed. At every deterministic time between T + δS and CS, with probability at least 1 − N⁻ᴬ for any prescribed A, the density in every such box differs from ρ by o(1), uniformly over starts. Only a bound at each deterministic time will be needed.

To prove this, compare two deterministic solutions z and y of equal mass. The difference of their potentials, after adding a scalar function of time, is a field H with

```math
 \Delta H=y-z,\qquad \dot H=a(y)-a(z).
```

Its supremum norm cannot increase by the maximum principle. If the initial potential difference has norm e and y starts within κ of ρ, then throughout the evolution y stays within κ of ρ. For any interval of length h the average pressure 1/(1+zₓ) lies between

```math
 (1+\rho+\kappa)^{-1}-2e/h
 \quad\text{and}\quad
 (1+\rho-\kappa)^{-1}+2e/h .
```

Use the intervals of length h immediately before and after a time t, with e ≪ h ≪ t. The scaling inequality bounds the earlier average above by (1−h/t)⁻¹ᐟ² times the final pressure at t, and the later average below by (1+h/t)⁻¹ᐟ² times that pressure. Thus if e = o(t) and κ = o(1), then z(t) is uniformly within o(1) of ρ.

Now fix a desired observation time. Reserve successive final intervals of lengths N raised to the powers 3/4, (3/4)², …, (3/4)ʲ, with j fixed and large enough that (3/4)ʲ < α. Their total is o(S). On the preceding long interval the comparison of Lemma 1 gives potential error at most N raised to the power 1/2 + o(1), relative to a deterministic profile flat to o(1) by Lemma 2. On each reserved interval restart the deterministic equation from the actual configuration. The previous error is little-oh of the new duration. The preceding paragraph gives flatness of the new deterministic endpoint. Lemma 1 bounds the new potential error by the square root of the duration times a power of log N. A union bound over the fixed number of restarts gives final potential error o(R). Summing Δ of this error over any box costs at most its boundary size times twice the supremum error. This proves the local density assertion.

# 6. An entropy inequality for block counts

For a probability law μ let Entμ(f²) be the integral of f² log f² minus its mass times the logarithm of its mass. The following estimate will be used twice. Its sharp coefficient is needed only for a partition into a fixed number of large boxes.

Let n sites be partitioned into a fixed number q ≥ 2 of pieces of sizes bᵢ, with bᵢ/n bounded below. Under the uniform composition law on n sites with k particles, the vector of piece totals ξ has law

```math
 \mu(\xi)\propto \prod_i \binom{b_i+\xi_i-1}{\xi_i},\qquad \sum_i\xi_i=k .
```

Write r = k/n, bounded away from zero and infinity. Let h be nonnegative and vanish unless every piece density differs from r by at most τ, for a small fixed τ > 0. Put

```math
 {\mathcal D}(h)=\frac{1}{2n}\sum_{i,j}b_i b_j
 \sum_\xi\mu(\xi)\big(h(\xi+e_i-e_j)-h(\xi)\big)^2 .
```

Illegal moves are omitted.

**Lemma 3.** For such h, with constants uniform over the indicated densities and proportions,

```math
 \operatorname{Ent}_\mu(h^2)\le
 [2r(1+r)+O_q(\tau)+o(1)]{\mathcal D}(h)
 +e^{-c_\tau n}\mu(h^2).
```

The constants may depend also on the lower bound for piece proportions. We first fix q and the proportions bound, then choose τ, then take n large.

**Proof.** On the affine hyperplane of sum k use Lebesgue measure normalized to have unit lattice covolume. In the strip |xᵢ/bᵢ−r| ≤ 2τ in each coordinate use the one-variable potential

```math
 V_i(t)=-\sum_{j=1}^{b_i-1}\log(t+j).
```

Continue each end by its tangent quadratic, matching two derivatives. The probability ν proportional to the exponential of minus the sum of these potentials has Hessian of its negative log density bounded below by the restriction of

```math
 \frac{1}{r(1+r)+O_q(\tau)+O_q(1/n)}
 \operatorname{diag}(1/b_i).
```

Indeed the second derivative is a sum of inverse squares, compared with its integral. It is also bounded above by C/n. At the center xᵢ = rbᵢ the derivatives equal a common constant up to O(1/n), by comparison of the harmonic sum with its integral. Thus both the continuous and discrete normalized measures have exponentially small mass outside the strip of width τ, relative to the center. For the original discrete law this follows from the same Taylor bound up to width τ and convexity beyond, since its unextended potential is convex on nonnegative inputs. Polynomial counts and the bounded distance to a lattice point nearest the center give the normalization bounds.

The log-Sobolev inequality for a strongly convex potential, after linear change of variables on the hyperplane, now gives

```math
 \operatorname{Ent}_\nu(H^2)
 \le [2r(1+r)+O_q(\tau)+o(1)]
 \int\frac1n\sum_{i<j} b_i b_j
          |\partial_{e_i-e_j}H|^2\,d\nu .
```

Indeed the inverse quadratic form on differentials is the weighted variance with matrix diag(b) − bbᵀ/n. We use the classical Bakry–Émery inequality in the convention that a standard Gaussian has constant two.

**Interpolating every transfer direction.** Take the density K of the sum of independent uniform segments [0,eᵢ−eⱼ], one for every i < j, on the parallel vector hyperplane. Its lattice translates sum to one almost everywhere because a spanning tree gives a lattice basis. Define H(x) as the average of h(ξ) with weights K(x−ξ), extending h by zero. For at least three pieces, deletion of any one edge still leaves a spanning tree. Differentiating the corresponding uniform segment gives

```math
 \partial_v H(x)=\sum_\xi K_{-v}(x-\xi)
                    \big[h(\xi+v)-h(\xi)\big],
 \qquad v=e_i-e_j ,
```

where the remaining density also gives a partition of unity. Thus each squared derivative is bounded by the corresponding average squared difference, with coefficient one. For two pieces use ordinary linear interpolation between consecutive integers instead. Its derivative is the nearest-neighbor difference on each unit interval. Its value weights are translates of the triangular hat function.

On the τ strip enlarged by any fixed distance, the density of ν at a bounded displacement from ξ is μ(ξ) times 1 + O_q(τ) + o(1). To see this, the tangent gradient is O_q(τ+1/n) there, and on integer points the unnormalized weights agree up to a common factor. Integrate on translates of one bounded fundamental cell and sum, using the exponential tail bounds, to compare the normalizations. The same argument with a smaller central strip controls the boundary of the comparison region. Jensen's inequality therefore bounds the continuous gradient integral by (1+O_q(τ)+o(1)) times the discrete form.

**Controlling entropy lost in interpolation.** Normalize μ(h²) = 1 and write a = ν(H²). Then a is bounded above and below by positive constants. The upper bound follows by Jensen. For the lower bound, retain the diagonal terms in H², using h ≥ 0 and the positive integral of K², or of the squared hat function. Set

```math
 \Psi_a(s)=s^2\log(s^2/a)-s^2+a .
```

This function is nonnegative and the expectation of Ψₐ(h) bounds Entμ(h²) from above. At every site with nonzero h we have log h² ≤ C_q(τ² n + log n), by the lower bound on the lattice weight from Taylor's formula. Hence Ψₐ has second derivative bounded above by C_q(1 + τ² n + log n) on the entire range of h, with the inequality at zero understood by continuity of its first derivative.

Apply the weight comparison to the average of Ψₐ(h) on the enlarged central strip. The remaining lattice mass contributes at most an exponentially small error since h vanishes there. Under the continuous measure, the average of Ψₐ(h) using the interpolation weights is bounded by Ψₐ(H) plus C_q(1 + τ² n + log n) times the variance in those weights. This is Taylor's upper bound, also valid for zero values. The integral of the variance is at most C_q times the discrete form divided by n. Indeed any two lattice sites in one interpolation stencil are joined by a bounded number of unit transfers. Sum their squared differences along fixed such paths and use bounded overlap and the local density comparison. Only stencils meeting the support contribute, so all paths are legal for large n. Since ν(Ψₐ(H)) equals Entν(H²), the added coefficient of the discrete form is O_q(τ²)+o(1). This proves Lemma 3.

# 7. Sharp entropy decay on locally balanced configurations

Let ℰ be the process Dirichlet form with edge weights P. For a rectangular region D write ℰᴰ for the corresponding sum on edges internal to D, retaining the original rates. In particular

```math
 {\mathcal E}(f)=\tfrac12\sum_\eta\pi(\eta)
 \sum_{xy}P_{xy}u_x(\eta)\,[f(\eta-e_x+e_y)-f(\eta)]^2 .
```

Terms with empty source are zero. We use the same notation for a conditional form when the exterior configuration and hence the total in D are fixed. Let ℰ₀ denote the full form with jump probabilities 1/N. A useful identity, obtained by removing the departing particle before summing, is

```math
 {\mathcal E}(f)=\frac{|\Omega_{m-1}|}{|\Omega_m|}
 \mathbb E_{\pi_{m-1}}\left\langle h_\zeta,-\Delta h_\zeta\right\rangle,
 \qquad h_\zeta(x)=f(\zeta+e_x),
```

where Ωₖ and πₖ are the configuration set and uniform law at mass k. In particular ℰ₀ ≤ ℰ/λ. This is the usual zero-range comparison by deletion of one particle.

Fix α > 0 so small that 3dα < 2/d. Start with a partition into Mᵈ boxes of side about L/M, with M fixed. Subdivide each by successive balanced bisections of longest sides until the leaf boxes have sides between R and 4R up to rounding, where R = Nᵅ. The aspect ratios are bounded solely in terms of d. Call a configuration good if every leaf density lies within δ of ρ. Then every larger box in the partition tree has the same property.

**Lemma 4.** Given ε > 0 one can choose M large and then δ > 0 small so that every nonnegative f supported on the good set satisfies, for N sufficiently large,

```math
 \operatorname{Ent}_\pi(f^2)
 \le \frac{2(1+\rho)^2+\varepsilon}{\lambda}{\mathcal E}(f)
      +o(N^{-10})\pi(f^2).
```

**Proof, first step. A rough bound inside each large box.** For a box D in the tree with largest side s we claim a bound with coefficient

```math
 C\big(s^2+R^{d+2}\log N+R^{3d}\big)
```

in front of the internal form, and an exponentially small error in a positive power of N. Constants in this rough bound are independent of M and δ once δ is smaller than a fixed number. All counts or exterior conditions for which f can be nonzero have bounded local mean density bounded away from zero.

At a leaf of volume b the unrestricted coefficient is O(b³). Here is an elementary justification. Order the sites along a nearest-neighbor Hamiltonian path by reversing direction on successive slices. Encode k particles interspersed with b−1 bars on a line of length s₀ = b+k−1. Each transfer along the path is an interchange of a particle and a neighboring bar. The uniform composition becomes the uniform law of a string with fixed weight.

Its variance is bounded by C s₀² times the adjacent-interchange form. Indeed the uniform random transposition form, with rates 1/s₀ for each pair, has gap bounded below by an absolute constant by the classical transposition Poincaré inequality. For a direct proof, lift to uniform permutations, reveal positions in a uniformly random order, and decompose the variance into squared martingale increments. Given the past and the next position i with h positions remaining, the conditional variance over its label is at most the average squared change from swapping i with a uniformly chosen remaining position, by Jensen coupling the conditional permutations. For each pair, the probability the earlier of its positions is exposed with h left is 2(h−1)/(s₀(s₀−1)). Summing with the factor 1/h gives coefficient at most 2/s₀. Write each swap as at most 2s₀ adjacent swaps, using each link at most twice, and use Cauchy–Schwarz and invariance of the uniform law. This proves the path bound. Finally entropy of the square costs at most C times log of twice the state count times the variance for nonnegative functions. This follows by the second derivative upper bound on Ψ₁ applied at the mean after normalizing the second moment to one, or by the elementary bound Ψ₁(s) ≤ C(1+log⁺ s)(s−1)² and the mean-square estimate around 1. The logarithm is O(b), proving the leaf bound.

At an internal node with n sites and k particles split the entropy by the two child totals. Conditioned on the totals, the children are independent, so the internal contribution is bounded by the sum of their conditional entropies by tensorization. For the remaining entropy apply Lemma 3 to the conditional square root of the second moment, with q = 2 and a fixed small strip width. The two proportions are bounded below. We describe why the resulting transfer form costs at most C(s² + R^{d+2}) times the internal form.

For child sizes b₁,b₂ and totals k₁,k₂ with k₁ positive, delete a uniformly chosen particle of child one. The remaining configuration ζ is uniform at the decreased totals. Conditional on ζ the deleted site x has probability (ζₓ+1)/(b₁+k₁−1). Insert a particle in child two at y with probability (ζᵧ+1)/(b₂+k₂). This gives the uniform law at the new totals, by counting inverse moves. The squared difference of the two conditional norms is at most the expected squared difference under this coupling. When changing the total-law weights from k to k−1 particles the ratio for a given decreased pair is

```math
 \frac{|\Omega_{n,k-1}|}{|\Omega_{n,k}|}
 \,\frac{b_1+k_1-1}{k_1},
```

where Ωₙ,ₖ denotes the composition set on n sites. Only pairs adjacent to the support are needed, so the last factor is bounded. Thus, writing H(x) = f(ζ+eₓ), the cost after summing is bounded by a constant times the deletion factor times the expectation of

```math
 \frac{1}{n}\sum_{x,y\in D}(\zeta_x+1)(\zeta_y+1)
                         (H(x)-H(y))^2.
```

If H is not identically zero, the weights ζₓ+1 have total O(b) on every leaf of volume b. Subtract the unweighted mean on D and split the difference via each leaf mean. The last display is bounded by a constant times the unweighted variance sum on D plus C Rᵈ times the sum of the within-leaf variance sums. The spatial Poincaré inequality in each rectangle, with constant at most C times its squared largest side, proves the stated cost by the deletion identity. This argument uses only the upper mass bound on each leaf, allowing individual sites to have much larger heights than the mean.

Summing the conditional inequalities level by level counts each internal edge at most once per level. The squared maximum side lengths form a geometric sum up to a fixed repetition factor, since after a bounded number of bisections along each branch the longest side shrinks by a fixed factor. The depth is O(log N). Each additive error from Lemma 3 is exponentially small in at least the minimum leaf volume, so all these errors together are smaller than every inverse power of N. This proves the rough bound.

**Second step. Recovering the exact coefficient.** Apply Lemma 3 once more to the top partition, now with q = Mᵈ and h(ξ) the conditional square root of the second moment of f. For the transfer from i to j, choose a uniform site in piece i conditioned on being occupied and a uniform site of j. More precisely, start the configuration at fixed totals with density Uᵢ/pᵢ relative to its uniform law, where

```math
 U_i=\frac{\#\{x\in i:\eta_x>0\}}{b_i},\qquad
 p_i=\frac{\xi_i}{b_i+\xi_i-1}.
```

Then choose uniformly from its occupied sites in piece i. Reversal of the transfer gives the new uniform conditional law biased by Uⱼ/pⱼ at the new totals. This follows because every legal triple of configuration, source and destination has the same weight. The squared difference of the two biased norms of f is bounded by the coupled mean squared move. The unbiased norm differs from the biased norm by at most an error eᵢ satisfying

```math
 e_i(\xi)^2\le \frac C{b_i}
  \mathbb E\!\left[\operatorname{Ent}_{i}(f^2)\mid\xi\right],
```

where the entropy on the right varies only piece i, with its total fixed. In fact the occupied count has the hypergeometric distribution for ξᵢ draws without replacement from bᵢ+ξᵢ−1 objects of which bᵢ are marked. Its mass at l is proportional to the product of the binomial counts for choosing l occupied sites and composing ξᵢ into l positive parts. Hoeffding's inequality for sampling without replacement bounds the centered log moment generating function of Uᵢ/pᵢ by Ct²/bᵢ for parameter t, since the densities here lie in a fixed compact interval. Apply the entropy variational inequality to the law tilted by f² at fixed exterior, optimize over t of either sign, and use the difference-of-squares formula for the two norms. Taking the exterior mean and using the reverse triangle inequality for the two-norm proves the claim.

For clarity, putting p₀ = ρ/(1+ρ), for any fixed γ > 0 we have

```math
 {\mathcal D}(h)
 \le \frac{1+\gamma}{p_0-C\delta-o(1)}\,{\mathcal E}_0(f)
    +C_\gamma\sum_i\mathbb E_\pi\operatorname{Ent}_i(f^2).
```

Indeed, square the sum of the biased norm difference and the two errors using coefficient 1+γ for the first. The average squared move has exactly the weight of the corresponding part of ℰ₀ after multiplication by pᵢ. For the errors, summing bᵢbⱼ/N over j gives bᵢ. Reversing a transfer changes the conditional total weight by only a bounded factor since the two mean occupancies lie in a fixed compact subinterval of (0,1). Pairs with both norms zero may be dropped. Thus the error constant is independent of M.

Include the conditional entropies by tensorization and use the rough bound inside the top pieces. Their combined cost is at most

```math
 C_\gamma\big[(L/M)^2+R^{d+2}\log N+R^{3d}\big]{\mathcal E}(f)
 +o(N^{-10})\pi(f^2).
```

The multiplier from Lemma 3 is bounded independently of M once δ is sufficiently small depending on M. Since ρ(1+ρ)/p₀ = (1+ρ)², taking γ small, M large, δ small and finally N large proves Lemma 4.

# 8. Matching the two bounds

**Upper bound.** Write f² for the density of the process at time t relative to π and H for its relative entropy. Detailed balance and the elementary two-point inequality for logarithms yield H′ ≤ −4ℰ(f). In the interval from T + δ₀S to CS, with any fixed δ₀ > 0, the law gives mass at most N⁻³⁰ to the complement of the good set of Lemma 4, by Section 5. Truncate f to zero there. The lost entropy costs at most O(N) times that probability, since the state count is exponential in O(N). For fixed γ > 0 the form of the truncated function is at most 1+γ times the original form plus Cγ N times that probability, by squaring the difference across each crossing edge and using reversibility. The exit rate is at most N.

Consequently for any fixed ε > 0 and sufficiently large N,

```math
 H'(t)\le-\frac{2\lambda}{(1+\rho)^2+\varepsilon}\,H(t)
                 +o(N^{-9}).
```

The entropy at the beginning of this interval is at most O(N). For every fixed κ > 0, choose ε small compared with κ. After an additional (1+κ)B the entropy tends to zero. Pinsker's inequality proves the desired upper bound since κ and δ₀ are arbitrary.

**Lower bound through time T.** At time T − δ₀S a single initial pile gives deterministic potential maximum at least δ₀S/(1+ρ). Lemma 1 transfers this to the stochastic potential with o(S) error. At stationarity, exchangeability and the uniform-composition formulas give

```math
 \operatorname{Cov}_\pi(\eta)
 =\rho(1+\rho)\frac{N}{N+1}(I-J).
```

This follows, for example, by differentiating the one-site generating factors in the composition count. Since the sum of squares in any Green row is bounded by CgL², a union bound using the variance gives

```math
 \pi\{\|G\eta\|_\infty>\varepsilon S\}
 \le \frac{C_\varepsilon Ng L^2}{S^2}=o(1).
```

Thus the distance tends to one at T − δ₀S. This suffices in dimensions above two.

**The extra time in dimension two.** Take the initial pile at the origin on the torus or at the corner with first coordinate zero on the box, and let ψ be the cosine in that coordinate of the first nonzero frequency, with the half-step shift for the box. Then ψ has mean zero, supremum norm at most one, and Δψ = −λψ. Define A(t) = ⟨z(t),ψ⟩. On each line parallel to the first coordinate the deterministic profile decreases with distance from coordinate zero, using circular distance on the torus. This property is preserved by the equation. Indeed consecutive differences in the ordered coordinate evolve by a linear system with nonnegative off-diagonal entries, since each flux difference is the corresponding density difference times a positive divided difference of a. The reflected or circular endpoints give the same property by symmetry. The initial differences are nonnegative.

Chebyshev's sum inequality on these lines, or its pairwise-difference identity, yields

```math
 0\le\langle a(z),\psi\rangle\le A,\qquad
 A'=-\lambda\langle a(z),\psi\rangle .
```

Once the deterministic profile is uniformly within o(1) of ρ, the upper bound can be replaced by ((1+ρ)⁻²+o(1))A, by the same identity using divided differences.

At t₋ = T − δ₀S, the potential at the starting vertex o is at least δ₀S/(1+ρ). We claim A(t₋) ≥ c(δ₀)N. Fix a small constant b > 0. Outside the central slab where the first coordinate has distance at most bL from zero, G(o,x) is bounded above by a constant depending only on b. Indeed the first one-dimensional heat kernel there is bounded by C/(bL) by monotonicity and summation of its row. The second is bounded by C/√(1+t) until time L². Integrate their product to that time and use the exponential tail of Section 2. Since G(o,x) ≤ g everywhere and g diverges, the central slab must carry at least δ₀N/(2(1+ρ)) particles for large L.

Choose b sufficiently small so that ψ ≥ 1/2 in this slab. On each coordinate line expand the inner product as the sum of (zᵢ−zⱼ)(ψᵢ−ψⱼ) over unordered pairs, divided by L. All terms are nonnegative. Retain just the pairs joining the slab to the region ψ ≤ −1/2, whose length is at least a fixed fraction of L. The retained sum over all lines is bounded below by a fixed positive fraction of the slab mass minus Cbm. Taking b small depending on δ₀ proves the claim.

By Lemma 2 the improved divided-difference bound applies after T + δ₀S. Integrating the differential inequality on the two intervals gives, at t = T + (1−κ)B for any fixed 0 < κ < 1 and sufficiently small δ₀,

```math
 A(t)\ge c(\delta_0)N
 \exp\left[-2\lambda\delta_0 S
 -\lambda\big((1+\rho)^{-2}+o(1)\big)(1-\kappa)B\right]
 \ge N^{1/2+\kappa/4}.
```

Here λS = O(log N), so δ₀ can be chosen before taking N large. Lemma 1 started at time zero gives

```math
 |\langle\eta(t)-z(t),\psi\rangle|
 \le\lambda N\|G(\eta(t)-z(t))\|_\infty
 \le\sqrt N\,(\log N)^{O(1)}
```

with probability tending to one. The equilibrium variance of the same statistic is O(N). This separates the two laws in total variation. Letting κ decrease to zero completes the proof of the theorem.

# Sources and attribution

The normalization and the fixed-density regime follow [M. Merle and J. Salez, Cutoff for the mean-field zero-range process](https://arxiv.org/abs/1804.04608), in particular their equation (2) and discussion of higher-dimensional tori. [J. Hermon and J. Salez, Cutoff for the mean-field zero-range process with bounded monotone rates](https://arxiv.org/abs/1811.03520) analyze the liquid and solid regimes on the complete graph. [J. Salez, Modern aspects of Markov chains](https://arxiv.org/abs/2508.21055), Problem 2.6, asks for cutoff on higher-dimensional lattices and tori.

The proof uses the classical Bakry–Émery log-Sobolev inequality for uniformly convex potentials, Hoeffding's comparison for sampling without replacement, the entropy variational principle and Pinsker's inequality. The potential comparison, the deterministic depletion estimate, and the proof of entropy decay restricted to locally balanced configurations are given above.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
