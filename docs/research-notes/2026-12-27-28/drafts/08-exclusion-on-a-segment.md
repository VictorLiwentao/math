# Cutoff for exclusion on a segment at arbitrary reservoir densities

**Wentao Li and Codex (OpenAI) · 27 December 2026**

Consider symmetric exclusion on a segment of N sites, with a Bernoulli reservoir at each end. We determine the worst-case total variation mixing time up to an additive constant on the diffusive scale, uniformly in both reservoir densities. In particular the window stays of order one throughout the transition from a positive bulk density to an empty system. This gives an affirmative answer to the extreme-density cutoff question of Hong-Quan Tran.

# 1. The cutoff theorem

An edge of the segment {1,…,N} exchanges its two bits at rate N². The two endpoints refresh independently at rate N², with probabilities p and q of receiving a one. By reflection and particle–hole exchange we can and do suppose that

```math
 0\le q\le\min(p,1-p).
```

Both parameters may depend on N. Write πₛ for the stationary law and d(t) for the maximum, over initial configurations, of the total variation distance to πₛ at time t. There is a unique stationary law, including for degenerate reservoirs. Indeed, under common swaps and common refreshes, every initial bit is eventually erased almost surely.

Set

```math
 P=Np,\qquad M=1\vee\sqrt P,\qquad
 \lambda=2N^2\big(1-\cos(\pi/(N+1))\big),\qquad
 T=\lambda^{-1}\log(N/M).
```

**Theorem 1.** There are absolute constants c, C > 0 such that, for all sufficiently large N and b ≥ 0,

```math
 d(T+b)\le C e^{-cb},\qquad
 d(T-b)\ge 1-Ce^{-cb}\quad(0\le b\le T).
```

For every fixed b ≥ 0, d(T+b) is bounded below by a positive constant depending only on b. Consequently for each fixed 0 < ε < 1,

```math
 t_{\rm mix}(\varepsilon)
 =\frac1{\pi^2}\log\frac{N}{1\vee\sqrt{Np}}+O_\varepsilon(1).
```

The error is uniform in the reservoir densities. The continuous-time window has order one.

The first sine mode detects an excess of size N exp(−λt) against fluctuations of order M. At the predicted time, a coupling by common swaps can still leave about M unmatched bits. The main step is to erase these bits in bounded time even when there are very few particles near one end. We switch to ordered height profiles with freely moving endpoint heights. Their area difference is a martingale. When its support is small, the number of available moves can be small too. We will show that the loss in the jump rate is compensated by an upper bound on the area of a profile supported on a short set.

# 2. One-time estimates

Write mᵢ(t) for the expected bit at site i, and hᵢ = min(i,N+1−i)/(N+1). The mean solves the discrete heat equation with boundary values p and q at 0 and N+1. In particular the stationary mean and the relaxation estimate are

```math
 r_i=p\Big(1-\frac{i}{N+1}\Big)+q\,\frac{i}{N+1},
 \qquad |m_i(t)-r_i|\le C h_i e^{-\lambda t}\quad(t\ge1).
```

To see the bound, subtract r and expand in Dirichlet sines. Every coefficient has absolute value at most two. The kth sine is bounded by k times the positive first sine, and the eigenvalue difference λₖ−λ is at least ck² for k ≥ 2, by the elementary bounds for sin on [0,π/2]. The same estimate applies to the survival probability of a bit traced backward to time zero, by taking zero boundary data and initial data one.

**Lemma 2.** At any fixed time from a deterministic start, and also at stationarity, the probability that all bits on a set S are one is at most the product of their means. The corresponding assertion holds for zeros. For the number X of ones in any interval, with mean μ,

```math
 \Pr(|X-\mu|>v)\le 2\exp\{-c v^2/(\mu+v)\},\qquad v>0.
```

**Proof.** The moments indexed by S evolve by moving a marked site to an unmarked neighbor at rate N². A refresh at a marked boundary replaces the moment by the one with that mark deleted, multiplied by the reservoir density. Products of one-point means satisfy the same system with an extra term

```math
 N^2\sum_{\{i,j\}\subset S,\ |i-j|=1}
 (m_i-m_j)^2\prod_{k\in S\setminus\{i,j\}}m_k.
```

This follows by differentiating the product. The off-diagonal coefficients in the moment system are nonnegative. Comparison from time zero proves the assertion for ones, complementation proves it for zeros, and passage to the limit gives stationarity. Expanding the product for the moment generating function at positive arguments gives the independent Bernoulli upper bound. For negative arguments apply the same procedure to the holes, then multiply by the deterministic exponential factor. Bernstein's bound follows. ∎

For the lower bound start with all sites occupied and use the statistic

```math
 F(\eta)=\sum_{i=1}^N \eta_i\sin\frac{\pi i}{N+1}.
```

Its expectation exceeds the stationary one by Δ ≥ cN exp(−λt), since 1−rᵢ ≥ i/(2(N+1)). By Lemma 2 each pair covariance is nonpositive, so the sum V of the two variances is at most C(P+N exp(−λt)). For t < 1 the trivial O(N) bound suffices. Centering the statistic halfway between its means and applying Cauchy–Schwarz against the sum of the laws gives

```math
 d(t)\ge\frac{\Delta^2}{2V+\Delta^2}.
```

Putting t = T−b or T+b proves both lower estimates. To see the order-one lower bound on the window, take B fixed and large enough that the upper bound of Theorem 1 gives d(T+B) ≤ 1/2. The lower bound at T+B+1 is a fixed positive number. For sufficiently small fixed ε the two mixing times at levels 1−ε and ε therefore differ by at least one.

# 3. Changing the coupling

Couple an arbitrary deterministic start and a stationary start with common swaps and refreshes until t₀ = T+b, where b exceeds an absolute constant. Tracing disagreements backward gives for their number H at the switch

```math
 \mathbb E H\le C N e^{-\lambda t_0}= C M e^{-\lambda b}.
```

This alone proves the upper bound when P ≤ 1. Suppose P ≥ 1. At any deterministic time after the switch, each marginal satisfies

```math
 m_i\le Cp,\qquad \min(m_i,1-m_i)\ge c p h_i.
```

Indeed rᵢ ≥ p hᵢ, 1−rᵢ ≥ hᵢ/2 and exp(−λt₀) ≤ p exp(−λb). The discrepancy between the two mean counts in an interval of length m is at most Cm√P/N.

Represent a bit string by integer heights indexed from 0 to N, and slopes uᵢ−uᵢ₋₁ equal to its bits. A swap of unlike bits changes a single interior height by one. A particle entering at the left decreases the left height by one, and an entry at the right increases the right height by one. Exits have the opposite signs.

Translate the first profile vertically until its difference D = u−v from the second is nonnegative with minimum zero. Its area A satisfies

```math
 A=\sum_{i=0}^N D_i,\qquad A(t_0)\le (N+1)H.
```

At indices with positive difference let the two height processes jump independently. At equality synchronize jumps of the same sign to the maximum possible extent, using separate clocks for the excess rates. This preserves the order. At an interior tie, a possible upward flip of the lower profile forces one of the upper profile by comparison with the two neighboring heights. The same comparison works for downward flips with the roles exchanged. At a left tie the upper first bit is at least the lower first bit, and at a right tie the upper last bit is at most the lower last bit. These are precisely the boundary inequalities needed for the coupling.

The drift of D divided by N² is the ordinary second difference inside, with endpoint drifts given by the inward differences. In fact the two boundary drifts of an individual height divided by N² are the first bit minus p and q minus the last bit. The sum of the difference drifts vanishes. Thus A is a nonnegative martingale with jumps of size one and absorption at zero. Let Q be its total rate of nonzero jumps. The two signs have rates Q/2. Every allowed jump at an index with Dᵢ > 0 contributes its full rate to Q.

**Lemma 3.** If the positive support of D is nonempty and is a proper subset of {0,…,N}, then Q/N² is at least the number of its connected components.

**Proof.** In an interior component the slope difference is +1 on entering and −1 on leaving. The upper string therefore has a change of bit at a positive height difference. This provides a flip at rate N². For a component touching the left end, either there is a bit change in one of the strings from the first bit through the slope on leaving, or the first bits are respectively zero and one. In the latter case the two left boundary rates add to N². The right end has the reflected argument. The indices counted in different components are disjoint. ∎

# 4. Two estimates at a deterministic time

Fix χ = 1/10. We use a parameter K ≥ 2 and call a time good when both of the following conditions hold, with absolute constants C chosen in the proof.

**Interval counts.** On every interval of m bits, writing y = m/N, the two particle counts differ by at most

```math
 CK\sqrt P\,(y\vee P^{-1})^{1/2-\chi}.
```

**Runs.** At each dyadic z = 1, 1/2, 1/4, … down to 1/(2N), among indices with hᵢ ≥ z/32 at most zN/16 belong to constant runs of the upper bit string of length greater than

```math
 L_z= C K z^{-1-\chi}/p.
```

**Lemma 4.** For every deterministic time t ≥ t₀, the probability of a bad time is at most C exp(−cK). The constants are uniform in t, N, p and q.

**Proof.** Enlarge the array on the right by deterministic zeros to the next power of two. Consider its dyadic blocks down to the smallest power of two m₀ ≥ 1/p. For a block of length m ≥ m₀ the expected count is at most CPy. By Lemma 2 its deviation from its own mean exceeds the threshold

```math
 K\sqrt{Py}\,y^{-\chi}
```

with probability at most

```math
 2\exp\{-c K y^{-\chi}\}.
```

Indeed Py ≥ 1 and y ≤ 2. There are at most 2/y blocks at the given scale. Summing over the two strings and all scales costs at most C exp(−cK). On the complementary event decompose any interval into at most two full dyadic blocks per level and at most two partial bottom blocks. Full-block deviations sum geometrically. The total counts in each bottom block are bounded by a constant times K times P to the power χ, since pm₀ < 2. This also controls the two remainders. Adding the mean differences on the full blocks, bounded in total by Cy√P, proves the first property.

For the second, a site with hᵢ ≥ z/32 in a run longer than the threshold at scale z, has a constant interval of length at least half the threshold to one of its sides, including the site itself. If there is no room on one side, omit that side. Along either available interval the average h is at least hᵢ/2 by concavity. Lemma 2 and the bounds on both the particle and hole means give probability at most

```math
 4\exp\{-cpz L_z\}\le 4\exp\{-c K z^{-\chi}\}.
```

The expected number of exceptional indices is bounded by N times this quantity. Markov's inequality and summation over the dyadic z prove the claim. ∎

The proof requires no regularity estimate at a random stopping time. Only the expected amount of bad time in a deterministic unit interval will enter the coupling bound.

# 5. Turning area into a jump rate

The power of the support fraction used for interval counts was chosen to match the loss in counting runs. Precisely, put

```math
 a=\frac{A}{N\sqrt P},\qquad R=\frac{Q}{N^2P}.
```

**Lemma 5.** Assume P ≥ C₀K, with C₀ a sufficiently large absolute constant. At a good time with 0 < a < 1,

```math
 R\ge c K^{-5/2}a^{3/2}.
```

**Proof.** Suppose that r of the N+1 height differences are positive, and put x = r/(N+1). First we claim

```math
 \frac{Q}{N^2}\ge c\max\{1,K^{-1}P x^{2+\chi}\}.
```

Take the largest dyadic z ≤ x, so z > x/2. Among positive indices discard index zero, the sites with hᵢ < z/32 and the exceptional sites at scale z. For r ≥ 8 this leaves at least a fixed fraction of r. If a component contains k internal changes of bit, at most k+1 runs meet it. Each such run contributes at most the run threshold to the remaining count. Indeed each run meeting a remaining site has length at most the threshold. Every such change permits an upper flip at an index with positive difference. Consequently, writing J for the number of components,

```math
 c r\le L_z(J+Q/N^2).
```

For proper support apply Lemma 3. For full support the inequality gives Q/N² ≥ cP/K−1, and the assumption on P absorbs the one. For r < 8 the second term of the claimed maximum is bounded by an absolute constant and Lemma 3 suffices. This proves the claim.

For proper support every difference is a difference of interval counts measured from a neighboring zero at distance at most r. The first good-time condition gives

```math
 a\le CKx(x\vee P^{-1})^{1/2-\chi}.
```

The bound holds also for full support because a < 1. For x ≥ 1/P the conclusion follows since

```math
 \frac32(3/2-\chi)=2+\chi.
```

For smaller x we have

```math
 a\le CK P^{-7/5},\qquad R\ge c/P,
```

which is more than required. ∎

# 6. Absorption in one additional unit of time

Start observing the coupled profiles at t₀ and stop at the first of absorption, a ≥ 1, or t₀+1. Denote the stopping time by σ. The probability of hitting the upper barrier, including starting above it, is at most

```math
 \mathbb E a(t_0)\le C e^{-\lambda b}
```

by the nonnegative martingale inequality. Before stopping, the generator applied to the square root of a is

```math
 \frac Q2\big(\sqrt{a+\ell}+\sqrt{a-\ell}-2\sqrt a\big)
 \le -c R a^{-3/2},\qquad \ell=(N\sqrt P)^{-1}.
```

This follows from the second derivative of the square root on [a−ℓ,a+ℓ], including a = ℓ by continuity. At a good time the last expression is at most −c divided by K to the power 5/2. At a bad time the drift is still nonpositive. Integrating and using nonnegativity at σ yields

```math
 \mathbb E\int_{t_0}^{\sigma}{\bf1}_{\rm good}(s)\,ds
 \le CK^{5/2}\mathbb E\sqrt{a(t_0)}
 \le CK^{5/2}e^{-\lambda b/2}.
```

Lemma 4 bounds the expected bad time on the full unit interval by C exp(−cK). Failure to couple by t₀+1 entails either hitting the upper barrier or spending the whole unit interval before stopping, up to its endpoint. We obtain, when P ≥ C₀K,

```math
 d(T+b+1)\le C\left(e^{-\lambda b}
       +K^{5/2}e^{-\lambda b/2}+e^{-cK}\right).
```

When P < C₀K, the expected Hamming discrepancy at t₀ gives the bound C√K exp(−λb) directly. Taking K = 2+b, absorbing the polynomial in the exponential, and increasing the constant to cover bounded b proves Theorem 1. Finally, replacing λ by π² in T changes the center by O((log N)/N). ∎

# Sources and attribution

The question is [Hong-Quan Tran, Cutoff phenomenon for some interacting particle systems](https://www.unige.ch/~tranh/these-version-240521.pdf#page=19), Chapter 2, Conjecture 1 (2024). We have used the explicit model and quantifiers in [the open problems catalogue, Q1285](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/probability-stochastic-processes-part-1.md#q1285). The proof includes the endpoints p = 0 and p = 1 and allows arbitrary variation with N.

For the segment with reservoirs see [H.-Q. Tran, arXiv:2211.14687](https://arxiv.org/abs/2211.14687). For the reversible network setting see [J. Salez, arXiv:2201.03463](https://arxiv.org/abs/2201.03463). The use of area between ordered profiles is related to H. Lacoin's coupling for exclusion on a segment, [Mixing time and cutoff for the adjacent transposition shuffle and the simple exclusion](https://arxiv.org/abs/1309.3873). The moving endpoints and the estimates for short positive components in Sections 3–5 are what allow the argument here to handle vanishing density.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
