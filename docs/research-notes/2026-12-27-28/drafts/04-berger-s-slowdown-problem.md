# Slowdown of ballistic random walks in random environments in dimensions two and three

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** For a nearest-neighbor walk in an i.i.d. uniformly elliptic random environment satisfying a stretched-exponential ballisticity condition, we prove that a fixed deviation from the limiting velocity has annealed probability at most exp{−c(log n)ᵅ} for every positive α below the dimension. This gives the low-dimensional extension of Berger’s slowdown theorem, including dimension two. The main estimate concerns the quenched probability of crossing a slab. A qualitative invariance principle gives tightness of its negative logarithm inside a diffusive tube. We use two independent routes to turn tightness into moment estimates, then use a growing number of disjoint routes to obtain a tail bound. Allowing the routes to spread beyond the diffusive width gives the final exponent.

# 1. The result

Let d ≥ 2. At each site of the integer lattice choose a random probability vector on the 2d nearest-neighbor steps. The vectors are independent and identically distributed under a law P, with every coordinate at least κ > 0 almost surely. Write the quenched and annealed laws as

```math
 P_\omega^x(X_0=x)=1,\qquad
 P_\omega^x(X_{n+1}=y+e\mid X_n=y)=\omega_y(e),
 \qquad \mathbb P^x=E_P P_\omega^x.
```

For a unit vector u let H⁺(L,u) and H⁻(L,u) be the first times the projection onto u is at least L and at most −L, respectively. Assume that for some 0 < γ ≤ 1 and all u in a neighborhood of one direction,

```math
 \mathbb P^0\{H^-(L,u)<H^+(L,u)\}\le C_u e^{-c_u L^\gamma}.
 \tag{1}
```

We use the standard ballisticity results recalled below. In particular, there is a nonzero deterministic velocity v.

**Theorem 1.** For every ε > 0 and 0 < α < d there exist positive c and C such that

```math
 \mathbb P^0\big\{\|X_n/n-v\|_\infty\ge\varepsilon\big\}
 \le C\exp\{-c(\log n)^\alpha\},\qquad n\ge3.
 \tag{2}
```

In particular, take a on the segment from 0 to v, with a ≠ v. The event that Xₙ/n is within distance r of a, where 0 < r < ‖v−a‖∞, satisfies the same bound by taking ε = ‖v−a‖∞−r.

Berger [1, Theorem 1.5 and §1.8] obtained the slowdown estimate for d ≥ 4 and proposed the extension to d = 2 and d = 3. Peretz [2, Theorem 1.8 and Remark 1.9] obtained nearly sharp regeneration-time bounds in dimension three. The planar case is also recorded in [7]. Our argument gives one proof in every dimension d ≥ 2. It does not give the endpoint α = d.

**Idea of the proof.** The walk needs a chance to escape a box before returning to its starting point. Suppose we can spend t units of negative log probability on the escape. We first pay a small fraction of t to reach the entrance of any one of many routes. At distance x, a route is divided into blocks of length comparable to x/M and width comparable to √(x/M). The cost of each block includes steering the walk toward the next one. In a diffusive tube one can fit roughly √M choices in each of the d−1 transverse directions. By widening the family of routes one can fit roughly M choices instead. The centers then move by at most a block width in one step. Thus we can take M just below t and obtain nearly tᵈ⁻¹ independent chances, each failing with probability exponentially small in t.

The difficulty is to make that last assertion about a single route without presupposing any strong tail estimate. The argument starts with just two routes. Their initial paths may intersect. Uniform ellipticity pays for this part deterministically. The remaining parts are independent. A moment inequality for their minimum and a separate tightness estimate close an induction on the block length.

# 2. Inputs and a slab estimate

We use the following standard consequences of (1).

- There is a law of large numbers with velocity v. For a suitable regeneration direction, the radius reached up to the first regeneration has a stretched-exponential tail. Regeneration durations have all finite moments. After the initial piece the time and displacement pairs are i.i.d. with the first-piece law conditioned on no backtracking.

- Under the quenched law the diffusively rescaled path, centered by the deterministic velocity, converges to Brownian motion with nondegenerate covariance.

For the first assertion see Sznitman and Zerner [3] and Sznitman [4]. Here is the slab convention in detail. Fix a direction u in a slightly smaller neighborhood and a rear distance bL with b > 0. Stop on leaving the longitudinal interval (−bL,L) or a transverse box of radius AL in an orthonormal frame about u. On a rear exit, the projection on u has fallen by at least bL from its starting value. On a transverse exit before hitting either end, one of the finitely many normalized tilts u ± λe, with e a transverse basis vector and λ > 0 small and fixed, has fallen by at least cL if A is large. The tilts lie in the neighborhood in (1). In either case choose a point where that projection was maximal up to the exit. From this point there has been a fall of at least c′L without any intervening rise above that maximum. The point belongs to a deterministic box of radius O(L). A quenched strong Markov bound at the first visit to each possible point, followed by averaging and a union bound over O(Lᵈ) choices and the finitely many directions, gives

```math
 \mathbb P^0\{H^-(bL,u)<H^+(L,u)\}
 \le C L^d\exp(-c L^\gamma).
```

Thus the asymptotic polynomial condition of arbitrarily high order holds. The implication to (T′) in Berger, Drewitz and Ramírez [5] applies. The quenched invariance principle follows from Rassoul-Agha and Seppäläinen [6] using the available regeneration moments. Uniform ellipticity rules out a degenerate step set. We need no rate of convergence.

After permuting and reflecting axes take v₁ > 0. Put k = d−1 and use coordinates

```math
 h(x)=x_1,\quad z(x)=(x_2,\ldots,x_d)-\theta x_1,
 \quad\theta=(v_2,\ldots,v_d)/v_1.
```

In transverse space use the maximum norm throughout. For integer L let T(L) be the first hit of height L. Define the escape cost

```math
 D_L=-\log P_\omega^0\{T(L)<T^+_0\},
 \qquad T^+_0=\inf\{n\ge1:X_n=0\}.
```

Here the return is to a **site**, while T(L) refers to a **level**.

**Proposition 2.** For every δ > 0 and 0 < a < d, uniformly for t ≥ Lᵟ,

```math
 P\{D_L>t\}\le C_{\delta,a}\exp(-c_{\delta,a}t^a).
 \tag{3}
```

In proving (3) we use only uniform ellipticity, independence and stationarity of the rows, directional escape along the first coordinate and the stated quenched invariance principle. We postpone the use of the regeneration tail to Section 7.

# 3. Crossing a confined block

Fix B = 10 and η = 1/20. A block has entrance height b, length L, transverse entrance and target centers u and w, and starting point y satisfying

```math
 h(y)=b,\qquad |z(y)-u|\le\sqrt L,\qquad |w-u|\le\sqrt L.
 \tag{4}
```

The centers may be real. Write C(L;b,u,w,y) for minus the logarithm of the quenched probability, starting from y, of reaching height b+L subject to

```math
 \begin{aligned}
 h(X_j)&\ge b &&(0\le j<T(b+L)),\\
 |z(X_j)-u|&\le B\sqrt L &&(0\le j\le T(b+L)),\\
 |z(X_{T(b+L)})-w|&\le\eta\sqrt L .
 \end{aligned}
 \tag{5}
```

We use lengths L ≥ L₀ for a fixed sufficiently large integer L₀. Write C(L) when the other parameters are clear. All estimates are uniform over (4).

Only departure rows on the levels from b through b+L−1, within the stated tube, enter this variable. In particular, the row of the arrival site has not been used. Also,

```math
 0\le C(L)\le A_0 L.
 \tag{6}
```

Indeed, interpolate from z(y) to w, rounding the ordinary transverse coordinates to lattice sites. Use transverse steps at each level before the next forward step, making the last adjustment before hitting the terminal level. The transverse change per level is bounded by a constant depending on d and θ. Rounding and the intermediate steps cost a bounded transverse error absorbed by (5) for L₀ large. Ellipticity pays for the resulting path of length O(L).

**Lemma 3.** The costs in (5) are uniformly tight under P.

**Proof.** First omit the lower height constraint. In units of time L, the height divided by L relative to its start converges on compact time intervals to the function s ↦ v₁s. The relative transverse process divided by √L converges to nondegenerate k-dimensional Brownian motion. Both assertions hold jointly in quenched law for a typical environment based at the starting point. Consequently the hitting time divided by L converges in probability to 1/v₁. The probability of staying in the tube with half its width and arriving within half the target radius is bounded below by some p > 0 with environment probability tending to one.

For uniformity, translate each deterministic starting point to the origin in law. The normalized initial transverse offset and target range over a compact set. Along any convergent subsequence of parameters, a Brownian path has positive probability of following the linear path from the limiting initial offset to the target, with strict margins and a short constant extension beyond time 1/v₁. These open tube probabilities admit a positive lower bound by compactness. The same lower bound, decreased if necessary, works after any fixed bounded initial displacement for all sufficiently large L.

To enforce the lower height constraint, first take H steps in the first coordinate direction, at cost at most H log(1/κ). Given q > 0, choose H so large that the annealed probability, from the new point, of ever falling below b is less than pq/4. This is possible by transience. Markov’s inequality makes the quenched probability at most p/2 except on a set of environments of probability at most q/2. For large L the first H steps fit in the tube and the unrestricted estimate for the rest holds except with probability at most q/2. Subtraction gives a success probability at least κᴴp/2. The bounded range of smaller lengths is covered by (6). ∎

# 4. Disjoint families of routes

We give the geometry explicitly. The same construction will be used for (5) and (3). Translate the initial height to zero and denote the initial transverse position by z₀. Use parameters m, F and M with m a positive integer and

```math
 \begin{array}{c|cc}
 & F & M\\ \hline
 \text{confined} & 1 & K m^2\\
 \text{escape} & m & K m
 \end{array}
 \qquad K=10^{10}.
 \tag{7}
```

The large fixed K serves only to separate the routes. At an integer height r with 2ML₀ ≤ r ≤ L/4, start the disjoint part of each route. Use the centers

```math
 z_\lambda(x)=g(x)+\lambda\sqrt{Fx},\qquad r\le x\le L,
 \tag{8}
```

where in the confined case g interpolates linearly from z₀ to w on [0,L], and for escape g is identically z₀. Take λ on the product grid with coordinate values j/(100m) for j = 1,…,m. This gives mᵏ routes.

**Prefix.** For each route, a deterministic path to height r within distance 1 of the center in (8) costs at most A₁r in negative log probability. The transverse change is at most 2r/√L + √(Fr)/100 and F ≤ r. As in (6), rounding a line suffices. In the confined case this path stays within the parent tube. For escape, take the first step forward and make all subsequent adjustments at strictly positive heights. No prefix uses a departure row at or above r.

**Subdivision.** Starting with s = r, use the intervals [s,2s] with successive doubling, merging the last interval with the remainder so that the last interval is [s,L] with 2s ≤ L < 4s. Divide each interval into M consecutive blocks by rounding the equally spaced division points down to integers. Each length l satisfies

```math
 \frac{s}{2M}\le l\le \frac{4s}{M}.
 \tag{9}
```

Adjacent lengths are within a factor of 16, and the number of blocks on one route is at most A₂M log(2L). The subdivision is identical on all routes. For a block [x,x+l] take its entrance center to be zλ(x) and its target center zλ(x+l).

**Compatibility.** The center change is at most

```math
 \frac{2l}{\sqrt L}+\frac{\sqrt F\, l}{100\sqrt s}
 \le \left(\frac4{\sqrt M}+\frac{2\sqrt F}{100\sqrt M}\right)\sqrt l
 \le\sqrt l.
```

A successful endpoint is an admissible start for the next block since 4η < 1. In the confined case, the block tubes stay inside the parent tube by (4), (8), (9) and the choice of K. At height L the total transverse error from w is at most √L/100 + η√l, which is at most η√L. All the blocks after the prefix have positive entrance height. Thus completing a route suffices for the parent event in either case.

**Independence.** Distinct routes at a common block entrance are separated by at least

```math
 \frac{\sqrt{Fs}}{100m}>2B\sqrt l .
```

Here MF = Km² in both cases. Their sets of tested departure rows are disjoint throughout that block. Distinct height blocks also use disjoint sets of departure rows. These statements concern deterministic sets of sites before the walk or environment is sampled.

**The cost for one route.** Start at the prescribed prefix endpoint. For each successive block i let πᵢ be the quenched distribution of its entrance point conditional on all previous block successes. It is a probability measure by (6), determined entirely by earlier departure rows within this route. At the first block it is a fixed point mass. Let Cᵢ(y) be the cost of the block from y. The negative log probability of completing the blocks from the prefix endpoint is

```math
 Z_\lambda=\sum_i -\log\left(\sum_y\pi_i(y)e^{-C_i(y)}\right)
 \le\sum_i\sum_y\pi_i(y)C_i(y).
 \tag{10}
```

The identity follows from the strong Markov property, and the inequality from Jensen’s inequality. It is important that we pay for hitting a window and propagate the conditional entrance law. Requiring a specified lattice endpoint would lose the tightness in Lemma 3.

The variables Zλ are independent across routes. A lower bound on the probability of any one route suffices, so no disjointness of walk events is needed. For the appropriate parent cost Y we have the deterministic bound

```math
 Y\le A_1r+\min_\lambda Z_\lambda.
 \tag{11}
```

# 5. From tightness to moments

**Lemma 4.** For every p ≥ 1 and σ > 0 there is a finite constant A such that

```math
 \|C(L)\|_{L^p(P)}\le A L^\sigma
 \tag{12}
```

uniformly in the block parameters.

**Proof.** Fix p and σ. Use the confined construction with m = 2 and a fixed r ≥ 2ML₀. All the child lengths are strictly smaller than L. Assume (12) for those lengths. For a block of length l, conditional on all preceding blocks of its route, Jensen’s inequality and independence give

```math
 E_P\left[\left(\sum_y\pi_i(y)C_i(y)\right)^p\ \middle|\ \text{earlier blocks}\right]
 \le \sum_y\pi_i(y)E_P C_i(y)^p
 \le A^p l^{\sigma p}.
```

Consequently (10) and Minkowski’s inequality give

```math
 \|Z_\lambda\|_p\le A\sum_i l_i^\sigma\le A D_\sigma L^\sigma.
 \tag{13}
```

The geometric sum from (9) has a constant independent of L and A. Explicitly,

```math
 \sum_i l_i^\sigma\le M\sum_{j=0}^{\lfloor\log_2(L/r)\rfloor}(4\cdot 2^jr/M)^\sigma
 \le D_\sigma L^\sigma.
```

Take two distinct routes. With W their minimum cost, independence gives

```math
 E_P W^{2p}\le E_P(Z_1^p Z_2^p)\le (A D_\sigma L^\sigma)^{2p}.
```

Choose

```math
 0<q<\min\{1,(2D_\sigma)^{-2p}\}.
```

By Lemma 3 there is H independent of L such that P{C(L) > H} ≤ q. On this exceptional set use (11) and Hölder’s inequality, obtaining

```math
 \|C(L)\|_p\le H+A_1r+
 q^{1/(2p)} A D_\sigma L^\sigma .
```

This proves the induction for A ≥ 2(H + A₁r), enlarged to cover L < 4r by (6). No independence is assumed between the exceptional event and the two routes. ∎

Let U(l) be the maximum cost over the admissible starting sites of a block with fixed centers and length l. For every δ > 0 and N > 0, (12) implies

```math
 P\{U(l)>u\}\le C_{\delta,N}u^{-N},
 \qquad u\ge l^\delta.
 \tag{14}
```

Indeed, use σ = δ/2, Markov’s inequality and a union bound,

```math
 P\{U(l)>u\}\le C l^{k/2} A^p l^{\delta p/2}u^{-p}
 \le C A^p u^{k/(2\delta)-p/2}.
```

Take p large. The use of the maximum only after proving (12) avoids a growing loss inside the moment induction.

# 6. Improving the tail and proving Proposition 2

Fix 0 < ξ < 1/10. Say that an exponent β > 0 is available if for every δ > 0, with constants allowed to depend on δ and β,

```math
 P\{U(l)>u\}\le C\exp(-c u^\beta),
 \qquad u\ge l^\delta .
 \tag{15}
```

We first prove that β = 1 is available. Fix δ > 0 and consider t ≥ Lᵟ. We may assume t is large and t ≤ A₀L by (6), increasing A₀ to cover the escape cost as well, since L forward steps suffice for escape. For a single prescribed parent start use (11) with

```math
 r=\lfloor c_0 t\rfloor,\qquad
 m=\lfloor t^{1/2-\xi}\rfloor,\qquad F=1.
 \tag{16}
```

Choose c₀ > 0 small enough that r ≤ L/4 and A₁r ≤ t/4. Then 2ML₀ ≤ r for large t. The number J of blocks on each route satisfies

```math
 J\le C_\delta t^{1-2\xi}\log t,\qquad
 Jt^\xi\le t/4
 \tag{17}
```

for large t. The smaller threshold exponent δξ is admissible in (14) and (15) for every child length l since

```math
 t^\xi\ge L^{\delta\xi}\ge l^{\delta\xi}.
```

We can therefore estimate even those child costs that barely exceed the cutoff. This is why availability was defined for every positive δ.

Write Uᵢ for the maximum cost of child i. These variables are independent down a route as well as across routes. By (10), a route with Zλ > 3t/4 satisfies

```math
 \sum_i U_i{\bf1}_{\{U_i>t^\xi\}}>t/2 .
 \tag{18}
```

**First improvement.** By (14), the probability that even one child on a given route exceeds t raised to ξ is at most 1/2 for all sufficiently large t. If C(L) > t, every route satisfies (18). Independence and the number of routes give

```math
 P\{C(L)>t\}\le 2^{-m^k}\le \exp(-c t^b),
 \qquad b=k(1/2-\xi).
 \tag{19}
```

Taking a union over the polynomially many parent starts preserves the exponent since t ≥ Lᵟ. This proves availability of b.

**Iteration.** If β is available, put β₀ = min(β,1). In (18) use the independent truncated variables

```math
 W_i=U_i^{\beta_0}{\bf1}_{\{U_i>t^\xi\}} .
```

For some a > 0 independent of i, (15) gives

```math
 E_P e^{a W_i}\le 1+C\exp(-a t^{\xi\beta_0}).
 \tag{20}
```

Indeed, above the cutoff the tail of the untruncated power is bounded by C exp(−2as) at argument s. Integrating the exponential, including the cutoff term, proves (20). Subadditivity of the power β₀ implies that the sum of the Wᵢ in (18) exceeds (t/2) raised to β₀. By (17), (20) and the exponential Markov inequality,

```math
 P\{Z_\lambda>3t/4\}\le
 \exp\left(-a(t/2)^{\beta_0}+C J e^{-a t^{\xi\beta_0}}\right)
 \le e^{-c t^{\beta_0}}.
 \tag{21}
```

Raising the bound to the number of routes and taking the union over parent starts proves availability of β₀ + b. Repeated application starting at b gives an exponent at least one in finitely many steps. In particular (15) holds with β = 1.

**Escape.** Return to a fixed starting site at the origin. We can drop the terminal window and the outer transverse constraint. Use the escape construction in (7) with the same r but now take

```math
 m=\lfloor t^{1-\xi}\rfloor,\qquad F=m,\qquad M=Km.
```

Again 2ML₀ ≤ r for large t. Now J is at most a constant times t raised to 1−ξ, multiplied by log t. Replace the child cutoff by t raised to ξ/2 so that J times this cutoff is at most t/4. Equation (15) with β = 1 and threshold exponent δξ/2 applies to every child. The argument of (18)–(21) gives a probability at most exp(−ct) for a single route to cost more than 3t/4 after its prefix. The escape version of (11) gives

```math
 P\{D_L>t\}\le \exp(-ct\,m^k)
 \le \exp\{-c' t^{1+(d-1)(1-\xi)}\}.
```

Taking ξ sufficiently small proves (3). ∎

# 7. From escape to velocity

Let τ be the first regeneration time for the regeneration direction in Section 2. This need not be the first coordinate direction used to cross slabs. For some ρ > 0 we have

```math
 \mathbb P^0\left\{\max_{0\le j\le\tau}\|X_j\|_\infty>R\right\}
 \le C e^{-cR^\rho}.
 \tag{22}
```

Fix 0 < a < d. We claim that

```math
 \mathbb P^0\{\tau>n\}\le C e^{-c(\log n)^a}.
 \tag{23}
```

It suffices to prove the claim with a larger a if necessary, so assume a > 1. Choose p > 1 with pρ > a and let R be the ceiling of (log n) raised to p. Put L = 3R and t = (log n)/3. Then t ≥ Lᵟ for δ = 1/(2p) and large n. Apply (3) translated to each site of the cube of radius R about zero. Except on an environment event of probability at most

```math
 C(2R+1)^d e^{-ct^a},
```

at each such site the walk has probability at least exp(−t) of leaving the cube before its next visit to that site. Indeed the translated target plane is outside the cube.

In each of these environments the strong Markov property at successive visits bounds the probability of at least j visits to a fixed site before exit by

```math
 (1-e^{-t})^{j-1}.
```

A walk remaining inside until time n has made at least (n+1)/(2R+1)ᵈ visits to some site. A union bound gives a probability at most

```math
 (2R+1)^d\exp\{-c n^{2/3}/(2R+1)^d\}.
```

Combining this with (22) and the exceptional environment estimate proves (23).

Write Sⱼ and Yⱼ for the duration and displacement of regeneration piece j, with j = 1 the initial piece. The conditioned-law description transfers (23) to all subsequent pieces with a constant factor. Choose max(1,α) < a < d and truncate at H = n raised to 1/4. By (23), the probability that one of the first n+1 pieces has duration above H is at most

```math
 C(n+1)\exp\{-c(\log H)^a\}.
 \tag{24}
```

For j ≥ 2, the independent vectors Yⱼ − vSⱼ have mean zero by the renewal velocity formula. Multiply each by the indicator of Sⱼ ≤ H. The resulting vectors have coordinates bounded by 2H and their means tend to zero by integrability. For sufficiently large n their accumulated mean up to any of the first n+1 indices is smaller than εn/4 in maximum norm. Hoeffding’s inequality coordinatewise and a union bound over partial sums show that, except with probability at most

```math
 C d n \exp(-c_\varepsilon n/H^2),
```

all these truncated sums from j = 2 are smaller than εn/2 in maximum norm. Off the event in (24), the initial piece and the unfinished last piece contribute at most 4H together. This proves (2) after adjusting constants for bounded n. ∎

# References

1. N. Berger. [Slowdown estimates for ballistic random walk in random environment](https://doi.org/10.4171/JEMS/298). *Journal of the European Mathematical Society* **14** (2012), 127–174.

2. T. Peretz. [Environment viewed from the particle and slowdown for ballistic RWRE in low dimensions](https://arxiv.org/abs/2204.12238v2). Preprint, version 2 (2025).

3. A.-S. Sznitman and M. Zerner. [A law of large numbers for random walks in random environment](https://doi.org/10.1214/aop/1022874818). *Annals of Probability* **27** (1999), 1851–1869.

4. A.-S. Sznitman. [An effective criterion for ballistic behavior of random walks in random environment](https://doi.org/10.1007/s004400100177). *Probability Theory and Related Fields* **122** (2002), 509–544.

5. N. Berger, A. Drewitz and A. F. Ramírez. [Effective polynomial ballisticity conditions for random walk in random environment](https://doi.org/10.1002/cpa.21500). *Communications on Pure and Applied Mathematics* **67** (2014), 1947–1973.

6. F. Rassoul-Agha and T. Seppäläinen. [Almost sure functional central limit theorem for ballistic random walk in random environment](https://doi.org/10.1214/08-AIHP167). *Annales de l’Institut Henri Poincaré, Probabilités et Statistiques* **45** (2009), 373–420.

7. M. Colbrook. [Near-quadratic logarithmic slowdown bounds for planar random media](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/973-near-quadratic-logarithmic-slowdown-bounds-for-planar-random-media.md). AIM problem collection, item 973. A record of the planar question and its sources.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
