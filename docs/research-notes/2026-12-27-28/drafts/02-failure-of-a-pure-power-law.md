# A logarithmic obstruction to pure power-law scaling of polar codes

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We give a constant-factor formula for the gap to capacity of polar codes with the original Arıkan kernel at any fixed successive cancellation error. The gap is comparable to a binomially weighted sum of the expected capacity variances at earlier depths. The same formula holds with a sum of Bhattacharyya parameters in place of the block error. We use it to show that a pure power law fails even for some fixed binary erasure channels. Their logarithmic scaling exponent exists, but along a subsequence the gap exceeds the bare power by at least a positive power of the logarithm of the block length. The proof does not assume that a normalized polarization profile converges.

# 1. Results

Let W be a binary-input memoryless symmetric channel with symmetric capacity strictly between zero and one. Use Arıkan’s binary polar transform [1] with N = 2ⁿ, standard successive cancellation (SC) likelihoods, uniform information bits and independent fair tie coins. Only the information set and frozen bits vary. At a fixed 0 < ε < 1 write

```math
 G_n(W,\epsilon)=I(W)-\max\{R:P_{\rm block}^{\rm SC}\le\epsilon\}.
```

In the finite-length scaling setting of [2–4], the distinction of interest is between a logarithmic scaling exponent and a constant-factor power law. If the gap is N raised to the power −1/μ + o(1), must it be comparable to N raised to the power −1/μ? The stronger specification appears, for example, in the introductory statement of [7]. It is separate from a universal numerical upper bound on μ.

**Theorem 1.** There are a fixed erasure probability x strictly between zero and one and a number 3/4 ≤ ρ < 1 such that on the binary erasure channel W with this parameter, for every fixed 0 < ε < 1,

```math
 \begin{aligned}
 \lim_{n\to\infty}G_n(W,\epsilon)^{1/n}&=\rho,\\
 \limsup_{n\to\infty}
 \frac{G_n(W,\epsilon)}{\rho^n n^\chi}&>0,\qquad
 \chi=-\log_2(2\rho-1)>0.
 \end{aligned}
\tag{1}
```

Thus no pure power of N gives a two-sided constant-factor estimate for the gap. Section 7 establishes the corresponding obstruction for the least required block length. The same conclusions hold on the same channel if the constraint is that the sum of the selected Bhattacharyya parameters is at most ε, or if one selects exactly the channels with Bhattacharyya parameter at most ε/N. The parameter x can be taken typical for a maximizing stationary law defined in Section 5. No variation of the physical channel with block length is used.

To state the underlying comparison, let Wᵢ be the channel after i independent fair choices of minus or plus branch. Set

```math
 \begin{aligned}
 m(W)&=I(W)(1-I(W)),\quad M_i(W)=\mathbb E m(W_i),\\
 J&=\lfloor\log_2 n\rfloor,\qquad
 b_J(k)=\Pr\{\operatorname{Bin}(k,1/2)\le J\},\\
 A_n(W)&=\sum_{k=0}^n b_J(k)M_{n-k}(W).
 \end{aligned}
```

**Theorem 2.** For every fixed W as above and every fixed 0 < ε < 1, under each of the three rate conventions of Theorem 1,

```math
 G_n(W,\epsilon)\asymp_{W,\epsilon} A_n(W).
\tag{2}
```

Here comparability means upper and lower bounds by positive constants for all sufficiently large n. In particular switching between the SC error and the sum constraint costs at most a constant factor in the gap. If for a given channel Mₙ is comparable to ρⁿ for some 3/4 ≤ ρ < 1, then its gap is comparable to ρⁿ times n to the power χ with χ as in (1). Theorem 1 does not require this additional assumption.

## The two mechanisms

There are two different sources of scale in the argument. A channel contributing to Mₜ is often of intermediate quality at depth t. It takes about log₂ n further plus branches to bring its Bhattacharyya parameter down to order 2⁻ⁿ. The chance of having too few such branches k steps later is the binomial tail in (2). Counting the last visit to a region of intermediate quality accounts for the sum over k. The proof must control paths that have enough plus branches but keep returning towards the middle.

For the lower bound, individual genie errors need not be independent. The instrument we use is a variance bound for a sum of conditional log probabilities from [5]. It limits how much entropy any selected set can carry, even when the allowed block error is close to one. To obtain a single fixed channel in Theorem 1, we combine the stationary variational principle of [6] with a return-time argument. That step prevents the loss in (1) from being absorbed by an opposing subexponential correction to Mₙ.

# 2. The channel estimates

Write Z for the Bhattacharyya parameter and ℓ = −log₂ Z. All synthetic descendants of a nontrivial channel are nontrivial. The recursions give

```math
 \ell^+=2\ell,\qquad \ell-1\le\ell^-\le\ell.
\tag{3}
```

We recall three estimates used in [5,6]. First,

```math
 Z^2\le1-I\le Z,\qquad
 \tfrac34 M_t\le M_{t+1}\le M_t.
\tag{4}
```

Indeed if D is the absolute difference of the posterior bit probabilities at uniform input then Z is the mean of √(1−D²). The binary entropy of (1−D)/2 lies between 1−D² and √(1−D²). The two child capacities have mean I and lie between I² and 2I−I². This last fact follows by expanding the capacity in even moments of D with positive coefficients of sum one. Under the minus transform these moments square. Thus averaging m over the two children subtracts from m at most m², giving (4). The plus identity Z⁺ = Z² and the minus bounds

```math
 Z\sqrt{2-Z^2}\le Z^-\le 2Z-Z^2
```

give (3). For the minus bounds apply separate convexity and the upper bound s+t−st to √(s²+t²−s²t²), with s,t independent copies of √(1−D²).

Second, for each fixed W there exist 0 < a < b < ∞ and c > 0 such that

```math
 \Pr\{a\le\ell(W_t)\le b\}\ge c M_t
 \quad\text{for all sufficiently large }t.
\tag{5}
```

Here is the argument. Use the comparison function of [6],

```math
 u(W)=\frac{\sqrt{1-Z}}{(1+\ell)^2},\qquad
 F_t(W)=\mathbb E u(W_t).
```

For the fair averaging operator T the ratio Tu/u tends to 5/8 as Z tends to zero and to 1/√2 as Z tends to one, uniformly by the Z bounds. We have m/u tending to zero at both ends by (4) and I ≤ 1−Z². On compact subintervals of 0 < Z < 1 the function m is bounded below by a positive constant. Indeed I ≥ 𝔼D²/(2 ln 2) ≥ (1−Z)/(2 ln 2). For some γ < 3/4 and a finite C, one therefore has Tu ≤ γu + Cm. Iteration using (4) shows

```math
 F_t\le \gamma^t u(W)+\frac C{3/4-\gamma}M_t.
\tag{6}
```

Thus Fₜ ≤ C′Mₜ eventually. Choose the interval [a,b] wide enough that m/u ≤ 1/(2C′) outside it. Then at least half of Mₜ comes from inside, proving (5).

Third, let S be any information set with block error at most ε. Write Iᵢ for the synthetic capacities indexed by the N positions. The selected entropy bound in [5, Lemma 5 and its consequence] gives

```math
 \sum_{i\in S}(1-I_i)\le C_\epsilon\sqrt N.
\tag{7}
```

To recall why, compute the sum of negative log posterior probabilities of the true selected bits using a uniform input vector and the true preceding bits. Its mean H is the left side. Its variance is at most 324N by [5], proved by replacing one physical posterior at a time with the uniform distribution and bounding the martingale increments of the log likelihood ratio. On the joint event that all genie decisions succeed, the probability of the sum being at least t is at most 2⁻ᵗ as an unconditioned joint probability. Replace each selected conditional probability by a point mass at the predicted bit and sum the resulting normalized law. The joint success has the SC success probability by symmetry and the first-error rule. Chebyshev at t = H/2 yields (7). Both other rate conventions satisfy the block constraint by the union bound.

# 3. Counting slow final segments

Fix K = 64 and L = 4096. Let R be the number of plus signs in k independent fair steps. Conditional on R = r, the counts d₀,…,dᵣ of minus signs before, between and after the plus signs are uniform over weak compositions of k−r into r+1 parts. In particular their common mean is (k−r)/(r+1).

**Lemma 3.** Suppose a segment of k steps starts with ℓ ≥ L. The probability of staying at or above L and finishing with ℓ ≤ 4·2ᴶ is bounded by

```math
 \begin{cases}
 C b_J(k) & k\le KJ,\\
 (3/5)^k & k>KJ .
 \end{cases}
\tag{8}
```

The bounds are uniform in the starting channel.

**Proof.** First take k ≤ KJ. Only paths with r > J require a bound. Write v = r−J. Starting just after the i-th plus, with i = 0 meaning the start, (3) implies

```math
 L\le 2^{i-r}\ell_{\rm end}
       +\sum_{j=i}^r 2^{i-j}d_j
 \qquad(0\le i<v).
```

The first term is at most four. Summing gives

```math
 \frac{(L-4)v}{2}\le
 \sum_{j=0}^r \alpha_j d_j,\qquad
 \alpha_j=\min(1,2^{v-j}),\qquad
 \sum_j\alpha_j\le v+2 .
```

For nonnegative integer cutoffs eⱼ of sum E, stars and bars gives

```math
 \Pr\{d_j\ge e_j\ \forall j\mid R=r\}
 =\frac{\binom{k-E}r}{\binom kr}
 \le (1-r/k)^E\le(63/64)^E ,
```

with the numerator zero for E > k−r. Consequently the expectation of a product of nonnegative increasing functions of the dⱼ is at most the corresponding product for independent geometric variables with tails (63/64)ᵉ. Expand each function in nonnegative increments times tail indicators to see this directly. The geometric exponential moment at 1/128 is less than three. By log convexity at αⱼ/128 and Markov's inequality, the conditional probability in question is at most

```math
 3^{v+2}\exp(-(L-4)v/256).
```

Since the probability of r = J+v is at most 64ᵛ times that of J, summing over v proves the first bound.

Now let k > KJ. While ℓ ≥ L each minus multiplies it by at least 1−1/L. Thus the terminal constraint implies

```math
 L 2^r(1-1/L)^k\le4\cdot 2^J,\qquad
 r\le J+2k/L< k/32 .
```

The bound follows by applying Markov's inequality to 32 raised to the power −R, since (33/64)·32¹ᐟ³² < 3/5. ∎

**Lemma 4.** For all sufficiently large n,

```math
 \Pr\{1\le\ell(W_n)\le n/32\}
 \ \ge\ c_W\sum_{0\le k\le KJ} b_J(k) M_{n-k}.
\tag{9}
```

**Proof.** Choose [a,b] from (5), then fixed positive integers d,D such that

```math
 2^d a> b+16K+1,\qquad 2^d b\,2^{-D}\le 1/32 .
```

For any k ≤ KJ require ℓ to be in [a,b] at t = n−k−d and follow this by d plus steps. This has probability at least a fixed multiple of Mₜ, hence of the moment at time n−k. On the remaining k steps require

```math
 k/(4K)\le R\le J-D,\qquad
 \sum_{j=0}^R 2^{-j}d_j\le 16K .
\tag{10}
```

We show that these requirements retain a fixed positive fraction of the probability of R ≤ J. Take J ≥ 2D. Lowering the cutoff to J−D costs at most a constant factor, since the last D terms can each be bounded by a fixed multiple of the term at J−D when k ≥ J−D. The ratio at a forward step in that range is at most 2K. If k < J−D the upper cutoff costs nothing. Among the terms up to J−D at least half the mass satisfies R ≥ k/(4K). Indeed every integer r below that bound pairs with r + ⌈k/(4K)⌉, still within the cutoff and with no smaller binomial mass. For k = 0 the conclusion is immediate. Given any allowed r the conditional mean of the weighted sum in (10) is less than or equal to 2k/(r+1) ≤ 8K. Markov's inequality proves the claim.

From time t+d onward, (3) and the weighted sum in (10) keep ℓ strictly above b and above one. At the end ℓ is at most 2ᴿ·2ᵈb ≤ n/32. Finally any one path is counted for at most d possible starting times t. Once d further steps have elapsed it can never again be in [a,b] on that path up to time n. Summing with this bounded multiplicity proves (9). ∎

# 4. Proof of the comparison theorem

For the upper bound, select exactly the positions with Z ≤ ε/N. By the chain rule, the rate gap for this choice is at most

```math
 \mathbb E[I(W_n)\mathbf 1_{\{\ell(W_n)< n+\log_2(1/\epsilon)\}}] .
```

For large n the cutoff is less than 4·2ᴶ. If ℓ at time n is below L the contribution is at most a constant times Mₙ by 1−I ≥ Z². Otherwise consider the last entrance into ℓ ≥ L, including time zero if appropriate. At a positive entrance time n−k, ℓ is in [L,2L] by (3). On this interval m is bounded below, so the probability of this starting condition is at most a constant times the moment at time n−k. For time zero the same bound holds with a W-dependent constant. The subsequent segment stays above the threshold and is bounded by (8), with no conditioning on its future.

For k > KJ both (8) and the binomial tail itself are bounded by (3/5)ᵏ. By (4),

```math
 \sum_{k>KJ}^n (3/5)^k M_{n-k}
 \le M_n\sum_{k>KJ}(4/5)^k=o(M_n).
\tag{11}
```

This proves the upper bound. The same estimate shows that the right side of (9) dominates a fixed multiple of Aₙ.

For the lower bound use any feasible set S. On the event in (9) each synthetic capacity is at least 1/2 by (4), and the corresponding entropy is at least 2⁻ⁿᐟ¹⁶. Equation (7) shows that selected positions in this event form a fraction at most

```math
 C_\epsilon\,2^{-7n/16}=o(M_n)
```

of the N positions, since 2⁻⁷ᐟ¹⁶ < 3/4. The total negative contribution of all selected positions to the gap is at most C(ε)/√N. The unselected positions contribute their capacities divided by N. This proves the lower bound in (2).

For later use, the binomial generating function, with 3/4 ≤ ρ < 1, is

```math
 \begin{aligned}
 \sum_{k=0}^\infty b_J(k)\rho^{-k}
 &=\sum_{j=0}^J\sum_{k=j}^\infty\binom kj(2\rho)^{-k}\\
 &=\frac{2\rho}{2\rho-1}\sum_{j=0}^J(2\rho-1)^{-j}
 \asymp_\rho 2^{\chi J}.
 \end{aligned}
\tag{12}
```

The part k > KJ is o(1) by (11) with Mₜ = ρᵗ. This gives the last assertion of Theorem 2. ∎

# 5. A fixed channel with the extremal exponential rate

We include the stationary argument from [6] in the form needed here. A closed family 𝒦 of BMS channels will be identified with a weakly closed set of probability laws of D on [0,1]. Assume it is closed under both branches and contains a nontrivial channel. One can take all erasure channels, including their limits. For a stationary law on pairs (W,B) with B a branch, the child Wᴮ has the same law as W. Only in the variational argument may the branch probabilities depend on the channel. The coding process still has fair branches.

Let P act on continuous functions on 𝒦 by

```math
 \begin{aligned}
 r_b(w)&=\frac{u(w^b)}{2u(w)},\qquad
 Pf(w)=\sum_{b\in\{-,+\}} r_b(w) f(w^b),\\
 \rho&=\lim_{t\to\infty}\|P^t1\|_\infty^{1/t}
      =\inf_{t\ge1}\|P^t1\|_\infty^{1/t}.
 \end{aligned}
\tag{13}
```

The branch maps are continuous in these coordinates. For two reliabilities d,e the minus reliability is de, and the plus reliabilities are (d+e)/(1+de) and |d−e|/(1−de), with respective weights (1±de)/2. The zero-weight term at de = 1 causes no discontinuity. At the endpoints the pair of weights in (13) has limits (1/2,1/8) for Z tending to zero and (0,1/√2) for Z tending to one. Use those limits. Submultiplicativity gives the limit in (13), and ρ ≥ 3/4 by (4) and m ≤ Cu, since Pᵗ1 = Fₜ/u at interior channels.

**Stationary principle [6].** Over stationary laws ν giving full mass to nontrivial channels,

```math
 \log_2\rho=\max_\nu H_\nu(B\mid W)-1,\qquad \rho<1 .
\tag{14}
```

**Proof.** First include endpoints and maximize

```math
 \mathcal J(\nu)=H_\nu(B\mid W)+\mathbb E_\nu\log_2 r_B(W).
```

Here log zero means minus infinity. For length-t paths starting at w give each word weight equal to the product of its successive r factors. The sum is Pᵗ1(w). Its logarithm is at least the entropy of any path law plus the expected log weight, with equality for normalized weights. Applying this to the Markov rule given by the conditional branch probabilities and averaging its starting point under the stationary marginal shows that log₂ ρ ≥ 𝒥(ν).

Conversely, take a maximizing start for Pᵗ1 and use the normalized path law. Let νₜ be the average of its t one-step joint laws. Its value of 𝒥 is at least t⁻¹ log₂ ‖Pᵗ1‖∞ by the chain rule for entropy, forgetting the preceding history given the current state and then forgetting the time. Any subsequential weak limit is stationary by telescoping. The functional is upper semicontinuous. For the log term truncate from below and decrease the cutoff. For the conditional entropy use the infimum of the cross entropies against continuous strictly positive conditional probabilities. This identity follows by first mixing the actual probabilities with a small uniform mass, then approximating in marginal L¹ by continuous probabilities clipped away from zero and one. Compactness therefore gives a maximizer.

The two endpoints are separate invariant states. On each the maximum is the logarithm of the sum of its limiting weights, strictly less than log₂(3/4). A maximizing stationary law thus gives them no mass. In the interior the log weight is −1 plus the change in log₂ u, a difference of identically distributed random variables whose positive part is bounded. Its mean change is zero by truncating both variables below and taking monotone limits of the two parts. Finally equality ρ = 1 would require conditionally fair branches. The strict decrease of m in fair expectation at every interior channel contradicts stationarity. Indeed the minus capacity is strictly below I by the moments argument in Section 2. ∎

Fix a maximizing law. Denote its channel marginal by π and its branch probabilities by p. Construct the two-sided stationary Markov process using this rule. Define

```math
 \begin{aligned}
 Y_i&=\ln\frac{r_{B_i}(W_{i-1})}{\rho\,p_{B_i}(W_{i-1})},\qquad
 S_t=\sum_{i=1}^tY_i,\\
 q_t(w)&=\rho^{-t}P^t1(w).
 \end{aligned}
```

The increments are integrable with mean zero by (14) and the log-weight calculation. Summing over all paths of positive conditional probability gives

```math
 \mathbb E_w e^{S_t}\le q_t(w),\qquad
 \lim_{t\to\infty}\|q_t\|_\infty^{1/t}=1 .
\tag{15}
```

Every invariant event of positive measure has conditional mean of Y₁ equal to zero. In fact Jensen and (15) bound that mean above by zero on taking t to infinity. The same holds on the complement, and the unconditional mean is zero. The ergodic theorem gives Sₜ/t → 0 almost surely. For π-almost every start and any δ > 0 the conditional probability of Sₜ ≥ −δt therefore tends to one. By (15), qₜ(w) has t-th root tending to one at those starts.

By (6) and m ≤ Cu the t-th root of Mₜ(w) tends to ρ at these same starts. So does the n-th root of Gₙ, since (2), (4) and (11) bound Gₙ above by Mₙ times a polynomial in n and below by a positive multiple of Mₙ.

# 6. Return times force a logarithmic factor

Knowing only an exponential rate for Mₙ leaves a problem. A negative power of n in Mₙ might cancel the positive power in (12). We now rule out this cancellation for a typical maximizing start.

**Lemma 5.** For π-almost every w,

```math
 \limsup_{s\to\infty}\frac1s\sum_{t=1}^s q_t(w)>0 .
\tag{16}
```

**Proof.** If the assertion failed, there would be a set E of positive π-measure α on which the averages tend uniformly to zero, by Egorov's theorem. Let A be the event that the time-zero state belongs to E and condition on A. Write τⱼ for the j-th strictly positive return time to A. The return-time identities are

```math
 \mathbb E_A\tau_j\le j/\alpha,\qquad \mathbb E_A S_{\tau_j}=0.
\tag{17}
```

For clarity, the intervals from one visit to just before the next partition the invariant saturation of A up to null sets by recurrence. In the two-sided process, integrating the sum of an integrable observable up to the first return over A thus gives its integral over the saturation. Apply this to one and to Y₁, whose integral over that invariant event is zero by Section 5. The induced return map preserves the conditional measure on A, since the first-return pieces translate to a partition of A. Iterating yields (17).

Choose an independent index U uniformly from 1,…,s. Jensen's inequality and (17) imply

```math
 \mathbb E_A \exp(S_{\tau_U}-\tau_U/s)
 \ge \exp(-1/\alpha).
\tag{18}
```

On the other hand a time t is at most one of the return times on each path. Thus (15) gives the upper bound

```math
 \begin{aligned}
 \mathbb E_A \exp(S_{\tau_U}-\tau_U/s)
 &\le\frac1s\sum_{t\ge1}e^{-t/s}\mathbb E_A e^{S_t}\\
 &\le\frac1{s\alpha}\sum_{t\ge1}e^{-t/s}\int_E q_t(w)\,d\pi(w)
 \longrightarrow0 .
 \end{aligned}
```

For the limit, the integrals have partial sums o(t) by the choice of E. Summation by parts against the exponential weight proves convergence to zero. This contradicts (18). ∎

Suppose now that at a nontrivial w we had

```math
 A_n(w)=o(\rho^n n^\chi).
\tag{19}
```

Write Rₜ = Mₜ(w)/ρᵗ. For a large integer s put j = ⌊log₂ s⌋. For s ≤ t ≤ 2s and 0 ≤ k ≤ Kj, the index n = t+k belongs to [s,3s] and its binomial cutoff is at least j. Positivity and (12) give

```math
 \begin{aligned}
 \sum_{n=s}^{3s}\rho^{-n} A_n(w)
 &\ge \sum_{t=s}^{2s} R_t \sum_{k=0}^{Kj}\rho^{-k} b_j(k)\\
 &\ge c_\rho s^\chi\sum_{t=s}^{2s} R_t .
 \end{aligned}
```

By (19) the left side divided by s raised to the power 1+χ tends to zero. Hence the averages of Rₜ over these intervals tend to zero, and so do its full initial averages by dyadic summation. But qₜ(w) ≤ C(w)Rₜ eventually by (6) and (4). This contradicts (16) for π-almost every w. Together with (2) this proves (1) for π-almost every w in any family of Section 5. The full-measure set can be chosen independently of ε since (19) and the exponential rate of Mₜ do not involve the error target.

In particular take the family of erasure channels. The maximizing law is supported on nontrivial erasure channels. Each such channel is represented by the usual three-output channel with its fixed erasure probability. This proves Theorem 1. ∎

## Size of the correction on the erasure family

The certificate in [5, Lemma 3 and Sections 4–5] gives

```math
 0.826029\le\rho\le0.826039,\qquad
 0.6168<\chi<0.6170 .
```

Indeed its lower test f satisfies Tf ≥ 0.826029 f on the erasure family. This is the central ratio bound of [5] together with the estimate between δ/2 and δ there. Below δ/2 both children lie on the linear piece and the ratio is one. Its upper test g satisfies Tg ≤ 0.826039 g, and f ≤ Cm ≤ C′g. Iterate and apply the root limit at any typical start. The lower bound in (1) is a subsequence assertion. A two-sided estimate with this correction would follow from a constant-factor estimate on Mₙ, which is a separate question.

# 7. Least block length at a prescribed gap

There is a minor inverse-function issue in comparing (1) with a statement about required block length, since optimal gaps at successive dyadic lengths have not been assumed monotone. On the erasure channel of Theorem 1 put

```math
 \mu=-1/\log_2\rho,\qquad
 N_\epsilon(\Delta)=\min\{2^n:G_n(W,\epsilon)\le\Delta\}.
```

For every sufficiently small fixed ε > 0 the following hold for the SC gap.

```math
 \begin{aligned}
 \lim_{\Delta\downarrow0}
 \frac{\log N_\epsilon(\Delta)}{\log(1/\Delta)}&=\mu,\\
 \limsup_{\Delta\downarrow0}
 \frac{N_\epsilon(\Delta)\Delta^\mu}
 {(\log(1/\Delta))^{\mu\chi}}&>0.
 \end{aligned}
\tag{20}
```

Indeed every gap is strictly positive if ε is sufficiently small. Theorem 2 with ε = 1/2 handles all large lengths by monotonicity in ε. For the remaining finitely many lengths the event that every output is erased forces error at least 1/2 conditionally for any code with an information bit. The first limit in (20) now follows by bounding Gₙ between (ρ−δ)ⁿ and (ρ+δ)ⁿ for all large n and letting δ decrease to zero.

For the second assertion we claim that for all large n and all 0 ≤ t ≤ n one has Gₜ ≥ c Gₙ with fixed c > 0. For n/2 ≤ t ≤ n, the cutoff at t is either J or J−1. For k ≤ KJ one has

```math
 b_J(k)\le(1+K)b_{J-1}(k)
```

by comparing the last term to its predecessor. Also k ≤ t for all such k once n is large. The monotonicity in (4), (11) and Theorem 2 give the claim. For t < n/2 it follows from Gₜ ≥ c′ (3/4)ᵗ at all t and ρ < √(3/4).

Take a subsequence with the positive lower bound on the normalized gap as in (1), and set Δ = c Gₙ/2. Then the least length exceeds 2ⁿ, while log(1/Δ) is comparable to n. Since ρ raised to μ equals one half, this proves (20). ∎

# References

1. E. Arıkan. [Channel polarization. A method for constructing capacity-achieving codes for symmetric binary-input memoryless channels](https://arxiv.org/abs/0807.3917). *IEEE Transactions on Information Theory* **55** (2009), 3051–3073.

2. S. B. Korada, A. Montanari, E. Telatar and R. Urbanke. [An empirical scaling law for polar codes](https://doi.org/10.1109/ISIT.2010.5513579). *IEEE International Symposium on Information Theory* (2010), 884–888.

3. S. H. Hassani, K. Alishahi and R. Urbanke. [Finite-length scaling for polar codes](https://arxiv.org/abs/1304.4778). *IEEE Transactions on Information Theory* **60** (2014), 5875–5898.

4. M. Mondelli, S. H. Hassani and R. Urbanke. [Unified scaling of polar codes](https://arxiv.org/abs/1501.02444). *IEEE Transactions on Information Theory* **62** (2016), 6698–6712.

5. W. Li and Codex. [The scaling exponent of polar codes is not universal](01-polar-scaling-depends-on-the-channel.md). Companion manuscript, 28 December 2026. In particular Section 6 proves the selected entropy bound for every fixed block-error target.

6. Dugongue. [Stationary branch entropy and fixed-error scaling for the binary polar kernel](https://github.com/Dugongue/MathProofs/blob/main/AtlasRows/Polar.md). Online research note. Source of the comparison function in Section 2 and the stationary principle in Section 5.

7. Moonshot AI. [TCSExam, background to the polar-code scaling-exponent problem](https://github.com/MoonshotAI/TCSExam/blob/83f365be4bebd0641a20ec8e9ceb41cbd3270a60/tasks/open/polar-scaling-exponent/instruction.md). The constant-factor description in the introduction is distinct from the formal upper-bound task at four.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the binomial comparison and return-time argument and wrote the manuscript.
