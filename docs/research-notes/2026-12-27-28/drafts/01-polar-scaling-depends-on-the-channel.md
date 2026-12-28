# The scaling exponent of polar codes is not universal

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We separate the scaling of Arıkan polar codes on erasure channels from their scaling on every other nontrivial binary memoryless symmetric channel. At any fixed block error target strictly between zero and one, the gap to capacity has upper exponential rate at most 0.826039 per polarization step on an erasure channel and lower exponential rate at least 0.826080 on every channel whose posterior reliability takes interior values with positive probability. The intervals are disjoint even without assuming a scaling limit. In particular a binary erasure channel and a binary symmetric channel of the same positive capacity below one cannot have the same scaling exponent. The proof uses a moment that vanishes exactly on erasure laws, a concave test function of capacity and a finite certificate using integer arithmetic. A variance estimate for selected posterior log probabilities gives the converse at every fixed error target.

# 1. Statement

Let W be a binary-input memoryless symmetric channel (BMS) of symmetric capacity I(W) strictly between zero and one. Use the original binary kernel of Arıkan [1], block length N = 2ⁿ and the usual successive cancellation (SC) likelihoods, with uniform information bits and independent fair tie coins. Optimize only the information set and the frozen values. Write

```math
 G_n(W,\epsilon)=I(W)-\max\{R:\ P_{\rm block}^{\rm SC}\le\epsilon\}.
```

For a uniform input let D be the absolute difference of its two posterior probabilities given the output. Its law on [0,1] describes W up to equivalence. An **erasure law** means that D belongs to {0,1} almost surely. All other laws are called nonerasure laws. This distinction includes channels obtained by relabeling or splitting output symbols.

**Theorem 1.** For every fixed 0 < ε < 1 the gaps are eventually positive and

```math
\begin{aligned}
 \limsup_{n\to\infty}G_n(W,\epsilon)^{1/n}
 &\le 0.826039 &&\text{for erasure laws},\\
 \liminf_{n\to\infty}G_n(W,\epsilon)^{1/n}
 &\ge 0.826080 &&\text{for nonerasure laws}.
\end{aligned}
\tag{1}
```

The same conclusions hold if the constraint instead requires the sum of the Bhattacharyya parameters of the selected channels to be at most ε. Further, for any fixed 0 < η < 1, both conclusions apply to the gap for the explicit information set consisting of all synthetic channels with Bhattacharyya parameter at most η2⁻ⁿ.

For example take a binary symmetric channel with crossover 1/4 and a binary erasure channel with erasure probability equal to the binary entropy of 1/4. They have identical capacity. The gap on the binary symmetric channel divided by the gap on the erasure channel grows at least exponentially in n. In the convention

```math
 G_n= N^{-1/\mu+o(1)},
```

the erasure exponent, if it exists, is strictly below 3.627 and the nonerasure exponent is strictly above 3.6275. Both comparisons can be checked by integer powers. Thus the conjecture of one common scaling exponent across BMS channels, as formulated for example in the background to [5], is false. The strict separation also answers the asymptotic comparison posed by [Goli, Hassani and Urbanke, ISIT 2012, Section IV, item 2](https://ieeexplore.ieee.org/document/6283641). Those authors suggested proving concavity of all erasure iterates, a property that [fails at iteration 19](03-goli-hassani-urbanke-concavity-conjecture.md). The exact values of the exponents and the separate threshold question at four fall outside Theorem 1.

## Why a gap can be proved without a limiting eigenfunction

For an erasure channel the two child capacities are x² and 2x−x², where x is the parent capacity. For any other channel both child capacities move inwards by the same amount V. Concavity makes this a gain for the average of a positive test function vanishing at the endpoints. The gain may be arbitrarily small, even among nonerasure channels of a prescribed capacity.

The extra factor in our test function is a small positive power of the moment h = 𝔼[D²(1−D²)]. This factor detects departures from erasure. Near the erasure laws its child ratios yield a positive average logarithmic increment after a small correction depending only on capacity. Farther from the erasure laws the loss in this increment is at most linear in a deviation parameter, whereas the concavity gain is quadratic. Completing a square reduces their competition to an inequality in a single real variable.

Throughout, ln is the natural logarithm. Capacities and binary entropies use logarithms to base two. The transfer operator ℒ averages over the two equally likely children.

# 2. Two scalar estimates for the channel recursion

A BMS channel can be represented as a mixture of binary symmetric channels with the component revealed, the crossover being (1−D)/2. Given independent copies d,e of D, the minus child has reliability de. The plus child has reliabilities

```math
 \frac{d+e}{1+de},\qquad \frac{|d-e|}{1-de}
```

with respective probabilities (1+de)/2 and (1−de)/2, omitting a zero-probability branch. These follow by conditioning on the agreement of the two observations in the plus channel after revealing the first bit.

Write

```math
\begin{aligned}
 x&=I(W),\quad w=1-x,\quad m=m(x)=x(1-x),\\
 a_j&=\mathbb E D^{2j},\quad a=a_1,\quad
 b=a-x,\quad h=a_1-a_2.
\end{aligned}
```

The entropy series and the minus law give

```math
 c_j=\frac1{(\ln 2)\,2j(2j-1)},\qquad
 x=\sum_{j\ge1}c_j a_j,\qquad
 I(W^-)=\sum_{j\ge1}c_j a_j^2.
```

Indeed these are the coefficients of 1 minus the binary entropy of (1−d)/2, as follows by differentiating the series in d and integrating back. They are positive and sum to one. Capacity conservation follows by the chain rule for the invertible two-bit transform. Consequently

```math
 \begin{aligned}
 y&=x^2,\quad z=2x-x^2,\quad V=\sum_j c_j(a_j-x)^2,\\
 x_-&=y+V,\qquad x_+=z-V,\qquad 0\le V\le m .
 \end{aligned}
\tag{2}
```

The elementary bounds used below are

```math
 \begin{aligned}
 0\le b\le m,\qquad
 0\le h\le\min\{a(1-a),3.6 b\},\qquad V\ge2.56 b^2.
 \end{aligned}
\tag{3}
```

To see the bound on b, put Z = 𝔼√(1−D²). The binary entropy inequality 1−x ≤ Z and Cauchy–Schwarz give w² ≤ 1−a. For completeness the scalar inequality follows by expanding √(1−d²) and 1 minus binary entropy in d². The coefficients of 1−√(1−d²) and the cⱼ both sum to one. The ratio of the former to the latter starts below one and increases, since successive ratios of this ratio are 1 + 1/(2j). Hence the former series is smaller on [0,1]. The first h bound follows from the second moment inequality. The other follows from b ≥ (1−c₁)h by monotonicity of the aⱼ. Finally, grouping the terms after the first in the variance gives V ≥ c₁ b²/(1−c₁). Here 0.721 < c₁ < 0.722.

**Lemma 2.** When h > 0, both child moments are positive and satisfy

```math
 \frac{h_-}{h}=2a-h,\qquad
 \frac{h_+}{h}\ge 2(1-a)\left(1+\frac h{1-a}\right)^{-3}.
\tag{4}
```

**Proof.** The first identity follows by squaring the moments a₁ and a₂ under the minus transform. For the second put u = d², v = e², s = u+v, p = uv. From the two conditional values of the plus reliability, the conditional mean of its squared reliability times one minus its squared reliability is

```math
 (1-u)(1-v)\frac{s(1+3p)-6p-2p^2}{(1-p)^3}.
```

This is at least

```math
 (1-u)(1-v)s(1+2p/s)^{-3}.
```

At s = 0 or p = 1 read the lower bound as zero. Otherwise divide the comparison by the common factor (1−u)(1−v)s, with boundary values obtained directly. At fixed p the left side after division is affine in p/s and the right side convex. On the interval from 0 to √p/2 the comparison holds at zero and is equality at the other end. This proves the inequality.

The weight (1−u)(1−v)s has expectation 2(1−a)h, and under its normalized law 2p/s has expectation h/(1−a). Jensen's inequality now gives (4). ∎

# 3. A one-dimensional certificate

We specify a piecewise linear test function f on [0,1]. Write B = 2⁶⁴ and δ = 2⁻⁵⁶. On the left half use the increasing grid consisting of zero, the points

```math
 \frac{i2^j}{B}\quad (256\le i<512,\ 0\le j<55),
```

and 1/2. Reflect to the other half. Start with the piecewise linear interpolant of B²x(1−x) on this grid. Repeat the following operation exactly 120 times. At every grid point x replace the value by the floor of the sum of the current interpolant at x² and 2x−x². All evaluations in one round use the same previous function. Interpolate linearly again. Call the resulting function f. There is no normalization.

For 0 < x < 1 define

```math
 p=\frac{f(x^2)}{2f(x)},\qquad q=\frac{f(w^2)}{2f(x)},\qquad r=p+q .
```

Here and henceforth p and q denote weights and need not sum to one.

**Lemma 3 (finite certificate).** The function f is symmetric, concave, strictly increasing up to 1/2 and zero at the endpoints. It satisfies

```math
\begin{aligned}
 0.826030\le r(x)\le 0.826037
 &\quad(\delta\le x\le1-\delta),\\
 f(2x)\ge1.64 f(x)&\quad(0\le x\le 2^{-20}),\\
 1.652060\le f(2\delta)/f(\delta)&\le1.652074.
\end{aligned}
\tag{5}
```

Further put

```math
\begin{aligned}
 C_0 &= p[\ln(2x)+2(m-m(x^2))]\\
 &\quad+q[\ln(2w)+2(m-m(w^2))],\\
 L &= 1.61 p w+q(10.8 x-\ln w).
\end{aligned}
```

Then

```math
 C_0-\frac{L^2}{1140m}\ \ge\ \frac1{25}
 \qquad(2^{-20}\le x\le 1-2^{-20}).
\tag{6}
```

**Proof.** Section 7 gives the complete integer checker. Here we explain why the tests certify the intervals between grid points.

Concavity and monotonicity are slope tests. The doubling inequality follows by testing grid endpoints above δ, because doubling preserves the grid there. On [δ/2,δ] the ratio f(2x)/f(x) is at least f(2δ)/f(δ) by concavity and linearity of f up to δ. Below δ/2 the ratio is two.

For a grid interval of length d and a child argument x² or (1−x)² with range [l,r′], let A be the left slope of f at l and C the right slope at r′. Replacing the argument by its chord costs at most d² max(|A|,|C|)/4 in function value. Evaluating f on the chord gives at least the chord of the two function values by concavity, and exceeds it by at most

```math
 (A-C)(r'-l)/4 .
```

Indeed at relative position t compare the secant slopes to the left and right of that point, and use t(1−t) ≤ 1/4. Summing the bounds for both children reduces the first line of (5) to the two endpoint tests, because f in the denominator is affine on the parent interval. This covers 14,080 intervals and their reflections.

For (6) use interval bounds on each of 9,728 intervals in the prescribed range. Bound f and m at the endpoints of each argument range, using their values at 1/2 for the upper endpoint of the value range whenever the argument interval includes 1/2. Use the upper bound on p or q when the lower bound on its bracket is negative. All rounding directions are specified in the code. For logarithms reduce the argument to [1,2] by doubling and use the first fifteen terms of

```math
 \ln y=2\sum_{j\ge0}\frac{t^{2j+1}}{2j+1},
 \qquad t=\frac{y-1}{y+1}.
```

Since 0 ≤ t ≤ 1/3, the remaining tail is below 10⁻¹². Rounding each summand down in units of 10⁻¹² costs less than fifteen additional units. This explains the sixteen-unit correction to the upper bound on ln 2. The checks complete with all inequalities satisfied. ∎

# 4. A strict lower rate off the erasure laws

Take θ = 1/800. The function we iterate is

```math
 \Phi(W)= f(x)\exp(-2\theta m)\,h^\theta .
```

**Proposition 4.** For every BMS channel,

```math
 \mathcal L\Phi\ \ge\ 0.826080\,\Phi .
\tag{7}
```

**Proof.** Suppose h > 0, the only case to check. Set

```math
 A=\ln(2a-h),\qquad
 B_1=\ln(2(1-a))-3\ln(1+h/(1-a)).
```

These are lower bounds for the logarithms of the two ratios in (4). For the rest of this section use

```math
\begin{aligned}
 Y&=V/m,\qquad T=(A+B_1)/2,\\
 C&=p[A+2(m-m(y))]+q[B_1+2(m-m(z))].
\end{aligned}
```

The child capacities in (2) are convex combinations of their erasure values y,z with x, with common weight Y on x. Thus concavity gives

```math
 \frac{f(x_-)}{2 f(x)}\ge (1-Y)p+Y/2,\qquad
 \frac{f(x_+)}{2 f(x)}\ge (1-Y)q+Y/2 .
```

Multiply each of these bounds by the corresponding positive exponential factor from Φ, then use exp(t) ≥ 1+t. The function m is 1-Lipschitz and the children have moved by V. In the part weighted by 1−Y the resulting error in the m correction is therefore at most 2θV(1−Y)r. In the part with common weight Y/2 there is no loss at all. The two capacities are symmetric about x, so

```math
 [m-m(x_-)]+[m-m(x_+)]=2(m-V)^2\ge0 .
\tag{8}
```

Adding the two contributions gives

```math
 \frac{\mathcal L\Phi}{\Phi}
 \ge r+\theta C + Y(1-r+\theta(T-C))-2\theta V ,
\tag{9}
```

where r ≤ 1 by concavity.

## 4.1 The central interval

Assume min(x,w) ≥ 2⁻²⁰. We have A ≥ ln x since 2a−h ≥ a ≥ x, and B₁ ≥ 2 ln w − 3 by (3) and w² ≤ 1−a. Hence T ≥ −22.5. Also A,B₁ ≤ ln 2, so C ≤ r(ln 2 + 1/2) ≤ 1. By (5) the coefficient of Y in (9), including the cost 2θm, is at least

```math
 1-0.826037-\frac{22.5+1+0.5}{800}>0.14 .
```

The critical point is to control C as the channel departs from erasure. Write t = b/m in [0,1]. Then

```math
 2a-h\ge 2x(1-0.8tw),\qquad
 1-a=w(1-tx).
```

By concavity of the logarithm, ln(1−0.8tw) ≥ −1.61tw and ln(1−tx) ≥ t ln w. The other term is estimated using (3),

```math
 3\ln(1+h/(1-a))
 \le 3\ln\left(1+\min\{1,3.6tx/(1-tx)\}\right)
 \le 10.8 t x .
```

For the last inequality, up to s = tx = 1/4.6 the derivative of ln((1+2.6s)/(1−s)) is 3.6/((1+2.6s)(1−s)), at most 3.6. Beyond that point the left hand side of the bound is constant. Consequently C ≥ C₀ − Lt. Since Y ≥ 2.56mt², completing the square gives

```math
\begin{aligned}
 \frac{\mathcal L\Phi}{\Phi}
 &\ge r+\theta[C_0-Lt+285mt^2]\\
 &\ge 0.826030+\theta\left[C_0-\frac{L^2}{1140m}\right]
 \ge 0.826080 .
\end{aligned}
```

## 4.2 The two ends

Put s = min(x,w) < 2⁻²⁰. The dominant child has distance 2s−s²−V from its nearer endpoint. Its logarithmic bound, B₁ at the left end and A at the right, is at least 0.69. At the left end use a ≤ 2s and h/(1−a) ≤ a. At the right end use a ≥ 1−s and h ≤ 1−a ≤ s.

First suppose δ/2 ≤ s < 2⁻²⁰. The weight of the other child, f(s²)/(2f(s)), is below 0.00003 by twenty applications of doubling in (5), since s² ≤ 2⁻²⁰s. Also r ≥ 0.826029. For s ≥ δ this is (5). For δ/2 ≤ s < δ, monotonicity and concavity give

```math
 \frac{f(2s-s^2)}{2f(s)}
 \ge(1-s/2)\frac{f(2\delta)}{2f(\delta)} .
```

Both logarithmic bounds exceed −83 by s ≥ 2⁻⁵⁷. Since the change in m to the dominant erasure child is at most s, we have C > 0.56. Indeed r ≤ 1 and the dominant weight is at least 0.826029−0.00003. In (9) the convex combination of r + θC and 1 + θT therefore exceeds 0.8267, while 2θV ≤ 2θs. This proves (7) here.

Finally suppose s < δ/2. Both child distances are then in the initial linear segment. At the left end s²+V ≤ ax ≤ 2s². At the right end s²+V is the entropy deficit of the plus channel, bounded above by Z² by the binary entropy inequality and Z⁺ = Z². The latter identity follows directly from the two plus outputs. In fact Z² < 0.2s here. To see this let U = (1−D)/2, so 𝔼 h₂(U) = s. On U ≤ √s use h₂(U) ≥ U log₂(1/U), and on U > √s use h₂(U) ≥ U, to get

```math
 Z\le 2\mathbb E\sqrt U
 \le 2\sqrt{2s/\log_2(1/s)}+2s^{3/4}.
```

For s ≤ 2⁻⁵⁷ its square is less than 0.2s. The dominant child therefore has distance at least 1.8s and alone contributes at least 0.9 exp(θ(0.69−1/2)), which exceeds the required value. This proves (7). ∎

# 5. An upper rate on the erasure family

The erasure family is closed under both branches. Extend the profile at very small arguments to remove the linear segment at zero. With c = f(2δ)/f(δ), set g = f on [δ,1−δ] and extend symmetrically by

```math
 g(s)=c^{-1}g(2s)\quad(0<s<\delta),\qquad g(0)=g(1)=0.
```

It is continuous, positive in the interior, and nondecreasing up to 1/2. For 0 < s ≤ 2⁻²⁰ its doubling ratio is at least 1.64. If s = min(x,1−x) ≤ 2⁻²⁸ then

```math
 g(s^2)/g(s)\le 1.64^{-28}<10^{-6}.
```

For s ≥ δ, the adjustment from f can only affect the smaller-distance child, and only when s² < δ. Thus (5) gives an upper bound 0.826037 + 0.0000005 for the transfer ratio. When s < δ the dominant term contributes at most c/2 ≤ 0.826037 by monotonicity. In particular on the erasure family,

```math
 \mathcal L(g\circ I)\le 0.826039\,(g\circ I).
\tag{10}
```

The moment m(x) is bounded above by a constant times g(x), since c < 2 and both functions are positive on the central compact interval. In the other direction Φ is bounded by a constant times m, since f is linear at the ends. Let Wₙ be the channel after n independent fair choices of branch and put Mₙ = 𝔼 m(I(Wₙ)). Iteration yields

```math
\begin{array}{ll}
 M_n\le C_W(0.826039)^n & \text{on erasure laws},\\
 M_n\ge c_W(0.826080)^n & \text{on nonerasure laws}.
\end{array}
\tag{11}
```

The second constant is strictly positive because h > 0 at the starting law. These bounds concern individual fixed channels at all depths.

# 6. From the recursion to the coding rate

For achievability we use the comparison function and fixed-channel argument of [6]. For the converse we prove a variance bound for selected conditional log probabilities. It handles all fixed errors below one, including errors too large to force every selected channel close to perfect.

Write Z for the Bhattacharyya parameter as in Section 2 and put

```math
 u(W)=\frac{\sqrt{1-Z}}{(1+\log_2(1/Z))^2},\qquad U_n=\mathbb E u(W_n),
```

with zero endpoint values. In addition to 1−I ≤ Z, we have I ≤ a ≤ 2(1−Z). Hence m ≤ C u. Directly from (2),

```math
 \mathcal L(m\circ I)=m-(m-V)^2\ge(3/4)m.
\tag{12}
```

The identities needed at the two ends are

```math
 Z^+=Z^2,\qquad Z\sqrt{2-Z^2}\le Z^-\le 2Z-Z^2.
```

Indeed the minus integrand for two copies s,t of √(1−D²) is √(s²+t²−s²t²). It is convex in either variable separately and at most s+t−st. These inequalities show that ℒu/u tends uniformly to 5/8 as Z tends to zero and to 1/√2 as Z tends to one. For the latter, 1−Z⁻ is O((1−Z)²). Away from the ends m is bounded below because I ≥ c₁a ≥ c₁(1−Z) and 1−I ≥ 1−a ≥ Z². Choose 1/√2 < γ < 3/4. There is an absolute A with ℒu ≤ γu + A m. By (12),

```math
 U_n\le \gamma^n u(W)+\frac A{3/4-\gamma}M_n .
```

Thus for each nontrivial fixed W we eventually have Uₙ ≤ C₁ Mₙ for an absolute C₁.

Each position of the transform is one synthetic channel. The genie-aided error probability, with the correct previous bits supplied, is P = 𝔼(1−D)/2 for that synthetic channel, and 2P ≤ Z ≤ 2√P by the formula for Z and concavity. The genie error probabilities are independent of the transmitted vector in the sense that their conditional probabilities are the same for every vector. Indeed adding a binary shift to the input bits translates the encoded word by its encoded shift. Output symmetry and summation over all future bits permute the likelihood terms, with the prescribed past shifted accordingly. Uniform averaging over transmitted vectors therefore computes these same probabilities for any frozen values. Coupling the tie coins, the union of the genie errors at selected positions is the SC block error event by inspecting its first error. No independence of those errors is required.

Selecting all positions with Z ≤ ε2⁻ⁿ is feasible under both constraints. Capacity conservation expresses the rate gap as the average of I at unselected positions and I−1 at selected positions. Using this selection gives

```math
 G_n\le\mathbb E[I(W_n)\mathbf1_{\{Z(W_n)>\epsilon 2^{-n}\}}]
 \le 2(1+n+\log_2(1/\epsilon))^2 U_n .
```

## A converse for every fixed error target

For this step consider any invertible binary linear encoder. Use an independent uniform input vector U of N bits and write X for the encoded vector and Y for the channel output. Given a deterministic set S of positions, form the random sum of information contents in bits

```math
 J_S=-\sum_{i\in S}\log_2\Pr(U_i\mid Y,U_{<i}).
```

All conditional probabilities are evaluated at the realized bits using the full uniform input distribution. In particular the mean Hₛ of Jₛ is the sum of the synthetic entropies in S.

**Lemma 5.** For independent binary-input channels at the N physical coordinates, Var(Jₛ) ≤ 324 N. This bound holds even when some posterior probabilities vanish.

**Proof.** The pairs (Xⱼ,Yⱼ) are independent. For each j replace the posterior on physical bit Xⱼ by a uniform bit, keeping all other posterior factors unchanged. Let Jₛ⁽ʲ⁾ be the information sum computed using this modified law at the same U. It is independent of the entire j-th pair in the stronger sense of being a function of the remaining pairs. Indeed the modified law does not use Yⱼ. Flipping Xⱼ translates U by a fixed vector leaving the modified law invariant. All prefix probabilities at the translated word are consequently unchanged.

Condition on Y. Let P and Q be the actual and modified posterior laws of U. We have P ≤ 2Q. For each realized prefix write Pᵢ and Qᵢ for its probabilities under the two laws. Work under P with the prefix filtration and put

```math
 V_i=1+\log_2(Q_i/P_i),\qquad 0\le i\le N.
```

This is a nonnegative supermartingale with V₀ = 1. Indeed the ratio Qᵢ/Pᵢ is itself a nonnegative supermartingale, since terms of zero P-probability can simply be dropped in the conditional expectation. Jensen gives the claim. The maximal inequality for this ratio gives

```math
 \Pr_P(V^*>1+t)\le 2^{-t}\quad(t\ge0),\qquad
 V^*=\max_i V_i,\qquad \|V^*\|_2<3 .
```

Here the last estimate follows by integration. Write V = 1 + M − A with M a martingale starting at zero and A predictable increasing from zero. To control the drift use

```math
 \begin{aligned}
 0\le\mathbb E_P[A_NV_N]
 &=\mathbb E_P\sum_i(V_{i-1}-A_i)\Delta A_i\\
 &\le \mathbb E_P[V^* A_N]-\tfrac12\mathbb E_P A_N^2 .
 \end{aligned}
```

The equality expands the product increments and uses predictability of Aᵢ. Thus the terminal L² norms of A and M are at most two and four times the L² norm of the maximum, respectively. By orthogonality of the martingale differences,

```math
 \left\|J_S-J_S^{(j)}\right\|_2
 =\left\|\sum_{i\in S}\Delta V_i\right\|_2
 \le \|M_N\|_2+\|A_N\|_2\le18 .
```

This conditional bound is uniform in Y. The variance inequality for independent coordinates gives

```math
 \operatorname{Var} J_S
 \le\sum_{j=1}^N\mathbb E(J_S-J_S^{(j)})^2
 \le324 N .
```

For example, expand the variance into squared martingale differences as the N pairs are revealed. The j-th difference is unchanged on subtracting Jₛ⁽ʲ⁾ and its squared norm is then at most the j-th summand. ∎

For the polar code take S to be the selected positions. The joint event that every genie decision in S succeeds has probability at least 1−ε under the uniform input. In fact the symmetry argument above transports all the genie decisions together, with fair tie coins, so their joint success probability agrees with the block success probability for the given frozen values.

Condition on Y and the tie coins. Define a new probability law on U by copying the posterior sequential probabilities at positions outside S and using point masses at the decoder's predicted bits at positions in S. Arbitrary definitions on posterior-null prefixes suffice. On a successful word of positive posterior probability, the posterior mass is exactly the mass under this new law times 2 raised to the power −Jₛ. It follows after averaging that

```math
 \Pr(\text{success and }J_S\ge t)\le 2^{-t}.
```

Taking t = Hₛ/2 and applying Lemma 5 and Chebyshev gives, for Hₛ > 0,

```math
 1-\epsilon\le 2^{-H_S/2}+1296N/H_S^2 .
```

Consequently Hₛ ≤ C(ε)√N for every fixed ε < 1. This argument also applies under the sum constraint, which implies the block constraint. Use I ≥ m at unselected positions and I−1 ≥ m−2(1−I) at selected positions. We obtain

```math
 G_n\ge M_n-2H_S/N
 \ge M_n-2C(\epsilon)2^{-n/2}.
```

By (12), Mₙ ≥ (3/4)ⁿ m(I(W)), so the last correction is o(Mₙ) for each fixed nontrivial channel. For the explicit set in Theorem 1 we use the same two bounds with η in place of ε. The upper and lower estimates now transfer (11) to (1) for all the asserted error targets. This proves Theorem 1. ∎

# 7. Integer certificate

Save the following listing as `polar.js` and run `node polar.js`. It requires a JavaScript runtime supporting BigInt and no packages. F stores integer ordinates. The function read evaluates the interpolant multiplied by Q = B² at an argument with denominator Q. Every grid gap in integer coordinates divides B, so the divisions used to obtain interpolation weights and slopes are exact. The floor in the iteration is intentional. The last two assertions check the comparisons with the exponents 3.627 and 3.6275.

```javascript
"use strict";
const B=1n<<64n, Q=B*B, H=B/2n;
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y;
function check(x,m="certificate failure"){if(!x)throw Error(m)}
const X=[0n];
for(let j=0n;j<55n;j++)for(let i=256n;i<512n;i++)X.push(i<<j);
X.push(H);
const N=X.length-1;
const lo=X[1];
check(N===14081 && lo===(1n<<8n));
function pos(y){
  let w=min(y,Q-y),a=0,b=N;
  while(b>a+1){let c=(a+b)>>1;if(X[c]*B<=w)a=c;else b=c}
  return [a,(w-X[a]*B)*(B/(X[a+1]-X[a]))];
}
const paths=X.map(x=>[pos(x*x),pos((B-x)*(B-x))]);
let F=X.map(x=>x*(B-x));
function read([i,v]){return Q*F[i]+v*(F[i+1]-F[i])}
for(let j=0;j<120;j++)F=paths.map(([a,b])=>(read(a)+read(b))/Q);
const f=y=>read(pos(y));
const S=F.slice(1).map((z,i)=>(z-F[i])*(B/(X[i+1]-X[i])));
check(S[N-1]>0n);
for(let i=1;i<N;i++)check(S[i-1]>=S[i],"concavity");
function slopes(y){
 let [i,v]=pos(y);
 if(2n*y===Q)return [S[N-1],-S[N-1]];
 let l=(v===0n && i)?S[i-1]:S[i],r=S[i];
 return 2n*y<Q?[l,r]:[-r,-l];
}
function cost(l,r,d){
 let a=slopes(l)[0],b=slopes(r)[1];
 check(a>=b);
 let low=max(a,-b)*d*d;
 return [low,low+(a-b)*(r-l)];
}
for(let i=1;i<N;i++){
 let a=X[i],b=X[i+1],d=b-a;
 let [l,h]=cost(a*a,b*b,d),[t,u]=cost((B-b)**2n,(B-a)**2n,d);
 for(let j of [i,i+1]){
  let g=read(paths[j][0])+read(paths[j][1]);
  check((4n*g-l-t)*1000000n>=826030n*8n*Q*F[j],"lower "+i);
  check((4n*g+h+u)*1000000n<=826037n*8n*Q*F[j],"upper "+i);
 }
}
check(1000000n*F[257]>=1652060n*F[1]);
check(1000000n*F[257]<=1652074n*F[1]);
for(let i=1;X[i]<=(B>>20n);i++)check(100n*F[i+256]>=164n*F[i]);
const D=1000000000000n;
const up=(x,y)=>(x+y-1n)/y; // nonnegative numerator, positive denominator
function partial(w){
  let a=w-B,b=w+B,t=a,u=b,s=0n;
  for(let j=1n;j<=29n;j+=2n){s+=2n*D*t/(j*u);t*=a*a;u*=b*b}
  return s;
}
const l2=partial(2n*B);
check(l2>693147180500n&&l2+16n<693147180600n);
function logLo(t){
 let k=0n;
 while(t<B){t*=2n;k++}
 return partial(t)-k*(l2+16n);
}
function side(a,b,fl,fh,m){
 let l=a*a,r=b*b,fy=f(l),gz=f(r);
 let pl=D*min(fy,gz)/(2n*fh);
 let ph=up(D*(2n*l<=Q&&Q<=2n*r?Q*F[N]:max(fy,gz)),2n*fl);
 let m2=2n*l<=Q&&Q<=2n*r?Q*Q/4n:max(l*(Q-l),r*(Q-r));
 let A=(logLo(2n*a)+2n*m-2n*up(D*m2,Q*Q));
 return [(A>=0n?pl:ph)*A, ph];
}
let tested=0;
function interval(a,b){
 let fl=min(f(a*B),f(b*B)),fh=max(f(a*B),f(b*B));
 let m=D*min(a*(B-a),b*(B-b))/Q;
 let [low1,p]=side(a,b,fl,fh,m),[low2,q]=side(B-b,B-a,fl,fh,m);
 let L=p*up(161n*D*(B-a),100n*B)+q*(up(54n*D*b,5n*B)-logLo(B-b));
 check((low1+low2-D*D/25n)*1140n*m*D>=L*L,"central "+a);
 tested++;
}
for(let i=1;i<N;i++)if(X[i]>=(B>>20n)){
 let a=X[i],b=X[i+1];
 interval(a,b);interval(B-b,B-a);
}
check(tested===9728);
check(826039n**3627n*2n**1000n<1000000n**3627n);
check(826080n**36275n*2n**10000n>1000000n**36275n);
console.log("Passed", N-1, "transfer intervals and", tested, "interior intervals");
```

The success message reports 14,080 transfer intervals and 9,728 interior intervals. As a check on reproducing the construction, the final ordinate at δ is

```
19428793421631436900239173744741496858565252891499502
```

# References

1. E. Arıkan. [Channel polarization. A method for constructing capacity-achieving codes for symmetric binary-input memoryless channels](https://arxiv.org/abs/0807.3917). *IEEE Transactions on Information Theory* **55** (2009), 3051–3073.

2. S. H. Hassani, K. Alishahi and R. Urbanke. [Finite-length scaling for polar codes](https://arxiv.org/abs/1304.4778). *IEEE Transactions on Information Theory* **60** (2014), 5875–5898.

3. M. Mondelli, S. H. Hassani and R. Urbanke. [Unified scaling of polar codes. Error exponent, scaling exponent, moderate deviations, and error floors](https://arxiv.org/abs/1501.02444). *IEEE Transactions on Information Theory* **62** (2016), 6698–6712.

4. H.-P. Wang, T.-C. Lin, A. Vardy and R. Gabrys. [Sub-4.7 scaling exponent of polar codes](https://arxiv.org/abs/2204.11683). *IEEE Transactions on Information Theory* **69** (2023).

5. Moonshot AI. [TCSExam, background to the polar-code scaling-exponent problem](https://github.com/MoonshotAI/TCSExam/blob/83f365be4bebd0641a20ec8e9ceb41cbd3270a60/tasks/open/polar-scaling-exponent/instruction.md). The introductory universality claim is the one addressed here. The formal benchmark asks a different question at four.

6. Dugongue. [Stationary branch entropy and fixed-error scaling for the binary polar kernel](https://github.com/Dugongue/MathProofs/blob/main/AtlasRows/Polar.md). Online research note. Section 6 here follows its comparison of the SC gap with the expected capacity variance.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the separation proof, implemented the integer checker and wrote the manuscript.
