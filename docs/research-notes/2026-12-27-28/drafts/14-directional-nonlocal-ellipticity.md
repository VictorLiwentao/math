# No uniform modulus of continuity under directional nonlocal ellipticity

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We construct bounded smooth solutions of homogeneous nonlocal elliptic equations in a ball that have no common modulus of continuity on the half-ball. The jump measures are even at every point, satisfy uniform upper and directional lower bounds on annuli, and are all comparable to a single translation-invariant atomic measure. This gives a negative answer to the directional ellipticity question of Fernández-Real and Ros-Oton. The examples work in each dimension at sufficiently small positive order and at each order below two in sufficiently high dimension. The construction uses two Riesz products. A correction of the jump rates makes each product exactly stationary for its own operator. Mixing the rates in proportion to the densities nearly preserves both laws, although their overlap tends to zero exponentially.

# 1. Directional ellipticity

Let n ≥ 2 and write β = 2s with 0 < β < 2. We consider

```math
 L_x U(x)=\frac12\int_{\mathbb R^n}
 \big(2U(x)-U(x+y)-U(x-y)\big)\,K_x(dy)
\tag{1}
```

with nonnegative even measures on the punctured space. The two bounds in question are

```math
\begin{aligned}
 r^\beta K_x(B_{2r}\setminus B_r)&\le\Lambda,\\
 r^{\beta-2}\int_{B_{\Lambda r}\setminus B_r}
 |e\cdot y|^2\,K_x(dy)&\ge\lambda
\end{aligned}\tag{2}
```

for all r > 0, all unit vectors e and all x in the unit ball. The balls in (2) are centered at zero.

**Theorem 1.** For each n ≥ 2 and all sufficiently small β > 0, there are fixed λ > 0 and Λ > 1 and a sequence of operators satisfying (2) with smooth bounded solutions such that

```math
 L^{(m)}_x U_m=0\quad\text{in }B_1,\qquad
 \|U_m\|_\infty\le2,\qquad
 |U_m(x_m)-U_m(y_m)|\ge1,
```

where both sequences of points tend to zero. The same conclusion holds for every fixed β in (0,2) and all sufficiently large n. For each admissible pair of parameters in this construction the measures are uniformly comparable to one fixed even measure. Each individual rate is smooth in x.

In particular there can be no positive Hölder exponent and estimate depending only on the data in (2). This resolves Open Question 3.4 of [1] in the negative. Evenness refers to opposite jumps from the same starting point. There is no assumption of detailed balance between different starting points. This distinction separates the problem from the divergence-form question discussed in [3,4]. The positive-measure lower bound of [2] is absent.

## Strategy

We first work on a circle with a fixed geometric series of jump lengths. Rates of comparable size can produce dramatically different stationary distributions. The main difficulty is to achieve exact stationarity while keeping the two opposite jump rates equal. Section 2 constructs the necessary correction. Section 3 combines two such families to obtain a smooth periodic function with oscillation at least one and exponentially small residual. In Section 4 we compress the periods into a ball and cancel the remaining bounded error by changing the weights of two distant jumps. This produces exact solutions of (1).

# 2. Stationary Riesz products on a circle

Use normalized measure on the circle of period one. Fix a large even integer B ≥ 16. For integer j define

```math
 N_j=B^{j-1},\qquad h_j=(2N_j)^{-1},\qquad
 r_j=N_j^\beta,\qquad
 D_j u(t)=2u(t)-u(t+h_j)-u(t-h_j).
```

Only indices j ≥ 1 are needed until Section 4. Fix either sign σ in {−1,1} and an integer m ≥ 1. Put

```math
 w_j(t)=1+\frac{\sigma}{2}\cos(2\pi N_j t),\quad
 P_k=\prod_{j=1}^k w_j,\quad
 Q_k=\prod_{k<j\le m}w_j,\quad
 \rho=P_m .
```

Empty products equal one. For k ≥ m take Qₖ = 1. The products Pₖ integrate to one, because in any nonempty signed sum of distinct frequencies the largest exceeds the sum of all smaller ones. A jump of length hₖ preserves every factor with index larger than k, by evenness of B.

**Lemma 2.** For B sufficiently large depending only on β there are smooth coefficients with

```math
 \tfrac13\le b_j(t)\le3,\qquad b_j=1\quad(j>m),
```

such that

```math
 \mathcal L_\sigma u=\sum_{j\ge1} r_j b_j D_j u,\qquad
 \int\rho\,\mathcal L_\sigma u=0
\tag{3}
```

for all smooth periodic u. One B suffices simultaneously for 0 < β ≤ 1.

*Proof.* The initial choice bⱼ = 1/wⱼ for j ≤ m removes the jth factor from the density in the adjoint equation. Finer factors are invariant under that jump. The error therefore comes entirely from the coarser factors. We cancel the error one frequency band at a time.

For k ≤ m write Tₖ = Pₖ − Pₖ₋₁. Its frequencies l satisfy

```math
 1-\frac1{B-1}\le |l|/N_k\le 1+\frac1{B-1}.
```

For i > k define the trigonometric polynomial dₖᵢ on this band by

```math
 \widehat d_{ki}(l)=
 \frac{\sin^2(\pi l/(2N_i))}
      {\sin^2(\pi l/(2N_k))}
 \widehat T_k(l)
```

and set its coefficients to zero off the band. Thus Dₖdₖᵢ = DᵢTₖ. We claim the pointwise bound

```math
 |d_{ki}(t)|\le C B^{-2(i-k)}P_{k-1}(t).
\tag{4}
```

The relative weight here is important because the minimum of the product may tend to zero.

To prove (4), multiply the quotient in the variable ξ = l/Nₖ by a fixed smooth cutoff equal to one on 3/4 ≤ |ξ| ≤ 5/4, supported where 1/2 < |ξ| < 3/2. The resulting smooth function and all derivatives of any fixed order are bounded by a constant times the square of Nₖ/Nᵢ. Indeed the denominator is bounded below and the numerator is the square of a sine whose argument and first derivative are of order Nₖ/Nᵢ. The resulting periodic multiplier has kernel bounded, for each positive integer M, by

```math
 C_M B^{-2(i-k)}N_k(1+N_k|z|_{\mathbb T})^{-M}.
```

This follows by integrating by parts in the inverse Fourier transform on the line and periodizing the rescaled kernel. The distance on the unit circle is denoted by the subscript T.

There is a uniform bound

```math
 \frac{P_{k-1}(t-z)}{P_{k-1}(t)}
 \le C(1+N_k|z|_{\mathbb T})^2 .
```

Indeed on the factors with Nⱼ|z| ≤ 1 the sum of the logarithmic changes is bounded by a geometric series, using the shortest representative of z. Each remaining factor contributes a ratio at most three, and there are at most

```math
 1+\log_B(1+N_k|z|_{\mathbb T})
```

such factors. Since |Tₖ| ≤ Pₖ₋₁/2, convolution with the kernel bound for M = 5 proves (4).

Now for each k ≤ m set

```math
 r_k\rho b_k
 =r_k P_{k-1}Q_k-\sum_{i>k}r_i Q_i d_{ki}.
\tag{5}
```

All terms in the sum for i > m are supported on the same finite frequency band for fixed k. The sum there converges with all derivatives by the multiplier formula and β < 2. The absolute size of the correction relative to the first term is at most

```math
 C\sum_{l\ge1}\big(2 B^{\beta-2}\big)^l ,
```

by (4) and the fact that Qᵢ/Qₖ ≤ 2ⁱ⁻ᵏ. Choose B so this bound is at most 1/2. Since the original coefficient 1/wₖ lies between 2/3 and 2, the claimed bounds on bₖ follow.

To see the cancellation explicitly, apply the adjoint to the initial choice of rates, including the tail bᵢ = 1 for i > m. This gives

```math
\begin{aligned}
 \sum_{i\ge1}r_i Q_i D_i P_{\min(i-1,m)}
 &=\sum_{k=1}^m\sum_{i>k}r_i Q_i D_i T_k .
\end{aligned}
```

Here we used Dᵢ1 = 0 and invariance of Qᵢ under the ith jump. Each Qᵢ on the right is invariant also under the kth jump. Applying Dₖ to the correction in (5) therefore subtracts exactly the corresponding inner sum. This proves (3) by self-adjointness of each unweighted difference. The tails converge absolutely on smooth functions since the second differences are of order hᵢ². ∎

# 3. A periodic equation with small residual

Pass to the unit n-torus and use coordinate differences

```math
 D_{j,a}u(x)=2u(x)-u(x+h_j e_a)-u(x-h_j e_a).
```

Here the vectors eₐ are the coordinate vectors. For each of the two signs, take the sum of the coordinate operators in Lemma 2, denoted L₊ and L₋. By integration one coordinate at a time their stationary probability densities are

```math
 R_\sigma(x)=\prod_{a=1}^n \rho_\sigma(x_a).
```

They have exponentially small overlap. Indeed

```math
\begin{aligned}
 \int\min(R_+,R_-)
 &\le \int\sqrt{R_+R_-}\\
 &\le\left(\int_{\mathbb T}
 \prod_{j=1}^m
 \left(1-\tfrac18\cos^2(2\pi N_j t)\right)dt\right)^n
 =q^{mn},\qquad q=\tfrac{15}{16}.
\end{aligned}\tag{6}
```

The last equality follows by taking constant Fourier coefficients. Each factor has only the two nonzero frequencies ±2Nⱼ besides its mean, so the same separation argument as before applies.

Mix the operators pointwise and choose a bounded source,

```math
 L=\frac{R_+L_++R_-L_-}{R_++R_-},\qquad
 F=\frac{R_+-R_-}{R_++R_-}.
```

Write the resulting operator as

```math
 Lu=\sum_{a=1}^n\sum_{j\ge1} r_j b_{j,a}(x)D_{j,a}u .
```

The coefficients b retain the bounds of Lemma 2 and equal one for j > m. For every smooth periodic u,

```math
 \left|\int R_\sigma L u\right|
 \le C\|u\|_\infty B^{m\beta}q^{mn}.
\tag{7}
```

In fact one may subtract Lσ inside the integral by (3). The common infinite tail disappears. The remaining differences are bounded in absolute value by four times the supremum of u, the sum of rates through m is at most a constant times Bᵐᵝ, and the density multiplying the difference of the two operators is

```math
 R_+R_-/(R_++R_-)\le\min(R_+,R_-).
```

All constants here may depend on n, B and β, independently of m.

Choose the parameters so that

```math
 \theta=B^\beta q^n<1 .
\tag{8}
```

For a given β first choose B by Lemma 2, then n large enough. For a given n ≥ 2 use the single B supplied for β ≤ 1 and then take β sufficiently small. In either case, solve

```math
 (\eta+L)u=\eta F,\qquad \eta=\theta^{m/2}.
\tag{9}
```

**Lemma 3.** Equation (9) has a smooth solution with

```math
 \|u\|_\infty\le1,\qquad
 \|Lu\|_\infty\le2\eta,\qquad
 \max u-\min u\ge1
\tag{10}
```

for all sufficiently large m.

*Proof.* Write L = D + J with D the constant-coefficient tail j > m. For any c > 0 the inverse of c + D on trigonometric polynomials has supremum norm at most 1/c, by the maximum principle at the maximum and minimum. It exists there by the nonnegative Fourier symbol of D. Extend this inverse by continuity to continuous functions.

For a sufficiently large constant A, possibly depending on m, the operator A − J preserves positivity and has supremum norm A. Indeed one takes A at least twice the sum of the suprema of the finitely many weights of the differences. The map

```math
 u\longmapsto(\eta+A+D)^{-1}\big(\eta F+(A-J)u\big)
```

is a strict contraction preserving the closed unit ball of continuous real functions. Its fixed point satisfies (9) in Fourier coefficients.

For fixed m the inverse gains β Sobolev derivatives. To see this, at a frequency vector l take a largest coordinate in absolute value and choose j > m so that

```math
 \tfrac1{2B}< h_j |l_a|\le\tfrac12 .
```

This is possible for all sufficiently large |l|. The corresponding summand in the tail symbol is at least a fixed positive multiple of |l|ᵝ. The finite part J, consisting of translations and smooth multipliers, preserves each Sobolev space. Iterating the fixed point identity starting in L² proves smoothness. The second bound in (10) follows directly from (9).

Finally, integrate (9) against each stationary density. Estimate (7) bounds the error in replacing the average of u by that of F by Cθᵐ/η. By (6),

```math
 \int R_+(1-F)\le2q^{mn},\qquad
 \int R_-(1+F)\le2q^{mn}.
```

Thus the two averages of u tend to 1 and −1. This proves the last assertion of (10). ∎

# 4. Exact harmonic functions on a fixed ball

Choose the largest integer ℓ ≥ 0 such that

```math
 B^{\ell\beta}\eta\le1 .
```

It tends to infinity. On Euclidean space put

```math
 V(x)=u(B^\ell x).
```

We now use all integer indices i for the jumps, with the same lengths hᵢ and rates rᵢ as in Section 2. Define the preliminary operator

```math
 L^0 W(x)=\sum_{a=1}^n\sum_{i\in\mathbb Z}
 r_i c_{i,a}(x)D_{i,a} W(x),\qquad
 c_{i,a}(x)=
 \begin{cases}
 b_{i-\ell,a}(B^\ell x),&i>\ell,\\
 1,&i\le\ell .
 \end{cases}
```

For i ≤ ℓ each jump of V is by an integer number of periods, since B is even. For the remaining indices, scaling (9) gives

```math
 L^0V(x)=B^{\ell\beta}(Lu)(B^\ell x),\qquad
 |L^0 V|\le2 .
\tag{11}
```

To turn this bounded residual into zero, use the two distant lengths h₀ = B/2 and h₋₁ = B²/2. Let e₁ be the first coordinate vector. Choose a smooth compactly supported function U, bounded by two, equal to V on the ball of radius two, and equal to the constants 2 and −2 respectively on the pairs of balls

```math
 B_1(\pm h_0 e_1),\qquad B_1(\pm h_{-1} e_1).
```

These prescriptions have disjoint neighborhoods, so smooth cutoffs suffice. For x in the unit ball the change affects only indices i ≤ 0. Hence

```math
 R(x)=L^0 U(x),\qquad
 |R(x)|\le C
```

uniformly in m by (11) and summability of the rates for i ≤ 0. The residual is smooth there. In fact the changed tail has smooth bounded derivatives of every fixed order for each m, and the coefficients of those jumps equal one.

At these two lengths the differences in the first direction are −P and Q respectively, with

```math
 P=4-2U(x)\ge2,\qquad Q=4+2U(x)\ge2 .
```

Take a fixed constant A larger than the uniform residual bound. Add to the two weights in the first direction the nonnegative quantities

```math
 \frac{A+R(x)}{2P}\quad\text{at }i=0,\qquad
 \frac{A-R(x)}{2Q}\quad\text{at }i=-1.
```

This changes the operator applied to U by exactly −R. Both additions are bounded independently of m and the original two weights are fixed positive numbers. Thus the new weights satisfy

```math
 c\,r_i\le a_{i,a}(x)\le C\,r_i
```

with fixed positive constants c and C. The measures for (1) are

```math
 K_x=\sum_{i\in\mathbb Z}\sum_{a=1}^n
 a_{i,a}(x)\big(\delta_{h_i e_a}+\delta_{-h_i e_a}\big).
```

Indeed the factor one half in (1) cancels the two equal contributions from each pair. The resulting solution is classical, hence also satisfies the viscosity tests with the function patched outside the contact neighborhood. At a contact from above the patch can only decrease (1), and at a contact from below it can only increase it.

For clarity, these are Lévy measures since the series of rates times min(1,hᵢ²) converges. Each annulus of radius ratio two contains at most one length, and rᵢ = (2hᵢ)⁻ᵝ. This gives the upper bound of (2). For every r > 0 some hᵢ lies strictly above r and at most Br. Taking Λ larger than B and the upper-bound constant, the contribution of this length to the second integral in (2) is at least

```math
 2c\, r_i h_i^2\sum_{a=1}^n |e\cdot e_a|^2
 = 2^{1-\beta}c\,h_i^{2-\beta}
 \ge 2^{1-\beta}c\,r^{2-\beta}.
```

Finally, choose representatives of the maximum and minimum points from (10) in the unit period cube. Dividing those points by the dilation factor gives two points tending to zero where U differs by at least one. This proves Theorem 1. ∎

# References and contributions

1. X. Fernández-Real and X. Ros-Oton, [Integro-Differential Elliptic Equations](https://doi.org/10.1007/978-3-031-54242-8), Progress in Mathematics **350**, Birkhäuser (2024). See [Section 3.6.4, Open Question 3.4](https://arxiv.org/abs/2411.12455).

2. R. W. Schwab and L. Silvestre, [Regularity for parabolic integro-differential equations with very irregular kernels](https://doi.org/10.2140/apde.2016.9.727), *Analysis & PDE* **9** (2016), 727–772.

3. A. Biswas, [Coercivity and regularity for nonlocal divergence-form operators with measurable kernels](https://arxiv.org/abs/2610.06408), preprint (2026).

4. L. Behn, R. Colombo, X. Fernández-Real, F. Grube, H. Prasad and X. Ros-Oton, [The coercivity conjecture for nonlocal energies](https://arxiv.org/abs/2611.16682), preprint (2026).

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
