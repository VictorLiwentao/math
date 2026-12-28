# Energy decay for every global solution of the subcritical nonlinear heat equation

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We prove that every global finite-energy solution of the focusing semilinear heat equation on Euclidean space in the Sobolev subcritical range tends to zero in energy norm. The solution may change sign. No symmetry, finite nodal count, or additional decay of the initial data is required. The main estimate bounds the sum of the Dirichlet and nonlinear integrals by a constant times the decreasing signed energy at the same time. We obtain this estimate by assigning a spatial scale to each point and testing the equation at the corresponding parabolic time. The strict subcritical scaling makes the costs of these tests summable. A localized Pohozaev identity then rules out a positive limiting energy. The same proof gives a Liouville theorem for eternal trajectories with signed energy bounded above.

# 1. Global solutions in the energy space

For N ≥ 1 let

```math
p_S=\begin{cases}
(N+2)/(N-2),&N\ge3,\\
\infty,&N\in\{1,2\}.
\end{cases}
```

Fix 1 < p < pₛ. We study real solutions of

```math
\partial_t u=\Delta u+|u|^{p-1}u
\quad\text{on }\mathbb R^N .
\tag{1}
```

Write q = p+1 and use the energy space

```math
\mathcal E=\{v\in L^q(\mathbb R^N):\nabla v\in L^2(\mathbb R^N)\},
\qquad \|v\|_{\mathcal E}=\|v\|_q+\|\nabla v\|_2 .
```

The gradient in this definition is distributional. For v in this space put

```math
\begin{aligned}
A(v)&=\int|\nabla v|^2,&B(v)&=\int |v|^q,\\
M(v)&=A(v)+B(v),&E(v)&=\tfrac12 A(v)-\tfrac1q B(v).
\end{aligned}
\tag{2}
```

Integrals in space are over the whole space unless specified otherwise. We write A(t), B(t), M(t) and E(t) when the argument is the solution at time t.

**Theorem 1.** Suppose u is continuous from [0,∞) into the energy space and is a classical solution of (1) for positive times. There is a constant C depending only on N and p such that

```math
M(t)\le C E(t)\quad(t\ge0),\qquad
\lim_{t\to\infty}\|u(t)\|_{\mathcal E}=0 .
\tag{3}
```

In particular the theorem applies to every global canonical solution with initial datum in this space. This answers the question of Bartsch, Poláčik and Quittner [1] following their equation (1.18). Their special cases include restrictions on sign changes in dimension one. The argument here uses neither radial symmetry nor square integrability. For the surrounding theory of estimates for solutions that may change sign see [2]. The positive-solution Liouville theorem in [3] has a different scope.

**Corollary 2.** An eternal solution in the same class with signed energy bounded above on the whole time axis is identically zero.

## Two reasons the signed energy alone is insufficient

The energy is decreasing and is nonnegative along global solutions. Algebraically it can be small while both positive integrals in (2) are large. An estimate of those integrals averaged over a long interval would still allow brief excursions. We first prove a pointwise estimate that excludes this cancellation along global trajectories.

The argument uses the two quantities

```math
\gamma=\frac{2}{p-1},\qquad
\alpha=2\gamma+2-N=\gamma q-N>0 .
\tag{4}
```

At time t choose the radius R at x so that the integral of the positive energy density on the ball, multiplied by R to the power α, equals one. In these units the ball has normalized energy one. If dissipation in the corresponding forward cylinder is small, then the initial slice nearly satisfies the elliptic identity obtained by testing with a cut-off copy of the solution. Otherwise the cost of the ball can be charged directly to dissipation. Section 3 proves the local statement, including the transfer of both energy terms between time slices. Section 4 sums it over a cover. The summability of the normalized costs is where the sign of α matters.

The second issue is that the resulting bound permits a nonzero limiting energy. Section 5 shows that the signed energy cannot move beyond the spatial scale √T on a time interval of length T with vanishing dissipation. A localized test by the solution converts this into an averaged estimate on both positive integrals in the exterior. This justifies the dilation test without a spatial moment assumption.

# 2. Dissipation and the sign of the energy

Write

```math
e=\tfrac12|\nabla u|^2-\tfrac1q|u|^q,\qquad
D(a,b)=\int_a^b\!\int|\partial_t u|^2 .
```

The local identity is

```math
\partial_t e=\operatorname{div}(\partial_t u\,\nabla u)-|\partial_t u|^2 .
\tag{5}
```

For a classical solution the spatially tested identity follows by taking a time difference quotient of the Dirichlet integral and integrating by parts in space before passing to the limit. Thus no mixed derivative is required. It implies

```math
E(b)+D(a,b)=E(a),\qquad 0\le a\le b<\infty .
\tag{6}
```

For completeness, integrate (5) with a cut-off equal to one on a ball of radius R, supported on the doubled ball, and equal to the square of a smooth function with gradient bounded by C/R. First take a > 0. Cauchy–Schwarz absorbs half the weighted dissipation and leaves at most

```math
C R^{-2}\int_a^b A(s)\,ds
```

from the flux. The endpoint energies are bounded in absolute value by M at the endpoints. This proves finiteness of the dissipation on the full slab by Fatou's lemma. The unabsorbed flux then tends to zero, yielding (6). Let a decrease to zero by continuity. In particular, on finite intervals,

```math
\|u(b)-u(a)\|_2\le \sqrt{b-a}\,D(a,b)^{1/2}.
\tag{7}
```

This estimate concerns the difference, even if neither function is square integrable.

## Negative energy forces finite lifetime

Here is a concavity argument in the form needed without an initial square integral. Suppose after a time translation that E(0) = −m for some m > 0. We can choose g with arbitrarily small energy norm so that u(0)−g is square integrable. Indeed take g equal to u(0) times a smooth exterior cut-off at a large radius R. The extra gradient term in its squared norm is at most

```math
C R^{N(1-2/q)-2}\|u(0)\|_q^2,
```

which tends to zero by subcriticality.

Put y(t) = ‖u(t)−g‖₂². Equation (7) and the time derivative in (6) give local absolute continuity. Testing the equation gives, almost everywhere,

```math
\tfrac12 y'(t)=-A(t)+B(t)+
  \int\nabla u\cdot\nabla g-\int |u|^{p-1}u g .
```

This test is justified by approximation of u(t)−g in the intersection of the inhomogeneous first Sobolev space with the Lebesgue space of exponent q by smooth functions of compact support. For every small ε > 0 the last two terms together are bounded below by −ε(A+B) − C(ε)M(g), by Young's inequality. Use B = qA/2 − qE to get

```math
\frac12 y'\ge
\left((1-\varepsilon)q/2-1-\varepsilon\right)A
+(1-\varepsilon)q(m+D(0,t))-C(\varepsilon)M(g).
```

Choose ε so that the first coefficient is positive and λ = (1−ε)q > 2. Then choose g sufficiently small that

```math
\tfrac12 y'\ge \lambda(m/2+D(0,t)).
\tag{8}
```

If the solution were global, y would tend to infinity. For Y(t) equal to the integral of y from zero to t, Cauchy–Schwarz gives

```math
(y(t)-y(0))^2\le4Y(t)D(0,t).
```

By (8), for some δ > 0 and all sufficiently large times, almost everywhere,

```math
YY''\ge \frac{\lambda}{2}(y(t)-y(0))^2
       \ge(1+\delta)(Y')^2 .
```

Thus the positive function Y to the power −δ is concave with strictly negative derivative on a half-line, an impossibility. Hence every global solution has E(t) ≥ 0 and

```math
D(t,\infty)\le E(t).
\tag{9}
```

# 3. A local estimate on a unit cylinder

For a smooth spatial test ψ of compact support write

```math
\mathcal N_\psi(v)=
\int\psi\big(|\nabla v|^2-|v|^q\big)
-\tfrac12\int(\Delta\psi)\,v^2 .
\tag{10}
```

At a classical time the equation gives

```math
\mathcal N_\psi(u(t))=-\int \psi u\,\partial_t u .
\tag{11}
```

The aim is to test (10) on a specified slice even if the time derivative is large on that slice.

**Lemma 3.** Let v solve (1) on the unit ball for times from zero to one, classically, and suppose

```math
\int_{B_1}(|\nabla v(0)|^2+|v(0)|^q)\le1,\qquad
d=\int_0^1\!\int_{B_1}|\partial_s v|^2\le1 .
```

For any fixed K there are constants C and θ > 0 depending only on N, p and K such that

```math
|\mathcal N_\psi(v(0))|\le C d^\theta
\tag{12}
```

for every smooth ψ supported in the ball of radius 1/2 with norm in C² bounded by K. No boundary condition on the unit ball is needed.

**Proof.** The first bound and Hölder's inequality control the initial square integral locally. The time derivative bound gives

```math
\sup_{0\le s\le1}\|v(s)\|_{L^2(B_1)}\le C,\qquad
\|v(s)-v(0)\|_{L^2(B_1)}\le\sqrt d .
\tag{13}
```

We need a later slice with a bounded gradient. A direct use of the signed energy would be circular. Take a nonnegative cut-off φ supported inside the unit ball, equal to one on the ball of radius 3/4 and satisfying |∇φ|² ≤ Cφ. Write

```math
E_\phi(s)=\int\phi e(v(s)),\qquad
X=\int_0^1\!\int\phi|\nabla v|^2 .
```

By (5),

```math
\sup_s |E_\phi(s)|\le C+d+C\sqrt{dX}.
\tag{14}
```

At each time, (11) and the definition of the energy give the exact relation

```math
\frac{q-2}{2}\int\phi|\nabla v|^2
=q E_\phi(s)+\int\phi v\,\partial_s v
-\tfrac12\int(\Delta\phi)v^2 .
\tag{15}
```

Integrate (15) in time. By (13) and (14), X ≤ C(1+√X), hence X ≤ C. The same energy identity controls the integral of φ times |v|ᵠ over the cylinder. This argument used the square root of X in the flux, allowing us to estimate X itself.

Choose a time s in (0,1) for which

```math
\int_{B_{3/4}} (|\nabla v(s)|^2+|v(s)|^q)\le C,\qquad
\int_{B_1}|\partial_s v(s)|^2\le 4d .
\tag{16}
```

The two averaging estimates allow this simultaneously, by enlarging the first constant. For d = 0 the claim is immediate. By strict subcriticality the first Sobolev space on the ball of radius 3/4 embeds continuously into some finite exponent strictly greater than q. Interpolation with (13) gives, for some 0 < θ ≤ 1/2,

```math
\|v(s)-v(0)\|_{L^q(B_{3/4})}\le C d^\theta .
\tag{17}
```

It follows that the ψ-weighted nonlinear integral changes by at most C dᶿ, by Hölder's inequality. The term with Δψ in (10) changes by at most C√d by (13). For the gradient term use (5) again, this time with ψ. Since the support of its gradient lies where φ is one,

```math
\left|\int\psi(e(v(s))-e(v(0)))\right|
\le C(d+\sqrt{dX})\le C\sqrt d .
```

Together with (17) this transfers the weighted squared gradient integral as well. Finally (11), (13) and (16) give the bound C√d for the absolute value of (10) at time s. Transferring back proves (12). ∎

# 4. Summing over the spatial scales

**Proposition 4.** At every positive time t of a global solution, for each ε > 0,

```math
|A(t)-B(t)|\le\varepsilon M(t)+C_\varepsilon D(t,\infty).
\tag{18}
```

Here and below the constants may depend on N and p.

**Proof.** Fix t, write w for the positive density |∇u(t)|² + |u(t)|ᵠ and suppose its integral M(t) is nonzero. Define R(x) by

```math
R(x)^\alpha\int_{B(x,R(x))}w=1 .
\tag{19}
```

The left side with a variable radius is continuous, goes from zero to infinity, and is strictly increasing once positive. Moreover

```math
R(x)\ge M(t)^{-1/\alpha},\qquad
|R(x)-R(y)|\le |x-y|.
\tag{20}
```

For the second inequality enlarge the ball at x by the distance to y and recenter at y. The enlarged ball contains the first one and the power in (19) has increased.

## The covering and its cost

Take a maximal disjoint family of open balls B(xᵢ,Rᵢ/100), where Rᵢ = R(xᵢ). This family is countable and the balls of radii Rᵢ/25 cover the space. Indeed the ball at any new center meets a selected ball and (20) makes their radii comparable. The balls of radii Rᵢ/2 have bounded overlap by (20) and volume comparison of the disjoint small balls. The family at this enlargement is locally finite, using also the lower bound in (20). We may choose a smooth partition of unity ψᵢ supported on balls of radii Rᵢ/4 with

```math
0\le\psi_i\le1,\qquad
|\nabla\psi_i|\le C/R_i,\qquad
|D^2\psi_i|\le C/R_i^2 .
\tag{21}
```

For example take scaled copies of one bump equal to one on the smaller covering balls and divide by their sum. At every point all active radii are comparable.

We claim

```math
\sum_i m_i\le C M(t),\qquad
m_i=R_i^{-\alpha}=\int_{B(x_i,R_i)}w .
\tag{22}
```

The full balls in (22) may overlap arbitrarily often. To prove the estimate, sort them into dyadic radius classes starting at the positive lower bound in (20). Starting with the smallest class and moving upwards, choose a maximal disjoint subfamily among the full balls in the current class disjoint from the previously selected ones. Each unselected ball meets a selected one of radius at most twice its own. Assign it to such a ball and assign each selected ball to itself.

Fix one selected radius R. Group the assigned balls into classes with radii in the intervals

```math
[2^l R,2^{l+1} R),\qquad l\ge -1 .
```

In each class the distance of any assigned center to the selected center is bounded by a fixed multiple of the lower endpoint of that interval. There are at most C of them by disjointness of the balls reduced by the factor 100. The total cost assigned to this ball is therefore bounded by

```math
C\sum_{l\ge-1}2^{-l\alpha}R^{-\alpha}\le C' R^{-\alpha} .
```

The convergence uses α > 0. The selected full balls are disjoint, proving (22).

## The tests

At center i put rᵢ = Rᵢ/2 and rescale by

```math
v_i(y,s)=r_i^\gamma u(x_i+r_i y,t+r_i^2s),\qquad
\varphi_i(y)=\psi_i(x_i+r_i y).
```

This solves (1) on the unit cylinder. The initial integral in Lemma 3 is at most one by (19). Its dissipation is

```math
d_i=r_i^\alpha D_i,\qquad
D_i=\int_t^{t+r_i^2}\!\int_{B(x_i,r_i)}|\partial_s u|^2 .
\tag{23}
```

By bounded spatial overlap,

```math
\sum_i D_i\le C D(t,\infty).
\tag{24}
```

The scaled tests satisfy the same fixed derivative bounds by (21). Each term of (10) scales with the same power, so that

```math
\mathcal N_{\psi_i}(u(t))=r_i^{-\alpha}
          \mathcal N_{\varphi_i}(v_i(0)).
\tag{25}
```

For dᵢ ≤ η with 0 < η < 1, (12) bounds the absolute value of (25) by C ηᶿ mᵢ. For dᵢ > η we only need the initial integral bound and Hölder's inequality on the unit ball. They give a bound C rᵢ⁻ᵅ ≤ C Dᵢ/η. The same initial bound gives absolute summability of all the cut-off terms, including the terms with second derivatives, by (22).

Sum (25). The Laplacians of the partition functions sum to zero. We have proved

```math
|A(t)-B(t)|\le C\eta^\theta M(t)+C\eta^{-1}D(t,\infty).
```

Choosing η small in terms of ε gives (18). ∎

**Consequence.** Since q > 2, the identity

```math
E(t)=\frac{q-2}{4q}M(t)+\frac{q+2}{4q}(A(t)-B(t))
\tag{26}
```

together with (18) and (9) implies M(t) ≤ C E(t). Indeed choose ε small enough to absorb the multiple of ε M(t) on the right. The estimate extends to time zero by continuity.

# 5. Excluding a positive limiting energy

We now have uniform bounds on A and B and finite total dissipation. By (18), A(t)−B(t) tends to zero, since ε was arbitrary. To force both terms to zero we need a second independent relation. It will come from the dilation test. We first prove that its boundary terms vanish on average.

For a function f of time write

```math
\langle f\rangle_T=\frac1T\int_T^{2T} f(t)\,dt ,
\qquad R=\sqrt{T}.
```

We will also use the following estimates. For any fixed g as in Section 2, with u(0)−g square integrable,

```math
\sup_{0\le t\le2T}\|u(t)-g\|_2=o(\sqrt T),\qquad
\int_0^{2T}\|\partial_t u(t)\|_2\,dt=o(\sqrt T).
\tag{27}
```

For the second assertion split the integral at a fixed time L, apply Cauchy–Schwarz after L, divide by √T and let L increase. The first follows by integration. Only the second estimate uses the whole interval starting at zero.

## Exterior control

Take a smooth function χ equal to one on the unit ball, zero outside the doubled ball, and between zero and one everywhere. Put χᴿ(x) = χ(x/R) and ηᴿ = 1−χᴿ. Weighted integrals with weight ηᴿ will be denoted by a subscript out. Integrate (5) with this weight. The initial exterior energy tends to zero. The integral of the weighted dissipation over all positive times tends to zero by dominated convergence. The flux on every subinterval of [0,2T] is bounded by

```math
\frac C R\sup_{s\ge0}\|\nabla u(s)\|_2
       \int_0^{2T}\|\partial_s u(s)\|_2\,ds=o(1)
```

by (27). The exterior identity follows by subtracting the compactly supported one from (6). Thus

```math
\sup_{0\le t\le2T}|E_{\rm out}(t)|=o(1).
\tag{28}
```

We must transfer this signed estimate to the positive terms. Use ηᴿ(u−g) as a test, justified as in Section 2. Rearrangement gives

```math
\begin{aligned}
B_{\rm out}-A_{\rm out}
={}&\int\eta^R(u-g)\partial_t u
-\int\eta^R\nabla g\cdot\nabla u\\
&+\int (u-g)\nabla\eta^R\cdot\nabla u
+\int\eta^R |u|^{p-1}u g .
\end{aligned}
\tag{29}
```

The first term tends to zero in averaged absolute value by (27). The second and fourth are uniformly small because the gradient and the q-power tails of the fixed function g tend to zero, and M is bounded. The third is uniformly small by (27) and the factor 1/R. By (26) with the exterior weight and by (28),

```math
\left\langle\int_{|x|\ge 2R}
    (|\nabla u|^2+|u|^q)\right\rangle_T=o(1).
\tag{30}
```

## The dilation test

Use the cut-off ψ(x) = χ(x/(2R)). Multiply (1) by ψ times x·∇u and integrate by parts. The identity is

```math
\begin{aligned}
\int\psi (x\cdot\nabla u)\partial_tu
={}& \frac{N-2}{2}\int\psi|\nabla u|^2
-\frac N q\int\psi|u|^q\\
&+\int (x\cdot\nabla\psi)e
-\int(\nabla\psi\cdot\nabla u)(x\cdot\nabla u).
\end{aligned}
\tag{31}
```

The last two terms tend to zero in averaged absolute value by (30), because |x||∇ψ| is uniformly bounded and supported between radii 2R and 4R. Equation (30) also removes the cut-offs from both main terms. The averaged absolute value of the left side is at most

```math
C\frac R T\sup_{s\ge0}\|\nabla u(s)\|_2
             \int_T^{2T}\|\partial_s u\|_2\,ds=o(1).
```

Consequently

```math
\frac{N-2}{2}\langle A\rangle_T
-\frac N q\langle B\rangle_T=o(1),\qquad
\langle A-B\rangle_T=o(1).
\tag{32}
```

The coefficient (N−2)/2 − N/q is strictly negative in the stated range. Both positive averages tend to zero. In particular the decreasing nonnegative E has limit zero. The pointwise bound in Section 4 now implies the full limit (3). ∎

## Eternal solutions

For an eternal solution with signed energy bounded above, apply (9) and the pointwise bound starting at every finite time. The dissipation over the entire time axis is finite by (6) and M is uniformly bounded. We cannot infer the backward limit of A(t)−B(t) directly from (18), since the future dissipation need not tend to zero at negative infinity.

In fact the backward argument only requires the second relation in (32) on the intervals [−2T,−T]. This follows directly from (29) with the weight identically one. Choose g from the slice at zero. Estimate (27) on [−2T,0] follows by integrating the time derivative backwards. The terms involving g in the unweighted version of (29) are bounded by C times its energy norm. First let T tend to infinity with g fixed, then choose that norm arbitrarily small. This proves the averaged relation without any estimate on future dissipation.

The exterior proof (28)–(30) on [−2T,−T] uses the slice at zero and integrates (5) backwards. The absolute dissipation in the exterior still tends to zero. The dilation calculation (31) is unchanged. Thus both averages vanish as before. The energy has limit zero at negative infinity, so monotonicity and nonnegativity force it to vanish identically. The pointwise bound proves Corollary 2. ∎

# References

[1] Thomas Bartsch, Peter Poláčik and Pavol Quittner. [Liouville-type theorems and asymptotic behavior of nodal radial solutions of semilinear heat equations](https://doi.org/10.4171/JEMS/250). Journal of the European Mathematical Society 13 (2011), 219–247. See the energy space in (1.5), the question following (1.18), and Proposition 5.4.

[2] Pavol Quittner. [A priori estimates of solutions to local and nonlocal superlinear parabolic problems](https://arxiv.org/abs/2412.05855v2). Section 1.1, in particular Remark 1.1.

[3] Pavol Quittner. [Optimal Liouville theorems for superlinear parabolic problems](https://arxiv.org/abs/2003.13223v2). See the positive-solution setting of Theorem 1.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
