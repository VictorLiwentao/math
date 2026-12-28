# Comparison and uniqueness for singular p-Laplacian evolution up to the first eigenvalue

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We prove weak comparison for the singular parabolic p-Laplacian with a positive homogeneous reaction up to and including the first Dirichlet eigenvalue. The data are nonnegative and ordered. The estimate holds for arbitrary energy solutions and implies uniqueness. The reaction cancels in the difference of the powers of order 2 − p. Raising its positive part to the power 2/(2 − p) produces a quadratic entropy whose diffusion dissipation is a sum of two convexity remainders. We regularize the entropy in both variables to retain this sign. A logarithmic test and a separate energy estimate on the zero time slices account for extinction.

# 1. The comparison theorem

Let Ω be a bounded connected Lipschitz domain in Euclidean space, T > 0 and 1 < p < 2. Write Q = Ω × (0,T) and set

```math
A(\xi)=|\xi|^{p-2}\xi,\qquad
\Delta_p z=\operatorname{div}A(\nabla z),\qquad
\lambda_{1,p}=\inf_{0\ne h\in W^{1,p}_0(\Omega)}
 \frac{\int_\Omega|\nabla h|^p}{\int_\Omega |h|^p}.
```

We set A(0) = 0. Consider the equations with zero lateral trace

```math
\begin{aligned}
u_t-\Delta_p u&=\lambda |u|^{p-2}u+f, & u(0)&=u_0,\\
v_t-\Delta_p v&=\lambda |v|^{p-2}v+g, & v(0)&=v_0 .
\end{aligned}\tag{1}
```

**Theorem 1.** Suppose

```math
0\le\lambda\le\lambda_{1,p},\qquad
0\le f\le g\quad\text{in }L^\infty(Q),\qquad
0\le u_0\le v_0\quad\text{in }W^{1,p}_0(\Omega)\cap L^2(\Omega).
```

Every pair of distributional solutions of (1) in

```math
 C([0,T];L^2(\Omega))\cap L^p(0,T;W^{1,p}_0(\Omega))
```

satisfies u(t) ≤ v(t) almost everywhere in Ω for every t in [0,T]. In particular, solutions with the same nonnegative data coincide.

This answers the question of Bobkov and Takáč [1, Remark 2.3] for the full indicated range. The weak formulation in their Section 2 gives (1) in distributions, and the stated time continuity fixes the traces. In fact we will prove that, without ordering the two nonnegative initial functions, the quantity

```math
\mathcal D(t)=\frac12\int_\Omega
 \left(u(t)^{2-p}-v(t)^{2-p}\right)_+^{\,2/(2-p)}
\tag{2}
```

is nonincreasing. The usual squared positive difference does not cancel the reaction. The choice in (2) comes from the scalar equation. Under the reaction alone, the power of order 2 − p of a positive solution grows at constant rate. The main issue is whether the resulting comparison survives nonlinear diffusion and passage through zero.

# 2. Weak tests and the zero time slices

Use the sum norm on

```math
V=W^{1,p}_0(\Omega)\cap L^2(\Omega).
```

Each solution has time derivative in the space dual to Lᵖ(0,T;V). This follows from the flux bound and from the inclusion

```math
 |z|^{p-2}z\in L^{p/(p-1)}(Q).
```

We use the time chain rule for a continuously differentiable function of the pair with globally Lipschitz gradient vanishing at the origin. Its spatial integral is absolutely continuous, and its increment is obtained by pairing the two time derivatives with the two partial derivatives of the function. To see this, convolve in time on interior intervals. The smoothed derivatives converge strongly in the dual space, and the two composed test functions are bounded in Lᵖ(0,T;V) locally in time by the Lipschitz bound and zero trace. Their weak limits are identified by strong convergence in L². The smooth-time identity therefore passes to the limit, and continuity in L² and integrability of the pairings give the endpoints. The same reasoning works for a scalar function with Lipschitz derivative multiplied by a smooth compactly supported spatial cutoff.

Testing the equation for z with the negative of its negative part gives

```math
\frac12\frac d{dt}\|z_-\|_2^2
 \le -\|\nabla z_-\|_p^p+\lambda\|z_-\|_p^p\le0 .
```

Thus both solutions are nonnegative at all times.

**Lemma 2.** For almost every time t, either v(t) vanishes almost everywhere or v(t) is strictly positive almost everywhere.

*Proof.* Set a = 2 − p. For a nonnegative smooth cutoff ψ compactly supported in Ω and ε > 0, test the equation with

```math
\psi^p(v+\varepsilon)^{1-p}.
```

The primitive for the time term is

```math
B_\varepsilon(s)=\frac{(s+\varepsilon)^a-\varepsilon^a}{a}
\quad(s\ge0).
```

For fixed ε its derivative has a Lipschitz extension to the real line. The cutoff power has bounded first derivatives, which suffice in the chain rule. Using the nonnegative source and putting L = log(v + ε), we obtain

```math
\begin{aligned}
(p-1)\int_Q\psi^p|\nabla L|^p
&\le \int_\Omega\psi^p B_\varepsilon(v(T))\\
&\quad+p\int_Q\psi^{p-1}|\nabla L|^{p-1}|\nabla\psi|.
\end{aligned}
```

Young’s inequality and the bound Bε(s) ≤ sᵃ/a give a uniform bound on the left. The integrands increase as ε decreases, since the gradient is the gradient of v divided by v + ε. Consequently, on almost every time slice the gradient norms of these logarithms along ε = 1/j are bounded on every ball in a countable basis of relatively compact balls.

If a ball on such a slice contained both a zero set of positive measure and a set of positive measure where v ≥ c for some c > 0, the difference of the two averages of L over these sets would tend to infinity. Poincaré’s inequality on the ball bounds that difference by a fixed multiple of the gradient norm. This contradiction proves the dichotomy on each ball. It propagates across overlapping balls by connectedness. ∎

Let K be the closed set of times where the L² norm of v is zero. For almost every t in K,

```math
 v_t(t)=0\ \text{in }V^*,\qquad
 \nabla v(t)=0,\qquad g(t)=f(t)=0 .
\tag{3}
```

Indeed, the absolutely continuous scalar pairing of v with each member of a countable dense subset of V has derivative zero almost everywhere on K. The assertion about the spatial gradient follows from the zero slice. The equation for v and the ordering of the data now give (3).

# 3. The entropy and its diffusion sign

Keep a = 2 − p and put

```math
 H(r,s)=\tfrac12(r^a-s^a)_+^{\,2/a}\qquad (r,s\ge0).
```

This is convex. Indeed, its square root up to a constant is the perspective

```math
 r\,\varphi(s/r),\qquad
 \varphi(t)=(1-t^a)_+^{1/a}.
```

The function φ is convex on the positive half-line. On (0,1) its derivative is

```math
 -t^{a-1}(1-t^a)^{1/a-1},
```

which increases to zero. Take the continuous extension of the perspective at r = 0, then square the nonnegative convex function.

For a symmetric two by two matrix M and vectors X,Y in the spatial Euclidean space define

```math
 \mathcal B_M(X,Y)=
 A(X)\cdot(M_{11}X+M_{12}Y)
 +A(Y)\cdot(M_{21}X+M_{22}Y).
```

Convexity of an entropy by itself does not give the sign of this expression for nonlinear diffusion. Here the following identity does.

**Lemma 3.** If r > s > 0 and M is the Hessian of H at (r,s), then

```math
 \mathcal B_M(X,Y)\ge0.
```

*Proof.* With S = rᵃ − sᵃ the gradient is

```math
 \nabla H=S^{p/a}\big(r^{1-p},-s^{1-p}\big).
\tag{4}
```

Put ξ = X/r and η = Y/s. Differentiating (4) gives

```math
\begin{aligned}
S^{1-p/a}\mathcal B_M(X,Y)
&=p\big(A(\xi)-A(\eta)\big)\cdot(r^a\xi-s^a\eta)\\
&\quad-(p-1)S\big(|\xi|^p-|\eta|^p\big)\\
&=r^a R(\xi,\eta)+s^a R(\eta,\xi),\\
R(\xi,\eta)&=|\xi|^p+(p-1)|\eta|^p-pA(\eta)\cdot\xi .
\end{aligned}
```

The last expression defining R is the remainder above the supporting plane to the pth power of the norm. Both remainders are nonnegative. ∎

# 4. A regularization that retains the sign

The second component of (4) can diverge at s = 0. For δ > 0 use the quadratic infimal convolution on the whole plane

```math
 H_\delta(x,y)=\min_{r,s\ge0}
 \left\{H(r,s)+\frac{(x-r)^2+(y-s)^2}{2\delta}\right\}.
\tag{5}
```

The minimizer Z = (r,s) is unique. Writing P = (x,y), one has

```math
 \nabla H_\delta(P)=(P-Z)/\delta .
\tag{6}
```

For completeness, the optimality condition puts (P − Z)/δ in the subdifferential of H extended by infinity outside the quadrant. Monotonicity gives

```math
 \langle P-P',Z-Z'\rangle\ge |Z-Z'|^2,
```

so both Z and P − Z are nonexpansive as functions of P. Testing (5) at each other’s minimizers gives (6) by taking a difference quotient. The gradient is globally Lipschitz and vanishes at the origin.

When 0 ≤ x ≤ y the gradient is zero. If x > y ≥ 0, then r > s > 0. Indeed r = 0 would force s = y on that face. Increasing r slightly decreases the objective, since the increase of H is at most quadratic. For r > 0 the right derivative in s at zero is negative infinite. At a positive point with r ≤ s the gradient of H is zero and optimality would give P = Z. Thus (4) applies, and

```math
 0\le y<s<r<x,\qquad
 P=Z+\delta\nabla H(Z).
\tag{7}
```

Let M be the Hessian in Lemma 3 evaluated at Z. The implicit function theorem and the two by two inverse formula yield

```math
 D^2 H_\delta(P)
 =M(I+\delta M)^{-1}
 =\frac{M+\delta(\det M)I}{\det(I+\delta M)}.
\tag{8}
```

Since M is positive semidefinite, (8) is a nonnegative combination of M and the identity. Both have nonnegative diffusion form. This is the reason for regularizing the pair together.

Composed with (u,v), the two components of (6) are admissible tests. On the active set u > v their spatial derivatives use (8). On the complement the components vanish, so their Sobolev gradients vanish almost everywhere there by locality. No Hessian formula on the diagonal is needed.

# 5. Comparison through extinction

Write (b,c) for the gradient in (6). On the active set, (4) and (7) imply

```math
 b>0,\qquad c<0,\qquad b+c\le0,\qquad
 b=(r^a-s^a)^{p/a}r^{1-p}\le r\le x .
```

In particular bf + cg ≤ 0. Adding the two tested equations and discarding the nonnegative diffusion contribution gives, for all 0 ≤ t₁ ≤ t₂ ≤ T,

```math
 \left[\int_\Omega H_\delta(u,v)\right]_{t_1}^{t_2}
 \le \lambda\int_{t_1}^{t_2}\!\int_\Omega
 \big(bu^{p-1}+cv^{p-1}\big).
\tag{9}
```

On x > y ≥ 0 the integrand before multiplication by λ equals

```math
 (r^a-s^a)^{p/a}
 \left[\left(\frac{x}{r}\right)^{p-1}
       -\left(\frac{y}{s}\right)^{p-1}\right].
```

It lies between zero and xᵖ, the upper bound following from b ≤ x and c ≤ 0. As δ decreases to zero, Z tends to P since its squared distance to P is at most 2δH(P). The expression tends to zero if y > 0 and to xᵖ if y = 0. On the inactive set the integrand is zero. Also Hδ tends to H by continuity, bounded above by x²/2 on the quadrant. Dominated convergence in (9) and Lemma 2 give

```math
 \mathcal D(t_2)-\mathcal D(t_1)
 \le \lambda\int_{[t_1,t_2]\cap K}\|u(t)\|_p^p\,dt .
\tag{10}
```

Simply dropping the right side would lose the extinction case. Instead, let G(t) be its indefinite integral from zero. Then D − G is nonincreasing, where D denotes the function in (2). It is continuous by strong L² continuity and the continuous quadratic-growth integrand in (2). Thus the distributional derivative of D is a finite measure with nonpositive singular part, and its absolutely continuous density is nonpositive almost everywhere off K.

On K one has the exact identity

```math
 \mathcal D(t)=J(t):=\tfrac12\|u(t)\|_2^2 .
```

The function J is absolutely continuous. The ordinary derivatives of D and J coincide almost everywhere on K, since both exist almost everywhere and their difference vanishes on K. The ordinary derivative of a function of bounded variation is the density of the absolutely continuous part of its derivative measure. Testing the first equation by u and using (3) gives, almost everywhere on K,

```math
 J'(t)=-\|\nabla u(t)\|_p^p+\lambda\|u(t)\|_p^p\le0 .
```

The full derivative measure of D is therefore nonpositive. This proves monotonicity, including at the first eigenvalue. Under ordered initial data D(0) = 0, so (2) proves Theorem 1. ∎

# References and contributions

1. V. Bobkov and P. Takáč, [On maximum and comparison principles for parabolic problems with the p-Laplacian](https://doi.org/10.1007/s13398-018-0536-6), *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas* **113** (2019), 1141–1158. See Section 2 and Remark 2.3 in the [preprint](https://arxiv.org/abs/1803.09562).

2. M. Loayza and M. Majdoub, [Uniqueness and comparison for a singular parabolic equation with a concave nonlinearity](https://arxiv.org/abs/2611.31119), preprint (2026). This related work treats the heat operator with a spatially weighted concave source on the whole space.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
