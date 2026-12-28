# Global regularity and relaxation for positive periodic scalar stretching

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** For the planar periodic scalar stretching equation with the square of a Riesz transform, every strictly positive smooth datum gives a global smooth solution. The solution stays uniformly bounded above and away from zero. All of its Sobolev norms remain bounded, and it converges in every smooth norm faster than any inverse power of time to the geometric mean of the initial datum in the active direction. The central estimate completes a square in the second derivative energy of the logarithm. The resulting error is quadratic in the same weighted derivative that occurs in the first energy dissipation.

# 1. The equation and the result

On the square torus with periods 2π consider

```math
 \partial_t\omega=\omega R_1^2\omega,\qquad
 \omega(0)=\omega_0,\qquad
 \widehat{R_1^2 w}(k)=
 \begin{cases}
 -k_1^2 |k|^{-2}\widehat w(k),&k\ne0,\\
 0,&k=0 .
 \end{cases}\tag{1}
```

The sign and the strict positivity hypothesis are important. Bianchini and Elgindi [1, Section 3.4] ask about smooth global existence in this setting, distinguishing it from their singularity construction on the whole space. Constantin and Sun [2, Section 6] studied a restricted class of positive data using a Fourier condition.

**Theorem 1.** Suppose ω₀ is smooth and has positive minimum. Equation (1) admits a unique smooth solution for all nonnegative times. There are positive constants m and M, depending on the datum, with

```math
 m\le\omega(t,x)\le M
 \qquad(t\ge0).
```

For all nonnegative integers k and N there is a constant C depending only on k, N and the datum such that

```math
 \|\omega(t)-\omega_\infty\|_{C^k}\le C(1+t)^{-N},
\quad
 \omega_\infty(x_2)=
 \exp\!\left(\frac1{2\pi}\int_0^{2\pi}
 \log\omega_0(s,x_2)\,ds\right).
\tag{2}
```

No smallness or Fourier support restriction is needed. The limiting profile can vary in the second coordinate because the multiplier in (1) vanishes on all frequencies with first component zero.

# 2. The second derivative estimate

The multiplier in (1) is bounded on every Sobolev space. For s > 1 the space Hˢ on the torus is an algebra, so the right side is locally Lipschitz there. Ordinary differential equation theory gives local existence, uniqueness and continuation while the norm stays bounded. On any compact subinterval of smooth existence strict positivity follows by integrating the scalar equation at each spatial point. Write

```math
 f=\log\omega,\qquad w=\partial_1 f,\qquad
 h=\sqrt{\omega}\,w=2\partial_1\sqrt\omega .
```

Then

```math
 f_t=R_1^2 e^f,\qquad
 (-\Delta) f_t=\partial_{11}\omega .
\tag{3}
```

In particular, the average of f in the first coordinate is constant in time. All norms and integrals below are spatial unless time is indicated. Testing the second equation in (3) by f gives the first energy identity used in [1],

```math
 \frac12\frac d{dt}\|\nabla f\|_2^2
 =-\int\omega w^2=-\|h\|_2^2.
\tag{4}
```

In two dimensions this controls the critical first derivative norm of f. To bound its supremum we will control the second derivative uniformly in time.

**Lemma 2.** With E = ‖∇f‖²₂ and Y = ‖D²f‖²₂ one has

```math
 Y'+\|\nabla h\|_2^2
 \le C E\|h\|_2^2 Y.
\tag{5}
```

*Proof.* Apply a spatial derivative to (3), test by the corresponding derivative of f and sum. Integration by parts gives

```math
 \frac12Y'=-\int\nabla w\cdot\nabla(\omega w).
```

The two gradient factors have opposite first order corrections after putting half the weight into each. More explicitly,

```math
\begin{aligned}
 \sqrt\omega\,\nabla w&=\nabla h-\tfrac12 h\nabla f,\\
 \omega^{-1/2}\nabla(\omega w)&=\nabla h+\tfrac12 h\nabla f.
\end{aligned}
```

Their dot product yields the exact identity

```math
 \frac12 Y'+\|\nabla h\|_2^2
 =\frac14\int h^2|\nabla f|^2 .
\tag{6}
```

Both h and the components of the gradient of f have integral zero. The two-dimensional Ladyzhenskaya inequality with Poincaré’s inequality gives

```math
\begin{aligned}
 \int h^2|\nabla f|^2
 &\le \|h\|_4^2\|\nabla f\|_4^2\\
 &\le C\|h\|_2\|\nabla h\|_2
       \|\nabla f\|_2\|D^2 f\|_2.
\end{aligned}
```

Young’s inequality absorbs half of the dissipation in (6) and gives (5). ∎

The coefficient in (5) has a bounded integral by (4),

```math
 \int_0^t E(s)\|h(s)\|_2^2\,ds
 =\tfrac14\big(E(0)^2-E(t)^2\big).
```

Thus Gronwall’s inequality bounds Y by its initial value times exp(CE(0)²). Integrating (5) now controls the time integral of the squared gradient norm of h. The conserved mean fixes the constant component of f. Consequently, on every interval of smooth existence,

```math
 \sup_{s\le t}\|f(s)\|_{H^2}^2+
 \int_0^t\|h(s)\|_{H^1}^2\,ds\le C(\omega_0).
\tag{7}
```

Sobolev embedding bounds f in the supremum norm, giving the two uniform pointwise bounds for ω. Composition with the exponential bounds ω in H² as well. This closes the estimate without assuming any lower bound on ω uniform in time at the outset.

# 3. Uniform estimates in every order

We give the higher order argument to record the strength of the long-time conclusion. The embedding of H¹ into L⁴ and the product rule show that multiplication by an H² function maps H¹ boundedly into itself in dimension two. Since w is h multiplied by exp(−f/2), (7) proves the case j = 1 of

```math
 \sup_{s\le t}\|f(s)\|_{H^{j+1}}^2
 +\int_0^t\|w(s)\|_{H^j}^2\,ds
 \le C_j(\omega_0),\qquad j\ge1.
\tag{8}
```

For j ≥ 2 assume the preceding bound, so ω is uniformly bounded in the Sobolev norm of order j and w is square integrable in time in the norm of order j − 1. For each multi-index α of length j, (3) gives

```math
 \frac12\frac d{dt}\|\nabla\partial^\alpha f\|_2^2
 =-\int\omega|\partial^\alpha w|^2
  -\int\partial^\alpha w\,R_\alpha,
 \qquad
 R_\alpha=\partial^\alpha(\omega w)-\omega\partial^\alpha w .
\tag{9}
```

For j = 2 the two types of products satisfy

```math
\begin{aligned}
 \|R_\alpha\|_2
 &\le C\big(\|D^2\omega\|_2\|w\|_\infty
        +\|\nabla\omega\|_4\|\nabla w\|_4\big)\\
 &\le C(\omega_0)\|w\|_{H^1}^{1/2}\|w\|_{H^2}^{1/2}.
\end{aligned}
```

Here we used interpolation and the two-dimensional embeddings of the Sobolev spaces of orders 3/2 and 1/2 into L∞ and L⁴, respectively. Thus for arbitrary η > 0,

```math
 \sum_{|\alpha|=2}\|R_\alpha\|_2^2
 \le\eta\|D^2 w\|_2^2+C_\eta(\omega_0)\|w\|_{H^1}^2.
```

For j ≥ 3 the product rule gives

```math
 \|R_\alpha\|_2\le C_j
 \|\nabla\omega\|_{H^{j-1}}\|w\|_{H^{j-1}}.
```

Indeed the products have at most j − 1 derivatives distributed between a component of the gradient of ω and w. A factor with more than one derivative left in its Sobolev bound is bounded. If neither factor has more than one derivative left, both have at least one, and the two L⁴ bounds suffice.

Summing (9), using the uniform lower bound m and absorbing the error by Young’s inequality, we obtain

```math
 \frac d{dt}\sum_{|\alpha|=j}\|\nabla\partial^\alpha f\|_2^2
 +c_j\|D^j w\|_2^2
 \le C_j(\omega_0)\|w\|_{H^{j-1}}^2 .
```

The right side has bounded time integral by induction. This proves (8). All these estimates apply directly on each fixed Sobolev lifespan of sufficiently high integer order, since (3) is an order-zero evolution for f. Equivalently one may first work on the common smooth lifespan, which persists as long as the H² norm stays bounded by the tame product estimate

```math
 \|\omega R_1^2\omega\|_{H^s}
 \le C_s\|\omega\|_{H^2}\|\omega\|_{H^s}
 \qquad(s\ge2).
```

This last bound also follows by placing the factor without the order-s weight in the Fourier sequence space ℓ¹, controlled by H². The continuation criterion and (7) therefore give a global smooth solution.

# 4. Selection of the limiting state

Put F = f − log ω∞. This function has zero average in the first coordinate at every time. The two gradients of F and log ω∞ are orthogonal in L². In view of (4) and the Poincaré inequality in the first coordinate,

```math
 Z(t)=\|\nabla F(t)\|_2^2,\qquad
 Z'(t)=-2\|h(t)\|_2^2\le-2m\|F(t)\|_2^2.
```

For any integer s > 1, (8) and interpolation imply

```math
 Z\le C_s(\omega_0)\|F\|_2^{2(1-1/s)} .
```

Combining these two estimates gives

```math
 Z'(t)\le-c_s Z(t)^{1+1/(s-1)}.
```

Integration, including the case where Z reaches zero, gives

```math
 Z(t)\le C_s(1+t)^{-(s-1)} .
```

Since s is arbitrary, the H¹ norm of F decays faster than every inverse power. Interpolating with the uniformly bounded higher norms in (8), then applying Sobolev embedding and smooth composition, proves (2). ∎

# References and contributions

1. R. Bianchini and T. M. Elgindi, [Finite-time singularity formation for scalar stretching equations](https://doi.org/10.1088/1361-6544/addcae), *Nonlinearity* **38** (2025), 075003. See Section 3.4 of the [author manuscript](https://arxiv.org/abs/2407.16450).

2. P. Constantin and W. Sun, [Remarks on Oldroyd-B and related complex fluid models](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2012/0010/0001/CMS-2012-0010-0001-a003.pdf), *Communications in Mathematical Sciences* **10** (2012), 33–73, Section 6.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
