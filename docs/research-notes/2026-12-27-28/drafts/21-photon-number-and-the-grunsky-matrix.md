# The planar photon-number integral and the Grunsky matrix

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** For a smooth planar Jordan curve the Euclidean photon-number integral is the circle value plus four times π² times the squared Hilbert–Schmidt norm of its exterior Grunsky matrix. This gives the proposed minimum and a quantitative estimate in terms of area and logarithmic capacity, with a sharp linear coefficient. An equivalent boundary-operator identity explains why the qualitative inequality also follows from classical spectral theory. No priority claim is made.

# 1. The inequality

Let C be a smooth regular simple closed curve in the plane, Ω its bounded interior and a its logarithmic capacity. For any smooth regular parametrization x of C write Δ = x(t) − x(s) and let the superscript ⊥ mean orthogonal projection onto the line perpendicular to Δ. In the normalization of Ruijsenaars and Stodolsky [1, equation (2)],

```math
             n_C=-2\int_0^{2\pi}\int_0^{2\pi}
             \frac{x'(t)^\perp\cdot x'(s)^\perp}
                  {|x(t)-x(s)|^2}\,dt\,ds.
```

**Theorem.** For every such C,

```math
              n_C\ge 2\pi^2+4\pi^2
                         \left(1-\frac{|\Omega|}{\pi a^2}\right)
                         \ge 2\pi^2 .
 \tag{1}
```

The minimum is attained exactly by circles. The coefficient 4π² of the area deficit in (1) is optimal.

The last inequality is the conjecture following equation (29) in [1]. Two facts specific to the plane will enter. The orthogonal projections can be recorded by derivatives of a single angle, and conformal parametrization forces all nonconstant modes of that angle into two opposite frequency quadrants.

# 2. The chord angle

Identify the plane with ℂ. For t ≠ s choose a local argument θ(t,s) of x(t) − x(s). The two projected velocities, expressed along the unit vector obtained by a positive right-angle rotation of Δ/|Δ|, have scalar coordinates |Δ|∂ₜθ and −|Δ|∂ₛθ. Thus

```math
                   n_C=2\iint\partial_t\theta\,\partial_s\theta
                          \,dt\,ds .
 \tag{2}
```

This uses only local derivatives. In particular the jump of the argument at the diagonal is never differentiated as a distribution. Regularity of the curve makes the two angle derivatives bounded up to the diagonal by Taylor expansion.

The integral is invariant under a smooth regular change of parameter by the chain rule. Take the normalized exterior Riemann map

```math
              f(z)=az+b+\sum_{j\ge1}c_j z^{-j},
                  \qquad |z|>1,\quad a>0 ,
```

and put x(t) = f(eⁱᵗ). Smooth boundary regularity for conformal maps gives a smooth diffeomorphism up to the unit circle with nonvanishing derivative [2].

Define

```math
 G(z,w)=\log\frac{f(z)-f(w)}{a(z-w)}
           =\sum_{m,n\ge1}g_{mn}z^{-m}w^{-n}.
```

In the variables 1/z and 1/w the ratio is holomorphic and nonvanishing on the bidisk, taking value one when either variable is zero. On the diagonal the divided difference extends with value f′(z)/a. The logarithm vanishing on the axes therefore exists, is smooth up to the distinguished boundary and has only mixed terms. One can also see the boundary regularity directly by expanding the divided differences of the Laurent series, whose coefficients decrease faster than any power.

Let u(t,s) = Im G(eⁱᵗ,eⁱˢ). The chord of the unit circle has both argument derivatives equal to one half, off the diagonal. Hence

```math
                 \partial_t\theta=\tfrac12+\partial_t u,\qquad
                 \partial_s\theta=\tfrac12+\partial_s u .
```

Both derivatives of u have integral zero. At frequencies (−m,−n) and (m,n) the magnitudes of the two Fourier coefficients of u are |gₘₙ|/2. Parseval in (2) gives the exact identity

```math
                 n_C=2\pi^2+
                        4\pi^2\sum_{m,n\ge1}mn\,|g_{mn}|^2 .
 \tag{3}
```

The excess is the squared Hilbert–Schmidt norm of the normalized Grunsky matrix times 4π². The sign convention for Grunsky coefficients does not affect (3).

# 3. The sharp deficit and the spectral interpretation

Expanding the ratio before taking the logarithm gives g₁ⱼ = −cⱼ/a. Indeed every term of degree two or higher in the logarithm expansion has exponent at least two in each reciprocal variable. Green's area formula on the circle parametrization gives

```math
             |\Omega|=\frac1{2i}\int_C\overline z\,dz
                  =\pi\left(a^2-\sum_{j\ge1}j|c_j|^2\right).
```

Keeping just the first row in (3) proves (1). If the minimum is attained all the cⱼ vanish, so C is a circle. Conversely the exterior map of a circle is affine.

For the ellipse f(z) = z + q/z with 0 < q < 1 the logarithm is log(1 − q/(zw)). Thus the sum in (3) is q²/(1 − q²), whereas the area deficit is q². Their ratio tends to one as q decreases to zero, proving sharpness. This also recovers the ellipse formula in [1].

**A second interpretation.** With the outward normal ν and arclength measure, use the double-layer kernel normalized as

```math
               K(x,y)=\frac1\pi
                    \frac{(y-x)\cdot\nu(y)}{|x-y|^2}.
```

The smooth curve makes this a Hilbert–Schmidt kernel. Directly rotating the two tangents through the same right angle shows

```math
                   n_C=2\pi^2\iint_{C\times C}
                        K(x,y)K(y,x)\,d\ell(x)d\ell(y)
                       =2\pi^2\operatorname{tr}(K^2).
```

In this convention the constant function has eigenvalue one. The reality of the remaining nonzero eigenvalues of the Neumann–Poincaré operator and the trace formula for the trace-class square give the qualitative bound as well. Formula (3) proves it directly without any spectral input.

# References

1. S. Ruijsenaars and L. Stodolsky. [On the Euclidean Version of the Photon Number Integral](https://arxiv.org/abs/0710.4276). Journal of Mathematical Physics 49 (2008), 023502. [Published version](https://doi.org/10.1063/1.2836411).

2. Ch. Pommerenke. Boundary Behaviour of Conformal Maps. Springer, 1992. See the Kellogg–Warschawski boundary regularity theorem.

3. D. Khavinson, M. Putinar and H. S. Shapiro. Poincaré’s variational problem in potential theory. Archive for Rational Mechanics and Analysis 185 (2007), 143–184. Background on the spectral interpretation.

4. [Möbius invariant energies and average linking with circles](https://doi.org/10.2748/tmj/1429549579). Tohoku Mathematical Journal 67 (2015). Related planar-domain energies.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) derived the formulas and wrote the note.
