# A single asymptotic direction for the vectorial doubly nonlinear Dirichlet flow

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** For the doubly nonlinear vectorial Dirichlet flow, we prove that every exponentially rescaled trajectory converges strongly in the Sobolev norm. The limit is a single vectorial first eigenfunction whenever the rescaled energy has positive lower limit. [Zixuan He’s earlier manuscript](https://worldresearchstate.com/research/papers/WRS-P005485/v/1/) of 10 December 2026 gives the same answer to Hynd’s question and also uses a rotation test. The difficulty is to exclude drift along a sphere of equilibria. Testing the equation with infinitesimal target rotations cancels the leading tangential velocity. The remaining angular error is integrable by two different dissipation estimates for the same Rayleigh deficit. We also obtain a finite variation estimate for the direction of a homogeneous moment.

# 1. A single limiting ground state

Let Ω be a bounded smooth domain in Euclidean n-space, and give the target and the space of derivative matrices their Euclidean norms. Fix an integer m ≥ 1 and 1 < p < ∞. Consider the system

```math
\begin{aligned}
|v_t|^{p-2}v_t&=\operatorname{div}(|Dv|^{p-2}Dv) &&\text{in }\Omega\times(0,\infty),\\
v&=0 &&\text{on }\partial\Omega\times(0,\infty),\\
v(\cdot,0)&=g\in W^{1,p}_0(\Omega;\mathbb R^m).
\end{aligned}
\tag{1}
```

We use the weak solution class of [1]. In particular the spatial Sobolev norm is locally essentially bounded in time, the time derivative is locally p-integrable in space and time, and the weak equation holds at almost every time against every zero-trace Sobolev test. We take the continuous representative described in Section 2. All unlabeled spatial integrals are over Ω.

Write λ for the best constant and μ for the exponential rate

```math
\lambda=\inf_{f\ne 0}
\frac{\int |Df|^p}{\int |f|^p},
\qquad
\mu=\lambda^{1/(p-1)}.
\tag{2}
```

The infimum is over vector-valued Dirichlet functions. Taking the length of f does not increase the gradient norm, and scalar functions embed along any fixed unit vector. Thus λ is the scalar first eigenvalue. Let φ denote its positive scalar eigenfunction with integral of its p-th power equal to one.

**Theorem 1.** For every weak solution of (1) there exists a vector a∞ in the target such that

```math
\lim_{t\to\infty}
\left\|e^{\mu t}v(\cdot,t)-\phi a_\infty\right\|_{W^{1,p}_0}=0 .
\tag{3}
```

The vector is nonzero if and only if

```math
\liminf_{t\to\infty}e^{p\mu t}\int |Dv(\cdot,t)|^p>0 .
\tag{4}
```

In this case the limit in (3) attains (2).

Hynd [1, Theorem 1.3 and the conjecture in Section 5] proved subsequential convergence under (4) and asked about convergence without passing to subsequences. The possible nonzero limits are classified by Hynd, Kawohl and Lindqvist [2]. At fixed norm they make up a sphere. Knowing the distance to that sphere tends to zero leaves open the possibility of turning around it indefinitely. This issue arises even if one already knows that the turning speed is square integrable.

Here is our method. Change the time variable and rescale the solution by setting

```math
s=\mu t,\qquad u(s)=e^s v(\cdot,s/\mu).
```

We follow a moment which detects the direction continuously even where the solution passes through zero,

```math
M(s)=\int |u|^{p-1}u .
\tag{5}
```

On a ground state φa this moment is exactly the vector a multiplied by the (p−1)-st power of its length. Its derivative splits into a scalar change of mass, a rotational term and a product of two errors. The scalar change has finite total variation. The rotational term would usually be first order in the velocity, but target symmetry makes it quadratic in the appropriate metric. The product of the errors is the only delicate term. One factor measures distance from the ground states, the other is a speed. The two energy identities in Section 2 integrate this product even when the quantitative estimate of distance in Section 3 has a small exponent.

**Proposition 2.** The moment (5) has finite total variation on every interval starting at positive time and extending to infinity. Under (4) its direction has finite length for all sufficiently large times. With

```math
\gamma=\frac{\min\{p,2\}}{\max\{p,2\}}, \qquad
e_\infty=\frac{a_\infty}{|a_\infty|},
```

we have, for all sufficiently large s,

```math
\left\|u(s)-\|u(s)\|_p\,\phi e_\infty\right\|_{W^{1,p}_0}\le C s^{-\gamma/2}.
\tag{6}
```

Estimate (6) concerns the shape at the instantaneous mass. It makes no assertion about the decay rate of the error in the limiting mass.

# 2. Two uses of the Rayleigh deficit

In any of the finite-dimensional Euclidean spaces below put J(x) = |x|ᵖ⁻²x, with J(0) = 0. Write w for the time derivative of u and z = u − w. The sign in this substitution matters. Since the original time derivative is −μ times the exponentially discounted z, the rescaled weak equation reads

```math
\int J(Du):D\eta=\lambda\int J(z)\cdot\eta
\qquad(\eta\in W^{1,p}_0).
\tag{7}
```

The three scalar quantities we use are

```math
E(f)=\frac{1}{p\lambda}\int|Df|^p,\qquad
N(f)=\frac1p\int|f|^p,\qquad
\delta(f)=E(f)-N(f)\ge 0 .
```

We suppress u in their arguments along the trajectory. On each compact time interval inside the positive half-line, E and N are absolutely continuous and

```math
E'=\int J(z)\cdot w,\qquad N'=\int J(u)\cdot w.
\tag{8}
```

For clarity, view E as a convex lower semicontinuous functional on the Lebesgue space with exponent p, extended by infinity outside its Sobolev domain. Equation (7) says precisely that J(z) is a subgradient at u. The curve has derivative in the time-space class with exponent p and this subgradient belongs to the conjugate class. These facts give the convex chain rule in (8).

Here are details that also fix the time representative. Use the continuous Lebesgue-space representative of u. At almost every pair of times s and s+h the difference of the energies is bounded above and below by pairing the corresponding endpoint subgradients with the increment of u. Integrate the inequalities against a nonnegative smooth time test, divide by h > 0 and pass to zero. Translation continuity in the conjugate class and strong convergence of the difference quotients give (8) distributionally. The resulting continuous energy representative bounds the actual energy from above by lower semicontinuity. For the converse at time s, choose a good time r in (s,s+h) with the conjugate power of the subgradient norm at most twice its average there. The subgradient bound from r to s has error at most

```math
2^{1/p'}\left(\int_s^{s+h}\|J(z)\|_{p'}^{p'}\right)^{1/p'}
\left(\int_s^{s+h}\|w\|_p^p\right)^{1/p},
\qquad p'=\frac{p}{p-1}.
```

This tends to zero. Thus the energies agree at every positive time. Weak Sobolev continuity now follows by boundedness and Lebesgue-space continuity, and equality of the limiting gradient norms gives strong Sobolev continuity by uniform convexity.

**Lemma 3.** Put

```math
\Psi(s)=\int (|u|+|w|)^{p-2}|w|^2
```

with the value zero when both vectors vanish. For almost every positive s,

```math
-E'\ge \frac{p}{p-1}\,\delta ,
\qquad
-\delta'\ge c_p\Psi .
\tag{9}
```

Consequently E and δ decrease to finite limits, δ tends to zero, and δ, Ψ and the absolute value of the mass derivative are integrable on every positive-time tail.

**Proof.** Test (7) by u. Young's inequality gives

```math
pE=\int J(z)\cdot u\le \frac{p-1}{p}\int |z|^p+N .
```

Since w = u − z, (8) gives the first inequality of (9) by subtraction of the full integral of the p-th power of z. For the second use

```math
-\delta'=\int (J(u)-J(z))\cdot(u-z).
```

The integrand bounds a positive constant times the integrand in Ψ. Indeed, for any two vectors x and y,

```math
(J(x)-J(y))\cdot(x-y)
\ge c_p(|x|+|y|)^{p-2}|x-y|^2 .
\tag{10}
```

One can normalize the sum of the two lengths to one. Strict monotonicity gives the estimate away from the diagonal by compactness, and the differential of J is uniformly positive near the nonzero diagonal. The sums |u|+|z| and |u|+|w| are comparable. The assertions follow by integration, monotonicity of the nonnegative integrable deficit and the identity N′ = E′ − δ′. ∎

The first inequality in (9) pays for time spent off the manifold of equilibria. The second pays for motion. Neither estimate alone will be used to bound the length of the angular motion.

# 3. Distance to the ground-state space

For a Dirichlet function f define a projection coefficient and two linear matrix fields by

```math
a(f)=\int \phi^{p-1} f,\qquad
Hf=f\otimes \frac{D\phi}{\phi},\qquad
Bf=Df-Hf .
\tag{11}
```

The point of (11) is that B annihilates every ground state, while the size of Bf can be estimated without deciding which ground state is closest to f.

**Lemma 4.** Both fields are bounded from the Dirichlet Sobolev space into the matrix Lebesgue space of exponent p. For every bound L on E(f),

```math
\|f-\phi a(f)\|_{W^{1,p}_0}\le C\|Bf\|_p
\le C_L\,\delta(f)^{1/q},\qquad q=\max\{p,2\}.
\tag{12}
```

**Proof.** First let f be smooth with compact support. Use the scalar test given by the quotient of the p-th power of the length of f by the (p−1)-st power of φ in the eigenfunction equation. Positivity and interior continuity of φ make this test admissible. Expanding gives

```math
\lambda\int |f|^p
=p\int J(Hf):Df-(p-1)\int |Hf|^p .
\tag{13}
```

In particular Hölder's inequality gives

```math
\|Hf\|_p\le\frac{p}{p-1}\|Df\|_p.
```

Density extends the operator and the identity to the whole Dirichlet space. Almost everywhere subsequential convergence identifies the extension with (11). Rearranging (13) yields the integral remainder identity

```math
p\lambda\delta(f)=\int
\big(|Df|^p-|Hf|^p-pJ(Hf):Bf\big).
\tag{14}
```

The remainder for two matrices X and Y in place of Df and Hf bounds

```math
c_p(|X|+|Y|)^{p-2}|X-Y|^2
```

from below. As in (10), normalize the sum of lengths to one and use strict convexity away from the diagonal and the positive Hessian near it. For p ≥ 2 this immediately controls the p-th power of the norm of Bf. For p < 2 use Hölder in the form

```math
\|Bf\|_p^2\le
\left(\int (|Df|+|Hf|)^{p-2}|Bf|^2\right)
\left(\int (|Df|+|Hf|)^p\right)^{(2-p)/p}.
```

The last factor is bounded in terms of L. This proves the second estimate of (12).

It remains to establish a linear estimate for B on the complement of its kernel. The kernel consists of all φa with constant a, since the ratio f/φ has zero weak gradient locally if Bf = 0. For this last assertion one can work on compact interior balls where φ is bounded away from zero, use the local product rule by truncating f, and pass to the limit using the integrability of Hf. Equivalently one may use the interior first derivative regularity of the scalar eigenfunction there. Connectedness then gives the assertion. The coefficient in (11) returns a on φa.

If the first bound failed, subtract the projection and normalize to find functions with coefficient zero, unit gradient norm and norms of B tending to zero. Pass to a subsequence converging weakly in the Sobolev space and strongly in the Lebesgue space by Rellich compactness. The limit belongs to the kernel and has coefficient zero, so it vanishes. On the other hand (14) tends to zero, since the gradient and H are bounded in norm and their difference tends to zero. To see this directly use

```math
\left||X|^p-|Y|^p\right|
\le p(|X|+|Y|)^{p-1}|X-Y|
```

and Hölder for both terms of the remainder. The deficit would therefore tend to zero, whereas the unit gradient norm and vanishing mass force it to tend to 1/(pλ). This contradiction proves the lemma. ∎

On a fixed positive-time tail the energy bound is uniform. Write a = a(u), choose e = a/|a| for a nonzero and take any fixed unit vector when a vanishes. Let θ be the pointwise unit direction of u, assigning a fixed unit vector at zeros. Then

```math
\int |u|^p|\theta-e|^2\le C\delta^\gamma .
\tag{15}
```

Indeed |u| times the distance between the directions is at most twice the distance from u to φa, by the reverse triangle inequality. For p ≥ 2 use this estimate twice, leaving the weight |u|ᵖ⁻² to be handled by Hölder. For p < 2 use it to the power p and bound the remaining angular factor by a constant. Inserting (12) gives the stated exponent in both ranges. This estimate concerns directions weighted by mass, so zeros of the solution require no control.

# 4. Cancellation of the tangential velocity

**Lemma 5.** For every unit vector e, without a condition on its dependence on time, the following estimate holds at almost every time at which (7) holds and the relevant norms are finite.

```math
\left|\int |u|^{p-1}
\big((\theta\cdot e)w-(w\cdot e)\theta\big)\right|
\le C_p\Psi .
\tag{16}
```

**Proof.** Let R be any constant skew-symmetric matrix on the target. In (7) take η = Ru. The left side vanishes pointwise under the integral, since each column of Du is orthogonal to its rotation by R. Hence

```math
\int J(u-w)\cdot Ru=0.
\tag{17}
```

For two vectors x and h we claim

```math
\left|J(x-h)\cdot Rx+|x|^{p-2}h\cdot Rx\right|
\le C_p\|R\| (|x|+|h|)^{p-2}|h|^2 .
\tag{18}
```

The entire second term inside the absolute value is defined as zero at x = 0. If x is nonzero and |h| ≤ |x|/2, Taylor expand J at x. The constant term and the radial part of the linear term vanish on pairing with Rx. The norm of the second differential on the segment is bounded by a constant times |x|ᵖ⁻³, and Rx supplies one more power of the length. If |h| > |x|/2, bound the two terms separately by

```math
\|R\|\left((|x|+|h|)^{p-1}|x|+|x|^{p-1}|h|\right)
\le C_p\|R\| |h|^p .
```

This proves (18) even in the singular range. Use (18) in (17) and choose

```math
R=b\otimes e-e\otimes b
```

for arbitrary unit b. The surviving integral is the component in direction b of the vector on the left of (16). Taking its supremum proves (16). ∎

Now M is locally absolutely continuous. The function defining the moment is continuously differentiable, homogeneous of degree p and has differential bounded by a constant times the (p−1)-st power of the length. The ordinary chain rule on almost every time line, Hölder and Fubini give

```math
M'=\int |u|^{p-1}
\big(w+(p-1)(\theta\cdot w)\theta\big).
\tag{19}
```

At a point where θ = e, the vector in parentheses in (19) is the sum of the vector in parentheses in (16) and p times the scalar product of θ with w times e. For general unit θ the error in this identity has length at most a constant times |θ−e||w|, since the expressions are uniformly Lipschitz in θ for unit w. Using the choice of e from Section 3, we obtain

```math
|M'-pN'e|\le C\Psi+C\int |u|^{p-1}|\theta-e||w|.
\tag{20}
```

No derivative of e has been taken. This is essential when the projection is small.

On the set |w| > |u| the last integrand is bounded by a constant times the integrand defining Ψ. On the complementary set, ignoring common zeros, it is the product

```math
\big(|u|^{p/2}|\theta-e|\big)
\big(|u|^{(p-2)/2}|w|\big).
```

The first factor is controlled in square mean by (15) and the second by Ψ. Thus

```math
|M'-pN'e|\le C\big(\Psi+\delta^{\gamma/2}\sqrt{\Psi}\big).
\tag{21}
```

A bound by the square root of Ψ alone would leave a gap on an infinite time interval. The additional positive power of the deficit is what closes the argument.

# 5. Integration and convergence

For any s in a fixed positive-time tail, the two inequalities (9) combine to give

```math
\begin{aligned}
\int_s^\infty \delta^{\gamma/2}\sqrt{\Psi}\,dr
&\le C\left(\int_s^\infty\delta\,dr\right)^{1/2}
\left(\int_s^\infty\delta^{\gamma-1}(-\delta')\,dr\right)^{1/2}\\
&\le C\left(\int_s^\infty\delta\,dr\right)^{1/2}
\frac{\delta(s)^{\gamma/2}}{\sqrt{\gamma}} .
\end{aligned}
\tag{22}
```

For the second integral work up to the first zero of the deficit and take a monotone limit. Thereafter the deficit vanishes identically and so does Ψ almost everywhere. This justifies (22) also for γ < 1.

**Proof of Theorem 1.** The absolute integrability of N′, (9), (21) and (22) show that M has finite variation on the tail. In particular it has a limit. By (12) the Sobolev difference of u and φa tends to zero, and

```math
\left|M-|a|^{p-1}a\right|\le
C(\|u\|_p+|a|)^{p-1}\|u-\phi a\|_p\longrightarrow0.
\tag{23}
```

The power map on the left is a homeomorphism of the target. Thus a has one limit a∞. Returning to (12) proves (3). The limit of the quantity in (4) is λ times the p-th power of the length of a∞, which proves the remaining assertions. ∎

**Proof of Proposition 2.** It remains to estimate the direction in the nonzero case. For all sufficiently large times both M and a are bounded away from zero. Put b = M/|M|. By (23) and (12),

```math
|b-e|\le C\delta^{1/q}.
```

The derivative of the normalization is orthogonal projection off b divided by the length of M. Applying it to (21) removes the component of the scalar mass term parallel to b and gives

```math
|b'|\le C\left(|N'|\delta^{1/q}+\Psi+
\delta^{\gamma/2}\sqrt{\Psi}\right).
```

Since γ/2 ≤ 1/q, monotonicity of δ, the tail integrability in Lemma 3 and (22) bound the length from s to infinity by a constant times the γ/2 power of δ(s). The limiting direction is e∞. The distance from e to e∞ has the same bound. By the reverse triangle inequality, the error in replacing |a| by the Lebesgue norm of u is at most the Lebesgue error in (12). A triangle inequality in the Sobolev norm now gives the same bound for the left side of (6). Finally a decreasing integrable function δ satisfies

```math
\delta(s)\le\frac{2}{s}\int_{s/2}^s\delta(r)\,dr
```

for sufficiently large s. This proves (6). ∎

**Scope.** The proof is independent of uniqueness for the evolution and applies to each weak solution separately. It does not assume a bound away from zero for the pointwise magnitude of the solution. On a disconnected smooth open set with finitely many components the same convergence statement holds with a separate limiting vector for each component attaining the least first eigenvalue. A component of larger first eigenvalue decays to zero in the common scaling by applying the result with its own rate.

# References

1. Ryan Hynd. [Compactness methods for doubly nonlinear parabolic systems](https://doi.org/10.1090/tran/6828). Transactions of the American Mathematical Society 369 (2017), 5031–5068. See (1.8), Theorem 1.3 and Section 5. [Author copy](https://bpb-us-w2.wpmucdn.com/web.sas.upenn.edu/dist/6/47/files/2017/10/TAMSCompactness-1g9c4rx.pdf).

2. Ryan Hynd, Bernd Kawohl and Peter Lindqvist. [On the uniqueness of eigenfunctions for the vectorial p-Laplacian](https://doi.org/10.1007/s00013-023-01920-8). Archiv der Mathematik 121 (2023), 745–755.

3. Walter Allegretto and Yin Xi Huang. A Picone’s identity for the p-Laplacian and applications. Nonlinear Analysis 32 (1998), 819–830. The identity in Section 3 is the corresponding remainder calculation with a vector-valued test.

4. Ryan Hynd and Erik Lindgren. [Large time behavior of solutions of Trudinger's equation](https://arxiv.org/abs/1702.01630). Journal of Differential Equations 274 (2021), 188–230. A related scalar evolution.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
