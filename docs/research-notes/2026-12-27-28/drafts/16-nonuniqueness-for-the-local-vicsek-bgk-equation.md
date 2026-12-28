# Nonuniqueness of finite-entropy solutions of the local Vicsek–BGK equation

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We construct nonnegative initial data for the local Vicsek–BGK equation on the two-dimensional torus that admit a continuum of distinct mass-preserving mild solutions. The solutions are uniformly bounded in L⁴ᐟ³ of phase space. The datum consists of two narrow radial beams and a diffuse component. On a backward characteristic the impact parameter is conserved. This lets us adjust the radial flux by an Abel inversion without changing the leading density. The resulting tangential linearization has a positive growing mode in logarithmic time. A right inverse on a time half-line allows that mode to persist in the nonlinear equation, with no change to the initial datum.

# 1. Statement and proof strategy

Write dm = dθ/(2π), e = (cos θ, sin θ), and X = (ℝ/ℤ)². We use the full first moment in the alignment law. For a density f put

```math
\begin{aligned}
(\rho,J)&=\int (1,e) f\,dm,\qquad
 M_J(e)=\frac{\exp(J\cdot e)}{\int \exp(J\cdot e')\,dm(e')},\\
 (\partial_t+e\cdot\nabla_x)f&=\rho M_J-f.
\end{aligned}
\tag{1}
```

**Theorem 1.** There are a nonnegative datum f₀ in L⁴ᐟ³(X × S¹) and a time T > 0 for which (1) has uncountably many distinct nonnegative solutions in C([0,T], L¹) with this datum. Each preserves the mass of f₀ and is bounded in L⁴ᐟ³ uniformly in time. For every t in [0,T] the identity

```math
 f(t,x,e)=e^{-t}f_0(x-te,e)+
 \int_0^t e^{-(t-s)}(\rho M_J)(s,x-(t-s)e,e)\,ds
\tag{2}
```

holds in L¹. In particular the solutions have uniformly bounded integrals of f |log f|.

This gives a negative answer to the finite-entropy uniqueness question of Merino-Aceituno, Schmeiser and Winter [1, Remark 2.7] in dimension two, at transport speed one. Our angular normalization multiplies their density by 2π. It leaves mass and first moment unchanged.

The three steps of the proof address distinct obstacles.

1. **Keeping a large density with a small moment.** A radial beam of impact width proportional to the three-halves power of the longitudinal coordinate gives density D/r on the scale r comparable to t. Opposite directions cancel the leading flux. The next term is of order one and grows like (t/r)² towards the center. We adjust it by prescribing the angular profile of an additional diffuse population.

2. **Controlling the center.** At radii comparable to or below the beam width, the flux calculation just described ceases to be accurate. A direct calculation there shows that high concentrations point outwards. This distinction matters because the new velocity law concentrates in a narrow angle. The derivative of that law has small integrated effect throughout the central region, including the very center where the flux vanishes.

3. **Producing distinct solutions.** In the coordinate log t the limiting equation for the moments is a convolution. Its tangential component has an exponentially growing mode. Inverting on the full line with a smaller exponential weight, then restricting to the past, gives a right inverse with a nontrivial kernel. A contraction solves for the nonlinear correction to each of a family of past-decaying modes.

We work first in the plane and periodize at the end. Constants may depend on all the fixed choices in the construction. We write ≲ for an inequality up to such a factor and ≍ for two inequalities.

# 2. Geometry and a prescribed radial profile

Use polar frames n = x/r and n⊥ at r = |x| > 0. A rotationally equivariant triple consists of the density and the radial and tangential components of the moment. All profiles below are measurable and values on null sets are immaterial. In the target frame let θ be the angle of e. At time t and radius r introduce

```math
\begin{aligned}
 q&=r/t,\qquad Q=1/q,\qquad u=(t-s)/t,\qquad v=1-u,\\
 y&=qn-ue,\quad R=|y|,\quad \eta=R/v,\quad a=1/\eta,\\
 E_\theta&=(1,\cos\theta,\sin\theta),\\
 \cos\phi&=(q\cos\theta-u)/R,\qquad
 \sin\phi=q\sin\theta/R .
\end{aligned}
\tag{3}
```

The physical source is (tv,ty), and φ is the velocity angle in its polar frame. In particular sin θ and sin φ have the same sign. We use M(j,w;φ) for the law with radial and tangential parameters j,w in this frame. Unless indicated otherwise integration in (u,θ) means 0 < u < 1 and the full circle with measure du dm.

Fix a large D > 0 to be chosen in Section 7. Take a smooth nonnegative function j of Q on [0,∞), zero on [0,5] and equal to Q² − 1 on [6,∞). Define the ideal gain moments

```math
 G(q)=D\int E_\theta M(j(a),0;\phi)\,\frac{du\,dm}{R}.
\tag{4}
```

The tangential component is zero. The bound on all components uniformly in q is included in Section 5. Write the radial component as B(Q) + P(Q), separating the isotropic law and its correction. Thus

```math
 B(Q)=D\int\cos\theta\,\frac{du\,dm}{R},\qquad
 P(Q)=D\int\cos\theta\, H(a,\phi)\,\frac{du\,dm}{R},
 \quad H(a,\phi)=M(j(a),0;\phi)-1.
```

For later use, for j ≥ 0 and a bounded vector perturbation d one has, with |φ| ≤ π,

```math
\begin{aligned}
 M_{(j,0)+d}(\phi)&\lesssim (1+j)^{1/2}\exp(-c j\phi^2),\\
 |\nabla_J M_{(j,0)+d}(\phi)|+|\nabla_J^2 M_{(j,0)+d}(\phi)|
 &\lesssim \exp(-c j\phi^2).
\end{aligned}
\tag{5}
```

Indeed 1 − cos φ is comparable to φ², the normalizing integral after removal of exp(j) is comparable to (1+j)⁻¹ᐟ², and the first derivative multiplies M by velocity minus its mean. The second uses the tensor square of that difference minus the covariance. Each centered velocity contributes a factor of order (1+j)⁻¹ᐟ² after reducing c. For radial derivatives each centered cosine instead contributes a full factor (1+j)⁻¹. In particular for k = 0,1,2 and a ≥ 6,

```math
 |\partial_a^k M(j(a),0;\phi)|\lesssim a^{1-k}e^{-c a^2\phi^2}.
\tag{6}
```

**Lemma 2.** P vanishes for Q ≤ 1, is continuous and locally Lipschitz from the right at 1, and is continuously differentiable for Q > 1. At infinity it satisfies

```math
 |P(Q)|+Q|P'(Q)|\lesssim Q^{-1}.
\tag{7}
```

**Proof.** When q ≥ 1 the past trajectory stays outside R < v. For q < 1 use symmetry to take 0 < θ < π. Along the ray φ increases from θ, and

```math
 \frac{du}{R}=\frac{d\phi}{\sin\phi},\qquad
 a=\cos\phi+\sin\phi\,\frac{Q-\cos\theta}{\sin\theta}.
```

The integrand for P is zero after the exit a = 0, with H extended by zero for negative a. Exchange θ and φ, then put z = sin θ / sin φ. The two signs of cos θ give

```math
\begin{aligned}
 a_\mp &=\cos\phi+\frac{Q\mp\sqrt{1-z^2\sin^2\phi}}{z},\\
 \frac{\pi P(Q)}D
 &=\int_0^\pi\!\int_0^1 H(a_-,\phi)\,dz\,d\phi\\
 &\quad+\int_{\pi/2}^\pi\!\int_1^{1/\sin\phi}
 [H(a_-,\phi)-H(a_+,\phi)]\,dz\,d\phi .
\end{aligned}
\tag{8}
```

For fixed Q the original integrals are absolutely convergent. In the first term near z = 0 this follows from the angular Gaussian in (6), and in the second the integrand vanishes once z is sufficiently large. For Q in compact subsets of (1,∞), differentiating brings a factor 1/z and (6) again gives integrability. As Q decreases to 1 we have a ≤ 1 + (Q−1)/z because θ ≤ φ. Only z < (Q−1)/4 contributes. Substituting z = (Q−1)w in the first term exhibits a factor Q−1. The argument a₋ is now

```math
 \cos\phi+1/w+
 \frac{(Q-1)w\sin^2\phi}{1+\sqrt{1-(Q-1)^2w^2\sin^2\phi}}.
```

The remaining integral and its derivative are bounded by (6), proving the endpoint assertion.

For Q ≥ 16 compare the first term with H(Q/z,φ). The comparison term integrates to zero by normalization. The two arguments differ by at most 2/z, so (6) gives, after integration in φ, errors O(1/Q) in value and O(1/Q²) in derivative, uniformly for z ≤ 1. In the second term the angular range for fixed z ≥ 1 has length at most C/z. Both arguments are below 5 for z > Q. On the rest, the first two derivatives of H in its first variable on the intervening segment are bounded by C exp(−c(Q/z)²), with an enlarged C on bounded arguments. The bounds for the value difference and its Q derivative therefore integrate to at most

```math
 C\int_1^Q z^{-2-k} e^{-c(Q/z)^2}\,dz
 \lesssim Q^{-1-k},\qquad k=0,1.
```

This proves (7). ∎

# 3. A diffuse population from an Abel inversion

For the free stream use coordinates l = x · e and b = det(x,e). At the initial end of the characteristic those coordinates are l−t and b. An isotropic gain D/|x| has the following exact compensator. At all but the exceptional collinear directions,

```math
 (e\cdot\nabla_x)\big[-D\log(r-l)\big]=D/r.
```

The initial radial moment of −D log(r−l) is D, by integration by parts in θ. Hence the radial moment of its free translate, before damping, is D − B(Q). This identity also shows B is bounded. For Q ≤ 2 the angular mean of the absolute logarithm after removal of log r is uniformly bounded since the translated argument divided by r lies between 1 − cos θ and a fixed constant. For Q > 2 one can instead remove log t, leaving a uniformly bounded remainder.

We want to compensate both P and the beam correction (Q² − 1)₊, computed below. On 0 < q ≤ 1 set

```math
 F(q)=j(1/q)-(q^{-2}-1)-P(1/q).
```

Thus F(1) = 0, F(q) = O(q) and F′ is bounded, by Lemma 2.

**Lemma 3.** There is a real function h with |h(s)| ≲ 1 + |log s| for 0 < s ≤ 1 such that the radial moment of the free translate of h(|b|/r) is F(q) for q ≤ 1 and zero for q ≥ 1.

**Proof.** Denote the unsigned sine at the initial position by s. For q < 1 the initial angle is π−α on the upper semicircle, with s = sin α. The two target angles are γ−α and π−γ−α, with γ = arcsin(s/q), 0 < s < q. Adding their cosine-weighted Jacobians gives

```math
 (\mathcal A h)(q)
 =\frac{2}{\pi}\int_0^q\frac{(2s^2/q^2-1)h(s)}{\sqrt{1-s^2/q^2}}\,ds
 =\frac{2}{\pi}\big[L'(q)-2L(q)/q\big],
\quad
 L(q)=\int_0^q h(s)\sqrt{q^2-s^2}\,ds .
\tag{9}
```

For q > 1 the initial angle φ varies bijectively from 0 to π, with θ = φ − arcsin(Q sin φ). In the product cos θ dθ/dφ the terms odd under φ ↦ π−φ cancel against the symmetric profile. The remaining term is −Q cos(2φ). The result is Q times the value of (9) at 1, which is also the moment there by the one-branch change of variables at q = 1.

To invert (9), prescribe

```math
 L(q)=\frac{\pi}{2}q^2\int_1^q F(v)v^{-2}\,dv,\qquad
 C(q)=L'(q)/q .
```

We have |C(q)| ≲ 1 + |log q| and |q C′(q)| ≲ 1. The desired identity for C is the Abel integral of h,

```math
 C(q)=\int_0^q\frac{h(s)}{\sqrt{q^2-s^2}}\,ds,\qquad
 h(q)=\frac1\pi\frac{d}{dq}
 \left(q\int_0^1\frac{C(q\sqrt z)}{\sqrt{1-z}}\,dz\right).
\tag{10}
```

The second formula defines h and has the asserted bound. To see it gives the first, apply the integral with kernel (y−x)⁻¹ᐟ² to C(√x) on 0 < x < y. For an Abel integral as on the right of the first formula this gives π times the integral of h up to √y, by Fubini and the beta integral. The definition gives precisely this equality, with zero integration constant at y = 0. The Abel operator is injective by applying it twice. The resulting L has the prescribed derivative and vanishes at zero. This proves (9) with value F. ∎

We will use the diffuse initial density

```math
 f_d(x,e)=-D\log(r-l)+h(|b|/r)+C_0(1+|\log|b||).
\tag{11}
```

On a disk of radius below 1/4 it is nonnegative for large C₀. The last term is unchanged along a ray and has zero moment since it is even under e ↦ −e. The diffuse density of the freely translated distribution in the small disk is bounded by C(1 + |log r|), whenever r+t is small. Indeed |b| = r |sin θ| is unchanged, the initial radius is at most r+t, and the positive argument of the first logarithm is at least b²/(2(r+t)). Each term is thus controlled by an integrable angular logarithm and 1 + |log r|.

# 4. The beams and the central region

Choose a nonnegative even smooth compactly supported probability density g on ℝ, strictly positive near zero, with second moment one. Write gₐ(b) = a⁻¹g(b/a) for a > 0 and set

```math
 c_0^2=\frac{2}{3D},\quad
 d(l)=c_0 |l|^{3/2},\quad
 A(l)=e^{-l}(1+3c_0^2|l|),\qquad
 f_p(x,e)=\pi D A(l)g_{d(l)}(b).
\tag{12}
```

Set fₚ to zero at l = 0. Choose a smooth radial cutoff χ equal to one on a disk about zero and zero outside a slightly larger disk of radius r₀ < 1/8, sufficiently small in the estimates below. Our datum is

```math
 f_0=\chi(r)(f_p+f_d).
\tag{13}
```

It is in L⁴ᐟ³. In (l,b) coordinates the integral in b of the four-thirds power of the beam is O(|l|⁻¹ᐟ²), and the remaining singularities are logarithmic.

Write (ρᶠ, Jᶠ, 0) for the free moments including damping. Our approximation is the sum of the free moments and (4),

```math
 Z^0(t,r)=(\rho^0,J^0,0)=(\rho^f,J^f,0)(t,r)+G(r/t).
\tag{14}
```

In this section only boundedness of the radial component of G is used, already proved in Sections 2 and 3. The density component will be bounded in Section 5.

**Lemma 4.** For sufficiently small t use z = r/d(t). The following estimates hold, taking the bound for the density component of G as given.

```math
\begin{aligned}
 |\rho^0(t,r)|&\lesssim (r+d(t))^{-1}+r^{-1/2}
                       &&(r+t\ \text{small}),\\
 J^0(t,r)&=j(t/r)+O\big((r+t)(1+t/r)^4\big)
                       &&(r\ge Ld(t),\ r+t\ \text{small}),\\
 r\rho^0(t,r)&=D+O\big(\sqrt r+(r+t)(1+t/r)^2\big)
                       &&(r\ge Ld(t),\ r+t\ \text{small}).
\end{aligned}
\tag{15}
```

Here L is a sufficiently large fixed number. For r/t sufficiently small, J⁰ is bounded below by a negative constant and

```math
 1+|J^0(t,r)|\asymp
 1+(t/r)^2\min(1,z^3).
\tag{16}
```

For r/t bounded below, J⁰ is bounded. At radii bounded away from zero all the free moments are uniformly bounded, with compact spatial support.

**Proof.** First work where the cutoff is one along all the characteristics. Put p = √(r²−b²), and write H₀(l,b) = A(l)g_{d(l)}(b). The undamped beam moment is exactly

```math
 \frac{D}{2r}\int_{-r}^r
 \big[H_0(p-t,b)-H_0(-p-t,b)\big]\,db .
\tag{17}
```

For the density replace the minus between terms by plus and multiply the integrand by r/p. These formulas follow by using b as variable on the two half-circles distinguished by the sign of cos θ.

Suppose first that r ≥ Ld(t). For sign ε = ±1 write l₀ = εr−t and m = |l₀|. On the support of the corresponding term, |b| ≲ |εp−t|³ᐟ² and |p−r| ≤ b²/r. Thus |b| ≤ r/2 by increasing L and decreasing the disk, and the longitudinal argument is comparable in absolute value to m with the same sign as l₀. Indeed the relative change is at most a constant times (r+t)²/r, uniformly small. The branch m = 0 is exceptional. The beam there can lose an entire term under the angular integration. We exclude the single radius r = t from the estimates, which are essential bounds. Its preimage at the sources in (21) has measure zero by the change of variables in Section 5.

For m > 0 Taylor expansion in the longitudinal argument gives

```math
 \int H_0(\epsilon p-t,b)\,db
 = A(l_0)-\frac{\epsilon}{2r}
       \left.\frac{d}{dl}(c_0^2|l|^3 A(l))\right|_{l=l_0}
    +O(m^5/r^3+m^4/r^2).
\tag{18}
```

For clarity, the expansion is only needed on |b| ≲ m³ᐟ², containing the supports at both endpoints. The first two longitudinal derivatives there are bounded by constants times m⁻⁵ᐟ² and m⁻⁷ᐟ² on the intervening segment. Integrating b⁴ times these bounds gives O(m⁵) and O(m⁴), respectively. The two errors in (18) result from p−r + b²/(2r) = O(b⁴/r³) and the quadratic Taylor remainder. The linear term uses the exact second moment in (12).

Subtracting the expansions and multiplying by D exp(−t)/(2r) gives

```math
 J_p^f=-D+\frac{3Dc_0^2}{2}\big((t/r)^2-1\big)_+
        +O\big((r+t)(1+t/r)^4\big).
\tag{19}
```

Indeed the term 3c₀²|l| in A contributes −3Dc₀² min(1,t/r), while the variance derivative contributes 3Dc₀² t/r outside r = t and (3Dc₀²/2)(1 + t²/r²) inside. For the density the Jacobian factor r/p changes each integral by O(m³/r²). Directly comparing H₀ with its value at l₀ gives a further error O(m²/r) by the first derivative bound. Thus rρᶠₚ = D + O((r+t)(1+t/r)²). Adding (11) and (4) proves the last two estimates of (15) since the damped diffuse radial moment is exp(−t) times D − B(Q) + F(q) for q ≤ 1, with F replaced by zero otherwise. This is the cancellation for which h was chosen.

For r ≤ Ld(t) the density bound follows immediately by comparison with 1/d(t). To check the sign of the moment, expand (17) about −t. Uniformly for 0 < z ≤ L this gives

```math
\begin{aligned}
 J_p^f
 &=\frac{3D}{2t}\,\Phi(z)+O_L(z/\sqrt t),\\
 \Phi(z)&=z\int_{-1}^1\sqrt{1-b'^2}
       \big[g(zb')+zb'g'(zb')\big]\,db'\\
 &=z\int_{-1}^1\frac{b'^2}{\sqrt{1-b'^2}}g(zb')\,db'.
\end{aligned}
\tag{20}
```

Here b′ = b/r. The linear term arises from the derivative of the width at −t. Differentiating A contributes O(z), and the second derivative remainder is O(z r/t²), bounded by the stated error. Integration by parts gives the last line. Since g is positive near zero, Φ(z) ≍ z on this fixed interval, even as z tends to zero. In the complementary region r ≥ Ld(t), r/t small, the error in (19) divided by (t/r)² is O(t³/r²) and can be made small by the choice of L. The bounded diffuse and ideal radial moments therefore give (16) and the lower bound on J⁰. They also show boundedness away from the center in the q coordinate.

The beam density estimate for r ≥ Ld(t) follows from the support calculation or the density expansion. At physical radii bounded below and t small, the beam term on its support has longitudinal coordinate bounded away from zero by the choice of r₀. The diffuse terms have only an integrable angular logarithm. This finishes the proof. ∎

# 5. The gain map at small times

We now work throughout with essential bounds on t > 0 and q > 0. A bounded triple U(t,q) is a correction to (14), in the local polar frame at each source. Define

```math
\begin{aligned}
 \mathcal F(U)(t,q)
 &= t\int e^{-tu}E_\theta\,\rho\,M(J_r,J_\perp;\phi)\,du\,dm-G(q),\\
 (\rho,J_r,J_\perp)&=Z^0(tv,tR)+U(tv,\eta).
\end{aligned}
\tag{21}
```

Thus U = ℱ(U) is the moment equation. For the limiting linear operator put

```math
 \mathcal K V(t,q)=D\int E_\theta
 \left(\nabla_J M(j(a),0;\phi)\cdot V_J(tv,\eta)\right)
 \frac{du\,dm}{R}.
\tag{22}
```

Here the subscript J on V denotes the last two entries. All angular changes of variables can be made off θ = 0,π. In particular the map (u,θ) ↦ (v,η) is nonsingular almost everywhere for each q > 0. The integrals do not depend on representatives.

**Lemma 5.** G is bounded. For each fixed bound on U and all sufficiently small T the following conclusions hold on 0 < t < T.

- ℱ(U) is bounded uniformly in T.

- With W = ℱ(0), we have

```math
 \sup_{q\ge t^{1/200}} |W(t,q)|\lesssim t^{1/300}.
\tag{23}
```

- The kernel of (22), estimated absolutely and restricted to η ≤ δ, has row mass at most C√δ uniformly in q for small δ. This also holds for the derivative of (21) with respect to its two moment inputs at any bounded correction. The full density derivative in (21) has row mass O(t).

- The difference between two corrections is governed by (22) up to the error in (30) at the end of the proof.

**Proof.** We first estimate the central part η ≤ δ for fixed small δ. Then

```math
 |u-q|\le R\le\delta v,\qquad q<1,\qquad v\asymp 1-q .
\tag{24}
```

Let dₛ = d(tv)/t, Z = R/dₛ and set

```math
 \Lambda=1+\frac{v}{R}\min(1,Z^{3/2}).
```

By (15)–(16), (5) and the lower bound in Lemma 4, in this region

```math
\begin{aligned}
 Rt|\rho| &\lesssim \min(1,Z)+\sqrt{tR},\\
 M &\lesssim \Lambda \exp(-c \Lambda^2\phi^2),\\
 |\nabla_J M| &\lesssim \exp(-c \Lambda^2\phi^2).
\end{aligned}
\tag{25}
```

For the ideal integrals (4) and (22) use Z = ∞ and replace Rt|ρ| by D. All arguments establishing the bound on G use just these ideal estimates. There is thus no dependence on the density estimate in Lemma 4 for this first application.

An elementary inequality used repeatedly is

```math
 \frac{\min(1,Z)+\sqrt{tR}}{\Lambda}\lesssim \sqrt{\eta}.
\tag{26}
```

For Z < 1 bound the first quotient by min(Z,η/√Z), at most η²ᐟ³. For Z ≥ 1 it is at most η. Reflection permits us to estimate 0 < θ < π and double. When φ ≥ π/2 the exponential dominates any inverse power of Λ. Thus both the gain and the moment derivative on this part are bounded by a constant times the integral of √η/R. By (24) and R ≥ |u−q| this is O(√δ).

For φ < π/2 exchange the angles as in (8). Now 0 < θ < φ, and with k = sin θ/sin φ we have

```math
 R=qk,\qquad
 \frac{du\,d\theta}{R}
 =\frac{d\phi\,dk}{\sqrt{1-k^2\sin^2\phi}},\qquad 0<k<1.
\tag{27}
```

At fixed k the values of Z and Λ in the restricted region are comparable to those obtained by replacing v by 1−q, by (24). Denote the latter angular scale by L′. Uniformly in L′ ≥ 1,

```math
 \int_0^{\pi/2}
 \frac{L'e^{-c(L')^2\phi^2}}{\sqrt{1-k^2\sin^2\phi}}\,d\phi
 \lesssim 1+|\log(1-k)|.
\tag{28}
```

Indeed below π/4 the denominator is bounded away from zero. Above π/4 the numerator is bounded, and the denominator dominates a constant times the square root of 1−k + (π/2−φ)². The right hand side is integrable in k. This proves the uniform gain bound on the central part. For a moment derivative one gains the small factor in (26), giving O(√δ). For the density derivative use tR in place of Rt|ρ| in the gain estimate, at cost O(t). One further observation is useful. When q ≥ √δ, the gain on the region in (27) has size O(√δ), since k ≤ δ/q.

Outside the central region the moments in the alignment law are bounded for fixed δ. On η ≥ δ the elementary estimate

```math
 \int_{\eta\ge\delta} R^{-1}\,du\,dm\lesssim 1+|\log\delta|
\tag{29}
```

is uniform in q. To verify it one may use the full integral for q ≥ δ/4. The part u ≤ 2q is bounded after scaling u by q, with an integrable point singularity at u/q = 1, θ = 0. The rest gives the logarithm. For q < δ/4 the restriction excludes u < δ/4. This proves the remaining uniform bounds, including the bound for G. The density derivative on η above a fixed small threshold is O(t) directly.

For a quantitative comparison take δ = t¹ᐟ¹⁰⁰. When q > t⁻¹ᐟ² both the true and ideal gains and moment derivatives are O(√t), using R ≥ q−1, (15) and boundedness away from zero physical radius. Otherwise, on η ≥ δ, the physical sum of time and radius at the source is O(√t), and tR ≥ Ld(tv) for small t. By (15)

```math
\begin{aligned}
 |J^0(tv,tR)-j(a)|&\lesssim t^{1/2}\delta^{-4},\\
 |Rt\rho^0(tv,tR)-D|&\lesssim t^{1/4}\delta^{-2}.
\end{aligned}
```

At the ideal parameter M is O(δ⁻¹). Its first and second derivatives are bounded globally by (5) and rotation. Therefore (29) gives an O(t¹ᐟ⁶) bound for the gain difference at U = 0 on this part, and for the difference of the moment derivatives there at U = 0, including the damping error. Combining with the central estimates for q ≥ √δ proves (23).

For the nonlinear comparison one may use the central estimates on the larger region η ≤ t¹ᐟ²⁰⁰. On the rest use the second derivative bound and (29), absorbing a logarithm into small powers whenever needed. Writing Δ = U₁ − U₂ and using the supremum over all times s < t in the first factor gives

```math
\begin{aligned}
 |(\mathcal F(U_1)-\mathcal F(U_2)-\mathcal K\Delta)(t,q)|
 &\lesssim \|\Delta\|_{s<t}
   \big[t^{1/400}+(1+|\log t|)\,m(t)\big],\\
 m(t)&=\max_i \mathop{\rm ess\,sup}_{s<t,\,p\ge t^{1/200}}
 |U_i(s,p)|.
\end{aligned}
\tag{30}
```

This proves the lemma. ∎

# 6. A right inverse in logarithmic time

Let τ = log t. For a complex number ζ with positive real part define K(ζ) on bounded triples of q by the integral (22) with V(tv,η) replaced by

```math
 v^\zeta h(\eta).
```

The corresponding operator on functions of τ and q with v raised to ζ times h(τ + log v,η) in place of V will be denoted by 𝒦 with superscript ζ. Thus at a real weight α > 0 it is the conjugate of (22) by tᵅ. The operators in this section act on L∞, with complexification when needed.

**Lemma 6.** Outside a countable set of α > 0, I − 𝒦ᵅ has a bounded right inverse on every half-line τ < τ₀, with a bound independent of τ₀.

**Proof.** The issue at q = 0 is that the source radius can become independent of θ in the limit. We factor the operator to remove this issue. Let B₀ be multiplication by

```math
 g_0(q)=\min(q,1)^{1/4}.
```

Divide the kernel of 𝒦ᵅ by g₀(η) to obtain an operator Aᵅ, so 𝒦ᵅ = Aᵅ B₀. The weighted row masses are bounded, since on η ≤ δ the absolute bound in Lemma 5 and a dyadic sum give O(δ¹ᐟ⁴) after division. The same argument applies to the transforms K(ζ). Call the reversed product B₀ Aᵅ the operator Lᵅ, and denote its transform by L(ζ). The row kernel of the reversed product has the form

```math
 (L^\alpha h)(\tau,q)=
 \int_{\mathbb R}\int_0^\infty
 k_\alpha(q,l,p)h(\tau-l,p)\,dp\,dl
\tag{31}
```

with l = −log v ≥ 0, p = η, and a matrix-valued function k. The map from q to this kernel is continuous in L¹(dl dp) and vanishes at both endpoints of (0,∞).

Here are details of that assertion. The factor g₀(q) gives vanishing at zero, and the row bound O(1/q) for q > 2 gives vanishing at infinity. On a compact interval of positive q, the part at small p has uniformly small row mass by the preceding sum. The tails near u = 1 are small uniformly, because on v below ε one can remove a factor εᵅ and use the same absolute bound. After restricting p away from zero and v away from zero the denominator R stays bounded below. The ends u = 0 and sin θ = 0 can then be discarded with arbitrarily small row cost. On each remaining angular half-circle use smooth cutoffs and the change of variables (u,θ) ↦ (l,p), whose absolute Jacobian is

```math
 \frac{qu|\sin\theta|}{v^2 R}.
```

It has a smooth inverse on the interior of each image. This proves the asserted L¹ continuity by approximation.

Consequently L(ζ) is compact on bounded functions, with range in the continuous functions vanishing at both ends. Indeed its rows admit uniform finite-rank approximation by interpolating their values at finitely many q. The dependence on ζ is analytic for Re ζ > 0 by the same estimates with a smaller positive weight. Moreover L(α) tends to zero in norm as α tends to infinity. For this, the rows of k₁ form a compact set in L¹, so their mass near l = 0 is uniformly small, and exp(−(α−1)l) tends uniformly to zero away from there. By the analytic Fredholm theorem [2], the points of noninvertibility of I − L(ζ) form a discrete subset of the right half-plane.

Choose α positive outside the real parts of this discrete set. We spell out the passage from frequency to time because passing to an inverse on the past is essential. On the whole line in τ approximate (31) by a finite-row interpolation P Q with

```math
 (Pz)(\tau,q)=\sum_{i=1}^N p_i(q)z_i(\tau),\qquad
 (Qh)_i(\tau)=\iint k_i(l,p)h(\tau-l,p)\,dl\,dp .
```

Here the kᵢ are sampled rows, and the pᵢ are bounded coefficient functions. Vector indices can be included in the finite index. The remainder E has absolute row mass less than 1/2 uniformly in q. Products of such integral operators have row mass bounded by the product of the bounds, by Fubini. Thus S = (I−E)⁻¹ is the identity plus a convergent series of integral operators. The finite matrix Q S P is convolution by L¹ kernels, since the leftmost factor Q already has integrable rows. At each real frequency ξ its multiplier is the product of the corresponding transformed operators. The matrix I − Q S P there is invertible, since I − L(α + iξ) is invertible and

```math
 I-L^\alpha=(I-E)(I-SPQ).
```

The equivalence uses the elementary identity for inversion of I − AB via I − BA. The determinant is the unit plus the Fourier transform of an L¹ function and has no real zero. Wiener's theorem for the unitized convolution algebra of ℝ [3], followed by the adjugate formula, now gives an inverse for I − Q S P on the full time line. Reversing the factorization inverts I − Lᵅ, and

```math
 (I-\mathcal K^\alpha)^{-1}
 =I+A^\alpha(I-L^\alpha)^{-1}B_0 .
\tag{32}
```

For real data take the real part of the output. Extend a forcing on the half-line by zero on its right, apply (32), and restrict the result to the half-line. Since (22) samples only earlier times, this is a right inverse with a uniform bound. No causality of the full inverse has been assumed. ∎

# 7. Growth of a tangential mode

**Lemma 7.** For D sufficiently large there are a real λ > 1 and a nonzero bounded triple H depending only on q, with just a tangential entry, such that K(λ)H = H.

**Proof.** Reflection in the radial axis makes the tangential component invariant under K(λ). Its scalar operator has the nonnegative kernel

```math
 (K_\perp(\lambda)h)(q)=
 D\int v^\lambda \sin\theta\sin\phi\,M(j(a),0;\phi)
 h(\eta)\,\frac{du\,dm}{R}.
\tag{33}
```

Here the mean tangential velocity under the law in (33) vanishes. Both sines have the same sign by (3).

Consider I = [1/4,1/2]. For q in its lower half, take cos θ near zero. For q in its upper half take cos θ near 3/4. Since

```math
 \eta=q+u(q-\cos\theta)+O(u^2)
```

uniformly for q in I, there are fixed angular intervals and a fixed delay interval [ε,2ε] with ε > 0 small on which η stays in I in the corresponding cases. The sines are bounded away from zero there, v is close to one and j(1/η) = 0. Thus K⊥(1) applied to the indicator of I dominates cD times that indicator with an absolute c > 0. Iteration gives spectral radius at least cD. This choice does not depend on beam width since the target profile j was fixed before choosing D.

For λ ≥ 1 the nonzero spectra of K⊥(λ) and the tangential block of L(λ) coincide by the factorization in Section 6. The latter is positive and compact. Its spectral radius varies continuously with λ by norm continuity and the spectral theory of compact operators. More explicitly, upper semicontinuity follows from the spectral radius formula, and each nonzero isolated eigenvalue persists in any sufficiently small surrounding disk by continuity of the Riesz projection. The radius tends to zero at infinity by Lemma 6. Choose D with cD > 1. At an intermediate λ > 1 the radius is one. The positive compact operator theorem [4] gives a real nonnegative eigenvector at eigenvalue one. Applying the first factor of K(λ) = A(λ)B₀ to this vector gives a bounded nonzero eigenvector of K(λ), because the reversed product fixes it. ∎

# 8. Nonlinear solutions with a common datum

Take D as in Lemma 7 and let W = ℱ(0) as in Lemma 5. The uniform bound on W does not by itself imply smallness near q = 0. We instead use

```math
 \|\mathcal F(W)(t,\cdot)-W(t,\cdot)\|_\infty\lesssim t^{1/400}.
\tag{34}
```

Indeed apply (30) with W and 0. On p ≥ t¹ᐟ²⁰⁰ and s < t use (23) at time s. On the complementary part the linear operator (22) has absolute row mass O(t¹ᐟ⁴⁰⁰). These estimates give (34), absorbing the logarithm into the difference of exponents.

Choose 0 < α < 1/400 as in Lemma 6. On 0 < t < T seek U = W + tᵅ V, viewing V as a bounded function of τ = log t and q. Define

```math
 \mathcal N(V)=t^{-\alpha}
   \big[\mathcal F(W+t^\alpha V)-W\big]-\mathcal K^\alpha V.
\tag{35}
```

On the closed unit ball of L∞, (34) gives a bound for the norm of 𝒩(0) of order T raised to the power 1/400 − α. By (30) a Lipschitz constant of 𝒩 on this ball is bounded by

```math
 C\sup_{0<t<T}
 \left[t^{1/400}+(1+|\log t|)(t^{1/300}+t^\alpha)\right].
```

Both bounds tend to zero. In this estimate Δ at earlier times is bounded by tᵅ times the norm of the difference of the V inputs, exactly canceling the outside weight.

Let S be the real right inverse from Lemma 6 with endpoint log T, and normalize H from Lemma 7 to have norm one. The function

```math
 h_T(t,q)=(t/T)^{\lambda-\alpha}H(q)
```

has norm one on the half-line and is in the kernel of I − 𝒦ᵅ. For every real parameter c in [−1/2,1/2], solve

```math
 V=c h_T+S\mathcal N(V).
\tag{36}
```

For a common sufficiently small T the right hand side maps the unit ball into itself and is a contraction. Applying I − 𝒦ᵅ to its fixed point proves U = ℱ(U). If two parameters produced the same V, subtraction of (36) would force them to agree. This gives uncountably many distinct moment triples on the plane.

# 9. Positivity, entropy and periodization

For any one of these triples the physical moments are Z⁰ + U, with the radial and tangential components rotated back to the frame at x. All three entries are bounded outside any disk around the origin. In the exterior |x| > r₀+t the free term vanishes and every earlier source lies in the corresponding exterior. There the density satisfies a homogeneous equation with bounded angular law, so its essential supremum in that region is bounded by a constant times the integral of the earlier suprema. Gronwall gives zero. The moment equation then gives zero first moment there as well.

Define f by the right hand side of (2) with these moments. Since |ρ| + |J| ≲ 1 + 1/r on the bounded support, (5) and normalization give

```math
 \int|\rho M_J|^{4/3}\,dm
 \lesssim |\rho|^{4/3}(1+|J|)^{1/6}
 \lesssim 1+r^{-3/2}.
```

This is integrable in two dimensions uniformly in time. The translation group is strongly continuous on L⁴ᐟ³ and the integral in (2) is a Bochner integral. Thus f is continuous in that space, hence also in L¹ on the common bounded support. Its moments are exactly the prescribed ones almost everywhere by (21), so we may use the moments of f in (2) for every t.

Even though we allowed signed corrections, the negative part has L¹ norm bounded by the time integral of the L¹ norms of the negative part of ρ, since M is nonnegative and normalized. These are in turn bounded by the norms of the negative part of f. Gronwall yields f ≥ 0. Integrating (2) in phase space gives constant mass by the scalar integral equation. The four-thirds bound and finite measure of the support give the asserted absolute entropy bound.

Finally decrease T so that r₀ + T < 1/4. Integer translates of the solutions have disjoint spatial supports at each time, and their sum satisfies the same local collision law. Periodization gives solutions on X with the periodization of the one datum (13). Distinct moment triples give distinct densities in phase space. This proves Theorem 1. ∎

**Probability normalization.** The construction can also have initial mass exactly one. After fixing D, shrink the support of χ until the mass in (13) is less than one, by absolute continuity of its integral. Supply the remaining mass by bounded smooth nonnegative data supported in a distant disk. These admit a bounded solution for short time by the contraction principle applied to (2) in a bounded ball of L∞, since the gain is Lipschitz there. The iteration preserves positivity and propagates support at speed at most one. For small T the two supports remain disjoint, so their sum is again a solution with the same multiplicity.

# References

1. S. Merino-Aceituno, C. Schmeiser and R. Winter. [Stability of equilibria of the spatially inhomogeneous Vicsek-BGK equation across a bifurcation](https://doi.org/10.1137/24M1715908). *SIAM Journal on Mathematical Analysis* **57** (2025), 6017–6038. See equations (1.1)–(1.2), Theorem 2.6 and Remark 2.7.

2. T. Kato. *Perturbation Theory for Linear Operators*. Second edition, Springer, 1976. Chapter VII, analytic families and the analytic Fredholm alternative.

3. W. Rudin. *Fourier Analysis on Groups*. Interscience, 1962. Chapter 1, convolution algebras and the Wiener theorem.

4. H. H. Schaefer. *Banach Lattices and Positive Operators*. Springer, 1974. Chapter V, spectral theory of positive operators.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the construction and proof and wrote the manuscript.
