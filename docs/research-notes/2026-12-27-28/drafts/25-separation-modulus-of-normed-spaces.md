# The separation modulus of normed spaces via Dirichlet energy and Gaussian contractions

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We show that the squared separation modulus of a finite-dimensional normed space is comparable to the largest first Dirichlet eigenvalue obtained by using the second moment of a probability measure on its unit ball as the coefficient matrix. We give an equivalent characterization by Gaussian contractions and compute the modulus of every unconditional sum from the moduli of its summands. For spaces with enough symmetries we obtain the square root of the dimension times the volume ratio of the dual, up to universal constants. The main construction turns a positive average Jacobian into a density with controlled directional Fisher information. It corrects one direction at a time using independent Gaussian inputs, without a lower bound on the Jacobian at individual points.

# 1. Main statements

Let X be a nonzero real normed space of finite dimension n with closed unit ball K. Write sep(X) for the least constant σ, understood as an infimum, with the following property. At every scale Δ > 0 one can choose a random partition into sets of diameter at most Δ for which

```math
 \Pr\{x,y\text{ lie in different cells}\}
 \le \sigma\,\frac{\|x-y\|_X}{\Delta}
 \qquad (x,y\in X).
```

It suffices to work at one scale by dilation. All comparison constants below are absolute.

**Theorem 1.** If the only linear maps commuting with every surjective linear isometry of X are scalar multiples of the identity, then

```math
 \operatorname{sep}(X)\asymp\sqrt n\,\operatorname{vr}(X^*).
```

Here the volume ratio of a body is the nth root of the ratio of its volume to the volume of a largest inscribed ellipsoid. This is the estimate in Naor’s Conjecture 6 [1]. Our proof also gives a two-sided characterization without symmetry assumptions.

Choose any Euclidean coordinates. For a positive semidefinite matrix Q define

```math
 \lambda(K,Q)=\inf_{\substack{f\in C_c^\infty(\operatorname{int}K)\\ \int f^2=1}}
 \int\langle Q\nabla f,\nabla f\rangle,
 \qquad
 \mathcal Q_K=\operatorname{conv}\{vv^{\mathsf T}:v\in K\}.
```

We use the same variational definition for singular Q. For positive definite Q this is the first Dirichlet eigenvalue of the corresponding constant-coefficient operator. Integrals use Lebesgue measure unless specified.

**Theorem 2.** For every X,

```math
 \operatorname{sep}(X)^2\asymp
 \sup_{Q\in\mathcal Q_K}\lambda(K,Q).
```

There is also a Gaussian characterization. Let R(K) be the infimum of the Euclidean outer radii of TK over invertible linear maps T for which there is a smooth map S from Euclidean space into TK satisfying

```math
 0\preceq DS(g)\preceq I\quad\text{for all }g,\qquad
 \mathbb E\,DS(G)\succeq \tfrac12 I,
 \qquad G\sim N(0,I).
```

The inequalities require a symmetric derivative. Then sep(X) is comparable to R(K). One can use any fixed threshold strictly between zero and one in place of one half, with constants depending only on the threshold.

**Theorem 3.** Let E be an absolute norm on m coordinates, meaning that its value is unchanged by independent sign changes. For nonzero finite-dimensional spaces Xᵢ write sᵢ = sep(Xᵢ) and give their direct sum the norm obtained by applying E to the vector of component norms. Then

```math
 \operatorname{sep}\left(\bigoplus\nolimits_E X_i\right)
 \asymp
 \inf_{\substack{r_i>0\\\|r\|_E\le1}}\ 
 \sup_{\|a\|_E\le1}
 \left(\sum_{i=1}^m\frac{s_i^2 a_i^2}{r_i^2}\right)^{1/2}.
```

In particular, for the usual sum norms, including p = ∞,

```math
 \operatorname{sep}\left(\bigoplus\nolimits_p X_i\right)
 \asymp \left(\sum_i s_i^{\min\{p,2\}}\right)^{1/\min\{p,2\}}.
```

The constants are uniform in p, the number of summands and their dimensions.

**Relation to other results.** Naor [1] develops the connection with isoperimetry. Gunes and Naor [2] use Dirichlet eigenvalues to obtain sharp estimates for unitarily invariant matrix spaces. Su, Sun and Xiong [3] announce a solution of the closely related isomorphic reverse isoperimetry conjecture. Their announced conclusion concerns the isoperimetric quotient of bodies after a volume-preserving change of position. We give a direct proof of the separation estimate and the variational and sum formulas. We make no priority claim relative to [3].

The two directions of Theorem 2 use different facts about smoothing. Three independent translations turn directional variation into Fisher information. In the reverse construction we add infinitely many small random vectors in a convex body. The correction still needed at each stage depends only on the earlier vectors. This order of conditioning is what permits Gaussian integration by parts.

# 2. From partitions to directional derivatives

Write V(K) for the infimum over smooth probability densities p compactly supported in the interior of K of

```math
 \sup_{v\in K}\int |\partial_v p|.
```

Write D(K) for the infimum over real functions f of norm one in L², smooth and compactly supported in the same interior, of

```math
 \sup_{v\in K}\|\partial_v f\|_2.
```

One can equivalently take functions in the Sobolev space with zero boundary values for D(K), by density. We prove

```math
 \operatorname{sep}(X)\asymp V(K)\asymp D(K). \tag{1}
```

**From a density to a partition.** Take a Poisson process of triples (z,u,t) with intensity dz du dt on Euclidean space times two positive half-lines. A point x chooses the first triple in time with u < p(x − z). The acceptance rate is one. Almost surely all points are covered. Indeed one may take a ball on which p exceeds a positive constant and a countable family of smaller balls covering space. For each smaller ball of sufficiently small fixed radius there is a positive rate of triples accepted throughout that ball. On compact sets only finitely many potentially relevant triples occur in each bounded time interval, since p is bounded with compact support. This also gives a simultaneous first choice with distinct times.

Equal choices give cells of diameter at most two. Among triples accepted by at least one of x and y, those accepted by exactly one have relative rate

```math
 \frac{\int |p(x-z)-p(y-z)|\,dz}
      {\int \max\{p(x-z),p(y-z)\}\,dz}
 \le \|x-y\|_X\sup_{v\in K}\|\partial_v p\|_1.
```

This bounds the separation probability, giving sep(X) ≤ 2V(K).

**From a partition to a density.** Use a partition of diameter at most one with constant σ. Restrict it to a finite grid W of mesh 1/j in the box [−j,j]ⁿ. In each nonempty restricted cell C choose its lexicographically first point z(C). Form the probability measure

```math
 \nu_j=\mathbb E\frac1{|W|}\sum_C\sum_{x\in C}\delta_{x-z(C)}.
```

It is supported in K. For a grid translation h, compare the measure and its translate in total variation norm, with the norm of two disjoint probability laws equal to two. Within each translated cell, the difference is bounded by the number of points of the symmetric difference of C and C + h. Terms with both points inside W count twice the separated pairs. Hence

```math
 \|\tau_h\nu_j-\nu_j\|_{\rm TV}
 \le 2\sigma\|h\|_X+\frac{|W\triangle(W+h)|}{|W|}.
```

Take a weakly convergent subsequence, approximate any fixed translation by grid translations and use lower semicontinuity of the norm. The boundary term vanishes. Convolve the limiting law with a smooth probability density supported in the interior of K. Taking difference quotients yields directional variation at most 2σ for unit directions. Shrinking by a factor of two gives V(K) ≤ 4σ. The use of grids avoids a measurability assumption on the volumes of individual random cells.

**From variation to quadratic energy.** The bound V(K) ≤ 2D(K) follows by applying Cauchy–Schwarz to the derivative of f². For the converse we use the following one-dimensional smoothing argument, related to the convolution bounds in [4].

If p is a smooth compactly supported probability density on the line, the layer-cake representation writes its law as a mixture of uniform laws on intervals. At level t put weight ℓ dt on each component interval of length ℓ of the set where p > t. Thus, by the one-dimensional coarea formula, the random length L of an interval in this mixture satisfies

```math
 \mathbb E\frac1L=\frac12\int|p'|.
```

For three independent uniform variables on intervals of lengths a ≤ b ≤ c, the density q of their sum satisfies

```math
 \|q''\|_\infty\le\frac4{abc},\qquad
 |q'|^2\le 2\|q''\|_\infty q.
```

The first estimate follows by differentiating the two shorter interval densities once each as measures. The second follows from nonnegativity and Taylor’s inequality with a Lipschitz derivative, taking the step opposite to the derivative. The support has length at most 3c, so the Fisher information is at most 24/(ab). For unordered lengths use the sum of the three reciprocal pair products. The functional

```math
 I_v(p)=\int_{\{p>0\}}\frac{|\partial_v p|^2}{p}
```

is convex under mixing densities by Cauchy–Schwarz. In one dimension this proves that the Fisher information of the sum of three independent variables is bounded by an absolute constant times the sum of pair products of their density variations.

For a smooth density p in Euclidean space take three independent copies and condition separately on their projections perpendicular to a fixed unit vector v. The conditional laws on the lines are independent. The expectation of the variation of one conditional density equals the integral of the absolute directional derivative of p, by cancellation of the normalizing marginal. Projecting the sum onto its perpendicular coordinate and averaging the line densities there can only decrease Fisher information by convexity. Equivalently, one can integrate first over the first two projected coordinates with their sum with the third held fixed. Thus, by independence and then homogeneity for arbitrary v,

```math
 I_v(p*p*p)\le C\left(\int |\partial_v p|\right)^2. \tag{2}
```

The square root of the convolution has unit L² norm and squared directional energy one quarter of this information. The square-root step also follows by using the smooth approximation √(q + ε) − √ε and passing to the Sobolev limit. The convolution is supported inside 3K. Shrink it by a factor of three and approximate in the Sobolev norm. This proves D(K) ≤ C V(K) and finishes (1).

# 3. A single ground state for all directions

Set

```math
 L=\sup_{Q\in\mathcal Q_K}\lambda(K,Q).
```

Then L ≤ D(K)² by testing all the forms on the same function. To obtain a function with energy at most 2L in every unit direction, fix a positive definite matrix Q₀ in the convex set of admissible matrices. For instance, average rank-one matrices from a basis contained in K. Maximize the first eigenvalue over

```math
 \mathcal C=\{(Q_0+A)/2:A\in\mathcal Q_K\}.
```

A maximum exists since the infimum of linear functions is upper semicontinuous. At a maximizer B, let f be the positive L²-normalized first Dirichlet eigenfunction. Its eigenvalue is simple by connectedness. For every matrix C in the same set the right derivative of the first eigenvalue along the segment from B to C is

```math
 \int\langle(C-B)\nabla f,\nabla f\rangle .
```

For clarity, testing at the segment parameter t with f gives the upper derivative bound. Testing at zero with the positive normalized minimizer at t gives the reverse bound. Those minimizers converge in the Sobolev norm to f by uniform ellipticity, compactness in L², uniqueness and convergence of their B-energies.

The derivative is nonpositive by maximality. Taking C to be the average of Q₀ and the rank-one matrix in direction v gives

```math
 \int|\partial_v f|^2\le 2\lambda(K,B)\le2L
 \qquad(v\in K).
```

This proves the spectral assertion of Theorem 2 by (1). After an invertible linear change reducing B to the identity, the Brascamp–Lieb theorem [5] shows that f is log-concave. Extend f by zero outside K. In particular we have a log-concave probability density f² on K with

```math
 I_v(f^2)\le 8L\qquad(v\in K). \tag{3}
```

# 4. Gaussian contractions and correction of a direction

**Lemma 4.** Suppose a smooth map S into a convex body J has symmetric derivative between zero and the identity, with expectation at least δI under the standard Gaussian law, where 0 < δ < 1. There is a probability measure ν supported in J such that for every smooth compactly supported test function φ and every Euclidean vector v,

```math
 \left|\int\partial_v\phi\,d\nu\right|\le C_\delta |v|\,\|\phi\|_\infty .
```

In fact the right side can be replaced by the same constant times the L² norm of φ under ν.

**Proof.** Take independent standard Gaussians G₁, G₂, … in the ambient space. Write Aⱼ = DS(Gⱼ). Fix a number q strictly between the square root of 1 − δ and 1, and put

```math
 a_j=(1-q)q^{j-1},\qquad
 Y=\sum_{j\ge1}a_j S(G_j).
```

The law ν of Y is supported in J by convexity. For an arbitrary v define the residual vectors

```math
 v_0=v,\qquad v_j=(I-A_j)v_{j-1}.
```

The inequality (I − Aⱼ)² ≤ I − Aⱼ and independence give

```math
 \mathbb E|v_j|^2\le(1-\delta)^j |v|^2.
```

No individual matrix has to be invertible. The sum of the first j corrected parts equals v − vⱼ. The part corrected at stage j is Aⱼvⱼ₋₁, and vⱼ₋₁ is independent of Gⱼ. Gaussian integration by parts at that stage gives

```math
 \mathbb E\,\langle\nabla\phi(Y),A_jv_{j-1}\rangle
 =\mathbb E\left[\phi(Y)\frac{\langle G_j,v_{j-1}\rangle}{a_j}\right].
```

The random coefficients on the right before multiplication by φ are orthogonal martingale differences. Their sum converges in L² since

```math
 \sum_{j\ge1}\frac{\mathbb E|v_{j-1}|^2}{a_j^2}
 \le \frac{|v|^2}{(1-q)^2}
       \sum_{j\ge1}\left(\frac{1-\delta}{q^2}\right)^{j-1}.
```

Sum the identities, use the residual estimate on the left and apply Cauchy–Schwarz on the right. ∎

If J = TK, the pullback of ν to K has distributional derivative in each direction v bounded in variation by a constant times |Tv|. As in §2 we may smooth and shrink by two. We have proved

```math
 \operatorname{sep}(X)\le C_\delta\max_{v\in K}|Tv|. \tag{4}
```

**Producing contractions from a noisy observation.** Let Z have a compactly supported log-concave density on a convex body J. Let G be an independent standard Gaussian and let Y = Z + G have density p. Define

```math
 m(y)=\mathbb E[Z\mid Y=y],\qquad
 S(g)=\mathbb E_Z m(Z+g).
```

The latter average uses the original law of Z at a fixed g. Differentiating the Gaussian convolution and the quotient defining the conditional expectation gives

```math
 m(y)=y+\nabla\log p(y),\qquad
 Dm(y)=\operatorname{Cov}(Z\mid Y=y)=I+\nabla^2\log p(y).
```

The covariance is positive semidefinite. Log-concavity of p by Prékopa’s theorem gives the upper bound I. Thus S is smooth with values in J and derivatives between zero and the identity. Moreover,

```math
 \mathbb E DS(G)
 =\mathbb E\operatorname{Cov}(Z\mid Y)
 =I-\int(\nabla\log p)(\nabla\log p)^{\mathsf T}p . \tag{5}
```

For the last equality integrate the Hessian against p. All integrals are finite by compact support of the input and Gaussian decay of the output.

To finish Theorem 2, let U have density f² from §3 and let M be its Fisher information matrix, so its quadratic form at v is the left side of (3). This matrix is positive definite, since a nonzero compactly supported density cannot have zero distributional derivative along a nonzero direction. Take

```math
 T=\sqrt 2\,M^{1/2},\qquad Z=TU.
```

The Fisher matrix of Z is I/2 by the change of variables. Adding independent Gaussian noise cannot increase it, since the score of the convolution is the conditional mean of the score of the input given the sum. This follows also by Cauchy–Schwarz in the convolution, valid for the weak derivatives here. By (5), S satisfies the required lower bound with threshold one half. By (3),

```math
 \sup_{v\in K}|Tv|\le4\sqrt L.
```

A scalar rescaling of T before adding the noise handles any fixed threshold less than one. Together with (4) this proves the Gaussian characterization. ∎

# 5. The volume-ratio formula

Put K in the position where its minimum-volume circumscribed ellipsoid is the Euclidean unit ball. Every linear isometry then acts orthogonally by uniqueness of the ellipsoid. The Euclidean outer radius is exactly one. Put

```math
 b=|K|^{1/n},\qquad J=b^{-1}K.
```

Here bars on a body denote volume. The uniform probability on J has mean zero and covariance a scalar multiple of the identity, since the covariance commutes with all the isometries. The slicing theorem of Klartag and Lehec [6] gives

```math
 |J|=1,\qquad Z\sim\operatorname{Unif}(J),\qquad
 \operatorname{Cov}Z=L_J^2 I,\qquad L_J\le C_0
```

for a universal constant C₀.

We use the observation Y = Z + G from §4. The expected conditional covariance in (5) is a scalar matrix αI, again by symmetry. To bound α from below write h for differential entropy with natural logarithms. By independence, the chain rule and the maximum entropy property of the Gaussian,

```math
 \begin{aligned}
 h(Z\mid Y)&=h(Z)+h(G)-h(Y)\\
 &\ge -\frac n2\log(1+C_0^2).
 \end{aligned}
```

On the other hand, condition on Y, use the Gaussian bound for a fixed trace of the covariance and apply Jensen’s inequality to the logarithm. This gives

```math
 h(Z\mid Y)\le\frac n2\log(2\pi e\,\alpha).
```

Consequently α is at least the reciprocal of 2πe(1 + C₀²). Lemma 4 and (4) with T equal to multiplication by 1/b give the desired upper bound C/b.

For the lower bound take a contact point v in K of Euclidean norm one. Averaging the matrices from its orbit over the compact isometry group gives a scalar matrix of trace one. Thus I/n belongs to the set of admissible second moments. By Theorem 2 and the Faber–Krahn inequality,

```math
 \operatorname{sep}(X)^2\ \gtrsim\
 \frac{\lambda(K,I)}n
 \ \ge\ \frac{\lambda(R B_2^n,I)}n
 \ \gtrsim\ \frac1{b^2},
 \qquad
 R=\frac{b}{|B_2^n|^{1/n}}\asymp b\sqrt n .
```

Indeed the first eigenvalue of the ball is at least n²/(4R²), by integrating the divergence of x times the squared test function and applying Cauchy–Schwarz.

Finally the Euclidean unit ball is the maximum-volume ellipsoid in the polar body by duality. The Blaschke–Santaló and Bourgain–Milman volume product bounds give

```math
 |K|^{1/n}|K^\circ|^{1/n}\asymp |B_2^n|^{2/n}\asymp n^{-1},
 \qquad
 \sqrt n\,\operatorname{vr}(X^*)=
 \frac{\sqrt n\,|K^\circ|^{1/n}}{|B_2^n|^{1/n}}\asymp b^{-1}.
```

This proves Theorem 1. ∎

The argument gives a spectral consequence in the same position. The ground state used for (3) has the sum of its coordinate energies equal to n times its average energy over the contact orbit. Thus its total energy is at most a constant times n/b². Together with the ball comparison,

```math
 \lambda(K,I)\asymp n\,|K|^{-2/n}.
```

# 6. Unconditional sums

We prove Theorem 3. Denote the unit balls of the summands by Kᵢ. For the upper bound, in each summand take a real smooth test function with unit L² norm and directional energy norm at most a constant times sᵢ in unit directions, as supplied by (1). Scale the ith function to rᵢKᵢ, preserving its L² norm, then take the product. The support lies in the interior of the sum ball, because the norm E is monotone on nonnegative vectors and the supports are compactly inside the component balls.

The different component derivatives of the product are pairwise orthogonal in L². Indeed each cross integral contains the integral of a function times its directional derivative, which vanishes. Thus a vector with component norms aᵢ contributes squared energy at most

```math
 C\sum_i s_i^2 a_i^2/r_i^2 .
```

Taking the indicated supremum and infimum proves the upper bound.

For the lower bound let f be a smooth test function for D(K) with unit L² norm. Take a random vector W of density f² and put

```math
 r_i=\mathbb E\|W_i\|_{X_i},\qquad
 M_i=\max_{v\in K_i}\|\partial_v f\|_2 ,
```

where v is supported in its own component. Each rᵢ is positive, and the vector r has E-norm at most one by convexity. We claim

```math
 s_i\le C r_i M_i . \tag{6}
```

To verify this, let p be the marginal density of Wᵢ and write r and M for the two scalar parameters of that component. By integrating the derivative of f² over the other coordinates and using Cauchy–Schwarz,

```math
 \|\partial_v p\|_1\le 2M \qquad(v\in K_i).
```

Choose a norm-one linear functional and a unit vector at which it equals one. The density of the scalar projection has total variation of its derivative at most 2M, by projecting in this direction. At least half its mass lies in the interval [−2r,2r]. Its supremum is at least 1/(8r), and the integral of the absolute derivative is at least twice the supremum. Hence rM is bounded below by an absolute positive constant.

Multiply p by a cutoff equal to one on 2rKᵢ, decreasing linearly in the component norm to zero at radius 4r. At least half the mass remains. After normalization the variation in any unit direction is at most 4M + 1/r, hence at most a constant times M. The derivative bound holds weakly for this Lipschitz cutoff. Scale back by a factor 1/(5r) and smooth within the remaining margin. Equation (1) proves (6).

Now take directions achieving all the component maxima and multiply them by aᵢ and independent signs. Every resulting vector is in the sum ball if the E-norm of a is at most one. Averaging the squared energies over the signs cancels all cross terms. Therefore

```math
 \sup_{v\in K}\|\partial_v f\|_2^2
 \ \ge\ \sum_i a_i^2 M_i^2
 \ \gtrsim\ \sum_i \frac{a_i^2 s_i^2}{r_i^2}.
```

This proves the reverse inequality. For p ≤ 2 the inner supremum in Theorem 3 is the largest of sᵢ/rᵢ, minimized by taking r proportional to s. For 2 < p < ∞ the supremum is the norm of the ratios with exponent 2p/(p − 2). Hölder’s inequality gives the Euclidean norm of s as a lower bound, with equality when the pth powers of the radii are proportional to the squares of sᵢ. The case p = ∞ follows by taking all radii equal to one. ∎

# 7. When the isometries are hidden

The position of the symmetries matters for algorithms. The positive oracle result in [2] uses a specified coordinate structure. We record a contrasting consequence of Theorem 1 for an oracle that only evaluates a norm in arbitrary Euclidean coordinates.

**Corollary 5.** For any fixed approximation factor A ≥ 1, a randomized algorithm guaranteed to estimate sep(X) within a factor A with probability at least two thirds for every n-dimensional X with enough symmetries requires exponentially many norm queries in the worst case, for all sufficiently large n. The same lower bound holds with additional access to the dual norm. The exponent can depend on A.

**Proof.** Compare the Euclidean unit ball with the random body

```math
 K_U=\operatorname{conv}\bigl(B_2^n\cup\{\pm R Ue_i:1\le i\le n\}\bigr)
```

where U is Haar orthogonal and R > 1 is a fixed large number. The signed permutations of the hidden frame act by isometries, so the commutant is scalar. The minimum circumscribed ellipsoid is the Euclidean ball of radius R. Moreover,

```math
 \left(\frac{|K_U|}{|B_2^n|}\right)^{1/n}
 \le\int_{S^{n-1}}h_{K_U}(\theta)\,d\sigma(\theta)
 \le 1+C R\sqrt{\frac{\log(2n)}n}.
```

Here σ is spherical probability and h denotes the support function. The first bound is Urysohn’s inequality, obtained by averaging rotations in the Brunn–Minkowski inequality. The second follows by a union bound on the spherical coordinate tails. Thus for fixed R and sufficiently large n the volume radius relative to the Euclidean ball is between one and two. By the proof of Theorem 1 the separation modulus is comparable to R√n, whereas that of the Euclidean ball is comparable to √n. Choose R so the two factor-A answer intervals are disjoint.

At a fixed unit vector θ both oracle answers coincide with their Euclidean values whenever

```math
 \max_i|\langle Ue_i,\theta\rangle|\le 1/R .
```

Indeed the support function there equals one, which also prevents any radial extension beyond the unit sphere in that direction. The exceptional probability is at most 2n exp(−c n/R²) by spherical concentration. Fix the algorithm’s random tape and follow its queries on the Euclidean oracle. Until the first discrepancy the same queries occur for the hidden frame. A union bound over the Euclidean transcript thus bounds the discrepancy probability, even for adaptive queries. Averaging over the tape, successful estimation on both inputs requires discrepancy probability at least one third. This gives the lower bound. ∎

# References

1. Assaf Naor. [Extension, Separation and Isomorphic Reverse Isoperimetry](https://doi.org/10.4171/MEMS/11). Memoirs of the European Mathematical Society 11 (2024). See Conjecture 6 and Remark 41.

2. Mustafa Alper Gunes and Assaf Naor. [The separation modulus of unitarily invariant matrix norms](https://arxiv.org/abs/2508.03853). Preprint, 2025.

3. Mengwei Su, Qiang Sun and Ge Xiong. [A complete solution to the Naor isomorphic reverse isoperimetry conjecture](https://arxiv.org/abs/2611.16898). Preprint, 2026.

4. Sergey G. Bobkov, Gennadiy P. Chistyakov and Friedrich Götze. [Fisher information and the central limit theorem](https://arxiv.org/abs/1204.6650). Probability Theory and Related Fields 159 (2014), 1–59.

5. Herm Jan Brascamp and Elliott H. Lieb. On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation. Journal of Functional Analysis 22 (1976), 366–389.

6. Bo’az Klartag and Joseph Lehec. [Affirmative resolution of Bourgain’s slicing problem using Guan’s bound](https://arxiv.org/abs/2412.15044). Geometric and Functional Analysis 35 (2025), 1147–1168.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proofs and wrote the manuscript.
