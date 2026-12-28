# When is a Lipschitz-free space over a Banach space complemented in its bidual?

**Wentao Li and Codex (OpenAI) · 27 December 2026**

For a real Banach space X we determine the least norm of a projection from the bidual of its Lipschitz-free space onto the canonical copy of the space. It is the supremum of the relative projection constants of finite-dimensional pairs V ⊂ W ⊂ X. In particular, the free space is complemented in its bidual if and only if X is isomorphic to a Hilbert space. This gives a negative answer for ℓ₁ and a norm-one projection for ℓ₂.

# 1. The projection constant

For a Banach space X with distinguished point zero, denote by Lip₀(X) the space of real Lipschitz functions vanishing at zero with the Lipschitz norm. The closed linear span of point evaluations in its dual is the Lipschitz-free space ℱ(X). We identify ℱ(X)∗ with Lip₀(X) and regard ℱ(X) as a subspace of Lip₀(X)∗ by its canonical embedding. Write

```math
 \lambda(V,W)=\inf\{\|P\|: P:W\to V\text{ linear},\
                                      P|_V=I_V\}
```

with value infinity if there is no bounded projection. Put

```math
 \Lambda(X)=\sup\{\lambda(V,W): V\subseteq W\subseteq X,\
                                      \dim W<\infty\}.
```

**Theorem 1.** For every real Banach space X,

```math
 \boxed{\lambda\big(\mathcal F(X),\mathcal F(X)^{**}\big)
                =\Lambda(X).}
```

When this number is finite the infimum on the left is attained.

**Corollary 2.** The free space ℱ(X) is complemented in its bidual if and only if X is isomorphic to a Hilbert space. In particular ℱ(ℓ₁) is not complemented in its bidual, while ℱ(ℓ₂) admits a projection of norm one from its bidual.

The two cases address questions of Godefroy, Lancien and Zizler [1, Problem 16] and Cúth, Kalenda and Kaplický [2, Question 1.6], respectively. In finite dimensions the upper bound is due to Braga, Gartland, Lancien, Motakis, Pernecká and Schlumprecht [4], extending the approach of [2]. The theorem proves the reverse inequality and treats arbitrary dimension. A norm-one projection may fail to split the norm additively. The impossibility of that stronger property in dimension at least two is proved in [3].

## 1.1. How the two inequalities work

For the lower bound, directions tangent to a finite-dimensional subspace V can be differentiated in the free space after averaging over V. Directions transverse to V initially give elements only of the bidual. A projection would bring both kinds of directions back into the free space. We represent the resulting operator on smooth gradients by vector measures on pairs of points. Its part on the diagonal fixes every tangent direction. Testing on functions vanishing in the limit while retaining their normal derivative on V forces this same part to take values in V. This produces an ordinary projection with no loss of norm.

For the upper bound, we represent a bidual element on smooth cylindrical functions by a vector measure. Two choices of representing measure may disagree, and mass may escape beyond the original Banach space. We first show that restriction to the original space respects the ambiguity. Next we project vector measures onto those whose action on gradients is represented by an element of the free space. That class is stable under scalar multiplication by bounded measurable functions. This stability permits a projection with precisely the finite-dimensional bound. Every ambiguity of representation then belongs to the range of that projection and acts as zero.

# 2. Recovering a projection onto a finite-dimensional subspace

We begin with a lemma in finite dimensions. If a function is used as a test on a free space, its value at zero is implicitly subtracted.

**Lemma 3.** Let W and E be finite-dimensional normed spaces, V a nonzero subspace of W and J a linear map from W to E injective on V. Write A for a compact ball of positive radius in V and m for normalized Lebesgue measure on A. Suppose

```math
 S:L_1(A,m;W)\longrightarrow \mathcal F(E)
```

is bounded and satisfies, for every v in V, every continuous scalar a on A and every smooth compactly supported f on E,

```math
 \langle S(av),f\rangle
      =\int_A a(x)\,df(Jx)[Jv]\,dm(x).
```

Then there is a linear map D from W to J(V) with norm at most ‖S‖ and Dv = Jv for all v in V.

**Proof.** Fix w in W. The map df ↦ (a ↦ ⟨S(aw),f⟩) is a bounded map from the subspace of smooth compactly supported gradients in C₀(E;E*) to L∞(m). Its norm is at most ‖S‖ ‖w‖ since the Lipschitz constant of f equals the sup norm of df. On simple functions of x with values in this gradient subspace apply this map on each piece and integrate over that piece. The resulting scalar functional has norm at most ‖S‖ ‖w‖ for the L₁(A,C₀(E;E*)) norm. Extend it by Hahn–Banach and restrict to C₀(A × E;E*). Since m is a probability measure, vector-valued Riesz representation gives an E-valued measure satisfying

```math
 \|\sigma_w\|_{\mathrm{var}}\le\|S\|\,\|w\|,\qquad
 \langle S(aw),f\rangle=\int_{A\times E}a(x)\,df(y)[d\sigma_w(x,y)] .
```

The measure need not be selected linearly in w. Define

```math
 \Gamma=\{(x,Jx):x\in A\},\qquad D w=\sigma_w(\Gamma).
```

We verify that this definition is independent of the extension. Fix a linear functional ξ on E and choose a smooth compactly supported scalar cutoff χ equal to one near zero. Test the measure against the derivative in y of

```math
 f_{x,r}(y)=\xi(y-Jx)\,\chi((y-Jx)/r).
```

For each fixed r this field is uniformly approximable by finite sums of fields a(x) df(y) of the indicated kind. Indeed the map from x into the gradient space is continuous in the uniform norm and one can use a finite partition of unity on A. The derivatives are bounded uniformly in r and converge pointwise as r decreases to zero to ξ on Γ and zero off Γ. Their integrals therefore determine ξ(Dw). This proves uniqueness, and linearity follows by applying uniqueness to linear combinations of representing measures. The variation bound gives the asserted norm estimate. For w in V we can use the measure on Γ with constant vector density Jw relative to m, giving Dw = Jw.

It remains to show that Dw belongs to J(V). Write L = J(V). Choose a linear functional ξ vanishing on L and a linear projection Q on E with kernel L. For any smooth compactly supported scalar h on E take

```math
 f_r(y)=h(y)\,\xi(y)\,\chi(Qy/r).
```

These functions tend pointwise to zero and have uniformly bounded Lipschitz constants for 0 < r ≤ 1. Indeed ξ(y) = ξ(Qy), so the factor 1/r from differentiating the cutoff is canceled on its support. Their differentials converge pointwise to h(y)ξ on L and zero elsewhere.

Every element of ℱ(E) sends a pointwise null, uniformly Lipschitz sequence to zero. This follows first for evaluations and then by norm density. Consequently, for all a and h as above,

```math
 0=\lim_{r\downarrow0}\langle S(aw),f_r\rangle
   =\int_{A\times L}a(x)h(y)\,\xi(d\sigma_w(x,y)).
```

Product tests determine finite measures on A × L. Thus the scalar measure obtained by applying ξ to the representing measure vanishes on every Borel subset of A × L. In particular ξ(Dw) = 0. This holds for every functional annihilating L, proving the lemma. ∎

## 2.1. Proof of the lower bound

Assume there is a projection Π from ℱ(X)∗∗ onto ℱ(X) of norm C. Fix finite-dimensional V ⊂ W ⊂ X with V nonzero. Use the ball and measure of Lemma 3.

We first construct a contraction

```math
 B:L_1(A,m;W)\longrightarrow \mathcal F(X)^{**}.
```

Restrict f in Lip₀(X) to W, mollify there with a smooth approximate identity at scale 1/j and denote the result by fⱼ. Fix a free ultrafilter on the positive integers and set

```math
 \langle B u,f\rangle
  =\lim_{j,\mathcal U}\int_A df_j(x)[u(x)]\,dm(x).
```

This definition is bilinear in u and f and the asserted bound follows from the Lipschitz estimate for convolution.

If u = av with v in V, then Bu already lies in ℱ(X). To see this first take a to be smooth and compactly supported in the relative interior of A. Integration by parts in direction v and uniform convergence of the mollifications give

```math
 \langle B(av),f\rangle=-\int_A f(x)\partial_v a(x)\,dm(x).
```

This functional belongs to the free space by integration of point evaluations over the compact set. Approximation in L₁ proves the assertion for all a. In particular Π leaves B(av) unchanged.

For 0 < ε < 1 choose finitely many norm-one functionals on X that norm W within a factor 1−ε, by compactness of the unit sphere in W and Hahn–Banach. Let J₀ be their joint map from X into E = ℓ∞ of this finite index set, and put J = J₀ restricted to W. Thus

```math
 (1-\varepsilon)\|w\|\le\|Jw\|\le\|w\| .
```

The induced map on free spaces sends δₓ to the evaluation at J₀x and is contractive. Compose it with ΠB to obtain S as in Lemma 3. Its tangent identity follows by testing B(av) against f ∘ J₀. The restriction to W is smooth and the mollified derivatives converge uniformly on A. Lemma 3 gives D, and composing D with the inverse of J on J(V) gives a projection of W onto V of norm at most C/(1−ε). Let ε decrease to zero and take the supremum over the pairs. We have proved Λ(X) ≤ C.

# 3. When the local constant is finite

We include this step to specify the finite-dimensional form of the complemented subspace argument of Lindenstrauss and Tzafriri [5]. If X is isomorphic to a Hilbert space, conjugating orthogonal projections gives Λ(X) finite. Conversely, suppose Λ(X) = C < ∞ and X is infinite-dimensional.

Every finite-dimensional V in X admits a projection from X of norm at most C. Indeed for each finite-dimensional W containing V choose a projection of W onto V of norm at most C, using attainment in finite dimensions. Take a pointwise subnet limit along these increasing domains, using compactness of bounded closed balls in V. Equivalently one may take an ultralimit containing every final segment of the directed set of domains.

Fix V of dimension n and such a projection P. By Dvoretzky's theorem the kernel of P contains a subspace H with an isomorphism J from Euclidean n-space onto H satisfying ‖J‖ ≤ 1 and ‖J⁻¹‖ ≤ 2. Let d be the Banach–Mazur distance from V to Euclidean n-space. Choose an isomorphism T from V to Euclidean n-space with both norms ‖T‖ and ‖T⁻¹‖ equal to √d, using finite-dimensional attainment and rescaling.

In V + H project onto the graph of JT with norm at most C. The projection has the form

```math
 x+Jy\longmapsto (I+JT)(Ax+By),\qquad A+BT=I_V .
```

Applying P and I−P to the two restrictions gives

```math
 \|B\|\le C^2,\qquad \|TA\|\le2(1+C)C .
```

Thus the identity of V factors through the Hilbert direct sum of two Euclidean n-spaces by

```math
 x\longmapsto (TAx,Tx/\sqrt d)
      \longmapsto T^{-1}(TAx)+\sqrt d\,B(Tx/\sqrt d).
```

The product of the two operator norms is at most C₁(C)√d. Restricting to the n-dimensional image of the first map shows d ≤ C₁(C)√d. This bounds all these distances uniformly. Taking a pointwise ultralimit of the resulting uniformly equivalent inner products on the finite-dimensional subspaces gives an equivalent Hilbert norm on X.

This proves the needed criterion. In particular ℓ₁ fails it, since the norm of a sum of n signed unit coordinate vectors is n in ℓ₁, whereas the expected squared Hilbert norm under any fixed isomorphic embedding would be O(n).

# 4. Vector measures that act as free-space elements

We now assume Λ(X) = C < ∞. The case of the zero space is immediate. By Section 3, X admits an equivalent Hilbert norm, written |·|. We continue to measure every operator and projection in the original Banach norm. The auxiliary Hilbert norm will only be used for compactness and smooth cutoffs.

A test function is a smooth compactly supported function of finitely many linear coordinates, that is,

```math
 f(x)=\phi(\ell_1(x),\ldots,\ell_d(x)),\qquad
 \ell_i\in X^*,\quad \phi\in C_c^\infty(\mathbb R^d).
```

Such functions are bounded, though their supports in X can be unbounded. Write ⟨u,f⟩ for the pairing with f−f(0).

**Lemma 4.** Test functions norm ℱ(X). More explicitly,

```math
 \|u\|=\sup\{|\langle u,f\rangle|:
                 f\text{ a test function},\ \|df\|_\infty\le1\}.
```

**Proof.** On a finite set containing zero choose one norm-one functional attaining the norm of each nonzero pairwise difference. Together they map X contractively into a finite-dimensional ℓ∞ space and preserve all distances in the finite set. Any normalized 1-Lipschitz data on this set therefore extend to a 1-Lipschitz function on the finite-dimensional target. We may prescribe value zero outside a sufficiently large ball at the same time, since the data are bounded. Convolve with an approximate identity and pull back. The test functions so obtained are 1-Lipschitz and recover the given data in the limit after normalization. This proves the formula on finite sums of evaluations and then on their closed span. ∎

Let ℳ be the Banach space of X-valued measures of finite variation on the norm Borel sets of X whose variations are Radon. Let 𝒟 consist of those measures σ for which there exists u in ℱ(X) with

```math
 \langle u,f\rangle=\int_X df(x)[d\sigma(x)]
 \qquad\text{for every test function }f.
```

Write Rσ = u. Lemma 4 gives uniqueness and ‖Rσ‖ ≤ ‖σ‖ᵥₐᵣ, so 𝒟 is closed in variation norm and R is a contraction on it.

**Lemma 5.** If σ belongs to 𝒟 and b is bounded Borel measurable on X, then bσ belongs to 𝒟.

**Proof.** First take b(x) = h(x)χ(|x|/r), where h is a test function or the constant one, r > 0, and χ is a smooth cutoff on the nonnegative half-line, equal to one near zero and zero outside [0,2]. We claim that for every test f, with f₀ = f−f(0),

```math
 \int_X b\,df[d\sigma]
 =\langle R\sigma,b f_0\rangle-\int_X f_0\,db[d\sigma].
```

To justify the product rule with this noncylindrical b, replace x inside the cutoff by its orthogonal projection onto a finite-dimensional Hilbert subspace containing the representing vectors of all the coordinates of h and f. The product of the resulting multiplier with f₀ is a test function, by compact support in this finite-dimensional subspace. The multipliers and their derivatives are uniformly bounded for fixed r and h.

Increase the subspaces so as to approximate the identity on a separable closed subspace carrying the variation of σ and all evaluations in a countable sequence of finite sums approximating Rσ. Such a separable subspace exists by the Radon property. The scalar functions converge pointwise there with uniform Lipschitz bounds, and their differentials converge in dual norm there. This proves the formula by dominated convergence and approximation of Rσ.

Multiplication by b is bounded on Lip₀(X) because b is Lipschitz with bounded support. Its adjoint preserves the free space, as seen on point evaluations. The second term on the right is integration of f₀ against a finite signed measure supported on a bounded set, hence also comes from the free space. Indeed the evaluation map has bounded norm on that set and separable range up to a null set. This proves the assertion for the specified multipliers.

Let r tend to infinity to obtain it for h alone by variation convergence. Finally the linear span of test functions and constants is a separating algebra. Its bounded measurable closure gives all scalar multipliers up to null sets for the variation of σ, by the monotone class theorem on its separable support. More explicitly, on that support the linear coordinates generate the Borel sets, and smooth compactly supported functions of each coordinate generate the coordinate sigma algebra. Bounded pointwise convergence gives convergence in L₁ of the variation. Closedness of 𝒟 finishes the proof. ∎

# 5. Projecting the vector measures

**Lemma 6.** There is a bounded linear projection Q from ℳ onto 𝒟 of norm at most C.

**Proof.** First fix a finite positive Radon measure m on X. Within L₁(m;X) put

```math
 \mathcal D_m=\{u:u\,m\in\mathcal D\}.
```

This is a closed linear subspace stable under bounded measurable multipliers by Lemma 5. We construct a projection onto it without having to choose projections measurably on a family of varying subspaces.

Let Hₘ = L₂(m;X), which is reflexive. The subspace 𝒟ₘ ∩ Hₘ is closed in Hₘ. Given finitely many vectors u₁,…,uₛ in this subspace, at each x take the span of their values. It admits a projection of norm at most C from X by Section 3. We approximate these projections by simple choices as follows.

Partition measurably according to a choice of basis among the listed values, using the empty basis for the zero span. The basis test is measurable, since linear independence of a fixed finite tuple is detected by the minimum norm of a linear combination over the Euclidean unit sphere of coefficients. The basis tuples take values in a separable space up to a null set by strong measurability.

For each independent tuple v = (v₁,…,vₗ) choose a projection onto its span, writing it as

```math
 P_v z=\sum_{i=1}^l \alpha_i(z)v_i,\qquad \alpha_i\in X^*.
```

For a nearby tuple w replace vᵢ by wᵢ in this expression and keep the same coefficient functionals. By continuity, in a sufficiently small neighborhood the resulting operator has norm at most C+δ and differs from the identity on the span of w by at most δ in restriction norm. For the latter assertion use the local bound on the coordinate inverse for an independent tuple. A countable subcover on the separable set of tuples and the first applicable choice give a measurable operator acting pointwise on Hₘ. Use zero for the zero span.

Its outputs lie in 𝒟ₘ ∩ Hₘ. Indeed they are, piece by piece, measurable scalar combinations of the uᵢ. Restrict to finitely many pieces and to the set where the coefficients in the chosen formula are bounded. The restricted functions are in the subspace by Lemma 5. Increasing these sets gives convergence in Hₘ by domination by (C+δ)‖z(x)‖ for an input z.

Direct these operators by enlarging the finite list of vectors and decreasing δ to zero. On Hₘ a subnet converges in the weak operator topology, by reflexivity and uniform boundedness. Its limit Qₘ has range in the closed subspace and fixes each member of it. For every z in Hₘ the pointwise bound survives,

```math
 \|(Q_m z)(x)\|\le C\|z(x)\|
 \quad\text{for }m\text{-almost every }x.
```

Indeed for any fixed positive excess over C this constraint defines a convex norm-closed subset of Hₘ, hence a weakly closed one. Let the excess decrease to zero. The projection therefore extends to L₁(m;X) with norm at most C, with range in 𝒟ₘ. It fixes 𝒟ₘ because truncating a member by indicators of bounded norm gives approximants in 𝒟ₘ ∩ Hₘ.

We must coordinate the choices for different measures. Take a maximal pairwise mutually singular family of Radon probability measures on X. Every finite positive Radon measure is a countable sum of parts absolutely continuous with respect to members of this family. Indeed take its absolutely continuous part relative to each member. The nonzero parts are mutually singular, have summable masses and so are countable in number. Any remaining positive part would be singular to every member, contradicting maximality after normalization.

Consequently ℳ is the isometric ℓ₁ sum of the measure spaces u m with u in L₁(m;X) over these fixed probabilities m. Here we use the vector Radon–Nikodym theorem, applicable since X is reflexive. Uniqueness of the absolutely continuous parts makes this decomposition linear. For each individual measure the parts can be obtained by restricting to pairwise disjoint measurable supports of the countably many contributing measures. Lemma 5 and closedness now show that 𝒟 is the corresponding sum of the 𝒟ₘ. The direct sum of the projections just constructed proves the lemma. ∎

# 6. Representing a bidual element without choosing a linear lift

Let Z be the closure of X in the compact product of extended real lines indexed by all continuous linear functionals on X, under the coordinate map x ↦ (ℓ(x)) indexed by ℓ in X∗. We identify X with its image. Closed balls for the auxiliary Hilbert norm are weakly compact, hence closed in Z. Thus X is Borel in Z. Each test function and its X*-valued differential extend continuously to Z, since the corresponding finite-dimensional function and all its first derivatives are compactly supported. Write df also for this extension.

For Φ in ℱ(X)∗∗ define a functional on the linear span of these extended gradients by

```math
 df\longmapsto \langle\Phi,f-f(0)\rangle .
```

It is well-defined and bounded by ‖Φ‖ since for a finite sum of tests the sup norm of the differential on Z equals its sup norm on X, which is precisely the Lipschitz constant. By Hahn–Banach and the vector-valued Riesz representation theorem there is a regular X-valued measure σ on Z with

```math
 \int_Z df[d\sigma]=\langle\Phi,f-f(0)\rangle,\qquad
 \|\sigma\|_{\rm var}\le\|\Phi\|.
```

Here the dual of C(Z;X∗) gives measures with values in X∗∗ = X. To recall the representation, apply scalar Riesz to continuous scalar functions times each fixed linear functional. The resulting scalar measures together define a weakly countably additive X-valued measure. Testing on finitely many disjoint sets with separately chosen norming functionals and approximating by continuous functions on disjoint neighborhoods gives variation at most the functional norm. Finite variation then implies norm countable additivity. The same finite partition approximation with compact subsets gives regularity of the variation. Continuous fields can be approximated uniformly by finite sums of simple tensors.

There are two issues to check before using the restriction of σ to X.

**Lemma 7.** The restriction to X gives a member σₓ of ℳ with no increase in variation. If the measure on Z annihilates all the test gradients, so does σₓ.

**Proof.** On each closed Hilbert ball the variation is a finite Radon measure for the weak topology. Choose an orthonormal basis, possibly uncountable. Only countably many coordinates can have positive integrals of their squares, since the sums over finite families are bounded by the squared radius times the mass. The union of the open sets where any of the other coordinates is nonzero is null. Indeed every compact subset of this union has a finite subcover and the measure is inner regular. Thus on each ball the measure is carried by a separable closed linear subspace. Take the closed span over integer radii. On this separable subspace the weak and norm Borel sigma algebras agree, and the norm topology is Polish. Restriction to it followed by inclusion gives the claimed norm Radon measure on X. We denote it by σₓ regardless of the choice of separable support.

For the second assertion choose a nonincreasing cutoff χ as in Lemma 5 with values in [0,1]. Fix a test f and direct the finite-dimensional Hilbert subspaces L by inclusion, requiring them to contain the representing vectors of its coordinates. Denote the Hilbert orthogonal projection onto L by P with subscript L. For fixed r > 0 let

```math
 c_{L,r}(x)=\chi(|P_L x|/r).
```

Each cutoff and its product with f are test functions. The annihilation assumption gives

```math
 \left|\int_Z c_{L,r}\,df[d\sigma]\right|
  =\left|\int_Z f\,dc_{L,r}[d\sigma]\right|
  \le \frac{C_0}{r}\|f\|_\infty\|\sigma\|_{\rm var},
```

where C₀ is independent of L and r by equivalence of norms.

For fixed r the extended cutoffs form a decreasing net on Z, by density of X. On X their infimum is χ(|x|/r). Off X it is zero. Indeed if all finite-dimensional coordinate lengths at a point of Z were bounded, every coordinate would be finite. The linear relations among the coordinates would persist by passage to the limit, and the bound would give a bounded functional on the Hilbert dual. Its Riesz vector would represent the point in X. An infinite coordinate already gives zero for a subspace containing its representing vector.

Integration of a decreasing net of continuous functions between zero and one against a finite Radon measure on a compact space commutes with the pointwise infimum. To see this, majorize the upper semicontinuous infimum by a continuous function with arbitrarily small excess integral. Every strictly larger continuous majorant eventually dominates the net by compactness and directedness. Apply this fact to the positive and negative parts of the scalar measure df[dσ]. We obtain

```math
 \left|\int_X\chi(|x|/r)\,df[d\sigma_X]\right|
 \le \frac{C_0}{r}\|f\|_\infty\|\sigma\|_{\rm var}.
```

Letting r tend to infinity proves the claim. ∎

## 6.1. End of the proof

For Φ choose any representing measure σ as above and put

```math
 \Pi\Phi=R\,Q\,\sigma_X .
```

If two measures represent the same Φ, their difference annihilates every test gradient. By Lemma 7 the difference of the restrictions lies in 𝒟 with R image zero. Q fixes this difference. Thus the formula for Π is independent of the choice. This argument works for all finite-variation representatives, even without the norm bound, so using sums and scalar multiples of representatives proves linearity. Using a norm-controlled representative gives ‖Π‖ ≤ C.

For an evaluation δₓ one may take the vector measure obtained by pushing x dt on [0,1] forward along the segment t ↦ tx. The fundamental theorem of calculus verifies the representation. Its restriction already lies in 𝒟, so Πδₓ = δₓ. By density Π fixes ℱ(X). This proves the upper bound, attainment, and Theorem 1. ∎

# References

1. G. Godefroy, G. Lancien and V. Zizler, [The non-linear geometry of Banach spaces after Nigel Kalton](https://arxiv.org/abs/1207.2958v1) (2012), Problem 16.

2. M. Cúth, O. F. K. Kalenda and P. Kaplický, [arXiv:1703.08384, version 2](https://arxiv.org/abs/1703.08384v2), Question 1.6.

3. B. M. Braga, C. Gartland, G. Lancien, P. Motakis, E. Pernecká and T. Schlumprecht, [On the L-embeddability of Lipschitz-free spaces in their biduals](https://arxiv.org/abs/2610.08616v1) (2026), p. 2. See also the transcriptions of [the ℓ₁ question](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q4078) and [the ℓ₂ question](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q4079).

4. B. M. Braga, C. Gartland, G. Lancien, E. Pernecká, P. Motakis and T. Schlumprecht, [On complementation and L-embedding of Lipschitz-free spaces in their biduals](https://arxiv.org/abs/2610.18608) (2026), finite-dimensional upper bound.

5. J. Lindenstrauss and L. Tzafriri, *On the complemented subspaces problem*, Israel Journal of Mathematics 9 (1971), 263–269.

6. J. Diestel and J. J. Uhl Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical Society, 1977.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
