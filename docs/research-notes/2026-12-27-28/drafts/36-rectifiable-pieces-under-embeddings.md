# Rectifiable pieces and embeddings of Lipschitz-free spaces

**Wentao Li and Codex (OpenAI) · 27 December 2026**

Suppose a complete metric space X contains a bi-Lipschitz copy of a set of positive volume in ℝⁿ. If the Lipschitz-free space of X embeds linearly and isomorphically into that of Y, some compact subset of Y carries a nonzero measure with n independent Alberti representations. In particular, when Y has σ-finite n-dimensional Hausdorff measure, it must contain an n-dimensional rectifiable piece of positive measure. We prove this by localizing an operator on Lipschitz functions to pairs of points approaching the same point of a compact set. The local part is continuous on bounded pointwise convergent sequences. That continuity turns the absence of independent curve directions into a rank bound.

# 1. Rectifiable pieces as an isomorphic invariant

For a pointed metric space M let ℱ(M) be the closed span of point evaluations in the dual of Lip₀(M), the real Lipschitz functions vanishing at the distinguished point, with the Lipschitz norm. By an embedding between Banach spaces we mean a bounded linear operator which is bounded below. All metric spaces in the statements below are complete.

A metric space is purely n-unrectifiable if its intersection with each Lipschitz image of a subset of ℝⁿ has zero n-dimensional Hausdorff measure. Equivalently, it contains no bi-Lipschitz copy of a compact subset of ℝⁿ of positive volume. The equivalence uses the bi-Lipschitz decomposition theorem of Kirchheim [1]. One first extends the map to the closure of its domain by completeness and passes to a bounded piece.

**Theorem 1.** Let n ≥ 1 be an integer. Suppose ℱ(X) embeds into ℱ(Y) and X is not purely n-unrectifiable. Then some compact subset of Y carries a nonzero finite Borel measure with n independent Alberti representations. In particular,

1. Y has Hausdorff dimension at least n.

2. If Y has σ-finite n-dimensional Hausdorff measure, then Y is not purely n-unrectifiable.

Consequently, among complete metric spaces with σ-finite n-dimensional Hausdorff measure, pure n-unrectifiability is an isomorphic invariant of the Lipschitz-free space.

For example, a compact subset of ℝⁿ of positive volume and a compact null subset have nonisomorphic free spaces. More precisely, the first free space cannot embed into the second. The positive-volume set can have empty interior. Taking Y to be a lower-dimensional Euclidean space recovers the [Euclidean embedding obstruction](34-linear-embeddings-detect-dimension.md), which also has a short proof using ordinary gradients on the target. Taking n = 2 and Y to be the union of the horizontal lines at integer heights recovers [Kania and Kąkol’s October 2026 answer](https://arxiv.org/abs/2610.36194) to the question of Aliaga and Medina [8].

## 1.1. Geometric inputs

An Alberti representation expresses a measure by integrating measures absolutely continuous with respect to length along Lipschitz curve fragments. A fragment is a Lipschitz map on a compact subset of an interval. Independence of n representations means that under a common Lipschitz map to a finite-dimensional Euclidean space, the n families have nonzero velocities in n independent cones. Any choice of a nonzero direction in each of these cones gives linearly independent vectors.

We use the following results.

- **Weak tangent fields.** Suppose ν is a finite Borel measure on a compact metric space K and no positive-measure restriction to a compact set has n independent Alberti representations. For each Lipschitz F from K to ℝⁿ there is a Borel set S of full ν-measure and a Borel assignment of hyperplanes W(y) on S such that, along every Lipschitz curve fragment γ in K,

```math
 (F\circ\gamma)'(t)\in W(\gamma(t))
 \quad\text{for almost every } t\in\gamma^{-1}(S).
```

This is the weak tangent field formulation of Bate's decomposition [2, Lemmas 2.8–2.9 and Theorem 2.11], as given in [3, section on curve fragments and Alberti representations]. For n = 1 use the zero subspace. Interval lengths are immaterial by rescaling.

- **Absolute continuity and rectifiability.** A finite measure with n independent Alberti representations is absolutely continuous with respect to n-dimensional Hausdorff measure. Indeed one can restrict to countably many narrower cone families and project the directions to ℝⁿ preserving independence. In ℝⁿ use the absolute continuity theorem of De Philippis and Rindler [4, Corollary 1.12]. A Hausdorff-null set has a null image under every such projection. To see the countable reduction, split each family by a countable cover of small cones, disintegrate the resulting submeasures relative to their sum, and restrict to pieces where a fixed choice of submeasures has positive densities in all n families. The projection can be chosen from a countable dense family because independence is open on sufficiently small closed cones of directions.

If the ambient Hausdorff measure is σ-finite, restrict further to a positive-measure Borel set of finite Hausdorff measure where the two measures are equivalent. Independent representations pass to this restriction and to the equivalent Hausdorff measure by multiplying the represented measures by the Radon–Nikodym derivative. Bate and Weigt [5] imply that this set is n-rectifiable. In particular it contains a positive-measure bi-Lipschitz piece by [1].

- **Tightness in free spaces.** A weakly precompact set in ℱ(Y) can be approximated uniformly, to any given norm error, by elements of ℱ(K) for a single compact subset K of Y, by Aliaga, Noûs, Petitjean and Procházka [6, Theorem 2.3]. We always include the base point in K.

Thus it suffices to prove the claim about Alberti representations. In the proof, the weak tangent field controls a derivative on K constructed from the given operator. We cannot apply the field directly to an arbitrary limit of difference quotients on pairs in Y. Such pairs might approach K from entirely unrelated directions. Section 3 supplies the required continuity and locality.

# 2. Oscillations on a set of positive volume

Inclusions induce isometries of free spaces by real Lipschitz extension. A bi-Lipschitz map induces a linear isomorphism onto the free space of its image, and a change of base point simply translates the evaluations. It therefore suffices to start with a compact set A in ℝⁿ of positive Lebesgue measure and an embedding

```math
 T:\mathcal F(A)\longrightarrow\mathcal F(Y).
```

Write P = T* and apply P to unnormalized functions by first subtracting their value at the base point.

For f Lipschitz on A define ∇f almost everywhere on A using any Lipschitz extension to ℝⁿ. This is independent of extension. A Lipschitz function vanishing on A has zero gradient at almost every point of A, by differentiability and the density theorem. The resulting map is linear, with ‖∇f‖∞ ≤ Lip(f).

**Observation 2.** If uniformly Lipschitz functions on A converge pointwise to zero, their gradients converge weak-star to zero in L∞(A).

**Proof.** Extend with the same Lipschitz bounds to a fixed ball containing A in its interior. Each subsequence has a further subsequence converging uniformly on the closed ball. The limit vanishes on A. Distributional convergence of the gradients and the uniform bound give weak-star convergence on the ball, hence on A by extending integrable test functions by zero. ∎

For a unit vector θ and a positive integer k, put

```math
 v_k(\theta)(f)=\int_A\cos(k\theta\cdot x)\,\theta\cdot\nabla f(x)\,dx .
```

This belongs to ℱ(A). Indeed integrating an ambient gradient against an L₁ vector field defines an element of ℱ(ℝⁿ), by approximation by smooth compactly supported fields and integration by parts. For the field used here the functional annihilates all functions vanishing on A. The annihilator characterization of the closed span of evaluations places the element in ℱ(A).

The norms are at most |A|, and testing on sin(kθ·x)/k gives a lower bound tending to |A|/2, uniformly in θ by the Riemann–Lebesgue lemma. In the same way vₖ(θ) tend weakly to zero uniformly in θ. For fixed k the dependence on θ is norm continuous. Thus their union over k and θ is weakly precompact. For some c > 0 and all sufficiently large k,

```math
 \|Tv_k(\theta)\|\ge c
 \qquad\text{for every unit }\theta .
```

Use tightness to choose a compact K in Y containing its base point with

```math
 \operatorname{dist}\big(Tv_k(\theta),\mathcal F(K)\big)<c/100
 \quad\text{for all }k,\theta .
```

This order of choices is important. The rank obstruction will provide a direction θ after K has been fixed.

We will also use a consequence of commuting derivatives. For every sequence of uniformly Lipschitz Uₖ on A, any fixed r perpendicular to θ and any scalar a in L₁(A),

```math
 \int_A a(x)\cos(k\theta\cdot x)\,r\cdot\nabla U_k(x)\,dx
 \longrightarrow 0 .
```

Indeed extend Uₖ to ℝⁿ with unchanged bounds. For a smooth compactly supported test h on ℝⁿ, testing the equality of mixed derivatives in directions r and θ against h sin(kθ·x) bounds the absolute integral with h in place of a by 2|r| Lip(Uₖ) ‖∇h‖₁/k. Approximate the zero extension of a in L₁.

# 3. The part of an operator supported over a compact diagonal

Let B denote the algebra of bounded Lipschitz functions on Y. For each f in B consider on the set of ordered pairs p ≠ q in Y the three functions

```math
 f(p),\quad f(q),\quad
 \Delta f(p,q)=\frac{f(p)-f(q)}{d(p,q)} .
```

Take the closure Z of the simultaneous coordinate map into the product of the closed bounded intervals given by the individual sup bounds. This is compact Hausdorff. Denote the two endpoint maps by p and q, with values in the compactification of Y defined by all the value coordinates. These coordinates recover the original topology of Y, for example by truncated distances. The slope coordinates extend continuously to Z, and all algebraic identities on pairs persist there, including

```math
 \Delta(fg)=f(p)\Delta g+g(q)\Delta f .
```

Let Z₀ denote the closed subset where both endpoints are the same point y of K.

**Lemma 3.** There are a finite positive regular measure β on A × Z and a bounded measurable vector b with values in ℝⁿ such that for f in B,

```math
 \int_A a(x)\cdot\nabla Pf(x)\,dx
   =\int_{A\times Z}a(x)\cdot b(x,z)\,\Delta f(z)\,d\beta(x,z).
```

The A marginal of β is bounded by a constant times dx. The formula holds for all integrable vector tests a.

**Proof.** The subspace of C(Z) consisting of slope functions Δf has norm Lip(f). On this subspace the assignment Δf ↦ ∂ᵢPf is well-defined and bounded into L∞(A). Apply it to simple functions of x with values in the subspace, then integrate the result. Its absolute value is at most ‖T‖ times the L₁(A,C(Z)) norm. Extend by Hahn–Banach, restrict to C(A × Z), and apply Riesz representation. Continuous functions on the product are continuous as C(Z)-valued functions of x, by compactness of Z.

Take β to be the sum of the variations of the n resulting signed measures and b to be their densities. Each variation has A marginal bounded by ‖T‖ dx, as is seen by testing against an arbitrary continuous function of absolute value at most one times a nonnegative continuous weight of x. This also extends the identity from continuous to integrable tests. ∎

Push the restriction of β to A × Z₀ forward to A × K by (x,z) ↦ (x,y), calling the result ρ. Define Df on A × K as the vector density with respect to ρ of the pushforward of b Δf on this same restriction. Thus

```math
 \|Df\|_{L_\infty(\rho)}\le C\,\operatorname{Lip}(f).
```

In the next lemma the slope is first taken in Y. The conclusion is that its weighted average D only sees the restriction to K.

**Lemma 4.** The operator D descends to Lipschitz functions on K. It is bounded for the Lipschitz seminorm on K and is weak-star continuous into L∞(ρ) along uniformly Lipschitz sequences converging uniformly on K. Moreover, for any compact E contained in K,

```math
 |Df(x,y)|\le C\,\operatorname{Lip}(f|_E)
 \quad\text{for }\rho\text{-almost every }(x,y)\in A\times E .
```

**Proof.** Suppose fⱼ in B have bounded Lipschitz seminorms and tend uniformly to zero on K. Choose tⱼ → ∞ so slowly that tⱼfⱼ still tend uniformly to zero on K. Set

```math
 \chi_t(y)=\min(1,\max(0,2-t\,d(y,K))).
```

Then χₜfⱼ, with t = tⱼ, converge uniformly to zero on Y and are uniformly Lipschitz. Indeed on the support of the cutoff the magnitude of fⱼ is at most its supremum on K plus 2 Lip(fⱼ)/t. In the product estimate one may use the value of fⱼ at the endpoint inside this support.

For a fixed g in B apply Lemma 3 to gχₜfⱼ. The left side tends to zero by Observation 2 and weak-star continuity of P. Here bounded pointwise convergence of normalized Lipschitz functions is weak-star convergence by density of finite sums of evaluations.

Off Z₀ the slopes of these products converge pointwise to zero. To check this, any two distinct compactified endpoints are separated by a bounded Lipschitz function. On pairs tending to these endpoints the inverse distance is therefore bounded. This handles distinct endpoints by uniform convergence. For a common endpoint outside K the extended truncated distance to K is positive. Indeed a net of points whose distances to K tend to zero has a subnet converging to a point of K by compactness. The cutoffs thus vanish on a neighborhood of that endpoint for all sufficiently large j.

On Z₀, the cutoff has value one and slope zero, since it is constant on a neighborhood of K. The slope of the product is g(y) Δfⱼ + fⱼ(y) Δg. The second term tends to zero. The uniform slope bounds and dominated convergence on the complement therefore yield

```math
 \int_{A\times K}a(x)\cdot Df_j(x,y)\,g(y)\,d\rho\longrightarrow0 .
```

These tests are dense in L₁(ρ) by the density of Lipschitz functions in C(K), bounded Lipschitz extension and the Stone–Weierstrass theorem. Hence Dfⱼ tend weak-star to zero. Taking a constant sequence vanishing on K shows that D factors through restriction. Extending functions from K by the scalar extension theorem and clipping the values to the range interval on K proves boundedness and the asserted continuity on K.

For locality, first suppose f on K vanishes on E. Extend it to a bounded Lipschitz function on Y and multiply by 1−χₜ with E replacing K in the cutoff. The products are uniformly Lipschitz and converge uniformly on K to f. Their slopes vanish above the diagonal of E. Passing to the limit shows that Df vanishes on A × E. For general f extend its restriction to E with unchanged Lipschitz constant and apply this vanishing statement to the difference. ∎

# 4. From a weak tangent field to a rank bound

We give the elementary approximation step explicitly. It concerns a scalar function and does not require any regularity of the measure.

**Lemma 5.** Let E be a compact metric space and h a Lipschitz function on E. Suppose that on every 1-Lipschitz fragment γ with values in E one has |(h ∘ γ)′| ≤ α almost everywhere on its domain. Given any β₀ > α, h is the uniform limit of functions of uniformly bounded Lipschitz constants whose restrictions to sufficiently small balls are β₀-Lipschitz. The permitted radius may tend to zero along the sequence.

**Proof.** Choose L greater than both β₀ and Lip(h). Give jumps of length at most r cost β₀ times their length and larger jumps cost L times their length. Write dᵣ for the infimum of the total cost of finite chains. Then β₀d ≤ dᵣ ≤ Ld. We claim

```math
 \sup_{p,q\in E}\big(h(q)-h(p)-d_r(p,q)\big)\longrightarrow 0
 \qquad(r\downarrow0).
```

Otherwise take chains with r tending to zero on which the increase of h exceeds the cost by a fixed positive amount. Their total lengths are bounded because h is bounded and each unit of length costs at least β₀. Parametrize the vertices by cumulative length. They form graphs of 1-Lipschitz maps on finite subsets of a fixed compact interval. Pass to a Hausdorff limit of the graphs. It is the graph of a 1-Lipschitz fragment on a compact set B containing zero and the limiting total length l.

Each complementary interval of B in [0,l] is approached by jumps whose lengths tend to the length of that interval. This follows from convergence of the domains and absence of vertices in each compact subinterval of the gap. For any fixed finite family of gaps those jumps are distinct and eventually cost L times their lengths. Thus the lower limit of total costs is at least

```math
 \beta_0 |B| + L(l-|B|).
```

On the other hand, extend h ∘ γ linearly across the gaps. This extension is Lipschitz, and its derivative agrees almost everywhere on B with the fragment derivative. Its total increase is at most α|B| + Lip(h)(l−|B|). This contradicts the fixed excess, proving the claim. Now take

```math
 h_r(q)=\inf_{p\in E}\big(h(p)+d_r(p,q)\big).
```

The claim gives uniform convergence. These functions are L-Lipschitz and have Lipschitz constant at most β₀ for pairs at distance at most r. ∎

**Lemma 6.** Suppose no compact subset of K carries a nonzero finite measure with n independent Alberti representations. There is a measurable field V(x,y) of proper linear subspaces of ℝⁿ on A × K such that, for every Lipschitz function f on K,

```math
 Df(x,y)\in V(x,y)
 \qquad\text{for }\rho\text{-almost every }(x,y).
```

**Proof.** First fix n Lipschitz functions f₁,…,fₙ and write F = (f₁,…,fₙ). Consider the matrix M whose columns are Dfᵢ. Apply the weak tangent field theorem to the K marginal ν of ρ and this F. Given ε > 0, partition its full-measure set into finitely many Borel pieces so that on each piece some fixed unit vector w has orthogonal projection of length at most ε onto every W(y) there. This uses compactness of the Grassmannian. Exhaust the pieces up to a ν-null set by countably many compact subsets E.

On each such E the scalar h = w·F has fragment derivative bounded by ε Lip(F) along 1-Lipschitz fragments in E. Apply Lemma 5 with β₀ = ε(1+Lip(F)). Extend the approximating functions from E to K, keeping a uniform Lipschitz bound. By compactness of K pass to a uniformly convergent subsequence. Its limit agrees on E with h.

Each approximant on E has Lipschitz constant at most β₀ on a finite cover by sufficiently small compact pieces. By Lemma 4 its D image is bounded in norm by Cβ₀ over A × E. This bound survives weak-star convergence. By locality of the limit, |Mw| ≤ Cβ₀ almost everywhere there. Thus the smallest singular value of M is at most Cε(1+Lip(F)) almost everywhere. Let ε decrease to zero to see that M is singular almost everywhere.

Finally choose a countable uniformly dense family in the unit Lipschitz ball normalized at the base point of K. Take the pointwise span of its D images. This is measurable, for example by successive orthogonalization. The preceding matrix conclusion for all n-tuples from this family makes the span proper almost everywhere. Set it to zero on the exceptional null set. Membership in this field of subspaces is weak-star closed in L∞(ρ), since it is the kernel of multiplication by the bounded measurable orthogonal projection onto the perpendicular spaces. Lemma 4 therefore gives membership for every Lipschitz function by approximation and scaling. ∎

# 5. An embedding forces n independent directions

**Proof of Theorem 1.** Suppose, to the contrary, that no compact subset of Y carries a nonzero finite measure with n independent Alberti representations. Apply Lemma 6. For almost every unit vector θ with respect to normalized surface measure,

```math
 \theta\notin V(x,y)
 \qquad\text{for }\rho\text{-almost every }(x,y).
```

This is Fubini's theorem, also valid for n = 1 since the only proper subspace then is zero. Fix one such θ and put zₖ = Tvₖ(θ). The zₖ are weakly null, with norms at least c for large k.

Choose bounded 1-Lipschitz functions gₖ on Y vanishing at the base point with zₖ(gₖ) ≥ 3c/4. Bounded tests suffice by clipping and bounded pointwise convergence. Pass to a subsequence on which gₖ converge uniformly on K. We may subtract earlier members of this subsequence to get functions fₖ with

```math
 \operatorname{Lip}(f_k)\le2,\qquad
 \sup_K |f_k|\to0,\qquad z_k(f_k)\ge c/2 .
```

Indeed fix each earlier index in turn and then choose a sufficiently late new index that the pairing against the earlier function has absolute value below c/4, using weak nullity.

Choose tₖ → ∞ so slowly that tₖfₖ tend uniformly to zero on K. Put uₖ = χₜfₖ for t = tₖ. For large k these have Lipschitz constants at most 7 by the product estimate in Lemma 4. They agree with fₖ on K, so the tightness estimate gives

```math
 z_k(u_k)\ge c/2-9c/100>c/3.
```

The bounded fields cos(kθ·x) Duₖ(x,y) have a weak-star convergent subsequence in L∞(ρ), since ρ is a finite measure on a compact metric space. Denote the limit by B₀. By weak-star closedness, B₀(x,y) belongs to V(x,y) almost everywhere.

For any g in the algebra of bounded Lipschitz functions on Y, the functions Uₖ = P(guₖ) on A are uniformly Lipschitz. Take r perpendicular to θ. By Section 2 and Lemma 3, for each continuous real test a on A,

```math
 \int_{A\times Z}a(x)\cos(k\theta\cdot x)\,
             r\cdot b(x,z)\,\Delta(gu_k)(z)\,d\beta\longrightarrow0 .
```

The argument of Lemma 4 shows that the part off Z₀ tends to zero in absolute integral. On Z₀ the term uₖ(y) Δg also tends uniformly to zero. The remaining term, on taking the weak-star limit, gives

```math
 \int_{A\times K} a(x)g(y)\,r\cdot B_0(x,y)\,d\rho=0 .
```

It follows that B₀ is parallel to θ almost everywhere. Since θ lies outside V almost everywhere, B₀ vanishes. In the case n = 1 membership in V alone implies this conclusion.

Use Lemma 3 one last time with g = 1 and r replaced by θ. The part off Z₀ again tends to zero. Thus

```math
 \begin{aligned}
 z_k(u_k)
 &=\int_{A\times K}\theta\cdot\cos(k\theta\cdot x)\,Du_k(x,y)\,d\rho+o(1)\\
 &\longrightarrow \int_{A\times K}\theta\cdot B_0\,d\rho=0.
 \end{aligned}
```

This contradicts the lower bound c/3, completing the proof. ∎

# 6. Scope and references

The conclusion before imposing σ-finiteness concerns a measure with independent curve representations. Passing from this measure to an n-dimensional rectifiable piece in Theorem 1 uses the finite-measure rectifiability theorem. We make no such passage for arbitrary targets of infinite, non-σ-finite n-dimensional Hausdorff measure.

1. B. Kirchheim, *Rectifiable metric spaces. Local structure and regularity of the Hausdorff measure*, Proceedings of the American Mathematical Society 121 (1994), 113–123.

2. D. Bate, [Purely unrectifiable metric spaces and perturbations of Lipschitz functions](https://doi.org/10.4310/acta.2020.v224.n1.a1), Acta Mathematica 224 (2020). See Lemmas 2.8–2.9 and Theorem 2.11.

3. J. Takáč, [Perturbations of measures and sets having curves in d directions](https://arxiv.org/abs/2604.15887) (2026), subsection on curve fragments and Alberti representations.

4. G. De Philippis and F. Rindler, [On the structure of 𝒜-free measures and applications](https://arxiv.org/abs/1601.06543), Annals of Mathematics 184 (2016), 1017–1039. See Corollary 1.12.

5. D. Bate and J. Weigt, [Alberti representations and rectifiability of metric spaces](https://arxiv.org/abs/2501.02948v2) (2026).

6. R. J. Aliaga, C. Noûs, C. Petitjean and A. Procházka, [Compact reduction in Lipschitz-free spaces](https://arxiv.org/abs/2004.14250v3), Studia Mathematica 260 (2021), 341–359. Theorem numbering follows the linked preprint.

7. R. J. Aliaga, [Lipschitz-free spaces and purely 1-unrectifiable metric spaces](https://arxiv.org/abs/2606.02918) (2026), for background and the Euclidean isomorphism problem.

8. R. J. Aliaga and R. Medina, [Lipschitz extension and Lipschitz-free spaces over nets in normed spaces](https://arxiv.org/abs/2601.03131) (2026), Section 3.5.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
