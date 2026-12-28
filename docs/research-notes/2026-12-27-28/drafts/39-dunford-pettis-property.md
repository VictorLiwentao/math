# The Dunford–Pettis property for Lipschitz-free spaces over subsets of ℓ₁ sums

**Wentao Li and Codex (OpenAI) · 27 December 2026**

The Lipschitz-free space of every subset of an ℓ₁ sum of finite-dimensional normed spaces has the Dunford–Pettis property. In particular, this holds for the free space of ℓ₁, answering a question of Fraser Mason. The argument constructs a single Lipschitz function that would detect a purported counterexample sequence. At the jth step we make the new summand almost insensitive to changes in the coordinates used in earlier steps. Each coordinate can therefore cause a large uncontrolled change just once. A metric approximation lemma supplies this control even when the subset contains no line segments.

# 1. Main result

For a pointed metric space M let ℱ(M) be the closed span of the evaluations δₓ in the dual of Lip₀(M), the real Lipschitz functions vanishing at the base point, with the Lipschitz norm. Its dual is canonically Lip₀(M).

**Theorem 1.** Let E₁,E₂,… be finite-dimensional real normed spaces. Put

```math
 X=\left(\bigoplus_{k=1}^{\infty}E_k\right)_{\ell_1}.
```

For every pointed metric subspace M of X, the Banach space ℱ(M) has the Dunford–Pettis property. In other words,

```math
 \mu_j\rightharpoonup0\text{ in }\mathcal F(M),\qquad
 f_j\rightharpoonup0\text{ in }\operatorname{Lip}_0(M)
 \quad\Longrightarrow\quad
 \langle\mu_j,f_j\rangle\to0 .
```

Both convergences are in the weak topology. Replacing the second by weak-star convergence would change the statement.

Taking every Eₖ to be the real line answers the question about ℱ(ℓ₁) in Mason [1]. Mason proved the corresponding result for every subset of a finite-dimensional Euclidean space. Silber [3] established other weak compactness properties of ℱ(ℓ₁), including the weak Banach–Saks property and weak sequential completeness.

## 1.1. The mechanism

A sum of many bounded Lipschitz functions can have a very large Lipschitz constant. We will construct functions hⱼ depending only on the first Nⱼ coordinates, where the integers Nⱼ increase. At most points relevant to our sequence, hⱼ will have small local Lipschitz constant in the first Nⱼ₋₁ coordinates. Where this estimate fails, a cutoff will suppress the subsequent summands.

To see the role of the ℓ₁ norm, consider changing coordinate k alone. Before Nⱼ reaches k the functions hⱼ do not see that change. At the first step reaching k we simply use the full Lipschitz bound. After that step the change is in an old coordinate. The local estimates and cutoffs now give a telescoping bound. Adding over the coordinates incurs no loss because the ambient norm is the sum of the coordinate norms.

The challenge is to obtain the local estimates on a general subset M. Even a 1-Lipschitz extension of a weakly null sequence need not be weakly null. We use weak convergence only on M, along parts of curves meeting a compact subset of M. We then build the extensions with the estimates we need.

## 1.2. Notation and reductions

Translate the base point to zero. We may pass to the closure of M, since Lipschitz functions extend uniquely to the completion and the free space is unchanged. Write Pₙ for projection onto the first n blocks, Qₙ = I−Pₙ and P₀ = 0. For every v in X,

```math
 \|v\|=\|P_n v\|+\|Q_n v\|.
```

The space X has the Radon–Nikodym property. Indeed it is the separable dual of the c₀ sum of the duals of the Eₖ. Thus Lipschitz curves on real intervals with values in X are norm differentiable almost everywhere.

# 2. What weak convergence says along a curve

Fix a compact K in M containing zero, a finite positive Borel measure ν on K and an integer N ≥ 0. Suppose fⱼ are weakly null in Lip₀(M) with Lipschitz constants at most one. Choose any 1-Lipschitz extensions Fⱼ to X.

**Lemma 2.** Given ε > 0, for every sufficiently large j there is a compact E in K with ν(K ∖ E) < ε such that, for every 1-Lipschitz curve γ on a bounded real interval with values in X,

```math
 |(F_j\circ\gamma)'(t)|
 \le \varepsilon\|\gamma'(t)\|+2\|Q_N\gamma'(t)\|
 \quad\text{for almost every }t\text{ with }\gamma(t)\in E .
```

**Proof.** For each fixed γ, at almost every t with γ(t) in K the derivative v = γ′(t) and all scalar derivatives aⱼ = (Fⱼ ∘ γ)′(t) exist, and

```math
 a_j\longrightarrow0.
```

Indeed take a density point of the times in K where these derivatives exist. Choose nonzero increments r tending to zero for which γ(t+r) lies in K. The difference quotients

```math
 f\longmapsto
 \frac{f(\gamma(t+r))-f(\gamma(t))}{r}
```

belong to the unit ball of the dual of Lip₀(M). A weak-star cluster point takes the value aⱼ on each fⱼ. Weak convergence gives the assertion.

We must make the bound uniform over curves at most points for ν. At x in K consider all 1-Lipschitz curves γ on [−1,1] through x at time zero for which the above derivatives exist there and the sequence aⱼ tends to zero. Keep the corresponding pairs (v,(aⱼ)). This family need not be countable. For any two of its members,

```math
 |a_j-\widetilde a_j|\le \|v-\widetilde v\|,\qquad
 |a_j|\le\|v\|.
```

These inequalities follow by comparing the two curves at the same time, using that Fⱼ is 1-Lipschitz.

For this x put

```math
 b_j(x)=\sup_{v\ne0}
 \frac{(|a_j|-2\|Q_Nv\|)_+}{\|v\|},
```

where the supremum is over the pairs just described, with value zero for an empty family. We claim that bⱼ(x) tends to zero for every x. In comparing two pairs we can normalize their nonzero velocities to unit length by rescaling time separately near zero. The same comparison inequalities hold for the normalized pairs because both rescaled curves are defined on some common neighborhood of zero.

Suppose the claim failed. Choose indices jᵣ tending to infinity and normalized witnesses with velocities vᵣ and scalar derivatives satisfying

```math
 |a_{r,j_r}|>2\|Q_N v_r\|+\eta
```

for some η > 0. After taking a subsequence the initial projections of the velocities converge to a point p in the finite-dimensional first N blocks, and the norms of their tails converge to a number b. For any fixed l the comparison just proved gives

```math
 |a_{r,j_r}|\le |a_{l,j_r}|
 +\|P_Nv_r-P_Nv_l\|+\|Q_Nv_r\|+\|Q_Nv_l\|.
```

First send r to infinity, using convergence to zero of the scalar derivatives for the fixed l-th witness. Then send l to infinity. This yields 2b+η ≤ 2b, a contradiction.

For measurability, the 1-Lipschitz curves form a closed subspace of the Polish space of continuous maps on [−1,1] into X. Existence and values of the derivatives at zero are Borel conditions, by the Cauchy criterion on rational difference quotients. The convergence of the scalar derivative sequence is Borel as well. Each strict superlevel set of bⱼ is therefore analytic by projection, hence measurable for the completion of ν. Since 0 ≤ bⱼ ≤ 1, choose for large j a compact set E with complement of measure less than ε on which bⱼ ≤ ε. Inner regularity applies to the completed measure.

For a given γ the first paragraph places almost every relevant time in the family used at x = γ(t), by translating the parameter and extending the ends constantly if needed. Zero velocities have zero scalar derivative. This proves the lemma. ∎

# 3. An extension with controlled variation in the first N blocks

Fix N and 0 < ε ≤ 1. Use the norm

```math
 L(v)=\varepsilon\|v\|+2\|Q_N v\| .
```

In particular, ε‖v‖ ≤ L(v) ≤ 3‖v‖ and L(v) = ε‖v‖ on the first N blocks.

**Lemma 3.** Let E ⊂ K ⊂ X be compact. Let F be 1-Lipschitz on X, and suppose that along every 1-Lipschitz curve γ on a bounded interval,

```math
 |(F\circ\gamma)'|\le L(\gamma')
 \quad\text{almost everywhere on the times in }E .
```

For every δ > 0 there are an integer m > N, a 3-Lipschitz function h depending only on Pₘx, and a Lipschitz function w from X to [0,1] such that

- |h−F| < δ on K,

- w vanishes on E,

- for every x with w(x) < 1, h is ε-Lipschitz locally at x along the first N blocks.

The last assertion means that in a neighborhood of x the ε estimate holds for pairs whose difference is in the first N blocks. If 0 belongs to K and F(0) = 0, we may impose h(0) = 0. We may also clip h to any interval containing F(K) and zero.

**Proof.** For r > 0 assign a jump from x to y cost L(y−x) if both endpoints are within distance r of E and ‖x−y‖ ≤ r. Give every other jump cost 3‖x−y‖. Let dᵣ be the infimum of costs of finite chains in X. The triangle inequality for L gives

```math
 L(y-x)\le d_r(x,y)\le3\|y-x\|.
```

We claim

```math
 \sup_{p,q\in K}\big(F(q)-F(p)-d_r(p,q)\big)\longrightarrow0
 \qquad(r\downarrow0).
```

Otherwise take chains with endpoints in K and r tending to zero on which the increase of F exceeds the cost by a fixed positive amount. Their lengths are bounded since F is bounded on K and each jump costs at least ε times its length. Replace each consecutive run of jumps charged at the full rate by a single jump between its endpoints. The cost cannot increase. Every remaining internal vertex is within r of E, because it was an endpoint of a jump charged at the lower rate.

Interpolate each resulting chain linearly at unit speed, extending constantly to a common bounded interval. The union of the vertex sets is relatively compact. Indeed for every fixed covering radius all sufficiently late internal vertices are within that radius of the compact set E, and the endpoints belong to K. The union of the interpolated segments is also relatively compact, by continuity of taking convex combinations of two points. Pass to a subsequence converging uniformly to a 1-Lipschitz curve γ. We may assume the lengths converge to l and the sets of vertex times converge in Hausdorff distance to a compact B in [0,l] containing the endpoints. At every time of B strictly between 0 and l the limit curve lies in E.

Here is the cost estimate in this limit. The sum of L over all increments is the L-length of the interpolated curve and is lower semicontinuous under uniform convergence, by the partition definition of length. Each complementary interval (a,b) of B is approached by a jump of length tending to b−a. This follows by convergence of the vertex times. The jump eventually has full cost, and γ on this gap is affine with endpoint distance b−a. Thus, in addition to the L-length, the lower limit of the costs includes at least

```math
 3(b-a)-L(\gamma(b)-\gamma(a))
```

for each such gap. Indeed one first takes any finite family of gaps, for which the corresponding jumps are eventually distinct, then increases to all gaps. Every excess in this sum is nonnegative.

The L-length of γ is the integral of L(γ′) since X has the Radon–Nikodym property. Subtracting the L-lengths on the affine gaps from the preceding estimate leaves the lower bound

```math
 \int_B L(\gamma'(t))\,dt + 3(l-|B|).
```

On B the scalar derivative bound holds almost everywhere by hypothesis. On the gaps F ∘ γ is 1-Lipschitz. The total increase of F is therefore at most the same integral plus l−|B|. This contradicts the fixed excess and proves the claim.

Now define

```math
 H_r(x)=\inf_{p\in K}\big(F(p)+d_r(p,x)\big).
```

These functions converge uniformly to F on K. They are 3-Lipschitz on X and respect the lower jump cost wherever it applies. Fix r sufficiently small, then take m > N so large that Pₘ approximates the identity uniformly on K with error less than r/8 and as much smaller as necessary. The function Hᵣ ∘ Pₘ approximates F on K to arbitrary prescribed accuracy. Subtract its value at zero when normalization is required, starting with sufficiently small approximation error. Clipping preserves the bounds.

Take w(x) = min(1,4 dist(x,E)/r), or w identically one if E is empty. When w(x) < 1, the projection Pₘx lies at distance less than r/2 from E by contractivity and the approximation on E. Nearby projected pairs therefore qualify for the lower cost. In the first N blocks this cost is exactly ε times the original distance. ∎

# 4. One Lipschitz function detects the whole subsequence

**Proof of Theorem 1.** Suppose the assertion fails. By passing to a subsequence, changing signs and rescaling, take weakly null sequences μⱼ and fⱼ of norms at most one with

```math
 \langle\mu_j,f_j\rangle\ge a>0 .
```

Put η = a/1000. By the tightness theorem of Aliaga, Noûs, Petitjean and Procházka [2, Theorem 2.3], a single compact K in M containing zero suffices to approximate all μⱼ by elements of ℱ(K) within η/2. Approximate further by finitely supported vectors vⱼ with ‖μⱼ−vⱼ‖ < η.

Write vⱼ as a finite transport plan

```math
 v_j=\sum_l c_{jl}\frac{\delta_{x_{jl}}-\delta_{y_{jl}}}
                         {\|x_{jl}-y_{jl}\|},\qquad
 c_{jl}\ge0,\quad \sum_l c_{jl}\le2 ,
```

using distinct endpoints in K for each pair. This follows from the finite transportation formula for the free-space norm. Equivalently the unit ball on a finite set is the convex hull of the normalized differences, by polarity of the Lipschitz inequalities. The inclusion into ℱ(M) is isometric by scalar Lipschitz extension.

Let νⱼ be the positive measure on K placing mass cⱼₗ at each first endpoint xⱼₗ. Pass to a subsequence with νⱼ converging weakly as finite measures to ν on K. Write Bⱼ for the sum of the absolute scalar coefficients when vⱼ is written in point evaluations, so |vⱼ(h)| is at most Bⱼ times the sup norm of h on K.

## 4.1. The choices

Let εᵢ = η 2⁻ⁱ. Start with N₀ = 0. We inductively choose indices jᵢ increasing, integers Nᵢ > Nᵢ₋₁, functions hᵢ and cutoffs wᵢ as in Lemma 3. At step i define from earlier choices

```math
 \Phi_i=\prod_{l<i}(1-w_l),\qquad
 G_{i-1}=\sum_{l<i}\Phi_l h_l .
```

The empty product is one. Choose bᵢ > 0 so small that

```math
 b_i\left(1+\operatorname{Lip}(\Phi_i)+
                \sum_{l<i}B_{j_l}\right)\le\varepsilon_i .
```

We require ∫wᵢ dν ≤ εᵢ at each step. Thus the previously chosen cutoffs give ∫(1−Φᵢ) dν ≤ η. Choose j = jᵢ large enough that the following estimates hold.

```math
 \begin{aligned}
 |\mu_j(G_{i-1})|&<\eta,\qquad
 \int_K(1-\Phi_i)\,d\nu_j<2\eta,\\
 \sup_{x\in K}|f_j(x)|&< b_i .
 \end{aligned}
```

Here Gᵢ₋₁ is restricted to M for the pairing. These conditions follow from the two weak convergences and uniform convergence of fⱼ on the compact K. The latter follows from pointwise convergence and the common Lipschitz bound.

We can simultaneously require the conclusion of Lemma 2 with N = Nᵢ₋₁ and ε = εᵢ. Take the resulting E and use Lemma 3 with F = Fⱼ and approximation error less than η/(1+Bⱼ). Set Nᵢ = m and denote the functions by hᵢ and wᵢ. Normalize at zero and clip hᵢ to [−bᵢ,bᵢ]. Then

```math
 |v_j(h_i-f_j)|\le\eta,\qquad
 \int_K w_i\,d\nu\le\nu(K\setminus E)<\varepsilon_i .
```

This completes the induction.

## 4.2. Uniform Lipschitz bound

The series

```math
 G=\sum_{i=1}^\infty\Phi_i h_i
```

converges uniformly because the bᵢ are summable. We claim that every partial sum and G itself have Lipschitz constant at most 8.

Fix a block k and vary only this block along a line segment of unit speed. Work first with a finite partial sum. The derivative terms falling on the Φᵢ contribute in absolute value at most

```math
 \sum_i b_i\operatorname{Lip}(\Phi_i)\le\eta .
```

Until Nᵢ reaches k the hᵢ are constant along the segment. The first index reaching k contributes at most 3 from the derivative of hᵢ. For all subsequent i the k-th block lies in the initial Nᵢ₋₁ blocks. At a point x of the segment the absolute derivative of hᵢ is then bounded almost everywhere by εᵢ + 3wᵢ(x). This follows from the local estimate when wᵢ(x) < 1 and the global bound otherwise. Consequently these later contributions are bounded by

```math
 \sum_i\varepsilon_i+3\sum_i\Phi_i(x)w_i(x)
 \le \eta+3,
 \qquad \Phi_i w_i=\Phi_i-\Phi_{i+1}.
```

All these derivative estimates are for real Lipschitz functions on an interval, so they integrate to the same bound on increments. The resulting bound 6+2η is less than 8. Varying finitely many blocks successively and then using continuity gives the same bound for every pair in X by summability of the block distances. Passing to the uniform limit proves the claim.

## 4.3. The contradiction

For j = jᵢ the first-endpoint measure gives

```math
 \begin{aligned}
 |v_j((1-\Phi_i)h_i)|
 &\le 3\int_K(1-\Phi_i)\,d\nu_j
                + 2 b_i\operatorname{Lip}(\Phi_i) \\
 &\le 8\eta .
 \end{aligned}
```

This is the product difference formula on each pair of the plan, using ‖hᵢ‖∞ ≤ bᵢ. Therefore

```math
 v_j(\Phi_i h_i)\ge a-10\eta .
```

The earlier terms have |vⱼ(Gᵢ₋₁)| ≤ η+8η by the choice of j and the Lipschitz bound. All later terms together have pairing against vⱼ of absolute value at most

```math
 B_j\sum_{l>i} b_l\le\sum_{l>i}\varepsilon_l\le\eta .
```

Finally replacing vⱼ by μⱼ in the pairing with G costs at most 8η. Thus μⱼ(G) ≥ a−28η > 0 on the selected subsequence. The restriction of G to M is a single member of Lip₀(M). This contradicts weak convergence of μⱼ to zero. ∎

# References

1. F. Mason, [The Dunford–Pettis property for Lipschitz-free spaces over ℝⁿ](https://arxiv.org/abs/2609.28842v1), 2026, final problems on p. 10. The question about ℓ₁ is transcribed as [Q4123 in the open problems catalogue](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-2.md#q4123).

2. R. J. Aliaga, C. Noûs, C. Petitjean and A. Procházka, [Compact reduction in Lipschitz-free spaces](https://arxiv.org/abs/2004.14250v3), Studia Mathematica 260 (2021), 341–359. Numbering refers to the linked preprint.

3. Z. Silber, [On isomorphic properties of Lipschitz-free spaces related to weak compactness](https://arxiv.org/abs/2612.20229), 2026.

Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
