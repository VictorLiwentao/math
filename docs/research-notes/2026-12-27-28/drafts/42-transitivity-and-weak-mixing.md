# Transitivity and weak mixing of Lipschitz-free operators

**Wentao Li and Codex (OpenAI) · 28 December 2026**

We characterize hypercyclicity of a Lipschitz-free operator by shortest paths on its underlying metric space. [Zixuan He’s earlier manuscript](https://worldresearchstate.com/research/papers/WRS-P001993/v/1/) of 3 December 2026 gives this distance criterion and its consequences for mixing and weak mixing. In particular every hypercyclic Lipschitz-free operator induced by a pointed map is weakly mixing. It also describes mixing by replacing a subsequence with the full sequence of times. A second result separates the dynamics of the map from those of its linearization. A transitive bi-Lipschitz homeomorphism of a bounded complete separable metric space can have a nontransitive linearization. On compact spaces transitivity does pass to the linearization.

# 1. Shortcuts and the main theorem

Let (M,d) be a separable metric space with distinguished point 0, and let f be a Lipschitz self-map fixing 0. The real Lipschitz-free space ℱ(M) is the closed span of the evaluations δₓ in the dual of Lip₀(M), the space of real Lipschitz functions vanishing at 0 with the Lipschitz norm. Its dual identifies isometrically with Lip₀(M). The bounded operator T induced by f is specified by

```math
 T\delta_x=\delta_{f(x)}.
```

An operator is hypercyclic if it has a dense forward orbit. Transitivity means that every pair of nonempty open sets U,V admits a positive time n at which the image of U meets V. Mixing requires this at every sufficiently large time, and weak mixing means transitivity on the product of two copies. For operators on a nonzero separable Banach space transitivity and hypercyclicity are equivalent by the Birkhoff transitivity theorem.

For each n ≥ 1 allow two kinds of undirected edges on M,

```math
 \begin{array}{ll}
  x\longleftrightarrow y & \text{at cost }d(x,y),\\
  f^n(x)\longleftrightarrow f^n(y) & \text{at cost }d(x,y).
 \end{array}
```

Let dₙ be the infimum of the costs of finite paths. Thus we keep the old edges and also allow shortcuts priced before iteration. The metric lies between d/max{1,Lip(fⁿ)} and d. Put

```math
 b_n(x)=d_n(0,x),\qquad
 c_n(x)=d_n(0,f^n(x)).
 \tag{1}
```

**Theorem 1.** The following conditions are equivalent.

1. T is hypercyclic.

2. For every finite nonempty A ⊂ M and every ε > 0 some positive time n satisfies (2) below.

3. There is an increasing sequence of times along which both functions in (1) converge pointwise to zero.

4. Every finite direct sum of copies of T is hypercyclic.

```math
 \max_{x\in A}\max\{b_n(x),c_n(x)\}<\varepsilon .
 \tag{2}
```

In particular hypercyclicity implies weak mixing. Also, T is mixing exactly when both functions in (1) converge pointwise to zero along the full sequence.

This answers the weak mixing question recalled in [1, Section 5] and gives the metric characterization requested in [1, Problem 5.1]. There is no isolation or completeness requirement on M. The short paths in (2) may use a succession of shortcuts. Section 3 gives an example where the more restrictive targeting property in [1] fails even though T is mixing.

**Theorem 2.** If M is compact and f is transitive then T is weakly mixing. There also exists a bounded complete separable M with a transitive bi-Lipschitz homeomorphism f fixing 0 such that T is not transitive.

This gives a negative answer to the general transitivity question discussed by Bargetz and Kügler [2]. The example in Section 4 uses a countable discrete alphabet and a separate two-valued function for each time. The same two open balls in ℱ(M) fail the transitivity test at all times.

# 2. Distance to the graph of an iterate

Give ℱ(M) × ℱ(M) the sum norm and write Gₙ for the graph of Tⁿ. For u and v given by finite sums with nonnegative coefficients, we claim the exact formula

```math
 \begin{aligned}
  u&=\sum_i a_i\delta_{x_i},\qquad v=\sum_j b_j\delta_{y_j},\\
  \operatorname{dist}((u,-v),G_n)
    &=\sum_i a_i c_n(x_i)+\sum_j b_j b_n(y_j).
 \end{aligned}
 \tag{3}
```

Here the scalars bⱼ in the expression for v are simply weights. Indeed, by Hahn–Banach the distance is the supremum over the unit ball of the annihilator of the graph. Its elements have the form

```math
 (-h\circ f^n,h),\qquad
 \operatorname{Lip}_d(h)\le1,\quad
 \operatorname{Lip}_d(h\circ f^n)\le1,\quad h(0)=0 .
```

The two inequalities say exactly that h is 1-Lipschitz for dₙ. This follows by testing the two kinds of edges and then summing along paths. The absolute values of all such h are bounded pointwise by dₙ(0,·). This very function is admissible and attains all the bounds simultaneously. The opposite signs in (u,−v) ensure that the contributions add. This proves (3).

**Proof of Theorem 1.** Suppose T is hypercyclic. Take u = v equal to the sum of the evaluations over A. Transitivity between balls of radius ε/2 around u and −u puts (u,−u) within ε of Gₙ for some n. By (3) every term in (2) is then less than ε. For mixing the same conclusion holds for all sufficiently large n.

Conversely, for arbitrary finite linear combinations u and v, the graph distance of (u,v) is bounded by the right side of (3) with absolute coefficients. This follows from the same dual formula or by subadditivity. If (2) holds, any finite list of such pairs can therefore be approximated by members of the same Gₙ with arbitrarily small error. Density gives transitivity of every finite product. The same reasoning gives mixing when the limits hold along every time.

Finally bₙ and cₙ are both 1-Lipschitz for d, the second by the shortcut edges. Apply (2) on longer and longer initial segments of a countable dense set, with errors decreasing to zero. The resulting times escape every bounded interval since bₙ(x) is positive for each fixed n and x ≠ 0. Extract an increasing subsequence and use the common Lipschitz bounds. The converse is immediate. The singleton case is trivial. □

A bounded linear operator on a general Banach space need not be weakly mixing when it is hypercyclic. Here the important feature is that one nonnegative dual function realizes every pointwise distance at once.

# 3. A mixing operator for which single shortcuts do not suffice

For later reference, one requirement of the targeting property of [1] is that for each target y and arbitrarily small ε one can find n ≥ 1 and v,w such that

```math
 d(v,w)<\varepsilon,\qquad d(f^n v,y)<\varepsilon,\qquad
 d(f^n w,0)<\varepsilon .
 \tag{4}
```

We construct a countable complete example with every nonzero point isolated where T is mixing but (4) fails for one y.

Take a base point 0 and, at each level i ≥ 0, distinct points

```math
 a_i,\quad u_i^k,\quad v_i^k\quad(k\ge1).
```

Define a shortest-path metric using just the following edges, where k and i range as above.

```math
 \begin{array}{c|c}
 \text{edge}&\text{length}\\ \hline
 (0,a_i)&1\\
 (a_i,u_i^k)&2^{-i}\\
 (u_i^k,v_i^k)&2^{-k}\ \text{if }i\le k,\quad 1\ \text{if } i>k\\
 (v_i^k,0)&\min\{1,2^{k-i}\}
 \end{array}
```

Every nonzero point is isolated since its incident edges have lengths bounded away from zero. For completeness, a Cauchy sequence staying away from 0 must eventually stay at one level, since different levels communicate only through 0. At a fixed level a Cauchy sequence away from 0 must eventually be constant or stay within a fixed pair indexed by k. Indeed switching pairs requires passage through 0 or an edge incident at aᵢ of length at least 2⁻ⁱ. This proves completeness.

Let f lower every positive level by one, preserving the letter and superscript. Send level zero and 0 to 0. Each edge maps to a pair at distance at most twice its length, so f is 2-Lipschitz.

The orbit of each point eventually reaches 0, so cₙ tends to zero pointwise. Fix i and choose k = ⌊n/2⌋ for large n. To travel from aᵢ to 0 in dₙ, first reach uᵢᵏ using preimages at level i + n, then cross to vᵢᵏ at level i, then use preimages to reach 0. This gives

```math
 b_n(a_i)\le 2^{-i-n}+2^{-k}+2^{k-i-n}\longrightarrow0 .
```

For fixed j the shortcut from uᵢʲ to aᵢ costs at most 2⁻ⁱ⁻ⁿ, and the shortcut from vᵢʲ to 0 costs at most 2ʲ⁻ⁱ⁻ⁿ. Hence bₙ tends to zero everywhere and T is mixing.

For (4) take y = a₀ and ε < 1/2. Necessarily fⁿv = a₀, so v = aₙ. Every aₙ has distance at least one from 0, since a route to 0 through a pair indexed by k crosses an edge of length one. Thus w must also be at level n. Its n-th image is at level zero, where every point has distance at least one from 0. This contradicts (4).

# 4. Transitivity before and after linearization

**The compact case of Theorem 2.** Suppose M is compact and has at least two points. Transitivity excludes isolated points. Otherwise the orbit of an isolated point must return to that point and be dense, which gives a finite cycle incompatible with the fixed point. By transitivity f has dense range and hence is onto. Choose a point z with dense forward orbit. There exist increasing times nⱼ with fⁿʲ(z) tending to 0. Then, for every fixed r ≥ 0,

```math
 c_{n_j}(f^r z)\le d(0,f^r(f^{n_j}z))\longrightarrow0.
```

The common Lipschitz bound and compactness give uniform convergence. Since f is onto, the supremum of bₙ equals that of cₙ. Theorem 1 applies. A singleton poses no difficulty.

## A transitive shift

Use the discrete alphabet consisting of 0, a distinguished symbol ∗, and countably many further letters. Give the two-sided shift space the complete separable metric

```math
 d(x,y)=\sup\big(\{2^{-|j|}:x_j\ne y_j\}\cup\{0\}\big).
```

The shift f, with (fx)ⱼ = xⱼ₊₁, and its inverse are 2-Lipschitz. We will restrict them to a closed invariant subspace.

Start with the one-letter word W₀ = ∗. Given a word of length L at stage k − 1, put q = 10(L + k + 1). Index the next word Wₖ from 0 to 3q + L − 1 and fill three blocks as follows.

```math
 \begin{array}{c|c}
 [0,k) & \text{zeros}\\
 [q,q+L) & W_{k-1}\\
 [3q,3q+L) & W_{k-1}
 \end{array}
```

Fill every remaining position with a different new letter. A new letter can recur only when the word containing it is copied later. Keep the origin at the original ∗ inside the first copy at each step. This nesting grows without bound on both sides of the origin and defines a two-sided word w.

Let M be the closure of the full shift orbit of w. The fixed point given by the all-zero word belongs to M because the zero blocks grow without bound. Use it as base point. Each finite block of w lies inside some Wₖ, and copies of this Wₖ recur arbitrarily far to the right inside later second copies. Thus every forward tail of w is dense in M. Visiting the first open set and then the second proves transitivity.

## A separation at every lag

For n ≥ 1 form an undirected bipartite graph with two copies of the alphabet. Put in the edge from left 0 to right 0 and join left a to right b if a and b appear in w in this order at distance n. Write Cₙ for the component of the two zeros.

**Claim.** At least one copy of ∗ is outside Cₙ for every n ≥ 1.

Prove the same assertion simultaneously for all positive lags in each finite word, always including the extra zero edge. The initial word satisfies it. At the next stage, a fresh letter has degree at most one on each side for a fixed lag, so deleting all its vertices cannot affect connectivity among old vertices and the two zeros.

Among the remaining positions, pairs internal to a block have lag less than L + k. The other lags lie within L + k of q, 2q or 3q. These four ranges are disjoint. In the small range one sees only edges of the old graph and the zero edge. In the ranges around q and 3q all additional edges start at left 0, leaving left ∗ isolated. Near 2q the edges between the copies are precisely those of the old word at signed lag n − 2q. A negative lag interchanges the two sides. At lag zero the edges form a matching of identical symbols, together with the zero edge. In all cases the claim follows by induction. If both copies of ∗ were joined to the zeros in the infinite graph, two finite paths would witness it inside a single large word. This proves the claim.

Let aₙ(x) and hₙ(x) indicate that the left and the right copy, respectively, of the central letter of x lie outside Cₙ. Both functions vanish at 0 and have Lipschitz constant at most one. All pairs of letters at lag n in M occur in w, since the two coordinates specify an open cylinder. Consequently

```math
 h_n\circ f^n=a_n,\qquad a_n(w)+h_n(w)\ge1.
```

Applying hₙ as a functional gives, for every u in ℱ(M),

```math
 \|T^nu+\delta_w\|\ \ge\ a_n(u)+h_n(w)
 \ \ge\ 1-\|u-\delta_w\|.
```

Here aₙ(u) denotes the dual pairing. Thus no positive iterate sends any member of the open ball of radius 1/3 about δ_w into the ball of that radius about −δ_w. This proves the second assertion of Theorem 2. □

# 5. Chaotic free operators

An operator is chaotic when it has a dense orbit and a dense set of periodic vectors. It is frequently hypercyclic if there is a vector whose orbit visits each nonempty open set at a set of times of positive lower density.

**Proposition 3.** There is a chaotic Lipschitz-free operator which is not frequently hypercyclic.

This answers the question recorded in [3, Question 5.1]. The counterexample is a consequence of Menet's linear example [4].

**Proof.** Let S be a chaotic bounded linear operator on a separable Banach space X which is not frequently hypercyclic, as in [4]. We can pass to the underlying real space without changing any of these orbit properties. Let M = X with base point 0 and f = S. Periodic points y give periodic vectors δᵧ, and any finite sum of these vectors is periodic by taking a common multiple of their periods. Hence T has dense periodic vectors.

To check (2), it suffices by the common Lipschitz bounds to consider a finite list of periodic points yᵢ. Let r be a common period and z a hypercyclic vector for S. For each i choose an iterate of z at time mᵢ within ε/3 of yᵢ. We can choose v arbitrarily close to zero and a positive multiple n of r with Sⁿv arbitrarily close to z. Indeed, take u sufficiently small and N ≥ r such that Sᴺu is close to z, using transitivity and the dense tails of a hypercyclic orbit. Set n = r⌊N/r⌋ and v = Sᴺ⁻ⁿu. Only finitely many operators act on u in this last step.

Choose the two tolerances so that

```math
 \|S^{m_i}v\|<\varepsilon/3,\qquad
 \|S^{m_i}(S^nv-z)\|<\varepsilon/3 \quad\text{for every }i.
```

Use the iterate of v at time mᵢ as the shortcut preimage, then take an ordinary edge to yᵢ. This gives

```math
 c_n(y_i)=b_n(y_i)\le
 \|S^{m_i}v\|+\|S^{n+m_i}v-y_i\|<\varepsilon .
```

Theorem 1 now proves hypercyclicity. Finally, the bounded linear map β from ℱ(X) to X given by βδₓ = x is onto and intertwines T with S. A frequently hypercyclic vector for T would therefore give one for S by taking inverse images of nonempty open sets under β. This is impossible. □

# References

[1] Christian Cobollo, Romuald Ernst, Quentin Menet and Alfred Peris. [Hypercyclicity and Lipschitz-free operators](https://arxiv.org/abs/2609.17874v1), 2026. See the targeting property and Section 5, including Problem 5.1 and the weak mixing question attributed there to Abbar, Coine and Petitjean.

[2] Christian Bargetz and Leon Kügler. [Some observations on transitivity of Lipschitz operators](https://arxiv.org/abs/2609.07921v2), 2026. See the question in the abstract.

[3] Christian Cobollo Gómez. [Geometric Structures in Banach Spaces. Differentiability, Operators and their Dynamics](https://riunet.upv.es/server/api/core/bitstreams/e5608006-65bf-48d5-a31c-a0595dd95708/content), doctoral thesis, 2025. Question 5.1, p. 167, as reported in [Open Problems Catalog, entry 2743](https://github.com/10m-u/open-problems-catalog).

[4] Quentin Menet. Linear chaos and frequent hypercyclicity. Transactions of the American Mathematical Society 369 (2017), 4977–4994.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proofs and wrote the manuscript.
