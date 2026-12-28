# Factor of iid perfect matchings on one-ended Cayley graphs

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** Every one-ended Cayley graph admits a factor of independent identically distributed labels that is almost surely a perfect matching. This answers Question 1.5 of Bowen, Kun and Sabok, arising from a question of Lyons and Nazarov. We prove the stronger conclusion of equivariance under the full automorphism group for every amenable one-ended vertex-transitive graph. In the nonbipartite case, we repair an arbitrary partial matching to obtain a feasible point of the fractional perfect matching polytope at a cost that vanishes with distance from the uncovered vertices. Short odd cycles correct the degree equations. One-endedness provides just enough local redundancy in edge cuts to preserve every odd-set inequality. Applying Edmonds’ theorem inside finite random cells and summing the costs of successive repairs yields an integral matching in the limit.

# 1. The question and the result

Let G be an infinite connected locally finite simple graph. Give each vertex an independent uniform label in [0,1]. For a subgroup H of Aut(G), a factor of iid is a measurable function of these labels commuting with H. The function may use the entire configuration. A matching is perfect if it covers every vertex. A graph has one end if deleting any finite vertex set leaves just one infinite component.

**Theorem 1.** Every one-ended Cayley graph of a finitely generated group Γ with a finite symmetric generating set admits a Γ-equivariant factor of iid perfect matching.

**Theorem 2.** Every amenable one-ended vertex-transitive graph admits an Aut(G)-equivariant factor of iid perfect matching.

Theorem 1 answers [3, Question 1.5]. Lyons and Nazarov [1] posed the general existence question and treated nonamenable groups in the bipartite case. Csóka and Lippner [2] proved existence for every nonamenable Cayley graph. Bowen, Kun and Sabok [3] settled the bipartite Cayley graph question and proved a matching theorem for one-ended regular bipartite hyperfinite graphings. The missing case of Theorem 1 is amenable and nonbipartite. Specific families have also been treated by other methods, including abelian groups [4] and several nonabelian families in the recent problem collection [6].

The restriction on ends matters. Even the nearest-neighbor graph of the integers admits no such factor. There are only two perfect matchings, interchanged by translation by one and preserved by translation by two. A factor would contradict ergodicity of the shift by two. For a contrasting example, Theorem 1 applies to the standard Cayley graph of the solvable Baumslag–Solitar group BS(1,2). Indeed its relation gives a closed odd walk. Its description as the semidirect product of the additive group ℤ[1/2] by ℤ acting by powers of two shows it is solvable and hence amenable. It is not virtually cyclic, since it contains a non-finitely generated subgroup, so the ends theorem for finitely generated groups gives one end.

## 1.1. Why almost perfect matchings are insufficient

In an amenable graph one can cut the graph into finite cells with arbitrarily small probability of cutting an edge. In a regular vertex-transitive graph the constant weight 1/d on every edge is a fractional perfect matching, where d is the degree. It also satisfies all the odd-set inequalities needed to sample a matching inside each cell. This gives matchings with arbitrarily small probability of leaving a given vertex uncovered. The same approximation works on the integers. It gives no control of the distance between two successive matchings.

The essential step is a repair theorem. Given a matching M, write U for its uncovered vertices. We construct edge weights f with the following properties, where ∂A is the set of edges with exactly one end in A.

```math
 \begin{aligned}
 & f(e)\ge 0,\qquad \sum_{e\ni x} f(e)=1,\\
 & \sum_{e\in\partial A}f(e)\ge 1
       &&\text{for every finite odd set }A,\\
 & 1-f(e)\le p(\operatorname{dist}(e,U))
       &&\text{for } e\in M .
 \end{aligned}
 \tag{1}
```

Here p is a fixed function tending to zero at infinity. Thus most old matching edges survive rounding when U is sparse. This does not prescribe which defects are paired, or route any path between them.

We start with a mixture of M and the uniform weighting. Its mixing parameter changes slowly with distance to U. It equals one at each defect. This leaves a small error in the degree equation at every vertex. On an odd cycle one can add alternating edge weights and change the degree sum at just the base point. These corrections can be superimposed with small relative cost.

The second line of (1) is the more delicate condition. If an odd set is covered by M, at least one matching edge crosses its boundary. An isolated crossing might lose more weight than the other boundary edges recover. We show that, apart from elementary exceptions, at least d other boundary edges occur within a fixed distance of that crossing. They contribute enough because the mixing parameter changes slowly. When a connected set contains a defect we use a different estimate. Its boundary size grows uniformly with its volume. We choose the mixing profile to decay slowly enough that the whole boundary carries at least unit weight.

# 2. Edge cuts in a one-ended graph

In Sections 2 and 3 let G be vertex-transitive and one-ended, of degree d. Amenability will only enter in Section 4. All distances are graph distances. For a set of vertices U, distance from an edge to U means the lesser of the distances of its two endpoints. An edge boundary is counted without orientation.

**Lemma 3 (small cuts).** Every nonempty finite A has at least d boundary edges. If some finite A of size at least two has exactly d boundary edges, then G admits an Aut(G)-equivariant factor of iid perfect matching.

**Proof.** Let λ be the minimum boundary size of a nonempty finite set, so λ ≤ d. Choose a minimizer A of smallest size. Any two of its automorphic images are disjoint or equal. Indeed, if they overlap, submodularity of the cut size makes their intersection and union minimizers, so minimality forces equality.

Consequently the images partition the graph, and the setwise stabilizer of A acts transitively on A. If m is its size and b the common number of neighbors outside A, then

```math
 \lambda=mb,\qquad b\ge 1,\qquad b\ge d+1-m .
```

Thus m ≤ d, and λ ≥ m(d+1−m) ≥ d. In particular λ = d.

Now suppose a nonsingleton finite set with boundary d exists. Choose such a set A of smallest size m. Counting internal degrees gives m ≥ d, since m(d+1−m) > d for 1 < m < d. An infinite one-ended transitive graph has d ≥ 3. If two distinct images A and B meet, their intersection and union again have boundary d. The same holds for both differences, using the second cut inequality

```math
 |\partial(A\setminus B)|+|\partial(B\setminus A)|
 \le |\partial A|+|\partial B| .
```

These inequalities follow by counting edges between the four regions of the two sets. The nonempty intersection and A minus B must both be singletons by minimality, contradicting m ≥ 3. The images again form an invariant partition. As above mb = d, so m = d and b = 1. Every part is a clique. The edges between distinct parts form an invariant perfect matching. ∎

Henceforth suppose that every nonsingleton finite set has at least d+1 boundary edges.

**Lemma 4 (two uses of one end).** There is a finite R with the following property. If A is finite and e ∈ ∂A has endpoints x ∈ A and y outside A, and both x and y have a neighbor on their own side of the cut, then at least d+1 edges of ∂A, including e, have both endpoints in B(x,R). Here and below graph balls are closed. In addition,

```math
 L(n)=\min \{ |\partial A|: A\text{ finite connected},\ |A|\ge n\}
 \longrightarrow\infty .
 \tag{2}
```

**Proof.** A cut with finitely many crossing edges has a finite side. Otherwise deleting the endpoints of the crossing edges would leave an infinite component on each side, since only finitely many components can result from deleting finitely many vertices. This contradicts one-endedness.

If the first assertion fails, take counterexamples at increasing radii and move x to a fixed origin o by automorphisms. By local finiteness pass to a fixed y and to pointwise convergence of the indicators of the sets. The limiting cut has both sides of size at least two, because of the neighbors at x and y. Every finite collection of its boundary edges eventually occurs inside the tested balls. There are therefore at most d such edges. This contradicts the preceding paragraph and our exclusion of nonsingleton minimum cuts.

For (2), suppose that there are finite connected sets of unbounded size with uniformly bounded boundary. For each choose a crossing edge leading to the infinite complementary component. Move its inner endpoint to o and pass to a limit as before. The inner endpoint has arbitrarily long simple paths on its own side in the limit, by connectedness, unbounded size and local finiteness. So does the outer endpoint, by its choice. The limiting cut has finite boundary and two infinite sides, another contradiction. ∎

The condition on both endpoints in the first assertion is essential. A large connected set can surround a single missing vertex. We will use the degree equation itself at any such vertex.

# 3. Fractional repair with a decaying cost

**Proposition 5.** Assume G is nonbipartite and has no nonsingleton finite set with boundary d. There exists a nonincreasing function p from the nonnegative integers to (0,1], with p(0) = 1 and p(n) tending to zero, such that every matching M admits weights satisfying (1). The weights can be chosen measurably and equivariantly under Aut(G) as a function of M alone. Set p(∞) = 0.

**Proof.** Fix an odd length ℓ for which G contains a simple cycle of length ℓ. Every vertex lies on such a cycle by transitivity. Put H equal to the size of B(o,ℓ+1). Choose ε in (0,1) and a > 1 satisfying

```math
 (d+1)(1-\varepsilon)a^{-R-1}\ge d,
 \qquad
 \tfrac12 H(a-1)a^{\ell+1}\le\varepsilon/d .
 \tag{3}
```

First choose ε with (d+1)(1−ε) > d, then take a close enough to one. With L as in (2), put

```math
 \begin{aligned}
 b_0&=1,\qquad b_n=\min\{1,(d+1)/L(n)\}\quad(n\ge1),\\
 p(n)&=\max_{0\le j\le n} a^{j-n} b_j .
 \end{aligned}
 \tag{4}
```

Since b is nonincreasing and tends to zero, p also has these properties. Indeed p(n+1) is the larger of bₙ₊₁ and p(n)/a, and the contribution from any finite initial segment tends to zero. In particular

```math
 p(n)/a\le p(n+1)\le p(n),\qquad p(n)L(n)\ge d+1\quad(n\ge 2).
 \tag{5}
```

For the last inequality use L(n) ≥ d+1 when n ≥ 2.

**The approximate weights.** If U is empty take f to be the indicator of M. Otherwise define

```math
 t_x=p(\operatorname{dist}(x,U)),\quad
 t_e=\max(t_x,t_y)\ \ (e=xy),\quad
 g(e)=(1-t_e)\mathbf1_M(e)+t_e/d .
 \tag{6}
```

Write rₓ = 1 − ∑_{e∋x} g(e). At uncovered vertices tₓ = 1, so rₓ = 0. At a covered vertex, let e₀ be its matching edge. Then

```math
 r_x=t_{e_0}-\frac1d\sum_{e\ni x}t_e,\qquad
 |r_x|\le (a-1)t_x ,
```

because every incident edge parameter lies between tₓ and atₓ.

**Correcting the degrees.** On a cycle of length ℓ through x, assign the edges in order starting at x the alternating numbers

```math
 \tfrac12,\ -\tfrac12,\ \tfrac12,\ \ldots,\ \tfrac12 .
```

Set the coefficients off the cycle to zero. The sum at x is one, the sum at every other vertex zero. Either traversal gives the same coefficients. Let hₓ be their average over all length-ℓ cycles through x. This removes the choice of a cycle, preserves the degree sums, and gives coefficients of absolute value at most 1/2.

Set

```math
 f(e)=g(e)+\sum_x r_x h_x(e).
 \tag{7}
```

At most H terms contribute to each edge. Each contributing x satisfies tₓ ≤ a^{ℓ+1} tₑ by (5). By (3) the correction has magnitude at most ε tₑ/d. The sums at vertices are now one, and

```math
 f(e)\ \ge\ (1-t_e)\mathbf1_M(e)+(1-\varepsilon)t_e/d .
 \tag{8}
```

This gives nonnegativity as well as the cost bound in (1). It remains to check the odd cuts. That step is necessary because local degree corrections on an odd cycle alone need not preserve the matching polytope.

**Cuts around uncovered vertices.** It suffices to check finite connected odd sets A. Any finite odd set has an odd connected component, and its boundary is contained in the original boundary. If A is a singleton or its complement has an isolated vertex, the sum over the cut is at least one by the corrected degree equation. We may therefore assume that neither exception occurs.

Let n = |A|. If A meets U, each inner endpoint of its boundary can be reached from a defect in at most n−1 steps inside A. Thus every boundary edge has tₑ ≥ p(n), and (5), (8) give

```math
 \sum_{e\in\partial A} f(e)
 \ge \frac{1-\varepsilon}{d}\,p(n)L(n)
 \ge \frac{(1-\varepsilon)(d+1)}d \ge 1 .
 \tag{9}
```

**Cuts away from uncovered vertices.** If A avoids U, parity gives a matching edge e crossing ∂A. Its two endpoints have neighbors on their own sides by the exclusions above. Choose d+1 edges from Lemma 4, including e. On each of them the parameter is at least a^{−R−1} tₑ by (5). Retain the first term of (8) on e and the second term on all chosen edges. By (3),

```math
 \sum_{e'\in\partial A} f(e')
 \ \ge\ 1-t_e+
   \frac{(1-\varepsilon)(d+1)}{d\,a^{R+1}}\,t_e
 \ \ge\ 1 .
 \tag{10}
```

This proves (1). All operations in (4)–(7) are measurable and invariant under relabeling by automorphisms. ∎

# 4. Finite cells and integral repair

We use amenability in its graph form. For every η > 0 there is a finite nonempty vertex set F with |∂F| < η|F|. We give the finite partition argument to ensure that all choices commute with the full automorphism group.

**Lemma 6 (finite cells).** On an amenable vertex-transitive graph, for every η > 0 there is an Aut(G)-factor of iid partition into finite cells of bounded diameter such that the probability of o having a neighbor in a different cell is at most η.

**Proof.** For any nonnegative automorphism-invariant kernel K(x,y) of bounded range with finite values, the row and column sums coincide,

```math
 \sum_y K(o,y)=\sum_x K(x,o).
 \tag{11}
```

Indeed each sum is constant in its base point. Sum over a Følner set and cancel the pairs with both endpoints inside. The absolute error is bounded by a constant depending on K and G times the number of boundary edges, since any remaining pair is within a fixed distance of the boundary. Divide by the volume and take a Følner sequence.

Take a finite F containing o. For z a vertex, let q_z(x) be the fraction of distinct images of F under automorphisms carrying o to z which contain x. There are only finitely many such images because they lie in a ball of fixed radius about z. This defines an invariant kernel q and

```math
 \sum_x q_z(x)=|F|,\qquad
 \sum_x\sum_{y\sim x}|q_z(x)-q_z(y)|\le 2|\partial F|.
```

The second inequality follows by averaging indicators. Apply (11) first to q and then to the kernel with arguments z,x defined by the inner sum in the second expression. Consequently

```math
 p_x(z)=q_z(x)/|F|
```

is a probability distribution in z for every x, with

```math
 \sum_{y\sim o}\sum_z |p_o(z)-p_y(z)|
 \le 2|\partial F|/|F| .
 \tag{12}
```

Use independent mean-one exponential random variables E_z at the vertices. Let x choose the center z minimizing E_z/pₓ(z), ignoring zero weights, and group vertices by the chosen center. Almost surely all choices are unique. Each cell is confined to a fixed-radius ball about its center.

To bound disagreements for two probability vectors u,v, use the same exponentials. For c_z = min(u_z,v_z) > 0 and C_w = max(u_w,v_w), the event that E_z/c_z is smaller than all E_w/C_w for w distinct from z guarantees both choices are z. This has probability

```math
 \frac{c_z}{c_z+\sum_{w\ne z} C_w}
 \ \ge\ \frac{c_z}{\sum_w C_w}.
```

Summing over z bounds the disagreement probability by

```math
 1-\frac{\sum c_z}{\sum C_z}\le \sum_z|u_z-v_z| .
```

Use the union bound, (12), and a choice of F with 2|∂F|/|F| ≤ η. ∎

**Lemma 7 (rounding with prescribed edge probabilities).** Suppose f satisfies the first two lines of (1). On any partition into finite cells, we can sample a matching inside the cells so that each edge internal to a cell is selected with conditional probability f(e). This sampling is equivariant with fresh iid labels, conditional on f and the partition.

**Proof.** In a finite cell C use the induced subgraph and the restriction of f. The degree sums there are at most one. For each odd A contained in C, the sum over internal edges satisfies

```math
 2\sum_{e\in E(A)} f(e)
 = |A|-\sum_{e\in\partial_G A} f(e)\le |A|-1 .
```

The boundary here is taken in the whole graph. These inequalities and nonnegativity put the restricted vector in the convex hull of matchings by Edmonds’ matching polytope theorem [5].

For measurability, order the vertices of each cell by fresh independent continuous labels. List the affinely independent subfamilies of its matching vectors in a fixed order for this labeled finite graph. Take the first whose convex hull contains the vector. Such a family exists by elimination of affine dependencies. Its barycentric coordinates are measurable functions of the vector. Sample from them using a second independent uniform label at the first vertex of the cell. Taking the union over the cells gives the matching. ∎

If x and all its neighbors belong to one cell, the internal edge probabilities at x sum to one, so x is covered with conditional probability one. Moreover, if x was already covered by e ∈ M, the conditional probability of losing e is then at most p(dist(e,U)) by Proposition 5. We now arrange that these losses are summable.

# 5. The limiting matching

**Proof of Theorem 2, nonbipartite case.** Use Lemma 3 if there is a nonsingleton minimum cut. Otherwise let p be the function in Proposition 5. Fix an increasing sequence of integers rⱼ with p(rⱼ) ≤ 2⁻ʲ, for j ≥ 1. Choose numbers ηⱼ satisfying

```math
 0<\eta_j\le 2^{-j}/|B(o,r_j+1)|.
 \tag{13}
```

One iid labeling supplies a countable sequence of independent iid label fields, by splitting binary digits. Start with the empty matching M₀. Given Mⱼ₋₁, repair it by Proposition 5, apply Lemma 6 with ηⱼ, and round by Lemma 7 to get Mⱼ. Use fresh fields for the partition and the rounding at each stage. If Uⱼ denotes the uncovered set of Mⱼ, then for every vertex x

```math
 \mathbb P(x\in U_j)\le\eta_j.
 \tag{14}
```

This follows directly from the preceding observation. It does not require that the previous matching have few defects.

Let Mⱼ(x) denote the partner of x, with a separate symbol for no partner. If Uⱼ misses B(o,rⱼ+1), then o is matched and its matching edge has distance at least rⱼ from Uⱼ. Unless o has a neighbor across the next partition, its partner changes with conditional probability at most p(rⱼ). Thus

```math
 \begin{aligned}
 \mathbb P\{M_{j+1}(o)\ne M_j(o)\}
 &\le |B(o,r_j+1)|\eta_j+\eta_{j+1}+p(r_j)\\
 &\le 2^{1-j}+\eta_{j+1}.
 \end{aligned}
```

The series is summable. By Borel–Cantelli and transitivity all vertices almost surely have eventually constant partners, simultaneously, since the graph is countable. By (14) none is eventually uncovered. The vertexwise limit is a perfect matching. It is an equivariant measurable function of the iid labels, with the empty matching as a fallback off the invariant event of simultaneous success. ∎

**Proof of Theorem 2, bipartite case.** We give the graphing reduction because the desired symmetry is the full automorphism group. Consider the space of isomorphism classes of G with distinct iid labels and a distinguished root, with law given by rooting at o. Join two states when the root moves along an edge with all labels unchanged. This is a standard Borel graph, described by its labeled finite rooted balls. Equivalently one can take the quotient of the space of distinct labelings by the compact stabilizer of o. Distinct labels ensure each component is a copy of G.

The rooted law makes this graph probability preserving. For a bounded nonnegative Borel function on directed edges of the rooted graph, average its value on the move from x to y over iid labelings, taking zero off neighboring pairs. This gives an invariant kernel to which (11) applies. The resulting equality of the two integrals is invariance of the edge measure under reversal, the graphing condition.

The graphing is hyperfinite. Indeed the iid labels yield the partitions of Lemma 6 for η = 2⁻ʲ. Keep the edges internal to the cells of every partition from index j onwards. These increasing Borel subgraphs have finite components and exhaust the graph on a conull invariant set, by summability and countability. All constructions can be performed off a single invariant null set of failures of uniqueness in the random choices.

Now apply Bowen, Kun and Sabok [3, Corollary 1.2] to this regular hyperfinite one-ended bipartite graphing. Its measurable perfect matching, restricted to a conull invariant set, specifies the partner of each root. Reading this rule at every vertex gives an Aut(G)-equivariant perfect matching almost surely. ∎

**Proof of Theorem 1.** An amenable group has amenable Cayley graphs, so Theorem 2 applies. For nonamenable groups use Csóka and Lippner [2]. ∎

# 6. Scope

The argument for nonbipartite graphs uses one end twice. A boundary that is locally too sparse would converge to a finite cut separating two nonsingleton sets. A bounded sequence of boundaries enclosing larger and larger connected regions would converge to a finite cut with two infinite sides. These are exactly the obstructions addressed in Lemma 4. The argument uses no quantitative lower bound on the rate of growth of L(n). The ability to choose an arbitrarily small next defect probability is what permits the slowly decaying profile in (4).

The construction gives measurability. Almost sure stabilization of the partner at a vertex does not supply a finite certificate of stabilization, and we make no finitary assertion. The two-ended classification is a separate question. We use no classification of generating sets and no result about two-ended groups in the proof.

# References

1. Russell Lyons and Fedor Nazarov. [Perfect matchings as IID factors on non-amenable groups](https://arxiv.org/abs/0911.0092). European Journal of Combinatorics 32 (2011), 1115–1125. See Section 1.

2. Endre Csóka and Gábor Lippner. [Invariant random perfect matchings in Cayley graphs](https://arxiv.org/abs/1211.2374). Groups, Geometry, and Dynamics 11 (2017), 211–243.

3. Matthew Bowen, Gábor Kun and Marcin Sabok. [Perfect matchings in hyperfinite graphings](https://arxiv.org/abs/2106.01988). See Corollary 1.2, Theorem 1.4 and Question 1.5.

4. Felix Weilacher. [Borel edge colorings for finite-dimensional groups](https://arxiv.org/abs/2104.14646). Israel Journal of Mathematics 263 (2024), 737–780.

5. Jack Edmonds. Maximum matching and a polyhedron with 0,1-vertices. Journal of Research of the National Bureau of Standards B 69B (1965), 125–130. [DOI](https://doi.org/10.6028/jres.069B.013).

6. Paata Ivanisvili, curator. [Nazarov problems, N196](https://github.com/paatai/nazarov-problems/tree/main/targets/fiid-matchings). Problem statements, related examples and case analyses, December 2026.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the repair argument and wrote the manuscript.
