# A Lipschitz-free space with pairwise nonisomorphic finite powers

**Wentao Li and Codex (OpenAI) · 28 December 2026**

We construct a countable compact metric space M with a single accumulation point such that the positive finite powers of its Lipschitz-free space are pairwise nonisomorphic. The same conclusion holds for the Banach space of real Lipschitz functions on M vanishing at the accumulation point. In particular, an infinite Lipschitz-free space need not be isomorphic to its countable ℓ₁-sum. The proof uses a normalized trace on the edges of finite graphs. Long cycles make this trace insensitive to the choice of a lift. A separate factorization theorem makes the contribution of all larger graphs negligible.

# 1. The square and the countable sum

For a pointed metric space M let Lip₀(M) be the Banach space of real Lipschitz functions vanishing at its basepoint, with norm the Lipschitz constant. Its canonical predual is the Lipschitz-free space

```math
 \mathcal F(M)=\overline{\operatorname{span}}\{\delta_x:x\in M\}
                  \subseteq\operatorname{Lip}_0(M)^*,
 \qquad \delta_x(f)=f(x).
```

We use ≅ for bounded linear isomorphism with bounded inverse. Finite powers can be given any of the usual product norms.

**Theorem 1.** There is an infinite countable compact metric space M, with exactly one accumulation point, such that for all distinct positive integers a and b,

```math
 \mathcal F(M)^a\not\cong\mathcal F(M)^b
 \quad\text{and}\quad
 \operatorname{Lip}_0(M)^a\not\cong\operatorname{Lip}_0(M)^b .
```

In particular,

```math
 \boxed{\mathcal F(M)\not\cong
        \left(\bigoplus_{j=1}^{\infty}\mathcal F(M)\right)_{\ell_1}.}
```

Indeed, splitting the indices into odd and even gives an isometric decomposition of the countable sum into two copies of itself. The analogous countable ℓ∞-sum assertion fails for Lip₀(M).

Aliaga and Medina [1, Question 2] ask whether the countable ℓ₁-sum isomorphism holds for every infinite metric space. Their positive results include nets in Banach spaces, extending a circle of results on free spaces over Banach spaces [2, 4]. Our example consists of finite graphs, rescaled and joined at a single point. It also shows why a decomposition into finite-dimensional summands alone gives no such isomorphism.

**Where the multiplicity is recorded.** A connected graph G has a quotient map from ℓ₁ of its edges onto ℱ(G). An operator on ℱ(G) can be lifted by choosing a flow independently for each edge. Different choices differ by circulations. If every cycle has length at least g, a circulation of mass one has coefficient at most 1/g on any edge. This is the reason to take the trace before passing to the quotient.

An isomorphism between two sums could still move a whole block through other blocks. To detect the original block we must show that a round trip through its complement has negligible normalized trace. Earlier blocks have small total rank. For later blocks the key assertion is Theorem 3 below. Every operator from a sufficiently late block to a fixed finite-dimensional space factors uniformly through ℓ₁. The dimension of the target affects when the assertion starts to hold, while the norm bound is absolute. This distinction permits us to pass to a single subsequence of graphs and test every fixed multiplicity.

# 2. A trace estimate for graph quotients

Orient each edge of a finite connected simple graph G arbitrarily. Write V, E, N and m for its vertex set, oriented edge set, vertex count and edge count. Use shortest path distance with all edge lengths one. Fix a vertex o as basepoint. The map

```math
 q_G:\ell_1(E)\longrightarrow Y_G=\mathcal F(V),
 \qquad e_{uv}\longmapsto\delta_v-\delta_u
```

is a metric quotient. In fact its adjoint takes a function to its edge differences and is isometric, since the graph is connected. These spaces are finite-dimensional. In particular every vector in the quotient has a lift of the same norm. The kernel consists of signed flows with zero divergence at every vertex. Vanishing away from o also forces vanishing at o by summing the divergences.

**Lemma 2.** Suppose G has girth g. If w belongs to the kernel of the graph quotient, then

```math
 \|w\|_\infty\le g^{-1}\|w\|_1 .
```

Consequently, for the ℓ₁-sum of a copies of the edge quotient, any operator D into the kernel of the direct sum quotient, acting on the a copies of the edge space, satisfies

```math
 |\operatorname{tr}D|\le \frac{am}{g}\|D\|.
 \tag{1}
```

**Proof.** Reverse edges where the flow is negative. A nonnegative circulation decomposes into positive multiples of simple directed cycles. Follow positive edges until a vertex repeats, subtract the least weight on that cycle and repeat. Each step removes an edge, with no cancellation in the total mass. The coefficient of any one edge is at most the sum of the cycle weights, whereas the total mass is at least g times this sum. For (1), apply the estimate to the appropriate component of each column of D and add the diagonal bounds. □

For a bounded operator T write γ₁(T) for the infimum of the products of norms in all factorizations through ℓ₁, allowing a finite set of coordinates. We will use the following elementary consequence. Let Q be the quotient of a copies just considered. If W acts on the quotient and factors through ℓ₁ with product of norms at most L, one may lift WQ to an operator C on the edge space such that

```math
 QC=WQ,\qquad \|C\|\le L,\qquad
 \operatorname{rank} C\le a(N-1).
 \tag{2}
```

Indeed write W = UV through ℓ₁, lift each column of U with its norm unchanged and let C be the lifted U composed with VQ. The last factor Q gives the rank bound. An operator of rank r on a finite-dimensional normed space has trace at most r times its norm in absolute value, by restriction to its range. Thus (2) contributes little to the trace divided by m when m/N is large. A general lift can have rank am.

# 3. Uniform factorization into a fixed target

**Theorem 3.** There is a sequence of finite connected simple graphs with girths and mean degrees both tending to infinity, and an absolute constant C, with the following property. For every positive integer k, all sufficiently late graphs G satisfy

```math
 \gamma_1(T)\le C\|T\|\qquad
 \big(T:Y_G\to Z,\ \dim Z\le k\big).
 \tag{3}
```

Here and below Z is any real Banach space of the indicated dimension. We prove the graph estimates first, then explain how to linearize a Lipschitz map on the small sets singled out by those estimates.

## 3.1. The graphs

For a large integer N put

```math
 d=(\log N)^4,\qquad b=\lceil N/d^{1/3}\rceil,
```

with natural logarithms. We can arrange the following properties simultaneously. Use Γ[A] for the closed one-step neighborhood of A and e(A) for its number of internal edges.

1. The girth tends to infinity with N, and m ≥ Nd/4.

2. Any two disjoint sets of size b have an edge between them.

3. For 1 ≤ |A| ≤ b one has |Γ[A]| ≥ |A| log N.

4. For every nonempty A with |A| ≤ N/d²,

```math
 e(A)\le |A|\left(1+\frac{8\log d}{\log(N/|A|)}\right).
 \tag{4}
```

Properties 2 and 3 imply connectivity, since each component must have more than b vertices and two such components cannot be disjoint.

Start with the random graph on N vertices in which edges occur independently with probability d/N. All assertions in the next three paragraphs hold with probability tending to one. There are at least Nd/3 edges by the binomial lower-tail bound. Each pair in property 2 has more than N edges across it. Indeed the mean is at least N times the cube root of d, so the lower-tail bound beats the at most 3ᴺ possible pairs. For a fixed A of size 1 ≤ a ≤ b and a superset B of size ⌈a·log N⌉, the expected number of edges from A to the complement of B is at least ad/2 for large N. The probability of at most a such edges is at most exp(−cad) for an absolute c > 0. The number of choices for a given a is at most

```math
 N^{a+\lceil ad^{1/4}\rceil}=\exp(o(ad))
```

uniformly in a. Summing over a proves property 3 even after the removal of a matching. The estimates for properties 1 and 2 likewise allow removal of a matching.

For (4), fix a ≤ N/d² and set L = log(N/a), so L ≥ 2 log d. Put h = ⌈a(1 + 8 log d/L)⌉. The probability that some set of size a spans at least h edges is at most

```math
 \binom Na\binom{\binom a2}{h}(d/N)^h
 \le \exp\{a(L+1)+h(1+\log d-L)\}
 \le d^{-2a}.
```

The last inequality holds for large N, since 1 + log d − L ≤ −0.4L and the contribution from the first a edges leaves only a(2 + log d) in the exponent. Sum in a. Edge removal preserves this estimate.

Finally let g = ⌊log N/(10 log d)⌋. Two distinct simple cycles of length at most g that meet would give a connected subgraph on j ≤ 2g vertices with at least j + 1 edges. The probability of such a subgraph is at most

```math
 \sum_{j\le 2g} N^j(j^2d/N)^{j+1}
 \le N^{-1}\sum_{j\le 2g}(d^{3/2})^{j+1}=o(1).
```

Here j² ≤ √d for large N. Consequently one edge from each cycle of length at most g can be deleted as a matching. Choose one resulting graph for each sufficiently large N.

## 3.2. Concentration and small induced subgraphs

Let f from V into Z be 1-Lipschitz. Once N is sufficiently large in terms of k there exists c in Z such that at least half the vertices satisfy ‖f(x) − c‖ ≤ 4. To see this, choose a 1/2-net of the dual unit ball of size at most 5ᵏ by packing disjoint balls of radius 1/4 into the ball of radius 5/4. For each scalar coordinate given by this net, fewer than b vertices lie more than one above its median, by property 2 applied to them and vertices at or below the median. The same estimate holds below the median. Outside a set of size at most 2·5ᵏb, any two vertices differ by at most two in every one of these coordinates. The net norms vectors within a factor of two. Take c to be the image of one of the remaining vertices.

Write h(x) = f(x) − c and u(x) = ‖h(x)‖. The set on which u > 5 has cardinality less than b, by property 2. Every one-step neighbor of a point with u > t + 1 has u > t. Iterating property 3, for every integer R ≥ 16 we have

```math
 \big|\{x:u(x)\ge R\}\big|
 \le b\,d^{-(R-6)/4}\le N d^{-R/8}.
 \tag{5}
```

The first inequality uses the inclusion in {u > R − 1} and the last uses b ≤ N. In particular, on the band

```math
 U_R=\{x:R\le u(x)\le 4R\}
```

every vertex subset A spans at most (1 + 64/R)|A| edges, by (4). This bound for all subsets, including very small ones, is what permits a lift with controlled error on every edge.

## 3.3. A lift on one band

**Lemma 4.** Let H be a finite graph such that each set A of vertices spans at most (1 + 64/R)|A| edges, for an integer R ≥ 16. Suppose a map h into Z has norm at most 4R at every vertex and changes by at most one on an edge. There are a finite index set I, a linear map B from ℓ₁(I) to Z and a map a on the vertices with

```math
 Ba(x)=h(x),\qquad \|B\|\le4,\qquad
 \|a(x)\|_1\le2R,\qquad
 \|a(x)-a(y)\|_1\le266\quad(xy\in E(H)).
 \tag{6}
```

**Proof.** We first choose a random spanning subgraph in which each connected component has at most one cycle and each edge is retained with probability R/(R + 64). To do this, make a bipartite graph with R copies of each edge on the left and R + 64 copies of each vertex on the right. Connect all copies of an edge to all copies of its endpoints. Hall's condition follows from the bound on internal edges applied to the set of endpoints of any collection on the left.

A matching covering the left side assigns each edge R endpoint tokens and each vertex at most R + 64 tokens. In the resulting bipartite multigraph between the original edges and vertices, color the incidences properly with R + 64 colors. For completeness, add dummy vertices to balance the sides and pair missing degrees across the sides until the graph is regular. Hall's theorem gives a perfect matching in each nonempty regular bipartite graph. Repeated removal gives the asserted coloring. Select a uniform color. The selected edges have distinct assigned endpoints and hence every connected component has at most as many edges as vertices.

In each component with a cycle, remove a uniformly chosen cycle edge. Conditional on the selected subgraph, the expected tree distance between the ends of any retained edge is at most two. For a cycle of length l the distance is one unless that edge is removed, in which case it is l − 1 with probability 1/l. Edges off the cycle have distance one.

Root each of the resulting trees and cut between successive depths whenever the child's depth is in a uniform residue class modulo R. The resulting pieces are rooted trees of height less than R. On the outcome just chosen use one coordinate for each piece root and one for each uncut tree edge. Assign to x the vector with coefficient R at the root of its piece and coefficient one on the path from that root to x. Send a root coordinate linearly to its h-value divided by R and a path coordinate to the h-increment in the direction away from the root. The coefficients telescope to h(x), the vector has norm at most 2R and the linear map has norm at most four.

Two adjacent vertices of the tree before the depth cuts have expected vector distance at most five. An uncut edge costs one, and a cut costs at most 4R with probability 1/R. Summing along the tree path gives conditional expected cost at most ten for each edge retained in the first selection, averaging also over the cycle deletion. A discarded edge costs at most 4R, so the unconditional bound is

```math
 10+4R\,\frac{64}{R+64}\le266 .
```

Take the ℓ₁ direct sum over the finitely many outcomes, weighting each vector by the probability of its outcome and using the corresponding linear map on each summand. This preserves the norm bound on B and gives exactly (6). □

## 3.4. Putting the bands together

Use R = 16, 32, 64, … . Let ψᴿ be the continuous piecewise linear tent which vanishes off [R,4R], has value one at 2R and is linear on each side. The sum of the tents equals one above 32. Let ψ⁰ be the complementary function on the nonnegative half-line, equal to one up to 16 and decreasing linearly to zero at 32.

Apply Lemma 4 to the graph induced by each nonempty band, with h from Section 3.2. Multiply a(x) there by ψᴿ(u(x)) and extend the resulting vector by zero outside it. Its image is exactly ψᴿ(u(x))h(x). On every edge the new vector difference has norm at most 268, since the multiplier is 1/R-Lipschitz and ‖a(x)‖₁ ≤ 2R. If just one endpoint lies in the band, the multiplier is at most 1/R there, giving the same estimate. Multiplying before extending by zero avoids a large jump at the edge of the band.

For the low band take the vector eₓ in ℓ₁(V) and send its coordinate to ψ⁰(u(x))h(x). This linear map has norm at most 32. In the direct sum of all these lifts the vector map A changes by at most 2 + 4·268 on an edge, since only two positive tents can occur at each endpoint. The output operator B has norm at most 32 and BA = h.

If f(o) = 0, then B(A(x) − A(o)) = f(x). The centered vector map induces a linear map on ℱ(V) with norm its Lipschitz constant, as follows by testing against the dual unit ball of the range. Applying this to f(x) = Tδₓ for an operator of norm one proves Theorem 3, for example with C = 35000. □

# 4. Detecting a block in the presence of all the others

Choose a subsequence Gᵢ of Theorem 3. Write Nᵢ, mᵢ and gᵢ for the vertex count, edge count and girth, and Yᵢ for the corresponding free space. We choose the subsequence recursively so that

```math
 m_i\ge i^2\sum_{j<i}m_j,
 \qquad
 \gamma_1(T)\le C\|T\|
 \quad\text{for }T:Y_j\to Z,\ j>i,\ \dim Z\le iN_i .
 \tag{7}
```

At each step only finitely many earlier target dimensions have to be accommodated. Also gᵢ tends to infinity and Nᵢ/mᵢ tends to zero.

Let u and v be bounded sequences of nonnegative integers. Consider

```math
 X_u=\left(\bigoplus_{i\ge1}Y_i^{\,u_i}\right)_{\ell_1},
 \qquad
 X_v=\left(\bigoplus_{i\ge1}Y_i^{\,v_i}\right)_{\ell_1},
 \tag{8}
```

where a zero multiplicity means omission. Within each block the sum norm is used as well.

**Theorem 5.** If Xᵤ and Xᵥ are isomorphic, or if their duals are isomorphic, then uᵢ = vᵢ for all sufficiently large i. Conversely, if both sequences have infinite support, eventual equality gives both isomorphisms.

We prove the necessity for the duals. This suffices also for the original spaces by taking adjoints. In particular, the proof places no continuity requirement in the weak-star topologies on a proposed isomorphism of the duals.

Let L bound the multiplicities. Fix i ≥ L. Denote the distinguished blocks by U and V, with multiplicities a = uᵢ and b = vᵢ. For each sum call the part before i the head, and that after i the tail. We use the same splitting on the biduals, identifying the head and the distinguished block with their biduals by finite dimensionality.

An isomorphism of the duals and its inverse give, on taking adjoints in the appropriate order, inverse operators

```math
 S:X_u^{**}\longrightarrow X_v^{**},\qquad
 T:X_v^{**}\longrightarrow X_u^{**}
```

of norms at most K, independent of i. Let A from U to V and B from V to U be their distinguished matrix entries. Inserting the three coordinate projections into TS and ST yields

```math
 I_U=BA+H_U+W_U,\qquad I_V=AB+H_V+W_V .
 \tag{9}
```

The H terms pass through the respective opposite heads. They have norm at most K² and rank at most L times the sum of Nⱼ over j < i. The W terms pass through opposite bidual tails.

**The tail estimate.** We give the details for the first tail term in (9). Let Z be the tail of Xᵥ. The map from its bidual to U in this composition is the second adjoint of a map R from Z to U of norm at most K. Indeed it is the adjoint of a map from U∗ to Z∗, and the target U is finite-dimensional. This is where using actual adjoints S and T matters.

By (7) each restriction of R to a single copy of a later block factors through ℓ₁ with product at most 2CK. After rescaling, the first maps have norm at most one and the last maps have norm at most 2CK. Take the ℓ₁-sum of the first maps and sum the outputs of the last maps. This gives a factorization of R through ℓ₁ with the same bound, even with arbitrarily many later summands.

Let J from U to Z∗∗ be the first map in the tail term. By the principle of local reflexivity [3] there exists a linear map D from J(U) to Z of norm at most two preserving all pairings with the finite-dimensional subspace R∗(U∗) of Z∗. It follows by testing against every functional in U∗ that

```math
 W_U=R^{**}J=RDJ,\qquad
 \gamma_1(W_U)\le4CK^2 .
 \tag{10}
```

The same argument applies to the second tail term. For an isomorphism of the original spaces one may work directly in (8), in which case local reflexivity is unnecessary.

**Taking the trace.** Use the quotient Qᵤ from the a edge spaces onto U and Qᵥ from the b edge spaces onto V. Lift A and B to rectangular maps between the edge spaces, denoted by hats, by lifting the images of the unit vectors under AQᵤ and BQᵥ. They have norms at most K. To lift a head term, first lift its map into the opposite head from the distinguished edge space to the head edge space, again one column at a time. Next lift the map out of that head from its edge space to the distinguished edge space. Composing these two rectangular lifts preserves the bound K² and gives rank at most

```math
 L\sum_{j<i}m_j .
```

The use of the head edge space avoids paying the norm of a linear section of the quotient. For the two tail terms use (2) and (10), with lift norms at most 4CK² and ranks at most aNᵢ and bNᵢ, respectively.

By (9) the operator

```math
 D_U=I_{a m_i}-\widehat B\widehat A-\widehat H_U-\widehat W_U
```

has range in the kernel of the quotient onto U. Its norm is bounded by 1 + (2 + 4C)K². Lemma 2 and the rank bounds therefore give

```math
 \begin{aligned}
 \left|a-m_i^{-1}\operatorname{tr}(\widehat B\widehat A)\right|
 &\le \frac{a[1+(2+4C)K^2]}{g_i}
       +\frac{K^2 L}{i^2}
       +4CK^2 a\,\frac{N_i}{m_i}.
 \end{aligned}
 \tag{11}
```

The identical estimate holds with b and the product in reverse order. The two rectangular products have exactly the same trace. Every term on the right tends to zero, uniformly in the bounded multiplicities. Thus |a − b| tends to zero, and integrality proves eventual equality. Zero blocks are covered by the same argument with zero-dimensional matrices.

For the converse, the common infinite tail contains a complemented copy of ℓ₁. In each of infinitely many nonzero summands select a unit vector and a norm-one functional taking value one there, and take the sum of the resulting projections. Since ℓ₁ absorbs any finite-dimensional space, adding either head to this common tail gives isomorphic spaces. Taking adjoints finishes the proof. □

# 5. A compact space with one accumulation point

Choose a base vertex in each Gᵢ, scale its path metric so its diameter is 2⁻ⁱ and identify the base vertices to a single point o. Between points in distinct summands set the distance equal to the sum of their distances to o. Let M be this metric space. Every neighborhood of o contains all but finitely many summands, and every other point is isolated. Consequently M is compact and countable with exactly one accumulation point.

A real function vanishing at o is 1-Lipschitz on M exactly when its restriction to every summand is 1-Lipschitz. Taking the supremum of the pairings with these functions on finite sums of point evaluations shows that the free-space norm is the sum of the block norms. Completion gives

```math
 \mathcal F(M)\cong
 \left(\bigoplus_{i=1}^{\infty}Y_i\right)_{\ell_1}
```

isometrically, since multiplying a metric by a positive scalar multiplies its free-space norm by that scalar and the factor is removed by a linear rescaling.

The a-fold power with the sum norm is (8) for the constant sequence a. Its dual is the corresponding a-fold power of Lip₀(M) with the maximum norm. Theorem 5 proves Theorem 1. □

**Corollary 6.** There are continuum many isomorphism types of Lipschitz-free spaces over countable compacta with a single accumulation point, and continuum many isomorphism types of their Lipschitz-function duals, even using only the graphs above, once or twice each.

Indeed, take one or two copies at each scale. Theorem 5 identifies isomorphism in either family with equality of the multiplicity sequences except for finitely many terms. Each equivalence class of sequences is countable.

# References

1. R. J. Aliaga and R. Medina, [Lipschitz extension and Lipschitz-free spaces over nets in normed spaces](https://arxiv.org/abs/2601.03131), 2026. The countable-sum question is recorded as Question 2, p. 11, in [the source catalogue](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/functional-analysis-operator-theory-part-1.md#q2245).

2. P. L. Kaufmann, [Products of Lipschitz-free spaces and applications](https://doi.org/10.4064/sm226-3-2), Studia Mathematica 226 (2015), 213–227.

3. J. Lindenstrauss and H. P. Rosenthal, The ℒₚ spaces, Israel Journal of Mathematics 7 (1969), 325–349.

4. R. J. Aliaga, [Isomorphisms between Lipschitz and Lipschitz-free spaces](https://arxiv.org/abs/2612.39652), 2026. For background on decompositions and complemented embeddings.

Wentao Li initiated the investigation. Codex (OpenAI) developed the construction and proof and wrote the manuscript.
