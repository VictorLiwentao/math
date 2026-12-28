# An infinitesimally Hilbertian PI space with a non-Hilbertian plane tangent almost everywhere

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** We construct a compact geodesic doubling metric measure space satisfying a weak (1,1)-Poincaré inequality and having quadratic Cheeger energy. At almost every point one of its measured tangents is the plane with the maximum norm and Lebesgue measure. This answers a question of Lučić, Pasqualetto and Rajala. The building blocks are increasingly fine directed grids. A unit flow controls the energy exactly under iteration and assigns enough mass to the tips of each grid to preserve the Poincaré inequality.

# 1. The result

A doubling space with a weak (1,2)-Poincaré inequality is called a PI space here. Infinitesimal Hilbertianity means that the Cheeger energy is quadratic. Lučić, Pasqualetto and Rajala [1] gave an infinitesimally Hilbertian example with non-Hilbertian tangents almost everywhere, and a PI example with such a tangent at an exceptional point. They asked in Question 1.5 if, in a PI space with quadratic energy, all measured tangents must have quadratic energy at almost every base point.

**Theorem 1.** There is a compact geodesic metric space (X,d) with a full-support doubling probability measure μ satisfying the following assertions.

1. The space supports a weak (1,1)-Poincaré inequality. In particular it is PI.

2. Its Cheeger energy is quadratic.

3. At μ-almost every x there are radii rⱼ decreasing to zero with pointed measured Gromov–Hausdorff convergence

```math
 \left(X,\frac{d}{r_j},\frac{\mu}{\mu(B(x,r_j))},x\right)
   \longrightarrow
 \left(\mathbb R^2,\|\cdot\|_\infty,\tfrac14\mathcal L^2,0\right).
```

The limiting space is not infinitesimally Hilbertian. Its gradient norm is the dual norm, which is the sum norm on the plane.

**Why a grid can have both properties.** At each stage replace each edge by a long grid with two terminals, making all forward paths geodesics. At the discrete sequence of terminal scales, affine interpolation in the height variable sees a one-dimensional derivative. A probability on forward paths makes the resulting quadratic energies increase under refinement. Between terminal scales, the middle of a grid looks like a normed plane on successively larger ranges of magnifications.

Graph replacements are a standard source of PI spaces [2]. Here the subdivision factors tend to infinity. We prove the necessary estimates directly. The danger is the junction between two large grids. Ordinary area weights make these junctions too thin for the needed estimates. Our flow gives every height layer the same mass, even when the number of sites in that layer is small. Two properties are essential. All incident edge weights are comparable, and the mean occupation measure of a forward path agrees exactly with the measure of the grid. The second identity avoids a multiplicative loss at each generation.

# 2. A grid carrying a unit flow

Fix an integer N ≥ 1000. All edges have length one for now. Make rows of vertices

```math
 (t,i),\qquad 0\le t\le 3N,\qquad
 0\le i\le m(t)=\min(t,N,3N-t),
```

with integer coordinates. Add a single edge entering (0,0) and a single edge leaving (3N,0). The two outer endpoints are the terminals. Height is t + 1 on the rows, zero at the first terminal and L = 3N + 2 at the last. All edges increase height by one.

A unit flow starts at the first terminal. At each row it is distributed uniformly over that row, and it ends at the last terminal. We give the edges and their weights simultaneously. Keep exactly the transitions of positive flow.

**Expansion.** For the step from a row of a sites to one of a + 1 sites, start with the matrix of conditional probabilities

```math
 P_{i,i}=\frac{a-i}{a+1},\qquad
 P_{i,i+1}=\frac{i+1}{a+1}\qquad(0\le i<a),
```

all other entries zero. Row sums are one and column sums are a/(a + 1). The small positive entries near the sides need correction.

For i = 0,…,a − 2 let b = i if i < (a − 1)/2 and b = i + 1 otherwise. In rows i, i + 1 and columns b, b + 1, add the matrix

```math
 \frac1{16}\begin{pmatrix}-1&1\\1&-1\end{pmatrix}.
```

Every subtracted entry was initially at least 1/3 and loses at most 2/16. Every initial superdiagonal entry below 1/3 receives an addition from the pair starting at its row. Every initial diagonal entry below 1/3 receives one from the pair ending at its row. All new positive entries are at least 1/16. Both kinds of sums are unchanged. Use the resulting entries divided by a as the edge flows.

**Middle and contraction.** Between equal rows use conditional probability 1/4 for each available move to a neighboring index, putting the remaining probability on the same index. This symmetric transition preserves the uniform law. On contracting steps reverse the edges of the corresponding expanding step with their actual flows unchanged. Give the two terminal edges flow one.

We record the consequences. Constants in this paper are independent of N and of the generation.

- The degree is bounded by an absolute constant. Each edge between rows changes the index by at most two.

- Between rows t and t + 1 the flow of each retained edge is comparable to 1/(1 + m(t)). The two terminal edges ensure that iterating the construction preserves both the degree bound and comparability of incident flows.

- A move keeping the index is present whenever both vertices exist. Adjacent indices on a row can be joined by two edges. On expanding rows use a common successor, in the middle the same choice works, and on contracting rows use a common predecessor. Thus a horizontal step in a row costs at most two.

- In the middle, away from the sides, all moves with index changes −1, 0, 1 occur. The distance between vertices in the middle is always at least their absolute height difference. Locally a change of index by two at fixed height costs two, and a change by one at fixed height costs at most two. We will use the more precise distance formula in Section 6.

# 3. The limit and its path measures

Take any sequence Nⱼ ≥ 1000 tending to infinity, put Lⱼ = 3Nⱼ + 2 and let

```math
 \ell_0=1,\qquad \ell_j=\ell_{j-1}/L_j .
```

Start with a single directed edge of length and weight one. In generation j replace each edge of length ℓⱼ₋₁ and weight W by a separate copy of the grid for Nⱼ, identifying its terminals with the old endpoints. Give each child length ℓⱼ and weight W times its grid flow. Keep the old heights and interpolate the new heights according to the grid. Each edge increases height by its length.

Old vertex distances in the undirected shortest path metric are unchanged. A replacement is attached only at its terminals and its terminal distance equals the old length. Let X be the completion of the union of the nested vertex sets with these distances. Height extends to a 1-Lipschitz function h on X.

For each edge e let Qₑ be the closure of all its descendant vertices, including the endpoints. We call this a cell. It meets the rest of the cells at its generation only at the incident endpoints. Indeed, at every later finite stage a path leaving the replacement must pass through an endpoint. Passing to limits gives the same distance constraint. Every descendant vertex lies on a forward path between the endpoints. Consequently, if the edge length is ℓ and the lower endpoint has height h₀, a point of relative height s = h − h₀ in Qₑ has distances s and ℓ − s to its endpoints. For two points of relative heights s,t their distance is at most

```math
 \min(s+t,2\ell-s-t)\le\ell .
```

The finite covers by these cells show compactness. Between vertices take shortest paths at successive refinements with mesh tending to zero. Compactness and a diagonal limit at a dense set of times give a geodesic. The same argument by approximation works for all pairs of points.

Give Qₑ mass wₑℓ if its weight is wₑ. More explicitly, choose children of a cell with probabilities equal to their grid flows divided by the number of steps Lⱼ. This probability law on nested cells maps to X by taking their unique limiting point. Each step in height is chosen uniformly, so h has uniform distribution on [0,1], also conditionally uniform on the height interval of a chosen cell. Vertices are null and the cell mass prescription holds. Denote the resulting full-support probability by μ.

**Lemma 2 (path identity).** In each cell Q of length ℓ and weight w there is a random unit-speed forward geodesic γ between its terminals such that

```math
 \int_Q f\,d\mu=w\,\mathbb E\int_0^\ell f(\gamma(s))\,ds
 \tag{1}
```

for every nonnegative Borel function f.

**Proof.** Choose a forward path through the grid by choosing at each vertex an outgoing edge proportionally to its flow. Conservation gives each edge inclusion probability equal to its flow. Refine the selected edges independently by the same procedure. The paths agree at all old times and the resulting map on the dense set of subdivision times preserves distances by height. Its extension is a geodesic and is measurable as a random path by the countable construction.

A descendant cell of weight w′ is traversed with probability w′/w, by multiplication of the successive flows. Its traversal time is its length. Other visits to that cell can only be at endpoints and contribute zero time. Thus (1) holds on the refining partitions up to null endpoints. Their mesh tends to zero, proving the identity. ∎

For Lipschitz u let g be its pointwise Lipschitz slope. Along every unit-speed geodesic the absolute derivative of u is bounded by g almost everywhere. Write Q(p,T) for the part of Q at distance at most T from either specified endpoint p. From (1), for 0 < T ≤ ℓ,

```math
 \begin{aligned}
 \mu(Q(p,T))&=wT,\\
 \int_{Q(p,T)}|u-u(p)|\,d\mu
      &\le T\int_{Q(p,T)}g\,d\mu,\\
 w|u(p)-u(q)|&\le \int_Q g\,d\mu
 \end{aligned}
 \tag{2}
```

where q is the other endpoint. The second inequality follows by integrating the derivative bound along the initial segment of each random path, reversing the orientation if necessary. These estimates also hold for upper gradients.

# 4. Quadratic energy

For a Lipschitz function u define

```math
 F_j(u)=\sum_{e=(p,q)\text{ at level }j}
       \frac{w_e}{\ell_j}\,|u(q)-u(p)|^2 .
```

Along a path replacing one edge, Cauchy–Schwarz bounds its squared endpoint difference divided by its length by the sum of the analogous terms on the path. Taking expectation and using the edge inclusion probabilities shows Fⱼ ≤ Fⱼ₊₁. Applying the same argument to the full geodesic of Lemma 2 gives

```math
 F(u)=\lim_j F_j(u)\le\int_X g^2\,d\mu .
```

In particular F is a finite quadratic form on Lipschitz functions.

Interpolate the vertex values of u at level j affinely in height on each level-j cell, obtaining uⱼ. This function is Lipschitz with constant at most that of u. Inside a cell use the height bound. Between cells a shortest path goes through their endpoints and the original bound holds on vertices. Also uⱼ tends uniformly to u since every cell has diameter at most ℓⱼ. Off the finite vertex set the local slope is at most the absolute slope of the corresponding affine function. Thus

```math
 \int_X (\operatorname{lip}u_j)^2\,d\mu\le F_j(u).
```

The same upper estimate holds for the asymptotic Lipschitz constant on shrinking balls. Together the two inequalities show that twice the Cheeger energy, the lower semicontinuous relaxation in L² of the squared slope integral, equals the relaxation of F. Indeed one direction uses F bounded above by the slope integral, and the other uses the interpolants for each Lipschitz function in a recovery sequence.

For clarity, this relaxation is quadratic. Take recovery sequences for two functions of finite relaxed energy. Apply the parallelogram identity to the sequences and lower semicontinuity to their sums and differences. This yields the inequality with the sum of the two relaxed energies of the sum and difference on the smaller side. Applying the same inequality to the sum and difference, using homogeneity of degree two, gives equality. This proves infinitesimal Hilbertianity.

# 5. A uniform Poincaré inequality

We give the details because estimates for a fixed finite grid, with constants depending on its width, would not suffice. Write A ≲ B if A ≤ CB with an absolute C, and A ≍ B for two such bounds.

Let B = B(x,r) with 0 < r ≤ 1. Choose j with ℓⱼ ≤ r ≤ ℓⱼ₋₁. We use length units ℓ = ℓⱼ in this section. Put R = r/ℓ, N = Nⱼ and L = 3N + 2, so 1 ≤ R ≤ L. Choose a parent Q of length Lℓ and weight W and a child in Q containing x. Choose one endpoint v of this child. Let σ be the distance from v to the nearer terminal of Q in grid units. At a row vertex (t₀,i₀) we have σ = 1 + min(t₀,3N − t₀).

We will prove

```math
 \mu(2B)\lesssim\mu(B),\qquad
 \int_B |u-a_B|\,d\mu \lesssim r\int_{\Lambda B} g\,d\mu
 \tag{3}
```

for a suitable scalar a_B and an absolute dilation Λ. We give estimates for g as in (2).

**A lower bound.** In all cases,

```math
 \mu(B)\gtrsim W\ell\,\frac{R^2}{1+\sigma+R}.
 \tag{4}
```

For R < 200 the chosen child lies in B up to a null set and has mass comparable to Wℓ/(1 + σ). In case of equality of the radius and the child length, excluded points are confined to one height slice by the two-endpoint distance estimate. For R ≥ 200 and σ ≤ R/4, the first R/2 units of Q at the nearer terminal lie in B and (2) applies.

In the remaining case v is in a row of width m(t₀) ≥ R/5. Set b = ⌊R/100⌋. In the next b rows the width decreases by at most b. There is an interval of b indices common to these rows and row t₀ within 2b of i₀, obtained by moving inward if needed. From v reach these indices along row t₀ at cost at most 4b and follow each fixed index forward. The b² corresponding forward edges that keep the index, including the step starting in row t₀, have their whole cells in B. Each has weight at least a constant times W/(1 + σ + R), proving (4).

**Large radii within a generation.** Suppose R ≥ N/1000. Cover 2B by the parent Q and all parents reached from Q in at most six adjacency steps, where adjacent parents share an endpoint. Indeed one can travel from x to a point of 2B at cost at most twice a parent length. Each traversal between distinct old vertices costs at least one parent length, and excursions returning to the same vertex can be deleted. The number of parents in this cover is absolutely bounded and their weights are comparable to W, by bounded degree and incident comparability. They lie in a fixed dilation of B. Their total mass is at most a constant times WLℓ, which is comparable to μ(B) by (4).

Take a_B equal to u at one terminal of Q. On each parent compare u first to its value at an endpoint by (2), then compare endpoint values along a chain of at most seven parents to the chosen terminal. In the endpoint estimate of (2) the reciprocal weight is canceled by the mass of the integrating parent up to a constant times Lℓ. The number of terms is bounded, and Lℓ ≲ r. This proves (3).

**Near a junction.** Now R < N/1000 and σ ≤ 100R. Let p be the nearer terminal. Since d(p,x) ≤ (100R + 1)ℓ, the ball 2B is covered by the pieces of incident parents of length 104Rℓ measured from p. No other old vertex is within that distance of p. Their total mass is at most a constant times Wr by (2), bounded by a constant times μ(B) by (4). These pieces lie inside 210B. Using (2) with a_B = u(p) proves the second estimate of (3).

**Interior radii.** It remains to treat R < N/1000 and σ > 100R. All cells of the chosen child generation meeting 2B lie inside Q, since leaving Q would require reaching a terminal. Each endpoint of such a child lies at graph distance at most 2R + 2 from v in grid units. Thus it has row coordinate within 4R and index within 8R of v. There are O(R²) such cells, and each weight is comparable to

```math
                        w_*=\frac{W}{1+\sigma}.
```

This gives doubling by (4).

For the integral estimate choose one representative endpoint z for each child meeting B. By (2), the integral of the deviations from u(z) over these children is bounded by ℓ times the integral of g over their union. We compare the vertex values to a common number.

Let T be the integer rows within 4R of t₀. There are at least ⌈R⌉ consecutive indices J common to all these rows within 10R of i₀. Indeed m(t₀) ≥ 100R − 1 and the widths change by at most 4R, so one may shift an interval toward the interior. Take exactly ⌈R⌉ such indices. Put

```math
                    a_B=\frac1{|J|}\sum_{k\in J} u(t_0,k).
```

From each z = (t,i) go along its row to (t,k) by the two-edge moves of Section 2, then along the fixed index k to (t₀,k). Average over k ∈ J. All edges used lie within 60R grid units of v, their weights are comparable to w_* and their cells lie inside 64B.

In the sum over representatives, counted with multiplicity, the average number of uses of any edge is O(R). For the row moves an edge can serve only sources on one of its two rows. There are O(R) such sources per row by the degree bound, and the monotone sequence of horizontal moves uses a given edge at most twice. For the fixed-index moves, the edge determines k. Its multiplicity is at most the O(R²) total number of representatives divided by |J|. This proves

```math
 \begin{aligned}
 \sum_z w_*\ell |u(z)-a_B|
 &\lesssim R\ell\sum_{e=(p,q)\ \mathrm{used}}
                  w_e |u(p)-u(q)|\\
 &\le r\int_{64B}g\,d\mu .
 \end{aligned}
```

Together with the within-cell comparison this proves (3).

For r > 1 the entire space is a cell of length one and (2) suffices. Replacing a_B by the average on B costs at most a factor two. Doubling bounds the ratio of the masses of ΛB and B by an absolute constant. Thus (3) gives the weak (1,1)-Poincaré inequality in average form. Cauchy–Schwarz gives the weak (1,2) version.

# 6. The measured tangent

Inside any parent of weight W consider children whose starting row and index satisfy

```math
 \frac54N\le t\le\frac74N,\qquad
 \frac14N\le i\le\frac34N .
```

The conditional probability of their union is bounded below by an absolute constant. Indeed the starting layer is uniform among the L steps and the vertex on that layer has the uniform distribution of the flow. Iterating the conditional bound shows that μ-almost every x belongs to such a child at infinitely many generations. For fixed x with this property take these generations and put

```math
                     R_j=\sqrt{N_j},\qquad r_j=R_j\ell_j .
```

In grid units write vⱼ for the starting vertex of the child containing x. For any fixed A, all points within ARⱼ of x lie within one unit of vertices of the middle grid, far from its boundary. Moreover, shortest paths between such vertices stay in the middle for large j. Reaching the boundary would already cost a fixed multiple of Nⱼ, while paths via vⱼ have length O_A(Rⱼ).

On this patch the distance between vertices with coordinate differences (a,b) lies between D = max(|a|,|b|) and D + 1. The lower bound follows from the available steps. For the upper bound choose D or D + 1 to have the parity of a. Use that many height steps of signs giving net height a, and prescribe index steps independently in {−1,0,1} summing to b. All intermediate sites stay in the middle because the length is O_A(Rⱼ).

Subtract the coordinates of vⱼ and divide by Rⱼ, assigning every nonvertex point to the starting vertex of its child. This gives distance errors O(1/Rⱼ) on bounded rescaled balls, with a grid of mesh 1/Rⱼ filling the limit plane. For the measure, the mass assigned to each interior starting vertex is exactly

```math
                             q_j=\frac{W\ell_j}{N_j+1}.
```

This uses the sum of the outgoing flows, so the number of children assigned to a site does not affect the calculation. Against any compactly supported continuous test function in the limiting coordinates, division by qⱼRⱼ² gives the ordinary Riemann sums for Lebesgue measure. Equivalently the preimage of a fixed square ball is sandwiched by grid squares whose radii differ by O(1/Rⱼ) in rescaled units. Thus μ(B(x,rⱼ))/(qⱼRⱼ²) tends to four. This proves the asserted pointed measured convergence.

**Failure of quadraticity in the limit.** On the maximum-norm plane the squared slope energy of a smooth compactly supported function f is

```math
                  \frac14\int_{\mathbb R^2}
                  (|\partial_1 f|+|\partial_2 f|)^2\,dx .
```

Relaxation does not lower it. Indeed Lipschitz functions are differentiable almost everywhere and their slopes there dominate the dual norm of their gradients. For an L²-convergent sequence of bounded energy the gradients are weakly precompact in L², their weak limit is the distributional gradient, and the convex integral is weakly lower semicontinuous. The constant sequence gives the other inequality for smooth functions.

Take sin x₁ and sin x₂ multiplied by the same smooth cutoff equal to one on [−A,A]² and vanishing outside [−A − 1,A + 1]² with uniformly bounded first derivatives. In the inner square the parallelogram difference of the squared dual norms, with the terms for the sum and difference first, is

```math
                          4|\cos x_1\cos x_2| .
```

Its integral grows quadratically in A. The transition region contributes at most O(A) in absolute value. For large A the parallelogram identity fails. This completes the proof of Theorem 1. ∎

# References

1. D. Lučić, E. Pasqualetto and T. Rajala. [Non-Hilbertian tangents to Hilbertian spaces](https://arxiv.org/abs/2111.06777). Proceedings of the Royal Society of Edinburgh Section A: Mathematics 153 (2023), 811–832. See Theorems 1.1, 1.2 and 1.4 and Question 1.5. [Published version](https://doi.org/10.1017/prm.2022.18).

2. J. Cheeger and B. Kleiner. [Inverse limit spaces satisfying a Poincaré inequality](https://arxiv.org/abs/1312.5227). Analysis and Geometry in Metric Spaces 3 (2015), 15–39. [Published version](https://doi.org/10.2478/agms-2015-0002).

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the counterexample, proved the estimates and wrote the manuscript.
