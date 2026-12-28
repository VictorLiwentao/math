# Uniform additive graph approximation of Euclidean spaces in every dimension

**Wentao Li and Codex (OpenAI) · 28 December 2026**

We construct a connected weighted graph on the integer lattice in every finite dimension whose distances differ from Euclidean distances by a uniformly bounded additive error. The degree is bounded and the edge lengths are bounded above and away from zero. This answers the question of Burago and Ivanov about dimension three. The argument also works for norms with smooth, positively curved dual sphere. Its two ingredients are a representation of a small patch of the dual sphere by averages of finite menus of steps, and a sequence of menus whose total cost has bounded discrepancy on every time interval.

# 1. A graph for a norm

**Theorem 1.** Let N be a norm on real m-dimensional space whose dual unit ball has smooth boundary with positive principal curvatures. There is a simple, connected, undirected graph on the integer lattice, with positive real edge weights, such that

```math
 \sup_{x,y\in\mathbb Z^m}|d_G(x,y)-N(x-y)|<\infty .
 \tag{1}
```

There are constants δ > 0 and D < ∞ such that each weight lies in [δ,D]. Even the Euclidean displacements of the edges are uniformly bounded. In particular the degree is bounded.

For Euclidean space this holds in every dimension. Burago and Ivanov [1] proved the planar result and asked for three dimensions. Our graph is allowed to be nonperiodic. The hypotheses on the edges matter. The question about an unweighted graph and the problem with the nearest-neighbor edge set prescribed are separate.

Here smooth means infinitely differentiable. A one-dimensional norm only requires the usual line graph with constant weights. Write m = d + 1 with d ≥ 1 for the rest of the paper.

## The construction in brief

First build a graph that gives the right upper bound for displacements in a narrow cone and the right lower bound in all directions. In suitable linear coordinates its layers have heights Ht, where t is an integer. Each layer offers the same finite menu at every horizontal position. Moving up one layer by a horizontal integer vector v costs c. For a horizontal covector p the quantity to minimize is

```math
 \alpha_t(p)=\min_{(v,c)\ {\rm available\ at}\ t}(c-p\cdot v).
 \tag{2}
```

This is a piecewise affine concave function. In the Euclidean case we want the average of (2) divided by H to equal the upper hemisphere near the pole, and to lie above the upper hemisphere everywhere else.

For the upper bound we first permit fractional choices from a menu. Ordinary convex duality expresses the optimal cost by adding (2) over the layers. At most d layers need fractional choices, so rounding moves the endpoint by a bounded amount. For the lower bound every upward crossing that is canceled by a downward one can be discarded after subtracting the same horizontal linear functional from the cost. This is why the construction works for undirected graphs.

The required control of averages is unusually strong. An error that merely tends to zero in the average may still diverge in the sum. We prove a bounded error in the sum, simultaneously for all p and all intervals of layers. The proof refines a sequence of threshold points one binary digit at a time. At resolution j we allow polynomial discrepancy in j. Changing the thresholds at that resolution affects the menu cost by only a constant times 2⁻ʲ. A finite description of the contenders for the cheapest step makes these estimates summable.

We give the geometric argument first under the required statement about the menus. Sections 3 and 4 prove the representation and the discrepancy estimate, respectively. Section 5 assembles the menus.

# 2. From costs to distances

Fix a nonzero direction. Choose its representative e of norm one and the unique supporting covector attaining one at e. Take e as the last basis vector and the other vectors in the kernel of that covector. In dual coordinates the unit ball K has a unique highest point (0,1). Write P for its horizontal projection and h for its upper boundary function. After a horizontal change of basis the local equations are

```math
 \begin{aligned}
 h(p)&=\max\{s:(p,s)\in K\},\qquad F(p)=1-h(p),\\
 F(0)&=0,\qquad \nabla F(0)=0,\qquad \nabla^2F(0)=I .
 \end{aligned}
 \tag{3}
```

Indeed, positive curvature gives a positive definite Hessian of F at 0. The function F is smooth near 0 and lower semicontinuous on the compact set P, with a unique minimum. For an upward displacement with vertical coordinate z > 0 we have

```math
 N(X,z)=\max_{p\in P}\{p\cdot X+zh(p)\}.
 \tag{4}
```

**Menu lemma.** There are H > 0, a finite set of horizontal integer steps, and nonempty menus indexed by all integers t, using these steps with real costs c bounded above and bounded away from zero. Every available step satisfies c ≥ |p·v| for all p in P. For a function A on P satisfying

```math
 A\ge h\quad\text{on }P,\qquad A=h\quad\text{near }0,
```

and a constant B, every finite integer interval I satisfies

```math
 \left|\sum_{t\in I}\alpha_t(p)-|I|H A(p)\right|\le B
 \qquad(p\in P).
 \tag{5}
```

**One family of layers.** Use the vertices (x,Ht) for integer x and t, joining (x,Ht) to (x + v,H(t + 1)) at the stated cost for each choice in the menu at t. Keep the cheaper edge in case of duplicates.

Consider any path between two such vertices and orient it to have nonnegative vertical displacement Hn. Fix p in P and subtract p applied to each horizontal displacement from the step's cost. Every adjusted cost is nonnegative in either direction. For each of the n intervening layers the path makes at least one upward crossing. Count one per layer and discard the other adjusted costs. Thus the length is at least

```math
 p\cdot X+\sum_{t\in I}\alpha_t(p)\ge p\cdot X+Hn h(p)-B ,
```

where X is the net horizontal displacement and I consists of the intervening layers. Maximizing gives N(X,Hn) − B, also when n = 0 by the support formula at height zero.

For the reverse bound choose ρ > 0 so small that the closed Euclidean ball of radius ρ is inside P and A = h there. Let γ be the minimum of F on its sphere, which is positive. For n sufficiently large and

```math
 \|X\|_2\le \gamma Hn/(2\rho),
 \tag{6}
```

consider the concave function on the entire horizontal dual space

```math
 L(p)=p\cdot X+\sum_{t\in I}\alpha_t(p).
```

By (5), on the sphere of radius ρ it is at most Hn(1 − γ/2) + B, strictly below L(0) ≥ Hn − B. Its maximum on the closed ball is therefore attained at an interior point p₀ and is also a global maximum. By (4) and (5) this maximum is at most N(X,Hn) + B.

At p₀ keep only steps minimizing (2) in their layer. The sum of their layerwise convex hulls contains X. Otherwise a strictly separating linear functional would give a direction in which L increases for a small positive displacement, since there are only finitely many inactive choices. Equivalently, we can choose probability weights on these active steps, one probability vector for each layer, with total expected displacement X. The total expected cost is precisely L(p₀).

Take an extreme point of this finite polytope of weights. There are at most n + d positive weights, by the n normalization equations and d displacement equations. Otherwise a nonzero perturbation in their common kernel would work in both directions. Hence at most d layers split their unit mass. Rounding each split to any of its active choices changes cost and endpoint by bounded amounts. We obtain a path to within a bounded distance of the requested endpoint, with cost at most N(X,Hn) + O(1).

**Putting the directions together.** The interior of (6) defines an open cone about the chosen direction. Use cones of half these apertures, meaning the same inequalities with the right sides halved. Finitely many cover the sphere by compactness. Each supplies one family of layers in its own linear coordinates. Return them to the original coordinates and dilate each entire family by a sufficiently large constant, scaling all its costs by the same factor. The established bounds persist with possibly larger additive constants.

To assign distinct lattice vertices to the families, give each a separate residue class of the first integer coordinate modulo the number of families. Every point of real space is a bounded Euclidean distance R from the lattice points in any one class. Dilate enough that the minimum separation within each family exceeds 2R + 2. Move every vertex to a nearest lattice point of its class. This is injective within and across families, and none of the resulting edges is a nearest-neighbor lattice edge. Keep the costs unchanged in this last move. Each path entirely within one family has length at least the norm distance between its moved endpoints minus a common constant B₀, by the triangle inequality. The step displacements are uniformly bounded.

Add all ordinary nearest-neighbor lattice edges at a constant cost greater than B₀ plus the largest norm of a standard basis vector. This makes a connected graph on the whole lattice. A path using k ordinary edges has at most k + 1 nonempty runs within families. The ordinary edges pay for all but at most one of the losses B₀, proving the global lower bound.

For two lattice points sufficiently far apart choose a family by the smaller cone containing their displacement. Before moving its vertices to the lattice, that family's vertex set is a full-rank lattice, so choose vertices a bounded distance from both endpoints. Their displacement still satisfies (6) in that family, with sufficiently large positive height. Apply the upward construction, then join the bounded errors at both ends by ordinary lattice edges after the move. All comparisons of distances here lose bounded amounts since there are finitely many fixed linear changes of coordinates. Short displacements can use ordinary edges alone. This proves Theorem 1 subject to the menu lemma.

# 3. Representing a curved patch by positive mixtures

Use |p| for the Euclidean norm in these coordinates and write Rₖ for the elementary convex function

```math
 R_k(x)=\max(0,x_1,\ldots,x_k).
```

We use positive mixtures of translates of R_d and of the one-dimensional function R₁ applied to integer linear forms. A translate of R_d is the saving obtained by being allowed to choose among the zero step and the d coordinate steps at prescribed additional prices. It is essential that the coefficients of the mixtures be nonnegative.

**Representation lemma.** For sufficiently small r > 0 there exists a convex function G on horizontal space with G ≤ F on P and G = F on the cube of radius r in the maximum norm. It has a representation

```math
 G(p)=a+b\cdot p+
 \int R_d(p-y)\,d\mu(y)
 +\sum_j\int (v_j\cdot p-s)_+\,d\nu_j(s).
 \tag{7}
```

The vectors vⱼ belong to a fixed finite set of integer vectors independent of r. Each measure has smooth strictly positive density on a closed rectangular box or interval, with support there and side lengths integer multiples of a common unit for that measure. Smoothness is required up to the edges from within. The supports are within O(r) of zero. Moreover,

```math
 |a|=O(r^3),\qquad \|b\|=O(r^2),\qquad
 \mu(\mathbb R^d)=O(r^2),\qquad \sum_j\nu_j(\mathbb R)=O(r).
 \tag{8}
```

**Proof.** We begin with the identity of distributions

```math
 \mathcal D R_d=\delta_0,\qquad
 \mathcal D=(-1)^{d-1}\partial_1\cdots\partial_d
                   (\partial_1+\cdots+\partial_d).
 \tag{9}
```

Indeed the sum of first derivatives is the indicator that some coordinate is positive, almost everywhere. Its mixed derivative is the signed mass at the origin given by differentiating one negative half-line indicator in each variable.

Take a smooth cutoff χ equal to one on the cube of radius two and supported inside the cube of radius three. Set

```math
 W(p)=\chi(p/r)(F(p)-|p|^2/2).
```

For small r this is well defined by zero extension. By (3), Taylor expansion and the product rule, its derivatives of order k up to d + 1 are O(r³⁻ᵏ). Thus the signed density g = 𝒟W has magnitude O(r²⁻ᵈ), and (9) yields R_d ∗ g = W by moving derivatives in the convolution with the compactly supported smooth function W.

To turn g into a positive density, take distinct integers Lᵢ ≥ 10 spaced at least ten apart and put

```math
 B=\prod_i[-L_i,L_i],\qquad
 d\mu(y)=\mathbf1_{rB}(y)(g(y)+Cr^{2-d})\,dy
```

for a sufficiently large fixed C. Its mass is O(r²). On the cube of radius 2r the integral against μ in (7) is

```math
 W(p)+r^3 Q(p/r),\qquad
 Q(u)= C\int_B R_d(u-y)\,dy .
 \tag{10}
```

Here Q is a polynomial of degree at most d + 1 on the cube of radius two. To see this, integrate the volumes of the sets where the integrand R_d exceeds t ≥ 0. The volume is

```math
 |B|-\prod_i\min(2L_i,L_i-u_i+t).
```

The breakpoints t = Lᵢ + uᵢ are positive and their order is fixed throughout the cube. Beyond the last breakpoint the integrand is zero. Integrating the polynomial pieces gives the asserted polynomial.

The extra polynomial can be charged to one-dimensional convex functions. Choose finitely many nonzero integer vectors wⱼ such that the polynomial from (10) and the Euclidean quadratic have decompositions

```math
 Q(u)=\sum_j q_j(w_j\cdot u),\qquad
 |p|^2=\sum_j\beta_j(w_j\cdot p)^2,\quad \beta_j>0 .
```

For each degree the powers of integer linear forms span the homogeneous polynomials. A functional annihilating all these powers gives a polynomial vanishing on the integer lattice, hence is zero. Adjoin the coordinate vectors and close the directions under sign changes and permutations. The sum of their outer products is a positive scalar multiple of the identity, so strictly positive βⱼ work. Missing qⱼ can be zero.

For each j form

```math
 U_j(t)=\frac{\beta_j t^2}{2}-r^3 q_j(t/r).
```

Use the interval [−r,r] for one copy of each coordinate vector, and [−Mⱼr,Mⱼr] for the other directions, where Mⱼ is a positive integer at least the sum of absolute coordinates of wⱼ. Denote the chosen half-length by lⱼ. All these functions are strictly convex on intervals large enough to include both the chosen interval and the image of the cube of radius 2r, since Uⱼ″ = βⱼ + O(r) there. Extend from the chosen interval by its two tangent lines, calling the result Vⱼ. The extended function agrees with Uⱼ for arguments from the cube of radius r, and lies below Uⱼ for those from the cube of radius 2r.

Define

```math
 G(p)=\int R_d(p-y)\,d\mu(y)+\sum_j V_j(w_j\cdot p).
```

Equations (3) and (10) give equality with F on the smaller cube and the desired inequality on the larger. Each extended function has the exact form

```math
 V_j(t)=U_j(0)+U_j'(0)t+
 \int_0^{l_j}\big[(t-s)_+U_j''(s)+(-t-s)_+U_j''(-s)\big]\,ds.
```

This proves (7) and (8), allowing both signs among the directions.

It remains to check G ≤ F outside the larger cube. Put z = ‖p‖∞. The tangent extension of the unperturbed quadratic in each direction removes precisely βⱼ times the squared excess over its interval divided by two. Replacing it by the perturbed extension changes the value by O(r³ + r²z), by the value and derivative bounds at the endpoints. The integral against μ is also O(r³ + r²z). The distinguished coordinate directions therefore yield, with c > 0 independent of r,

```math
 G(p)\le |p|^2/2-c(z-r)_+^2+O(r^3+r^2z).
```

For 2r ≤ z ≤ η and η sufficiently small, the deficit absorbs the error and the O(z³) Taylor remainder of F. On the compact part of P with z ≥ η, F has positive minimum and G tends uniformly to zero by (7) and (8). This finishes the proof. □

# 4. Bounded error for the translated maximum

**Sampling lemma.** Let σ be a probability on a box in k dimensions with a smooth density bounded above and bounded away from zero there. Suppose the side lengths are integer multiples of one unit. There exists a two-sided sequence of points yₜ of the box such that

```math
 \sup_{p\in\mathbb R^k,\ I}
 \left|
 \sum_{t\in I}R_k(p-y_t)
 -|I|\int R_k(p-y)\,d\sigma(y)
 \right|<\infty ,
 \tag{11}
```

where I ranges over finite integer intervals.

We give the proof because bounded error for the sums, uniformly over the translate p, is the step that permits (1). By translation and common scaling we can use a box with one corner at zero and integer side lengths. It suffices to construct a sequence indexed by the positive integers with bounded prefix error. Differences of prefixes then handle intervals, and reflecting the sequence handles the other half-line.

## 4.1. Two elementary rounding bounds

We use a version of the floating variables argument of Beck and Fiala [2]. The variables have values in [0,1] and we want to round them to zero or one. Certain equations with integral right sides must remain exact. In addition, suppose a finite family of test sums, with coefficients zero or one, contains each variable in at most t tests.

In the first version the exact equations prescribe sums over disjoint groups partitioning the variables. We can round preserving these equations with error at most 2t in each test. At any stage let m be the number of fractional variables. Each group still containing such variables contains at least two. There are at most m/2 relevant exact constraints. Fewer than m/2 tests have more than 2t fractional entries. Keep those tests fixed and move in a nonzero null direction on the fractional variables until one hits a boundary. Once a test is released its remaining error is at most 2t. The process terminates. If t = 0 the tests can be ignored.

The second version prescribes row and column sums in disjoint matrices, each with at most s columns. There is a rounding with error at most 2st per test. For the fractional variables form the bipartite incidence graph of rows and columns within each matrix. Every nonempty component has minimum degree at least two. In a component with e edges, u rows and v columns, the dimension left by the exact equations is at least e − u − v + 1. This is at least one and also at least e/2 − s + 1. The maximum of these bounds is at least e/(2s). Hence there is overall dimension at least m/(2s), and the previous argument applies while keeping tests with more than 2st fractional entries fixed.

## 4.2. Refining a sequence of boxes

Divide the box into unit cubes and split each cube repeatedly into s = 2ᵏ children of equal side length. At level j the side length is 2⁻ʲ. Use the integer index c of a cube, with its lower corner at 2⁻ʲc. Assign the times to level-zero cubes with bounded prefix errors for their σ-masses. For example, for each symbol of probability π > 0 list the events m/π for integers m ≥ 1 and merge the finitely many lists, breaking ties consistently. The counts up to a given event time differ from their targets by a bounded amount because the total event count differs from the event time by at most the number of lists.

At the refinement from level j to j + 1, let c(t) be the already assigned parent, b(t) the child label to choose, and q(c,b) the conditional probability of child b in parent c. Set c₀ = 0 and use the fixed list of integer features

```math
 \Phi(c)=\big(c_i-c_l\big)_{0\le i,l\le k,\ i\ne l}.
```

In particular the individual coordinates are included. We shall ensure the estimate

```math
 \left|\sum_{t=1}^n \mathbf1_{\Phi(c(t))\in J}
  \big(\mathbf1_{b(t)=b}-q(c(t),b)\big)\right|
 \le C(1+j)^D
 \tag{12}
```

for every n, child label b and axis-parallel box J in feature space. Constants will be independent of j. The count here is centered at the conditional probabilities of the parents actually seen. This centering is important.

All feature values lie in integer intervals of size O(2ʲ). Enclose each interval in an integer interval of power-of-two size and successively bisect. In each coordinate a point belongs to O(1 + j) such dyadic intervals and an arbitrary interval is a disjoint union of O(1 + j) of them. The analogous bounds for products are polynomial in 1 + j, since k is fixed. We apply the rounding bounds to dyadic test boxes, and pass to general boxes using this decomposition.

**At block boundaries.** Partition the times into consecutive blocks of length

```math
 L=2^{A+(2k+3)j}
```

with a sufficiently large fixed integer A. Write N_c(n) for the parent counts up to n. At every boundary n = mL round the desired cumulative counts q(c,b)N_c(n) to floors or ceilings, preserving their sum N_c(n) over b in each c. Use the first rounding bound on fractional parts with tests summing over parents in a dyadic feature box for a fixed child label. This makes (12) hold at all block boundaries with polynomial error. The zero boundary has all counts zero.

Let Eⱼ bound the absolute prefix error of each individual level-j cube from its σ-mass times prefix length. There are O(2ᵏʲ) parents and every parent has mass at least c₁2⁻ᵏʲ for a constant c₁ > 0. We justify the choice of A below. It ensures that in each block each parent occurs

```math
 M_c\ \ge\ c_1 L2^{-kj}-2E_j\ \ge\ c_1 L2^{-kj}/2
```

times. The differences m(c,b) of consecutive rounded cumulative counts differ from q(c,b)M_c by at most two. All conditional probabilities are bounded below uniformly, so these differences are nonnegative for large A and sum over b to M_c.

**Inside a block.** Form one matrix per parent with one row for each of its occurrence times in the block and one column per child. Fill column b with the constant m(c,b)/M_c, giving integral column sums and row sums one. Use the second rounding bound with tests combining a child label, a dyadic feature box and a dyadic interval of times in the block. Each variable belongs to at most a polynomial in 1 + j + A tests. Decomposing an arbitrary feature box and a prefix of the block into dyadic pieces gives total rounding error bounded by a polynomial in 1 + j + A. This assigns exactly one child to each occurrence while realizing both boundary counts.

For clarity, this rounding step uses the block proportions m(c,b)/M_c in place of q(c,b). In a prefix of fraction θ of the block the number of occurrences of parent c is θM_c + e_c, where |e_c| ≤ 4Eⱼ by subtracting prefix errors. The contribution from the change of proportions on the θM_c terms interpolates the two boundary errors. For any feature box the remaining absolute error is at most

```math
 \sum_c \frac{2|e_c|}{M_c}
 \le C_2 E_j 2^{2kj}/L .
 \tag{13}
```

**Choice of constants.** Require the last bound to be at most one. Subject to this and the stated lower bounds on M_c, the estimates so far give (12) with a bound C₃(1 + A + j)ᴰ for fixed C₃,D independent of A and j. Taking a single parent in (12) shows that

```math
 E_{j+1}\le E_j+C_3(1+A+j)^D .
```

Thus we may inductively use Eⱼ ≤ C₄(1 + A + j)ᴰ⁺¹ with C₄ fixed. For this proposed bound all the requirements on L hold simultaneously by choosing A large, since the ratios in question are bounded by fixed polynomials in 1 + A + j times 2⁻ᴬ⁻³ʲ. This closes the induction and proves (12).

At each time the nested closed cubes now specify one point yₜ. A point on a boundary retains its assigned sequence of cubes. The conditional averages below converge to its function value regardless of this convention.

## 4.3. Summing the resolution errors

Fix p and write f(y) = Rₖ(p − y). For a parent c and a child b write f_c and f_{c,b} for the corresponding conditional means under σ. Put h = 2⁻ʲ for this subsection. We claim that for every prefix

```math
 \left|\sum_{t=1}^n(f_{c(t),b(t)}-f_{c(t)})\right|
 \le C h(1+j)^D .
 \tag{14}
```

Because the conditional mean of the child means is f_c, the sum is

```math
 \sum_b\sum_{t=1}^n
 \big(\mathbf1_{b(t)=b}-q(c(t),b)\big)
 \big(f_{c(t),b}-f_{c(t)}\big).
 \tag{15}
```

The second factor is O(h). To use (12) we must control how it varies across the many parents.

Write y = hc + hz with z in the unit cube, and append coordinates p₀ = c₀ = z₀ = 0. Choose the least index i giving the largest value of pᵢ − hcᵢ. Denote that value by M. The set of c for which this choice is made is a box condition on Φ(c), allowing open endpoints. Only indices l with

```math
 -1\le \lambda_l=(p_l-p_i)/h-(c_l-c_i)\le0
```

can affect the maximum anywhere in the cube. For each l the active range allows at most two integer differences cₗ − cᵢ. Specifying which l are active and their differences, and putting each other l strictly below the range, again imposes just box conditions on the features. Thus there are a bounded number of classes, independent of p and j. On each class

```math
 f(hc+hz)=M+h\psi(z),\qquad
 \psi(z)=\max_{l\ {\rm active}}(\lambda_l-z_l).
```

Here ψ is the same bounded function for every parent of the class. In particular, although M varies with c, it cancels in the second factor of (15).

If w is the density, the normalized difference (f_{c,b} − f_c)/h on this class is the value at x = hc of

```math
 U(x)=
 \frac{\int_{D_b}\psi(z)w(x+hz)\,dz}{\int_{D_b}w(x+hz)\,dz}
 -
 \frac{\int_{[0,1]^k}\psi(z)w(x+hz)\,dz}{\int_{[0,1]^k}w(x+hz)\,dz},
```

where D_b is the corresponding half-size subcube of the unit cube. For a fixed class use this formula throughout the box of possible lower corners. U and all its mixed derivatives using each coordinate at most once are bounded uniformly. This follows by differentiating the density alone and using its positive lower bound.

Consequently (12) also holds, up to a fixed factor, if the summands are multiplied by U(hc(t)). Indeed, repeated application of the fundamental theorem of calculus writes U(x) as its corner value plus, for each nonempty coordinate subset, the integral of the corresponding mixed derivative on that coordinate face from zero up to the indicated coordinates of x. Each such integral is a superposition of indicators of coordinate upper boxes with bounded total absolute weight. Intersecting these boxes with the class conditions still gives feature boxes, since Φ includes the original coordinates. Applying this to (15) proves (14).

Finally the level-zero conditional means have bounded prefix error relative to the overall mean by the initial assignment. Even for unbounded p the oscillation across the box is uniformly bounded, and a common constant cancels. Telescope the conditional means at each time and sum (14) over j. The convergent series of 2⁻ʲ times a polynomial yields (11). □

# 5. Choosing the steps

We now prove the menu lemma. Use (7) and take H fixed and large enough that

```math
 H>4\left(1+\max_{p\in P,\,v\in\mathcal V}|p\cdot v|\right),
```

where the fixed set of possible steps consists of zero, the coordinate vectors and their negatives, and the directions in (7). Choose r sufficiently small after H. Put c₀ = H(1 − a). In the following description, a price is added to c₀ to give the actual cost of a step.

Use a finite list of layer types with the following frequencies.

- With frequency H times the mass of μ, use the zero step at price zero and all positive coordinate steps at respective prices yᵢ. The vector y follows the sampling lemma for normalized μ on the successive occurrences of this type.

- For each j, with frequency H times the mass of νⱼ, use zero at price zero and vⱼ at price s, following the sampling lemma in dimension one for normalized νⱼ.

- For each nonzero component bᵢ of b, with frequency H|bᵢ|, use only the coordinate step with sign equal to the sign of bᵢ, at price zero.

- On the remaining layers use only zero at price zero.

By (8) the remaining frequency is positive for sufficiently small r. All prices have magnitude O(r), so the actual costs are positive, bounded and dominate the absolute values of the horizontal pairings. Use the merged event lists of Section 4.2 to assign the types with bounded count errors on every interval, extending in both directions by reflection. Enumerate the occurrences of each type in order by all integers. An interval of layers selects an interval in the occurrence sequence of each type.

For the first type the value of (2) is c₀ − R_d(p − y). For the second it is c₀ − (vⱼ·p − s)₊. The third type supplies the prescribed linear terms. Thus the mean specified by the type frequencies and the sampling measures is exactly H(1 − G(p)). The errors on an arbitrary interval are bounded by (11) within each type and by the type count errors times bounds for the means. The latter bounds are uniform because p lies in the compact set P. Summing over the finite list proves (5) with A = 1 − G. The representation lemma gives A ≥ h with equality near zero. This proves the menu lemma and completes the proof of Theorem 1. □

# References

[1] Dmitri Burago and Sergei Ivanov. [Uniform approximation of metrics by graphs](https://arxiv.org/abs/1210.2435v2). Proceedings of the American Mathematical Society 143 (2015), 1241–1256. [Published paper](https://doi.org/10.1090/S0002-9939-2014-12299-4). See the introductory question on three-space and the [lattice formulation in AIM 861](https://github.com/MColbrook/AIM/blob/main/problems/861-bounded-additive-graph-approximation-of-euclidean-three-space.md).

[2] J. Beck and T. Fiala. Integer-making theorems. Discrete Applied Mathematics 3 (1981), 1–8.

[3] Z. Cai, K. Chen, S. Du, A. Filtser, S. Pettie and D. Skora. [The Squishy Grid Problem](https://doi.org/10.4230/LIPIcs.SoCG.2026.27). 42nd International Symposium on Computational Geometry, LIPIcs 367 (2026), 27:1–27:16. This work concerns the related prescribed-grid setting.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
