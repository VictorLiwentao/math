# Diameter-two renormings and the Radon–Nikodým property

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** A real Banach space admits an equivalent norm for which every slice of the closed unit ball has diameter two if and only if it fails the Radon–Nikodým property. Replacing slices by nonempty relatively weakly open sets gives the corresponding characterization of failure of the convex point of continuity property. We adapt the radius-one constructions in [4]. The additional step is to synchronize pairs of choices so that a single bounded functional takes nearly opposite extremal values on two points of the prescribed set. The argument applies at arbitrary density character.

# 1. Two renorming theorems

Let X be a real Banach space. For a bounded nonempty set A, a slice is a set of the form

```math
\{x\in A:g(x)>\sup_A g-\alpha\},\qquad g\in X^*,\quad\alpha>0.
```

We use the dentability characterization of the Radon–Nikodým property (RNP). Every nonempty bounded set must have slices of arbitrarily small diameter. For the convex point of continuity property (CPCP), every nonempty bounded convex set must have nonempty relatively weakly open subsets of arbitrarily small diameter.

**Theorem 1.** X fails the RNP if and only if it admits an equivalent norm for which every slice of the closed unit ball has diameter two.

**Theorem 2.** X fails CPCP if and only if it admits an equivalent norm for which every nonempty relatively weakly open subset of the closed unit ball has diameter two.

The reverse implications follow from the definitions and invariance under equivalent renorming. The forward implication of Theorem 1 answers the question of Acosta, Becerra-Guerrero and López-Pérez [1, p. 3], also discussed in [2]. By Theorem 2 it remains to prove Theorem 1 only for spaces with CPCP.

**From radius to diameter.** The questions in [3] concern the infimum over centers of the largest distance to the set. The manuscripts [4] obtain radius one in both settings. We use their two tree constructions and give the details of the modifications below. In a general normed space radius one alone allows diameter strictly below two. For instance the coordinate vectors of c₀ have radius one and diameter one.

The issue in passing to two points is simultaneous control. A functional large at the first point may be large at the second as well. Even when the two functionals are small at each other's points, their difference could have norm close to two on the new unit ball. We pair the choices at the time of construction. In the weakly open case we make both coordinates follow the same path of choices, with fresh functionals for each coordinate. In the slice case we use convex averages in which **every independent choice of the worse endpoint** still approximates the same vector. This keeps a whole pair inside a slice.

We write ‖·‖ for the original norm and B_X for its closed unit ball. Each new ball below contains a fixed positive multiple of B_X. This last detail requires care when X is nonseparable, since the functionals are constructed on a countable tree but must control translates by vectors anywhere in X.

# 2. Weakly open sets

Suppose that CPCP fails. Let C be a bounded convex set whose nonempty relatively weakly open subsets have diameter at least d > 0. The same holds for D = C − C. Indeed, given a point u − v of such an open set in D, hold v fixed and vary u in C. The set D is convex, symmetric and contains 0. Set ρ = d/16.

**Lemma 3 (a finite list).** Let E be a finite-dimensional subspace containing x ∈ D, and let V be a convex weak neighborhood of x. For n ≥ 1 and τ > 0 one can choose a finite list of points y ∈ D ∩ V with functionals f_y such that

```math
\begin{gathered}
\operatorname{dist}(y,E)=\rho,\quad f_y|_E=0,\quad
\|f_y\|=1/\rho,\quad f_y(y)=1,\\
|f_y(z)|\le1\quad\text{for every }z\text{ on the list}.
\end{gathered}
```

For each n-tuple of functionals gᵢ in the original dual unit ball, some y on the list satisfies |gᵢ(y − x)| < τ for every i.

**Proof.** Every weak neighborhood of x contains a point of D farther than ρ from E. Otherwise shrink that neighborhood to a weakly open one on which |h(z − x)| < ρ for a finite family of norm-one functionals norming E within a factor two. For z in its intersection with D, take a closest point e ∈ E. Then ‖e − x‖ ≤ 4ρ and ‖z − x‖ ≤ 5ρ. This contradicts 10ρ < d. When E = {0} the distance bound already gives the contradiction.

Impose the n strict inequalities as well, and use the segment from x to the far point to attain distance exactly ρ. The inequalities persist on a relatively weak-star open neighborhood of the tuple. Compactness of the product of the dual balls gives a finite list. Hahn–Banach applied in X/E gives the functionals, with the cross bounds following from the common quotient norm. ∎

## 2.1. A tree of pairs

At stage n ≥ 1 construct a finite tree of depth n. Its root has both coordinates equal to pₙ, a rational absolutely convex combination of points produced in earlier stages. Allow 0. Arrange that every eligible combination is used infinitely often, for example by revisiting the first m stored points with coefficients of denominators at most m in successive finite rounds. The resulting set P of eligible combinations is dense in the closed absolutely convex hull K of all the points produced. We have P ⊂ D and K is bounded.

Each node has two point values, labeled + and −. Process the nodes in order of increasing depth. At a node, apply Lemma 3 first to its + coordinate and then to its − coordinate. In each application use the span of **all** point values constructed to date, including those in the preceding list, and take V given by

```math
 |f(y-x)|<\tau,\qquad \tau=n^{-3},
```

for all functionals already produced, including earlier stages. Use n as the tuple length. A child of this paired node consists of a choice from each list. Take the whole Cartesian product. Generate new lists separately at each paired node, even when a coordinate value is repeated.

For a path π from the root to a leaf write y⁺(π), y⁻(π) for its terminal coordinates and fⱼ⁺(π), fⱼ⁻(π) for the chosen functionals at step j. Define

```math
 u_\pi=\frac1n\sum_{j=1}^n
             \big(f_j^+(\pi)-f_j^-(\pi)\big).
```

For every n-tuple in the dual unit ball there is one path such that both endpoints agree with pₙ on that tuple to within n⁻². Choose the two children at each step using the same tuple. All paths give agreement to within n⁻² on all earlier-stage functionals.

**Lemma 4 (paired estimates).** For ε ∈ {+1,−1} one has

```math
 |u_\pi(y^\varepsilon(\pi))-\varepsilon|\le 2n^{-2}.
```

If paths π and σ first choose different pairs at step j, then

```math
\begin{aligned}
 |u_\sigma(y^\varepsilon(\pi))|&\le j/n+2n^{-2},\\
 \|u_\sigma-u_\pi\|&\le 4(n-j+1)/(n\rho).
\end{aligned}
```

**Proof.** On its own coordinate a chosen functional starts at one. On the other coordinate it starts at zero on the parent and either annihilates the new point or changes by less than τ. At every subsequent step the change is less than τ. This proves the first estimate.

For the cross estimate, a functional on σ tested on the opposite coordinate of π always has absolute value at most nτ at the leaf. To see this, compare the two lists at the depth of the functional. If the test point's list came first, the functional annihilates the point at that depth. If it came second, the functional annihilates its parent and the constraint in V bounds the change. The same reasoning applies to the matching coordinate whenever the two lists are distinct. At depths up to j the matching coordinates can use the same list, where the bound is 1 before subsequent changes. After j, even if one coordinate value was shared at the split, the paired parents are different and all the lists are distinct. Hence at most j terms of the matching sign contribute a unit, with total error after division at most 2nτ. The norm estimate follows by cancellation of the common prefix. ∎

## 2.2. Translates and the new ball

Let Y be the closed linear span of the point values. For each p ∈ P, take a net of paths rooted at p along which n tends to infinity and both terminal values tend weakly to p. The tuple property gives such a net by indexing with finite subsets of the dual ball and lower bounds on n. Along a subnet let u_π converge weak-star to ℓ_p. Its norm is at most 2/ρ, and ℓ_p vanishes on Y since later stages annihilate each previously generated point.

For every path, with its own root pₙ, put h_π = u_π − ℓ_{pₙ}. All of Lemma 4 holds on Y, and the norm bound on differences within a stage is unchanged. For each p the chosen subnet satisfies

```math
 y^\pm(\pi)\rightharpoonup p,\qquad
 h_\pi(b)\longrightarrow0\quad(b\in X).
```

Put η = ρ/32 and let the new unit ball be

```math
 B=\overline{\{b+z:\ \|b\|\le\eta,\ z\in K,\
                   \sup_\sigma |h_\sigma(b+z)|\le1\}} .
```

This is bounded, symmetric and convex. Since ‖h_σ‖ ≤ 4/ρ, it contains ηB_X. Write N for its norm. In particular N ≥ |h_σ| for all paths σ.

Let U be a nonempty relatively weakly open subset of B. There are b with ‖b‖ ≤ η, p ∈ P and γ > 0 with b + p ∈ U and all the constraints bounded by 1 − γ. Indeed, take a point of the defining set in U, contract both summands slightly and use the norm density of P in K and the uniform bound on the functionals.

On the selected subnet rooted at p, put v⁺ = b + y⁺(π) and v⁻ = b + y⁻(π). We check the constraints for both at once. An earlier stage contributes at most 1 − γ + 2n⁻² by agreement on its functionals. A later stage contributes at most 1/8 since its functionals annihilate the endpoints. For σ in the current stage with first split j, Lemma 4 gives

```math
 |h_\sigma(v^\pm)|\le
 |h_\pi(b)|+\frac jn+\frac{2}{n^2}+
             \frac{n-j+1}{8n}
 \le 1+|h_\pi(b)|+\frac{2}{n^2}+\frac1{8n}.
```

The same final bound holds for σ = π. The term measuring the change on b is paid for by the part of the path after the split. This is why we average along long paths.

Let s be the final upper bound in this display. Then v⁺/s and v⁻/s belong to B, since the summands also meet the defining constraints after scaling. Both converge weakly to b + p, so eventually both lie in U. Their N-distance is at least

```math
 \frac{h_\pi(v^+-v^-)}s
 \ge\frac{2-4n^{-2}}s\longrightarrow 2 .
```

The upper bound two holds throughout B. This proves Theorem 2. ∎

# 3. Slices in a space with CPCP

Assume from now on that X has CPCP and fails the RNP. We recall the vector-measure argument of [4, entry 303] in a form that specifies the freedom needed to choose pairs.

## 3.1. Large values on small sets

Take a bounded set all of whose slices have diameter at least d > 0. Each point x of this set belongs to the closed convex hull of points in it at distance at least d/3 from x. Indeed, otherwise separation gives a slice contained in the ball of radius d/3 about x. Thus we can build a finite-branching tree of points with immediate successors at those distances, and positive transition probabilities giving conditional mean within d·2⁻ⁿ⁻⁷ of each node at depth n, starting at depth zero.

Use the probability space (Ω, μ) of infinite paths with its cylinder σ-algebra, and write wₙ for the value at level n. On each atom at level n, the conditional means of wₖ converge as k tends to infinity, by the summable errors. Their limits zₙ form a bounded martingale with ‖zₙ − wₙ‖ ≤ d/64 and

```math
 \|z_{n+1}-z_n\|\ge d/4.
```

There is a bounded operator T from L¹(μ) to X taking the normalized indicator of every level atom to its zₙ value. Martingale consistency gives a well-defined map on the dense union of the level step functions, with norm at most the uniform bound on zₙ. Write Y for the closed span of its range. For measurable A of positive measure and f ∈ X* set

```math
 x_A=T(\mathbf1_A/\mu(A)),\qquad D_f=T^* f\in L^\infty(\mu).
```

Take increasing finite-dimensional subspaces Eₘ with dense union in the separable space Y.

**Lemma 5.** Put M = 48/d. Each positive-measure A and each m admit a functional f in the original dual unit ball annihilating Eₘ with D_f > 1/M on a positive-measure part of A. At the same time

```math
 \sup_{\|f\|\le1,\ f|_{E_m}=0}\|D_f\|_1\longrightarrow0 .
```

**Proof.** If the first assertion fails, using both signs gives |D_f| ≤ 1/M almost everywhere on A for each such f. For any level atom L, quotient duality yields

```math
 \operatorname{dist}(x_L,E_m)
 \le 1/M+\|T\|\mu(L\setminus A)/\mu(L).
```

The last proportion tends to zero almost everywhere on A along the level atoms by scalar martingale convergence. Choose a finite set H of unit functionals norming Eₘ within a factor two. By comparison with a nearest point in Eₘ,

```math
 \|v\|\le 3\operatorname{dist}(v,E_m)+2\max_{h\in H}|h(v)|.
```

Omit the maximum when Eₘ = {0}. Applying this to successive differences of zₙ, the scalar terms tend to zero almost surely. The upper limit on A is at most 6/M, contradicting the jump bound.

For the second assertion, otherwise there are m tending to infinity and functionals as in the supremum with uₘ = D_{fₘ} bounded away from zero in L¹ norm. These functions converge weak-star to zero in L∞ since the functionals tend to zero on Y. By separability of L¹ pass to a subsequence with |uₘ| and sgn(uₘ) converging weak-star to u and v. Then u ≥ c > 0 on some positive-measure A and |v| ≤ 1. For a probability density h supported on A put

```math
 h_m^\pm=h\left(1\pm\tfrac12(\operatorname{sgn} u_m-v)\right).
```

These are nonnegative with masses tending to one. Their normalized T-images converge weakly to Th by testing against all D_g. Yet

```math
 f_m(Th_m^+-Th_m^-)
 =\int h|u_m|\,d\mu-\int hv u_m\,d\mu
 \longrightarrow\int hu\,d\mu\ge c.
```

Normalization changes the left side by a quantity tending to zero. Thus every nonempty relatively weakly open subset of the convex set of images of probability densities supported on A has diameter at least c, contradicting CPCP. ∎

**Lemma 6 (independent replacements).** Given A of positive measure and ε > 0, there are finitely many positive-measure subsets Aᵢ of A and positive weights λᵢ summing to one such that

```math
 \left\|x_A-\sum_i\lambda_i x_{B_i}\right\|<\varepsilon
 \qquad\text{whenever }B_i\subseteq A_i,\quad\mu(B_i)>0 .
```

**Proof.** In the convex set of images of probability densities on A, take the union of relatively weakly open sets of diameter below ε/2. It meets every slice by applying CPCP inside that slice. Thus x_A is within ε/2 of a finite convex combination of points Th in the union.

At each such Th fix a basic relative weak neighborhood contained in one of the small sets. Its conditions involve finitely many integrals against bounded densities D_g. Partition A into finitely many cells so their oscillations on each cell are smaller than the tolerances. Replacing h on each cell by its mass there times any normalized indicator of a positive-measure subset keeps the image in the neighborhood. Drop zero masses. Multiplying the remaining masses by the original convex weights gives the assertion. ∎

## 3.2. Pairs of successors

Use εₖ = 2⁻ᵏ⁻⁴ for k ≥ 0. At a node s of depth k keep a set B_s of positive measure, x_s = x_{B_s}, and a list (A_{s,i}, λ_{s,i}) from Lemma 6 with error εₖ. Start with Ω. For each i provide infinitely many pairs of children t⁺ and t⁻ indexed by j ≥ 1, both with their sets contained in A_{s,i}. Denote this pair by a = (s,i,j). Different children are distinct nodes even if labels elsewhere coincide.

For each child t at depth l we choose a functional F_t of norm at most M with the following estimates, where t precedes itself as well as all its descendants.

```math
\begin{array}{ll}
 1\le F_t(x_v)\le 1+\varepsilon_l &\text{if }t\text{ precedes }v,\\
 |F_t(x_v)|\le\varepsilon_l &\text{otherwise}.
\end{array}
```

Here is the construction. Create individual children in a fair order with their parents already present, for example by increasing sum of the labels i + j along the path, breaking ties arbitrarily. At step r let m₀ be the minimum of the measures of all the B and A sets stored so far. By Lemma 5 choose m ≥ r so large that for all unit-ball functionals f annihilating Eₘ,

```math
 M\|D_f\|_1<\varepsilon_l\,2^{-r-2} m_0 .
```

Before choosing B_t remove from A_{s,i} the previously recorded exceptional sets

```math
 L_v=\{|D_{F_v}|>\varepsilon_{|v|}\}
```

for earlier nonroot v that do not precede s. Those created before s was formed were already avoided in B_s. Those created afterwards cost at most the sum of 2⁻ᑫ⁻² μ(A_{s,i}) over their steps q, as follows from the bound below. Hence a positive-measure set remains.

Apply the first part of Lemma 5 there, and on a positive-measure subset B_t arrange that c ≤ D_f ≤ (1 + εₗ)c for some c ≥ 1/M, by partitioning the positive range into multiplicative intervals. Set F_t = f/c. The displayed L¹ bound ensures that μ(L_t) < 2⁻ʳ⁻² m₀ and that |F_t(x_v)| ≤ εₗ for all previous nodes. Future descendants stay in B_t and future nodes outside the branch avoid L_t. This proves the two estimates and completes the induction, taking the new list from Lemma 6 as soon as the child is formed.

For each pair a define G_a = F_{t⁺} − F_{t⁻}. For fixed s,i take a weak-star cluster point ℓ_{s,i} of the tails as j tends to infinity. It vanishes on Y by the annihilations. Put

```math
 H_a=G_a-\ell_{s,i},\qquad \|H_a\|\le4M.
```

At every node under t⁺ the value of H_a lies in [1 − εₗ, 1 + 2εₗ]. Under t⁻ the negative has those same bounds. Elsewhere |H_a| ≤ 2εₗ. For any given b ∈ X and fixed s,i we can make |H_a(b)| arbitrarily small by a suitable j.

## 3.3. Why both endpoints survive in a slice

Set η = 1/(32M). For ‖b‖ ≤ η form subtrees P from the root by choosing one pair for each i at each retained node, always keeping **both** children and requiring |H_a(b)| ≤ εₗ for each chosen pair at depth l. Give the two children probabilities λ_{s,i}/2 each. Such trees exist by the cluster point property.

For a retained s let y_s(P) be the limit of the conditional means of the x-values on successive levels below s. Lemma 6 applies to any selection of one child per i and therefore also to their averages. Thus at each depth k the mean changes by at most εₖ, and

```math
 \|y_s(P)-x_s\|\le e_{|s|},\qquad
 e_k=\sum_{l\ge k}\varepsilon_l .
```

Each y_s(P) is exactly the weighted average of the corresponding child limits.

Take as new ball B the closed convex hull of all

```math
 b+\sigma y_s(P),\qquad
 \|b\|\le\eta,\quad \sigma\in\{-1,1\},\quad s\in P
```

over the allowed subtrees for b. This bounded ball is symmetric since P is also allowed for −b. Taking midpoints over the signs shows that it contains ηB_X. Write N for its norm.

Every pair a at depth l satisfies

```math
 |H_a(v)|\le(1+3\varepsilon_l)N(v)\qquad(v\in X).
```

Indeed, if the pair was chosen for a generator, the translate contributes at most εₗ and the averages at most 1 + 2εₗ. If it was omitted, neither child nor any descendant occurs in P, so the averages contribute at most 2εₗ and the translate at most 1/8. This is the first use of keeping the two children together.

For a slice given by g > β choose a generator in it with margin δ > 0. At every sufficiently large depth k there is a descendant u such that g(b + σy_u(P)) ≥ β + δ, by exact averaging. For each i at u, choose the worse of its two children w(i), the one minimizing g(b + σy_t(P)). Independent replacement gives

```math
 \left\|\sum_i\lambda_{u,i}y_{w(i)}(P)-y_u(P)\right\|
 \le e_{k+1}+\varepsilon_k+e_k=2e_k.
```

Consequently when 2‖g‖eₖ < δ some worse child is in the slice. Its partner is there too. For their pair a, evaluating the difference of the two generators with σH_a shows that their distance is at least

```math
 \frac{2(1-\varepsilon_{k+1})}{1+3\varepsilon_{k+1}}.
```

As k tends to infinity this approaches two. This proves Theorem 1. ∎

# References

1. M. D. Acosta, J. Becerra-Guerrero and G. López-Pérez. [Stability Results of Diameter Two Properties](https://journalofconvexanalysis.com/articles/jca22001/). Journal of Convex Analysis 22 (2015), 1–17.

2. G. López-Pérez, E. Martínez Vañó and A. Rueda Zoca. [Big Weak Open Radius Versus Big Slice Diameter](https://arxiv.org/abs/2510.15461). Mediterranean Journal of Mathematics (2026).

3. G. López-Pérez and A. Rueda Zoca. [Strongly regular Banach spaces with big weakly open subsets in the unit ball](https://arxiv.org/abs/2607.12471). See Questions 1 and 2.

4. sparklesviii23, Solved Conjectures. [Renorming spaces that fail CPCP so weakly open sets have radius one](https://github.com/sparklesviii23/solved-conjectures/tree/814487a0d8d114dbf4e1b6aa806c48e5c7b551ea/results/functional-analysis/lopez-perez-rueda-zoca-2026-question-2) and [Renorming spaces without the Radon–Nikodým property so all slices have radius one](https://github.com/sparklesviii23/solved-conjectures/blob/814487a0d8d114dbf4e1b6aa806c48e5c7b551ea/results/functional-analysis/lopez-perez-rueda-zoca-2026-question-1/paper.tex). Entries 302 and 303, including the appendix to 303.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the paired constructions and wrote the manuscript. The radius-one framework and the underlying tree and vector-measure lemmas are due to [4].
