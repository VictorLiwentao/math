# A continuous spectral symmetrization of arbitrary bounded open sets

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** Every nonempty bounded open set in dimension at least two can be joined to a ball by a continuous path of open sets of the same volume along which the first Dirichlet eigenvalue decreases weakly and the torsional rigidity increases weakly. Continuity holds for every Dirichlet solution in the strong Sobolev norm. [Kaiwen Jin’s manuscript](https://github.com/yuiyuiui/AI4MResearch/tree/main/papers/continuous-path-to-the-ball-dirichlet-eigenvalue-and-torsion) of 26 December 2026 also addresses the general-domain question in Remark 3.5 of Buttazzo [1]. The central step is local. We follow an auxiliary path for a short time, approximate it by polyhedra, and correct the two spectral errors exactly by removing spherical surfaces of zero volume. A quantitative comparison between the first eigenvalue and the torsion function allows the two improvements to occur at very different rates.

# 1. The question and the construction

For a bounded open set D let Rᴅ be the zero-extended Dirichlet inverse of the negative Laplacian. Write wᴅ = Rᴅ1, T(D) = ∫wᴅ and λ(D) for the first Dirichlet eigenvalue.

**Theorem 1.** Suppose d ≥ 2 and Ω is a nonempty bounded open subset of Euclidean d-space. There are bounded open sets Dₜ in one fixed bounded region, 0 ≤ t ≤ 1, starting at Ω and ending at a ball, such that, for s ≤ t,

```math
 |D_t|=|\Omega|,\qquad T(D_s)\le T(D_t),\qquad
 \lambda(D_s)\ge\lambda(D_t).
```

For every square-integrable f, the map t ↦ Rᴅₜ f is continuous in the strong H¹ norm, with all solutions extended by zero.

Buttazzo and Pratelli [2, Theorem 1.1] give this path from a polyhedron. To use their theorem one needs to reach just one polyhedron. An approximating sequence alone does little here. Passing between two excellent approximations can reverse either inequality, and even a cut of zero volume can produce a jump in the Dirichlet inverse.

We first follow continuous Steiner symmetrization in one direction. We fill its jumps in the ordered space of closed Sobolev ideals. This gives a continuous auxiliary curve, some of whose members need not be open sets. Close to the starting point, a strict local energy estimate lets us parametrize this curve by the gain in torsion. In this parameter the gain in the first eigenvalue is Hölder continuous. We prove the estimate for arbitrary ideals in Section 3.

The rest of the proof converts this short auxiliary curve into a curve of actual open sets. We prescribe slightly smaller improvements in the two numbers and approximate the ideals with any requested accuracy. The deliberate losses are chosen in a cone. Its two directions are the effects of cutting two small spheres in each component carrying the first eigenvalue. Coordinating the radii across tied components makes each perturbation scalar to first order on the whole first eigenspace. We need a uniform estimate on *increments* of the effects, since an estimate on the size of an error alone would give no continuous choice of radii. The spheres are then opened along caps, giving the desired polyhedron.

# 2. Dirichlet spaces and order

Work in a ball B large enough to contain all the constructions with room to spare. Use the Dirichlet norm on H = H¹₀(B). An ideal I will mean a closed linear subspace such that v ∈ I, u ∈ H and |u| ≤ |v| almost everywhere imply u ∈ I. The spaces H¹₀(D) of open subsets, extended by zero, are ideals. For instance, approximate |v| by nonnegative functions compactly supported in D and take minima with the positive and negative parts of u. We use the strong H¹ continuity of these lattice operations.

Let Rᵢ f solve the weak Dirichlet equation in I, and use wᵢ, T(I), λ(I) as above. We use only nonzero ideals. The order property gives the usual comparison principle by testing with a positive part. In particular,

```math
 |R_I f|\le \|f\|_\infty w_I,\qquad
 T(I)=\|w_I\|_H^2,\qquad
 1/\lambda(I)=\|R_I\|_{2\to2}.
```

The functions Rᵢ f for bounded f have dense linear span in I by orthogonality. Thus wᵢ generates I as a closed ideal. We call {wᵢ > 0}, taken modulo null sets, the support of I. Every element vanishes almost everywhere off this support. For an open D the support agrees with D by interior ball comparison.

We use Mosco convergence of the subspaces. Weak limits of bounded sequences from converging spaces must belong to the limit, and every limit vector must have strongly convergent approximants. Equivalently the orthogonal projections converge strongly on H, by the least-distance characterization of the projection. This topology is metrizable on the subspaces using a countable dense set. It gives strong convergence of Rᵢ f in H for each f. It also gives operator norm convergence of the inverses on L² by factoring through the compact embedding H → L² and its adjoint. In particular both T and λ are continuous.

Here are two order facts used below. If I ⊂ J then

```math
 T(J)-T(I)=\|w_J-w_I\|_H^2.
```

Equality implies I = J by generation. Also, every pair I ⊂ J can be joined by a continuous increasing chain of ideals. To see this, take a maximal chain between them. It contains the intersection and the closed union of each nonempty subchain. These are the monotone projection limits, so its T-values form a closed interval once there are no consecutive distinct ideals.

For this last point take U strictly contained in V in the chain. Call a point exceptional if in every neighborhood some smooth multiplier supported there takes an element of V outside U. There must be at least two exceptional points. Otherwise partitions of unity imply that every element of V supported compactly away from at most one point belongs to U. This gives V ⊂ U by truncation, cutoffs and the zero H¹ capacity of a point for d ≥ 2. Here all ideals are supported in a fixed smaller ball. Using disjoint neighborhoods of two such points, adjoin to U a localized element of V outside U from the first neighborhood, taking the closed ideal generated. The result still localizes into U on the second neighborhood, as is seen by applying a multiplier there to dominated finite sums and taking limits. This gives a strict intermediate ideal. In a gap between consecutive elements it could be inserted into the chain. Thus the chain is parametrized continuously by T, as asserted.

# 3. A quantitative comparison using only torsion

**Lemma 2.** On ideals in B with λ ≤ Λ there are constants C and β > 0, depending only on B, d and Λ, such that

```math
 |\lambda(I)-\lambda(J)|\le C\|w_I-w_J\|_2^\beta .
```

The issue is that the zero sets can differ on complicated collections of very small obstacles. We will transfer a trial function as a multiple of torsion. The multiplier is regularized on a scale much larger than the L² difference of the two torsion functions.

**A determinant estimate.** Let w = wᵢ and let u be a nonnegative normalized first eigenfunction in I. Both functions and their right-hand sides are uniformly bounded. For u this follows by testing with truncated powers and Sobolev iteration. In detail, with χ = d/(d−2) for d > 2 and χ = 2 for d = 2 one obtains

```math
 \|u\|_{p\chi}\le (C_B p^2(1+\Lambda))^{1/p}\|u\|_p,\qquad p\ge2,
```

by testing with u times the (p−2)-nd power of its truncation and applying Sobolev to u times the half power. The product of the factors at geometric p is finite. Also 0 ≤ u ≤ Cw, by comparison. Use zero extensions throughout.

For some α in (0,1), uniformly in the ideal,

```math
 |u(y)w(z)-w(y)u(z)|\le C |y-z|^\alpha
 \quad\text{for a.e. }(y,z).
 \tag{1}
```

To prove this, write D(R) for the essential supremum of the left side on pairs in a ball of radius R, keeping its center fixed. In a concentric ball of radius s between R/2 and R subtract from each function the solution with the same right-hand side in the intersection of I with H¹₀ of the small ball. The subtractions have size at most CR² by comparison with ball torsion. Denote the resulting functions by U and W.

At almost every interior y the pair (U(y), W(y)) is obtained by integrating the trace pair (u,w) on the sphere against a common density between zero and the Poisson density at y. Indeed for each linear combination its value is bounded above by the full harmonic extension of the positive part of its trace. The positive excess is an admissible test in the intersection ideal, since it has zero trace there on the sphere and is dominated by the absolute value of the combination before subtracting the harmonic majorant. Taking a countable dense set of coefficients gives simultaneous inequalities. Separation in two dimensions proves the assertion, since the integrals against densities in the indicated interval form a compact convex set with precisely these support functions.

Choose the radius s so the determinant of almost every pair of trace values is bounded by D(R). This follows by using Lebesgue points with values in the closed essential range in the larger ball and slicing in the radius. For y,z in the ball of radius θR the two Poisson densities relative to uniform probability are at most 1.1 if θ is a sufficiently small dimensional constant. Antisymmetrize the double integral for the determinant. The difference of the two products of densities has absolute value at most 1.1², and antisymmetrization introduces a factor of one half. Consequently

```math
 D(\theta R)\le (1.1^2/2)D(R)+CR^2 .
```

Iteration proves (1), using balls from a countable base or taking Lebesgue points. The argument also applies to balls crossing the ambient boundary, working with the zero extension of I in a larger space.

**Transferring a trial function.** Put v = u/w on {w > 0} and zero elsewhere. Testing the torsion equation with u²/(w+ε) and taking limits gives

```math
 \int|\nabla u|^2=\int w v^2+\int|\nabla u-v\nabla w|^2 .
 \tag{2}
```

All limits are dominated because u ≤ Cw. For a bounded Lipschitz function a the corresponding identity for wa has last term ∫w²|∇a|², directly by testing with wa².

Use a bar for averaging on a ball of radius r, set σ = α/2 and put

```math
 a=\frac{\bar u}{\bar w+r^\sigma},\qquad F=\nabla u-v\nabla w .
```

Translation in H¹ and the quotient rule give

```math
 \|a\|_\infty\le C,\quad \|\nabla a\|_\infty\le C r^{-1-\sigma},
 \quad \|wa-u\|_2\le C(r+r^\sigma).
```

These estimates use the bounded support and the derivative of a ball average. The zero extension of w satisfies −Δw ≤ 1 distributionally, by testing with the minimum of a nonnegative test function and w/ε and letting ε decrease to zero. The submean inequality gives the following inequality for small r.

```math
 w\le\bar w+Cr^2\le\bar w+r^\sigma.
```

We claim, for some η > 0,

```math
 \|w\nabla a\|_2\le\|F\|_2+Cr^\eta .
 \tag{3}
```

After differentiating the ratio and using the submean bound, it suffices by Jensen's inequality to bound

```math
 \int \fint_{B_r(x)} |v(y)-a(x)|^2|\nabla w(y)|^2\,dy\,dx .
```

Let b = α/(8(d+2)). The part with w(y) ≤ rᵇ is O(rᵇ) by testing the equation with min(w,rᵇ). The outer shell of the averaging ball of thickness r to the power 1+b costs O(rᵇ) by interchanging integrals. In the remaining region the small ball of that thickness centered at y lies inside the averaging ball. The submean bound gives

```math
 \bar w(x)\ge c r^{db+b},\qquad
 |v(y)-a(x)|\le C\big(r^{\alpha-2b-db}+r^{\sigma-b-db}\big).
```

The second inequality follows by averaging (1) against the other point and including the denominator regularization. Both exponents are positive. This proves (3).

By (2) and (3) the trial function wa has energy at most λ(I) + O(rᵋ) for some ε > 0 and norm tending to one at a power rate. For the trial function wⱼ a in J the same identity changes the energy by at most

```math
 C(1+r^{-2-2\sigma})\|w_I-w_J\|_2 ,
```

and the L² norm changes by at most C‖wᵢ−wⱼ‖₂. Take r to be a sufficiently small positive power of this distance, use the Rayleigh quotient and interchange I,J. Zero distance was covered by generation. This proves Lemma 2.

# 4. A strict local estimate for continuous Steiner motion

Fix a direction and write points as (y,z), with z along it. We use the interval motion of Brock [3]. We give the facts about continuous Steiner motion needed here, including the strict estimate. They concern the original functions before any jumps of spaces are filled.

For a finite union of intervals in a line keep the lengths fixed and multiply each center by exp(−t) up to the first contact. Merge touching intervals and repeat, ignoring endpoints modulo length zero. This is a semigroup preserving length and inclusion. Between contacts, containment of one interval in another persists since their centers approach each other. At contacts the containment holds for the merged blocks as well. By applying inclusion to intersections, the transformation contracts symmetric difference, so extends by density to measurable sets of finite length. It preserves nested families and commutes with translation up to multiplying the translation by exp(−t).

Transform nonnegative functions by applying this operation on the z-lines to their superlevel sets. Denote the result by Cₜ u. This is well defined by nesting and continuity in measure, first at rational levels and then almost everywhere. It preserves distributions and contracts L², by the layer formula for the product of two functions and inclusion applied to intersections. It contracts L∞ differences by order and the rule for shifting levels. Translation covariance therefore takes Lipschitz functions to Lipschitz functions with bound at most exp(t) times the old constant. The semigroup is strongly continuous in L² by approximation. For nonnegative H¹ functions supported in a fixed bounded region, for 0 ≤ h ≤ 1,

```math
 \|C_h u-u\|_1\le C h\|\partial_z u\|_1.
 \tag{4}
```

Indeed all endpoints have bounded speed up to mergers, their number never increases, and integration of the initial number is the one-dimensional coarea formula. One can first use piecewise affine functions and then take limits. Also every transformed point of an interval union stays within Ch of the old set and conversely in the sense of neighborhoods, by following points moving with their intervals through contacts. The upper inclusion passes to functions vanishing on an open patch, shrinking the patch by Ch.

**Energy.** We record the following computation because we need a uniform strict inequality on a single interior patch. At a regular fiber and level l write the superlevel intervals as (aⱼ,bⱼ), with endpoints functions of (y,l). Their oriented derivatives are Xⱼ = (∇ᵧ aⱼ, ∂ₗ aⱼ) and Yⱼ = (−∇ᵧ bⱼ, −∂ₗ bⱼ). The energy density in these variables is the sum over endpoints of

```math
 L(p,r)=(1+|p|^2)/r,\qquad r>0 .
```

This is the change of variable from z to level on each branch. The function L is strictly convex, with positive definite Hessian.

In a merged block with total length D, initial length-weighted center m and q = exp(−h), the final endpoints are qm ± D/2. This follows by evolution of the first moment. The oriented derivative of the new left endpoint takes the following fractions of Xⱼ and Yⱼ respectively,

```math
 A_j=\tfrac12+q(m-a_j)/D,\qquad
 B_j=\tfrac12+q(b_j-m)/D .
```

The right endpoint takes the complementary fractions. They lie in [0,1] because the contracted old interval belongs to the final interval by inclusion. Each row sum is at least one. Indeed the length-weighted average of Aⱼ+Bⱼ is one, and the same is true for the complementary row. Jensen's inequality and L(cp,cr) ≤ cL(p,r) for c ≥ 1 show that the new total density is no larger than the old one.

These calculations give

```math
 \|\nabla C_h u\|_2^2\le\|\nabla u\|_2^2 .
 \tag{5}
```

For detail, start with compactly supported continuous piecewise affine functions on a finite triangulation, chosen with no z-flat simplex of positive value. For almost every (y,l), l > 0, there are finitely many affine branches locally. The order of contacts and the final blocks are piecewise given by finitely many algebraic comparisons, by the center and length formula. On an open cell of constant choices the computation applies, with identical ties merged together. Boundaries of the cells are null. The preimage of exceptional pairs (y,l) has measure zero on the positive set, since the distribution on positive levels on almost every line is absolutely continuous and is preserved. The new endpoints have strictly signed level derivatives by the row sums, and the Lipschitz estimate above justifies the change of variables. This proves (5) on this class. Approximation and weak lower semicontinuity give it in H¹.

Suppose there is a box of base points and positive levels with a superlevel interval whose closed span and short margins on both sides lie in an interior patch on which u is smooth. Suppose its endpoints are transverse, with a uniform gap to any other interval, and its midpoint varies with base or level with some derivative bounded away from zero. We can always shrink such a box to have strict margins and uniform bounds. The interval stays single for small h. Its two oriented derivatives mix with weights (1±q)/2. They are separated by a fixed positive amount. Uniform strict convexity on the resulting compact range shows that the energy drops by at least ch on integration over this box, with c > 0. The bound persists for functions sufficiently close in C¹ on the compact patch, with the same support bound.

To justify this local statement for functions rough elsewhere, approximate in H¹ and in C¹ on the indicated patch, using gradients off simplex faces for the last approximation. This is achieved by smoothing and then interpolating on shape-regular fine meshes with generic small perturbations. The transverse endpoints persist. On a smaller box the relevant branch slopes stay bounded and separated, and the margins still prevent contacts for small h. The loss ch therefore passes to the limit by lower semicontinuity of the transformed energy.

**Finding a patch.** On a connected component U of Ω take f to be its torsion or its positive first eigenfunction. Unless U agrees with a ball in both measure and Dirichlet space, the directions giving such a patch form a dense open set.

Here is the proof. The function is positive and real analytic inside U. For almost every line in any fixed direction its zero extension is continuous on the line and zero off U, by slicing compactly supported approximations. Thus there is an interior interval at positive level with two transverse endpoints, by choosing a regular value along one of these lines. The span and margins can be kept compactly in U. The conditions for a varying midpoint persist under small changes of direction.

Assume an open family of directions has no varying patch. Continue one such pair of endpoints smoothly for nearby directions e, base points and levels. Its midpoint coordinate must be a constant c(e) in the latter two variables, since otherwise there is a varying patch. Reflection in the plane z = c(e) in direction e therefore preserves f on paired open neighborhoods. The reflections depend smoothly on e. Composing with the original reflection gives local rigid motions through the identity preserving f on a fixed smaller neighborhood.

Differentiate these motions. The resulting infinitesimal rigid fields X have X·∇f = 0 throughout U by analyticity. The same holds almost everywhere for the zero extension of the component function since its weak gradient vanishes off U. Thus this extension is invariant under the corresponding one-parameter motions, by transport along the smooth rigid flow, or by mollifying with a radial kernel. Each motion fixes the center of mass of f. The skew parts of the fields span all rotations mixing the original direction with its orthogonal complement, by differentiating the matrices Id − 2eeᵀ. These rotations generate all rotations about the common center. Hence the extension is radial.

The radial representative is continuous away from the center. The radii met by U form an interval, and on this interval the representative is strictly positive by interior positivity. Any compact subannulus in it lies in the Dirichlet space in the sense that all tests there are dominated by a multiple of f. Consequently the space agrees with that of the corresponding annulus or ball, using the polarity of the center and the zero trace on the bounding spheres. The sets agree in measure. In the annulus case choose a regular positive level giving a radial superlevel band of radii a < b with a > 0. In every direction, for transverse distances r between 0 and a, the midpoint on the positive branch is

```math
 \tfrac12\left(\sqrt{a^2-r^2}+\sqrt{b^2-r^2}\right).
```

It varies strictly. Almost every such line has the compact span and short margins in U, by the same slicing property. This is a contradiction. We have proved the patch assertion.

# 5. A short continuous curve of ideals

We construct a Mosco-continuous curve Iₓ starting at H¹₀(Ω). Its supports have volume V = |Ω| and vary continuously in measure. It contains fixed open neighborhoods of finitely many prescribed interior points in the sense of containing their test functions. On some 0 ≤ x ≤ a it satisfies

```math
 T(I_x)=T_0+x,\qquad \lambda(I_x)=\lambda_0-g(x),
 \tag{6}
```

where g is nondecreasing and Hölder continuous, g(0) = 0 and g(x) > 0 for x > 0. Subscripts 0 denote the starting values.

**The case of balls.** If every component agrees with a ball in measure and space, the balls have disjoint interiors. For one ball the theorem is immediate, keeping Ω at time zero and using the ball thereafter. For at least two, transfer volume t from another ball to a largest ball, keeping the others unchanged in size. Dilate all their centers about the origin by 1+Ct to maintain disjointness. This works for a fixed C since the enlarged radius increases by at most the same relative factor. First eigenvalues scale as the inverse square of radius, and ball torsions are a common constant times volume to the power 1+2/d. Thus the eigenvalue improves linearly to first order and the gain x in torsion is strictly increasing, with at worst a quadratic start in case of a tie. This gives (6), including Hölder continuity. For countably many balls the path is Mosco continuous by finite-component approximation for recovery. For the upper condition, the L² mass on a tail of small balls is uniformly small for bounded energy by their Poincaré inequalities, and the restrictions to each moving ball, separately extended by zero, have weak limits in its limiting space. These limits sum in the Dirichlet space by the energy bound. The supports are continuous in measure by summable volumes. At time zero use Ω itself.

**Steiner motion.** Otherwise choose a direction giving a varying patch for torsion on a nonball component. If Ω is connected choose the direction also good for its eigenfunction. Define Oₛ as the union of positivity sets of Cₛ f for nonnegative compactly supported Lipschitz f in Ω. These are open by Section 4, and O₀ = Ω. They have volume V. Indeed finitely many of the images are covered by the positivity set of the image of their sum, and an exhaustion gives the reverse bound. Compact subsets persist at nearby times by the uniform Lipschitz bound and L² continuity of the images. This also proves continuity in measure. All sets stay bounded in one fixed region.

Write Hₛ = H¹₀(Oₛ). For s ≤ t the map Cₜ₋ₛ carries nonnegative elements of Hₛ into Hₜ. For compactly supported nonnegative Lipschitz tests this follows by dominating them by a multiple of one Cₛ f using a finite subcover. Then use the semigroup law, truncation of a continuous function at a positive level and (5). Approximation gives the assertion on the entire cone. The variational characterizations of T and λ show they improve weakly.

**One-sided limits.** From the left the spaces converge in Mosco sense to Hₛ. Compact subsets give recovery. For a bounded sequence of nonnegative functions with weak limit v, move each forward the remaining short time. The transformed functions lie in Hₛ, have bounded energy, and still tend to v in L² by compactness and contraction. Split signed functions into positive and negative parts for the general upper condition.

From the right there is also a Mosco limit Hₛ⁺, possibly larger. To see this, suppose v ≥ 0 is a weak limit along times decreasing to s. For each fixed t > s the same forward argument gives Cₜ₋ₛ v ∈ Hₜ. As t decreases to s these functions recover v strongly in H by (5) and L² continuity. For a signed limit the two parts have the corresponding recoveries by compactness in L². Thus all possible weak limits have strong recoveries along every sequence from the right. They form a closed subspace by a diagonal argument, and an ideal by taking minima with strong approximants. It contains Hₛ by persistence of compact subsets and has support Oₛ modulo null sets by continuity in measure. Every preceding space maps forward into it and it maps forward into every subsequent space, on positive cones.

Insert the chains of Section 2 between the two limits at each jump, keeping the same physical time s along a chain. The forward mapping property continues to hold between any two positions, using the identity at equal times. All supports on an inserted chain still agree with Oₛ modulo null sets.

If H₀⁺ is larger than H₀ we use just its initial inserted chain. Otherwise all spaces near time zero converge to H₀. Indeed an intermediate space is squeezed between the two limiting spaces at its time. For the same reason there is convergence to the appropriate side at every physical time, including along inserted chains. Formally, approximate vectors of a right limit strongly by vectors at slightly later ordinary times, chosen on the same side of the time under consideration, and use the one-sided Mosco limits and inclusion. This proves the upper condition, while recovery follows from the smaller endpoint.

In this second case all torsions near time zero are C¹ close on the chosen compact patch to the starting torsion. This follows from strong convergence and interior harmonic estimates on the difference, since compact subsets persist. For two positions I,J in order, at times s ≤ t near zero, the strict estimate of Section 4 applied to wᵢ gives

```math
 T(J)\ge 2\int C_{t-s}w_I-\|C_{t-s}w_I\|_H^2
 \ge T(I)+c(t-s).
```

The case t = s on a chain is governed by Section 2. Thus in either case we have a continuous curve parametrized by x = T−T₀ on a nontrivial interval. Indeed the filled monotone T-values omit no intermediate value by the one-sided limits, and the strict estimate forces convergence of physical times when T-values converge. At an inserted interval use the continuity of its chain and the one-sided limits at its ends.

In this parametrization, for y ≥ x and respective physical times t ≥ s,

```math
 \|w_{I_y}-C_{t-s}w_{I_x}\|_H^2\le y-x .
```

Expand the square using the torsion equation in the later space. By (4) and boundedness in L∞ the remaining motion of w in L² costs at most C√(t−s). This proves a one-half Hölder bound in L² for the torsions. Lemma 2 supplies the claimed Hölder bound for g.

**An initial plateau.** We are done with (6) unless λ stays constant on an initial interval. This cannot happen for connected Ω. In the physical motion case apply the strict patch estimate to the starting normalized eigenfunction. In the initial chain case the old positive eigenfunction u would still minimize in an enlarged ideal J of the chain. Testing the two eigenvalue equations against their respective torsions gives

```math
 \lambda_0\int u(w_J-w_0)=0 .
```

This is impossible since the difference is nonnegative, has positive integral, is supported almost everywhere in Ω and u is strictly positive there.

For disconnected Ω fix an initial minimizing component and choose two small closed interior balls elsewhere, away from all prescribed points. After shortening the interval, each ideal on the plateau has a minimizing function vanishing on both balls. Indeed move the original component eigenfunction by the physical motion, which leaves the two patches untouched for sufficiently small time by the bounded displacement estimate. Its Rayleigh quotient cannot increase, so it minimizes. On an initial chain use the original eigenfunction.

Remove a solid ball in the first patch of radius

```math
 r(x)=\exp(-1/x^2),\qquad r(0)=0,
```

and dilate to restore volume V. The eigenvalue is now exactly

```math
 \lambda_0(1-\omega_d r(x)^d/V)^{2/d},
```

Here the dimensional factor is unit ball volume. The very small radius accounts for logarithmic capacity in dimension two. The loss is O(x²) or smaller by the elementary annulus estimate in Section 6. The dilation contributes o(x). Before dilating, cut a spherical surface in the second patch with variable radius. This changes no volume and leaves the displayed eigenvalue unchanged by the same minimizing function. By Section 6 its torsion loss is continuous and strictly increasing in the small capacity parameter with slope bounded above and below by positive constants in the sense of difference quotients. Choose the unique small parameter giving final torsion T₀+x/2. It varies continuously from zero. The resulting curve has (6) after using x/2 as parameter, with a smooth and strictly positive gain for positive times.

Here cuts on ideals mean intersection with the space imposing zero Dirichlet data on the indicated closed obstacle. The continuity and support assertions for these operations are verified next. Interior neighborhoods of all prescribed points can be retained by choosing the auxiliary balls disjoint from them and shortening the curve.

# 6. The two spectral controls

Fix finitely many distinct points interior to Ω, each surrounded by a fixed closed ball on whose neighborhood all nearby ideals under consideration contain every compactly supported smooth test. Inside each patch we may impose a zero condition on a solid concentric ball or on its bounding sphere alone. Calling the latter a screen, cutting a screen leaves its interior as a separate open ball. We always ignore a radius-zero cut.

These operations are continuous in Mosco sense when the ideals and radii vary and the cuts stay strictly inside the patches. To check this, use a smooth partition into smaller patches containing the cuts and an exterior portion. Multiplying by these cutoffs preserves the ideals. In the patches the condition is just the ordinary zero trace condition, together with interior vanishing for solid cuts. For positive limiting radii transport this condition by smooth radial diffeomorphisms converging to the identity in C¹, acting only in the patches. Composition preserves strong convergence and transports bounded weakly converging sequences to the same weak limit, as is seen first in L². At radius zero use the zero capacity of the center for recovery. For fixed cuts the exterior portions are recovered from the underlying ideal by the exterior cutoff and the interior portions can be kept unchanged. This proves the assertion, including its weak upper condition. Local tests show that the support loses exactly the volume of the solid cuts. Dilations act continuously as well by change of variables. They multiply λ by the inverse square of the scale and T by its (d+2)-nd power.

Choose a common outer radius R for the disjoint annuli, strictly inside the patches. Use the capacity parameter

```math
 k(\rho)=
 \begin{cases}
 2\pi/\log(R/\rho),&d=2,\\
 (d-2)|S^{d-1}|/(\rho^{2-d}-R^{2-d}),&d>2,
 \end{cases}
 \qquad k(0)=0 .
```

Let Hᵨ be the harmonic profile on ρ < |z| < R with boundary values zero and one, extending it by zero inside. Set H₀ = 1. For ρ < ρ′,

```math
 H_\rho(\rho') k(\rho')= k(\rho')-k(\rho),\qquad
 |\partial B_{\rho'}| H_{\rho'}'(\rho')=k(\rho').
 \tag{7}
```

These follow by integrating the radial equation.

**An incremental formula.** Let P,Q impose solid cuts with respective radii ρⱼ ≤ ρ′ⱼ on the same underlying ideal. Use bounded f ≥ 0 and denote its solutions in P and Q by U and W, respectively. Suppose in the patch at point pⱼ their values on the outer sphere are within ε of Aⱼ ≥ 0 and ‖f‖∞ is bounded by M. Then

```math
 \langle f,U-W\rangle
 =\sum_j (A_j^2+e_j)\big(k(\rho'_j)-k(\rho_j)\big),
 \tag{8}
```

where, for bounded Aⱼ, the maximum absolute error is bounded by a constant times ε + MR² plus a term tending to zero with the maximum radius for fixed R.

Indeed, in its annulus U is between the harmonic profile times (Aⱼ−ε)₊ and that profile times Aⱼ+ε+MR²/(2d). For the upper bound use the source barrier

```math
 \frac{(R^2-\rho^2)H_\rho(z)-(|z|^2-\rho^2)}{2d}
```

with source one and zero boundary values. The same bounds hold for W with its own profile, and hence for its radial derivative into the annulus at the inner sphere relative to the derivative of that profile. The derivatives exist by local boundary regularity for bounded data.

Test the U equation with W. Integrating the W equation against U away from and inside the patches gives

```math
 \langle f,U-W\rangle =
 \sum_j \left(\int_{B_{\rho'_j}\setminus B_{\rho_j}} fU
 +\int_{\partial B_{\rho'_j}} U\,\partial_r W\right).
```

All balls here are centered at their respective points. This identity uses only integration by parts on smooth inner annuli. A cutoff off those balls is an admissible common test, so the rest of the boundary never enters. Apply (7) to the surface terms. The volume terms are negligible even relative to arbitrarily short increments, since the derivative of ρᵈ with respect to k tends to zero as ρ decreases to zero. This proves (8).

For torsion use f = 1. The ball interiors retained by screens add their separate torsions, proportional to radius to the power d+2, again of vanishing derivative in k. Their first eigenvalues tend to infinity and can be disregarded in computing the first eigenvalue. In particular (8) gives the solid-ball bound and the two-sided difference quotient bound used at the end of Section 5. In applying it take R small enough for the old torsion to be nearly constant on the outer sphere and then take the spaces close and all radii small. Interior convergence on the outer sphere follows from the torsion equation and Mosco convergence.

**Ties at the first eigenvalue.** Write u₁,…,uₘ for the orthonormal first eigenfunctions of the initial domain, one positive on each minimizing component and zero elsewhere. This is a finite list by compactness and simplicity on connected components. Choose two points pᵢ and qᵢ in each such component so that

```math
 A=\sum_i \frac{w_0(p_i)^2}{u_i(p_i)^2}
 \quad<\quad
 D=\sum_i \frac{w_0(q_i)^2}{u_i(q_i)^2}.
```

The ratio cannot be constant on a component, by comparing the inhomogeneous torsion equation with the eigenfunction equation. Make these the prescribed points in Section 5.

For an underlying ideal P near the starting space with the common patches, cut screens at these points with parameters

```math
 k(\rho_{p_i})=s/u_i(p_i)^2,\qquad
 k(\rho_{q_i})=t/u_i(q_i)^2 .
```

Write P(z) for the resulting ideal at z = (s,t) and consider

```math
 L_P(z)=\big(T(P)-T(P(z)),\ \lambda(P(z))-\lambda(P)\big),
 \qquad M=\begin{pmatrix}A&D\\1&1\end{pmatrix}.
```

**Lemma 3.** Given ε > 0 one can fix R, a neighborhood of the starting ideal and a small nonnegative parameter square so that, throughout them,

```math
 |L_P(z')-L_P(z)-M(z'-z)|\le \varepsilon |z'-z| .
 \tag{9}
```

Only ideals with the fixed patches are considered. The map also depends continuously on P and z.

The first row follows from (8), moving one coordinate at a time. For the other row consider the two solid-cut spaces for an increasing coordinate. Let their inverses be R₁,R₂ with top eigenvalues μ₁,μ₂. With normalized nonnegative top eigenfunctions f₁,f₂ one has

```math
 \langle f_2,(R_1-R_2)f_2\rangle
 \le\mu_1-\mu_2\le
 \langle f_1,(R_1-R_2)f_1\rangle .
```

Apply (8) to both quadratic forms. The data are uniformly bounded by Section 3. As the underlying spaces approach the initial one and the radii go to zero, each f has, along subsequences, an L² limit of the form ∑cᵢuᵢ, with ∑cᵢ² = 1. This follows from compactness and convergence of the inverses. For this same f the solutions on *both* solid-cut spaces converge on each fixed outer sphere to the limit function divided by λ₀. Use strong L² convergence and interior estimates with bounded right-hand sides. At pᵢ we can therefore use Aᵢ = cᵢuᵢ(pᵢ)/λ₀ in (8), with error made arbitrarily small by first fixing a small R and then restricting the neighborhood and radii. Uniformity follows by the same subsequence argument and the finite dimensionality of the limiting sphere of functions.

For an increment in s the resulting leading coefficient is

```math
 \sum_i \frac{c_i^2 u_i(p_i)^2}{\lambda_0^2 u_i(p_i)^2}
 =\lambda_0^{-2}.
```

It is independent of which minimizing function is selected at either end. The computation at the qᵢ is identical. Conversion from μ to λ multiplies the difference by a factor tending to λ₀². This proves (9) by changing the coordinates separately. The preceding continuity facts prove the last assertion.

# 7. Continuous polyhedral approximation with arbitrary tolerance

We need a curve of polyhedra Pₓ for 0 < x ≤ a, after shortening a as necessary. It must converge to Ω in the Dirichlet topology at zero, have volume V, contain slightly smaller common patches, and approximate (6) with any prescribed positive continuous tolerance on this half-open interval.

**Pointwise approximation.** Let I be one of the ideals with torsion w. Approximate w in H¹ by continuous compactly supported piecewise affine functions vₙ with error o(δₙ), where δₙ decreases to zero. Choose the positive levels δₙ to avoid vertex values, adjusting them by factors between one and two if necessary. Put Pₙ = {vₙ > δₙ}. On the smaller common patches w is bounded below by ball comparison. Mollification followed by fine interpolation ensures these patches are retained. We can keep all approximations in a fixed larger ball. Indicators converge in L¹ to that of {w > 0}, directly by the error bound.

The functions (vₙ−δₙ)₊ converge strongly in H¹ to w. Thus every element of I has strong recovery, first by truncating each function dominated by a multiple of w against the approximants and then by ideal generation. For the upper condition suppose hₙ ∈ H¹₀(Pₙ) converge weakly in H. Truncate them first at a fixed absolute height K. Multiply the truncations by

```math
 1-\min(1,2|w-v_n|/\delta_n).
```

The products have bounded H¹ norm, have the same L² limit as the truncations and belong to I by domination by 2Kw/δₙ. The limit of the truncations is therefore in I. Let K increase to infinity. This proves Mosco convergence. The approximants are ordinary polyhedral open sets with polygonal or polyhedral level boundaries.

**Bridges.** Given two polyhedral approximations P,Q, join P to P ∩ Q and then reverse the corresponding motion from Q. For the first segment express the complement of Q in a large closed box as a finite union of closed convex polytopes. This can be done by subdividing along all boundary planes, including faces if needed. Inside each such polytope dilate it from a relative interior point by the common factor θ increasing from zero to one, and delete the closed copies from P. Start with P itself at θ = 0.

These decreasing open sets are continuous in volume and Mosco topology. For approach from larger factors, compactly supported tests persist because the closed obstacles converge in Hausdorff distance. For approach from smaller factors the limiting zero condition holds in the interiors of the final full-dimensional obstacles, hence on their open faces by the trace theorem. For lower-dimensional obstacles it holds on the relative interiors of the codimension-one pieces by the same local zero trace condition. Remaining edges of codimension at least two have zero H¹ capacity. Explicitly, cut off a bounded function near such a compact flat piece by a logarithmic cutoff in the normal distance, with Dirichlet cost tending to zero. Truncation removes the boundedness restriction. On each face away from edges, the space with zero trace is obtained by compactly supported approximation from the two sides. This gives exactly the required zero condition, including where obstacles meet the old boundary, using the intersection identity below. At factor zero the finite set of centers is polar. Volume continuity follows directly from the finite union description.

The bridges stay close whenever the endpoints tend to a common ideal and support. Indeed

```math
 H^1_0(P\cap Q)=H^1_0(P)\cap H^1_0(Q).
```

For nonnegative functions use minima of compactly supported nonnegative approximants. The same minimum argument gives strong recovery in intersections when the two endpoint spaces tend to the same ideal. The upper condition follows from containment in one endpoint. Every intermediate space is squeezed between the intersection and one endpoint, and the indicator convergence is equally immediate. All common interior patches survive.

Apply these facts on compact subintervals of (0,a]. In the product metric of Mosco convergence and indicator L¹ convergence, for any requested accuracy the endpoint proximity needed to control a whole bridge can be chosen uniformly on the compact image, by the preceding sequential argument. Subdivide each interval [a/2ⁿ⁺¹,a/2ⁿ] finely and choose the pointwise approximants sufficiently close, using the stricter requirement at shared endpoints. Insert the bridges. Finally dilate continuously at each parameter to volume V. Since the required dilations can be arbitrarily close to one, the same argument gives every prescribed tolerance after dilation. Require the product distance to tend to zero at zero as well, and keep slightly smaller patches inside throughout. In particular the endpoint at a can be taken to be an actual piecewise affine level polyhedron.

# 8. Choosing the losses and closing the path

There remains a compatibility issue. We can spend some of each gain in (6), but the two expenditures must remain in the interior of the cone of the columns of M. It is insufficient simply to subtract a common linear function of time, since the eigenvalue can have flat intervals.

Set m = (A+D)/2. We construct nonnegative continuous losses h₁,h₂, zero at zero and positive afterwards, such that

```math
 x-h_1(x),\quad g(x)-h_2(x)\ \text{are nondecreasing},\qquad
 A< h_1(x)/h_2(x)<D ,
 \tag{10}
```

with a fixed margin in the last condition. Take q < 1 sufficiently near one and bₙ = qⁿg(a). Choose x₀ = a and xₙ for n ≥ 1 the first point where g reaches bₙ. Then xₙ decreases to zero. If g has Hölder exponent β with constant K, we have

```math
 x_n-x_{n+1}\ge ((1-q)b_n/K)^{1/\beta}.
```

Put h₂ = c gᵖ with p > max(1,1/β), and take h₁ to interpolate linearly the values mc bₙᵖ at xₙ. On each interval the ratio in (10) lies between mqᵖ and mq⁻ᵖ. Choose q after p to put these bounds strictly inside (A,D). For sufficiently small c the slopes of h₁ are at most one by the spacing bound, and the derivative of the scalar function r ↦ crᵖ on the range of g is at most one. This proves (10). It is here that the quantitative estimate of Section 3 prevents trouble from highly concentrated gains.

Fix the margin and choose the error of Lemma 3 small enough that the Lipschitz constant of M⁻¹(Lₚ−M) is less than 1/4. Shorten the initial curve to remain inside the resulting neighborhood. For the polyhedral path from Section 7 set

```math
 b(x)=
 \begin{pmatrix}
 T(P_x)-(T_0+x-h_1(x))\\
 \lambda_0-g(x)+h_2(x)-\lambda(P_x)
 \end{pmatrix}.
```

Choose the approximation error a sufficiently small fixed multiple of h₂(x), so b(x) is close to h(x) on that scale. Then z₀(x) = M⁻¹b(x) has both coordinates bounded below by a fixed positive multiple of h₂(x), and norm bounded above by another such multiple. On the closed ball about z₀ of radius half its smaller coordinate solve

```math
 z=z_0-M^{-1}\big(L_{P_x}(z)-Mz\big).
```

By choosing the error of Lemma 3 small relative to the fixed coordinate bounds, this maps the ball into itself and is a contraction, since the bracket vanishes at zero. All choices are consistent. The margin in (10) depends only on A,D and can be fixed before choosing the neighborhood, and one may reduce c at the end to stay in the parameter square. The fixed point is continuous in x by uniqueness on the entire small square and continuity of the maps, and tends to zero as x decreases to zero.

Remove precisely the prescribed spheres from Pₓ. The resulting *open* sets have volume V. Their two values are exactly

```math
 T_0+x-h_1(x),\qquad \lambda_0-g(x)+h_2(x).
```

They are continuous in the required Dirichlet topology, including at zero by the shrinking cut argument of Section 6. Use the given Ω there. This establishes both monotonicities from the original open set to a polyhedron with finitely many spherical screens.

At the endpoint erase each screen by retaining successively smaller closed spherical caps down to a point, then deleting no obstacle. The sets increase, so both quantities improve weakly, and their volumes stay constant. The trace argument of Section 7 applies on the smooth sphere, with its moving rim of codimension two removed by logarithmic cutoffs in local coordinates. Thus this is continuous in Mosco topology even at the last point. We now have the uncut polyhedron. Apply [2, Theorem 1.1] and concatenate, rescaling time to [0,1]. This completes the proof of Theorem 1.

# References

1. Giuseppe Buttazzo. [On the continuity of the continuous Steiner symmetrization](https://doi.org/10.68381/jca30033). Journal of Convex Analysis 30 (2023), 615–626. See Remark 3.5.

2. Giuseppe Buttazzo and Aldo Pratelli. [An application of the continuous Steiner symmetrization to Blaschke–Santaló diagrams](https://doi.org/10.1051/cocv/2021038). ESAIM Control, Optimisation and Calculus of Variations 27 (2021), article 36. See Theorem 1.1 for the polyhedral case.

3. Friedemann Brock. Continuous Steiner-symmetrization. Mathematische Nachrichten 172 (1995), 25–48.

4. Alexander Yu. Solynin. [Continuous symmetrization via polarization](https://arxiv.org/abs/1102.1004). St. Petersburg Mathematical Journal 24 (2013), 117–166.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the construction and proof and wrote the manuscript.
