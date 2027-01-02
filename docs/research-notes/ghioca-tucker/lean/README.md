# Formalized steps in the rational Ghioca–Tucker construction

[Paper](../dmm.pdf) · [Proof audit](../verification.md) · [Module imports](DMM.lean) · [Axiom audit](Audit.lean) · [Recorded output](axioms.txt)

**Partial formalization.** Theorems 1.1 and 7.1 are written proofs. This project has no Lean declaration establishing either theorem in full. [Theorem statements](DMM/Theorems.lean) collect the conclusions. [`open_family`](DMM/Theorems.lean#L42) is unconditional. [`rational_of_geometry`](DMM/Theorems.lean#L68) and [`varying_of_geometry`](DMM/Theorems.lean#L87) require the explicit elliptic hypotheses in [`CM.Geometry`](DMM/GeometricReduction.lean).

## Replay

The checked configuration used Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.10 or later, run from this directory.

```sh
lake exe cache get
./check.sh
```

The script builds `DMM`, runs `lake env lean Audit.lean`, checks the printed axiom lists and runs `lake env leanchecker DMM`. The [audit script](check_audit.py) checks the declaration names and axiom lists against the local source and the three permitted foundational axioms. With the adjacent [coefficient file](../equations.txt), it also compares the five integer forms character by character after whitespace and exponent normalization. The separate [Python computation](../check.py) reconstructs the forms from the matrix in the paper. The script reading the axiom output is a consistency check. The proofs are checked by Lean.

For a single replay of the local declarations against a fresh environment containing only the external imports, run the following commands in this directory. [Replay.lean](Replay.lean) uses Lean’s kernel replay facility. The standard per-module checker in `check.sh` is available separately.

```sh
lake build DMM
lake env lean Audit.lean > audit.log
python3 check_audit.py audit.log
lake env lean -s 65536 --run Replay.lean $(sed 's/^import //' DMM.lean)
```

## Paper to Lean

The project uses homogeneous coordinates and the induced maps on projective points. Density is tested against polynomials on nonzero representatives. All mathematical declarations are in the `DMM` namespace. Start with [the unconditional fiber results](DMM/FiberResults.lean), [local current tests](DMM/AnalyticCriterion.lean) and [conditional geometric reduction](DMM/GeometricReduction.lean).

| Statement | Lean declaration | What the proof establishes |
| --- | --- | --- |
| Construction | [`basefree_zero`](DMM/BaseFree.lean#L164) · [`projective_factor`](DMM/Projective.lean#L68) | No common projective zero of the four displayed quintics over any field of characteristic zero. Positive iterates on the curve factor through the same conic. |
| Geometry of the example | [`rational_fiber`](DMM/FiberResults.lean#L16) · [`regular_zero`](DMM/ReducedResult.lean#L61) · [Hilbert functions](DMM/HilbertResult.lean) | Both pairs of defining equations have rank two off the vertex and generate prime ideals after extension to any algebraically closed field of characteristic zero. The curve has Hilbert polynomial 40n − 180 and the octic has polynomial 4n² − 16n + 36. |
| Theorem 1.1(1) | [`rational_curve_dense`](DMM/TorsionResult.lean#L59) | Density over every algebraically closed field of characteristic zero, in particular over the algebraic closure of ℚ. |
| Theorem 1.1(2) | [`rational_periodic_support`](DMM/AmbientResult.lean#L65) | For every positive iterate, a projective zero set over ℂ containing the curve and mapped onto itself is the whole space. |
| Theorem 1.1(3) | [`collision_transfers`](DMM/NormalTransfer.lean#L73) · [`CM.obstruction`](DMM/GeometricReduction.lean) | A collision forces two normal pullback identities. The ensuing impossibility proof still takes geometric hypotheses described below. |
| Elliptic quotient | [`CM.lattes_semiconjugate`](DMM/EllipticLattes.lean#L35) · [`CM.eta_range`](DMM/EllipticSegre.lean#L35) · [`CM.eta_fibre_bound`](DMM/EllipticFibres.lean#L67) | The elliptic action on actual Weierstrass points induces the rational maps on the two factors. The product quotient maps onto the quadric with fibers of size at most four. |
| Theorem 7.1, common open | [`common_open`](DMM/FiberResults.lean#L58) · [`Lift.smooth_charts`](DMM/LiftSmooth.lean) · [`FamilyIdeal.total_prime`](DMM/FamilyPrime.lean) | One rational principal open containing zero works for all the tests. Both intersections lift over square-zero ideals on every normalized chart. The vanishing ideal of the total punctured family is prime. |
| Theorem 7.1, density | [`cofinite_family_dense`](DMM/TorsionResult.lean#L67) · [`total_preperiodic_dense`](DMM/TorsionFamily.lean#L45) | Fiberwise and total-space density on the base-point-free locus. The generic-fiber argument works at a transcendental parameter. |
| Theorem 7.1, variation | [`varying_moduli`](DMM/AnalyticModuli.lean#L63) | Only finitely many complex parameters yield maps projectively conjugate to a fixed finite list from the family. |
| Theorem 7.1, containment | [`surface_preperiodic`](DMM/SurfaceImage.lean#L99) | The octic contains the curve, maps onto the quadric and is distinct from it. The quadric maps onto itself. |
| Theorem 7.1, generic fiber | [`geometric_generic_fiber`](DMM/FiberResults.lean#L27) · [`CM.generic_minimum`](DMM/GeometricReduction.lean) | Density, full periodic support and the dimension-two witness hold over the algebraic closure of ℂ(T). Minimality uses the geometric input below. |
| Theorem 7.1, rank tests | [`BT.detected_rank_one`](DMM/AnalyticPowers.lean#L59) · [`BT.green_current_descent`](DMM/AnalyticProjective.lean) | Among the powers on two-dimensional holomorphic test domains, the largest with a nonzero germ is one. Two projective lifts on the same domain give the same current on overlap, including for continuous weights. |
| Theorem 7.1, Green potential | [`BT.local_rank_tests`](DMM/AnalyticCriterion.lean#L33) · [`BT.local_green_square`](DMM/AnalyticBedford.lean#L80) | On a holomorphic disk in each good fiber, a compactly supported Laplacian test detects the first power. In every moving surface parametrization, the local Hessian current exists and its Bedford–Taylor square vanishes. |

## Proof routes

**Geometry of the fibers.** The [eight chart identities](DMM/JComplete.lean) exclude a Jacobian defect modulo 101. The proof [specializes](DMM/Specialize.lean) a hypothetical characteristic-zero defect to the residue field. To handle motion in the parameter, a homogeneous linear system that works at zero provides an open set where the same test works. For a square-zero extension the residual errors transform by the linearized equations. [Solving them](DMM/LiftLinear.lean) and renormalizing the pivot lifts the point.

**The ideals, including at the vertex.** Smoothness away from the origin does not in itself eliminate a component or nilpotents at the origin. The [regular sequence argument](DMM/ConnectedCurve.lean) lifts syzygies from a plane section. [Connectedness](DMM/ConnectedResult.lean) and the rank test give a prime vanishing ideal. To pass to the generated ideal, the [projected radial derivation](DMM/ReducedEuler.lean) acts on the degree-n pieces by n times an invertible minor. Stability of a minimal prime under tangent derivations puts it into the equation ideal modulo every power of the maximal ideal. [Krull intersection and saturation](DMM/ReducedGlobal.lean) then give equality. [The family proof](DMM/FamilyPrime.lean) applies the filtration argument to a common section to propagate polynomial vanishing from infinitely many fibers.

**Arithmetic density.** Start with the two commuting maps of the projective line. Each inverse level above zero is finite. The union is infinite and the other map preserves each level, so these points have finite joint orbits. A tangent line singles out an individual point of the conic. The height theorem and the Nullstellensatz lift the conic points to the intersection. On a component through a chosen representative, the pencil meets every nonempty principal open for all but finitely many parameter values. This proves density directly, without presupposing irreducibility of the intersection.

**Periodic support.** The [tangent calculation](DMM/TangentCone.lean) and [distinct slopes](DMM/DiagonalSlopes.lean) force a polynomial vanishing along the indicated iterates to vanish on the quadric. [Noetherian stabilization](DMM/AmbientResult.lean) then rules out a proper periodic support. The argument uses equality of the image with the support.

**Commuting maps.** The Lean argument uses translation periods in place of several of the paper’s geometric tools. The [finite-fiber argument](DMM/ObstructionFibers.lean) bounds the number of partners in a correspondence. Translating by points killed by a common iterate and applying the pigeonhole principle produces periods. The [dominance argument](DMM/ObstructionDominance.lean) extends these periods by closure. [Cancellation](DMM/NormalTransfer.lean) takes place in the polynomial ring before restricting to the quadric. The two multiplicities need not be one.

**Pullback curves.** The [normal curve on the quadric](DMM/NormalImage.lean) has prime cone ideal. An irreducible component upstairs maps onto it. Each of the two sign changes fixes a point on that component, by the explicit sections and the four-point description of the quotient fibers. Under the local [single-branch condition](DMM/SheetLocal.lean), the two reflections must preserve the component, which then contains every point over the image. For a subsequent affine isogeny, choose a component V surjecting onto the normal curve. Its period group is finite because [the periods downstairs are killed by 32](DMM/NormalPeriods.lean) and the fibers on V are finite. If V − V were proper, it could contain only finitely many of the curves V − v, contradicting finiteness of the stabilizer. Thus [V − V fills the torus](DMM/SheetDiff.lean). Each kernel translation meets V and the local condition forces it to preserve V. [The proof](DMM/SheetLift.lean) gives global irreducibility from these local and closed-map assumptions.

**Local current calculation.** The [integration by parts](DMM/AnalyticAdjoint.lean) identifies the distributional limit of the smooth Hessians. [Positivity and cutoff estimates](DMM/AnalyticMass.lean) bound each entry in total variation on a smaller neighborhood. [Weak limits](DMM/AnalyticWeak.lean) act on continuous weights, and [uniqueness](DMM/LineWeakUnique.lean) allows any such realization on tests supported there. The [mixed integral](DMM/AnalyticMixedTest.lean) vanishes before passing to the limit by the conic factorization. The [local square theorem](DMM/AnalyticBedford.lean) combines these steps without hypotheses about the integration identities or existence of the limiting actions.

**Comparing the two powers.** A first-power test on a disk can be made into a test on a surface domain by adjoining a free second variable. The map ignores that variable. A [product test function](DMM/AnalyticTensor.lean) has a first diagonal complex Hessian entry equal to the Laplacian of the disk test times the second bump. Its integral factors and [remains nonzero](DMM/AnalyticSurfaceTest.lean). A nonzero germ can be detected inside any neighborhood, so the choice of cutoff is immaterial. In the other direction, every surface parametrization permits a smaller neighborhood where all square tests vanish. [Comparison on intersections](DMM/AnalyticPowers.lean) rules out a nonzero square germ for any other realization. For a change of lift, the difference of potentials is [locally the real part of a holomorphic logarithm](DMM/AnalyticOverlap.lean). [Distributional descent](DMM/AnalyticDescent.lean) gives equality on the overlap.

## What remains

- The [geometric reduction](DMM/GeometricReduction.lean) quantifies over arbitrary homogeneous presentations of degree greater than one and arbitrary positive commuting iterates. The missing input is a realization of `CM.Geometry` on the actual elliptic product. This includes its compact Hausdorff group topology, density of the expanding kernels, the algebraic closed families and their dimension and projection properties, the local branch condition on the inverse curves, and complex multiplication for entries of period homomorphisms. [Divisibility follows from density](DMM/EllipticDivision.lean). The [inverse sheet proof](DMM/SheetConclusion.lean) derives global irreducibility from the stated inputs.
- The [relative dimension model](DMM/RelativeSpecial.lean) uses homogeneous presentations on the ambient projective space and commutation on a closed support. The paper explains why the full-support result permits this presentation for a putative witness to specialness of the curve. Lean provides the dimension-two candidate unconditionally. The lower bound still uses the complex geometric reduction after [transporting the generic fiber](DMM/TransportResult.lean).
- The Green tests are local statements in analytic coordinates. The step identifying them with the global current on the smooth total space, including the comparison of powers with the pushforward under the inclusion, remains in the paper. The [written comparison](../verification.md#comparison-with-the-global-rank) explains the implication from the parametrized version to the formulation in the paper.

## Certificate recovery

The optional [base-point recovery](recover_certificates.py) reconstructs the four base-point certificates and the four certificates used to exclude points on the quadric above a specified diagonal point. [Jacobian recovery](recover_jacobians.py) reconstructs eight further certificates. Install the [paper dependencies](../requirements.txt) and run each Python program from this directory. The programs compare their results with the committed Lean constants. For the largest identities the [packing argument](DMM/Packed.lean) bounds carries before integer comparison. Lean checks the polynomial identities independently of the Python solvers.
