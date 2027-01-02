# Formalized steps in the rational Ghioca–Tucker construction

[Paper](../dmm.pdf) · [Proof audit](../verification.md) · [Module imports](DMM.lean) · [Axiom audit](Audit.lean) · [Recorded output](axioms.txt)

**Partial formalization.** Theorems 1.1 and 7.1 are written proofs. This project has no Lean declaration establishing either theorem in full. The table identifies the strongest conclusions and the inputs that remain mathematical arguments.

## Replay

The checked configuration used Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.10 or later, run from this directory.

```sh
lake exe cache get
./check.sh
```

The script builds `DMM`, runs `lake env lean Audit.lean`, checks the printed axiom lists and runs `lake env leanchecker DMM`. The [audit script](check_audit.py) checks the declaration names and axiom lists against the local source and the three permitted foundational axioms. With the adjacent [coefficient file](../equations.txt), it also compares the five integer forms character by character after whitespace and exponent normalization. The separate [Python computation](../check.py) reconstructs the forms from the matrix in the paper. The script reading the axiom output is a consistency check. The proofs are checked by Lean.

## Paper to Lean

The project uses homogeneous coordinates and the induced maps on projective points. Density is tested against polynomials on nonzero representatives. All declarations are in the `DMM` namespace.

| Statement | Lean declaration | What the proof establishes |
| --- | --- | --- |
| Construction | [`basefree_zero`](DMM/BaseFree.lean#L164) · [`projective_factor`](DMM/Projective.lean#L68) | No common projective zero of the four displayed quintics over any field of characteristic zero. Positive iterates on the curve factor through the same conic. |
| Theorem 1.1(1) | [`rational_curve_dense`](DMM/TorsionResult.lean#L59) | Density over every algebraically closed field of characteristic zero, in particular over the algebraic closure of ℚ. |
| Theorem 1.1(2) | [`rational_periodic_support`](DMM/AmbientResult.lean#L65) | For every positive iterate, a projective zero set over ℂ containing the curve and mapped onto itself is the whole space. |
| Theorem 1.1(3) | [`collision_transfers`](DMM/NormalTransfer.lean#L73) · [`CM.no_collision`](DMM/ObstructionResult.lean#L80) | A collision forces two normal pullback identities. The ensuing impossibility proof still takes geometric hypotheses described below. |
| Elliptic quotient | [`CM.lattes_semiconjugate`](DMM/EllipticLattes.lean#L35) · [`CM.eta_range`](DMM/EllipticSegre.lean#L35) · [`CM.eta_fibre_bound`](DMM/EllipticFibres.lean#L67) | The elliptic action on actual Weierstrass points induces the rational maps on the two factors. The product quotient maps onto the quadric with fibers of size at most four. |
| Theorem 7.1, density | [`cofinite_family_dense`](DMM/TorsionResult.lean#L67) · [`total_preperiodic_dense`](DMM/TorsionFamily.lean#L45) | Fiberwise and total-space density on the base-point-free locus. The generic-fiber argument works at a transcendental parameter. |
| Theorem 7.1, variation | [`varying_moduli`](DMM/AnalyticModuli.lean#L63) | Only finitely many complex parameters yield maps projectively conjugate to a fixed finite list from the family. |
| Theorem 7.1, containment | [`surface_preperiodic`](DMM/SurfaceImage.lean#L99) | The octic contains the curve, maps onto the quadric and is distinct from it. The quadric maps onto itself. |
| Theorem 7.1, Green potential | [`family_rank_tests`](DMM/AnalyticNonzero.lean) · [`residual_distributional_test`](DMM/AnalyticFirst.lean#L20) · [`green_square_pairing`](DMM/AnalyticRank.lean#L58) | Local uniform convergence and vanishing of mixed products for the approximants on moving patches. A genuine holomorphic arc in each base-free complex fiber admits a nonzero Laplacian pairing with arbitrarily small support. The limiting square calculation has explicit integration hypotheses. |

## Proof routes

**Arithmetic density.** Start with the two commuting maps of the projective line. Each inverse level above zero is finite. The union is infinite and the other map preserves each level, so these points have finite joint orbits. A tangent line singles out an individual point of the conic. The height theorem and the Nullstellensatz lift the conic points to the intersection. On a component through a chosen representative, the pencil meets every nonempty principal open for all but finitely many parameter values. This proves density directly, without presupposing irreducibility of the intersection.

**Periodic support.** The [tangent calculation](DMM/TangentCone.lean) and [distinct slopes](DMM/DiagonalSlopes.lean) force a polynomial vanishing along the indicated iterates to vanish on the quadric. [Noetherian stabilization](DMM/AmbientResult.lean) then rules out a proper periodic support. The argument uses equality of the image with the support.

**Commuting maps.** The Lean argument uses translation periods in place of several of the paper’s geometric tools. The [finite-fiber argument](DMM/ObstructionFibers.lean) bounds the number of partners in a correspondence. Translating by points killed by a common iterate and applying the pigeonhole principle produces periods. The [dominance argument](DMM/ObstructionDominance.lean) extends these periods by closure. [Cancellation](DMM/NormalTransfer.lean) takes place in the polynomial ring before restricting to the quadric. The two multiplicities need not be one.

## What remains

- The project needs the geometric conclusions for the smooth complete intersections and their pullbacks.
- [`CM.no_collision`](DMM/ObstructionResult.lean#L80) quantifies over projective maps presented by homogeneous forms of degree greater than one, arbitrary exponents and arbitrary positive commuting iterates. Its [remaining inputs](DMM/ObstructionReduction.lean) include a compact Hausdorff topological group structure on the complex elliptic points, density of the growing kernels, divisibility, the geometry of the periodic incidence and its period maps, and intersection and pullback facts for curves. Those inputs still need proofs for this example.
- For Theorem 7.1 the calculation of minimal relative special dimension needs the geometric obstruction over the generic field. For Green rank, the local analytic tests must be identified with the global currents. The two integrations by parts in `green_square_pairing` are hypotheses. Neither the first-power pairing on an arc nor convergence of the mixed forms alone proves the assertion about the global wedge product.

## Certificate recovery

The optional [recovery program](recover_certificates.py) reconstructs the four base-point certificates and the four certificates used to exclude points on the quadric above the specified diagonal point. Install the [paper dependencies](../requirements.txt) and run `python3 recover_certificates.py` from here. It compares recovered data with the committed Lean constants. Lean reduces the polynomial identities independently of Python.
