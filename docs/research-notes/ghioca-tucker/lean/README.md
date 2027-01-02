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

All declarations below are in the `DMM` namespace. File links open the corresponding source.

| Paper | Lean | Inputs and scope |
| --- | --- | --- |
| §§2, 6, 7 | [`normal`](DMM/Quintic.lean#L94), [`normal_iterate`, `factor_family`](DMM/Family.lean#L37) | Exact integral quintics and octic, the one-parameter perturbation, the product identity and factorization through a single conic on the cone. |
| §§2, 6 | [`segre_restriction`](DMM/Segre.lean#L42), [`lattes_base`, `lattes_add`](DMM/Lattes.lean#L10) | Restriction in scaled Segre coordinates and addition formula in the generic affine chart. Identifying the map as a global elliptic quotient is a written step. |
| §§2, 7 | [`projective_factor`](DMM/Projective.lean#L68) | The map on `Projectivization K (Fin 4 → K)` and agreement of positive iterates after the first step. Assumes the maps have no common projective zero. |
| §§2–3 | [`ambient`](DMM/Orbit.lean#L120), [`periodic_carrier`](DMM/Correspondence.lean#L22) | Finite-component recurrence, the containment argument and finite-fiber orbit lifting. Uses incidence and dimension hypotheses. The construction of the correspondence, Raynaud's theorem and étaleness remain external. |
| §§2–4 | [`rho_not_torsion`](DMM/Directions.lean#L29), [`branch_index`](DMM/Directions.lean#L85), [`three_directions`](DMM/Directions.lean#L106) | Infinite order for the actual complex ratio, finite branch-set separation and the scalar test on a two-by-two matrix. |
| §5 | [`leading_order`](DMM/Leading.lean#L72) | Cancels the normal power and derives (5.3) coefficient by coefficient in integral domains, given the substitution laws, nonvanishing conditions and multiplicative orders. |
| §§4–5 | [`support_contradiction`](DMM/Divisors.lean#L58), [`divisor_obstruction`](DMM/Divisors.lean#L120) | The first uses (5.4), disjointness and forward injectivity. The second derives the contradiction from two pre-subtraction identities, rotations and covering degrees. The geometric objects and pullback formulas are inputs. |
| §6 | [`transfer_minor`, `exclude_zero`](DMM/Certificate.lean) | Characteristic-zero transfer and the monomial evaluation argument. No numerical matrix rank or branch-line test is asserted as a Lean theorem. |
| §7 | [`normal_first_order`, `spectrum_escape`](DMM/Family.lean), [`family_density`](DMM/Orbit.lean#L47) | Infinitesimal response, escape from a finite spectrum and density from fiberwise data. Finiteness and invariance of the fixed-point spectrum and actual algebraic density are written inputs. |
| §7 | [`uniform_potential`](DMM/Potential.lean#L97), [`escape_rate`](DMM/Rate.lean#L78) | Uniform convergence of normalized Euclidean log norms on all nonzero lifts above compact base-free parameter sets, continuity, scaling and functional equation. `basefree_open` gives openness in the complex topology. |
| §7 | [`family_density_zero`](DMM/Conic.lean#L71), [`family_derivative`](DMM/Mixed.lean#L35), [`mixed_zero`](DMM/Mixed.lean#L24) | Conic charts and the common covector giving zero mixed wedge density. Uses differentiable chart data. Here “density” refers to a differential form. |
| §7 | [`stage_limit` and `square_test`](DMM/Mixed.lean#L55), [`first_pairing`](DMM/Green.lean#L74) | Convergence on compact lifted patches and the limit argument with continuous test functionals. The integration identities, realization of these functionals by currents, fiber mass 40 and first weak limit are inputs. |

## How to read the conditional statements

In `divisor_obstruction`, the two arrays are coefficients of effective divisors on the periodic surface. The map `T` takes a prime curve to its image under the return map. The two arrays of residual orders have finite support. The theorem derives the obstruction without assuming disjointness. [The audit](../verification.md) explains its version of the forward-orbit argument.

For `square_test`, fix a smooth test function supported inside a compact chart. The functional `P i` pairs multiplication by a continuous function with the smooth form at stage $i+1$ wedged with the complex Hessian of the test function. The functional `L` is the analogous pairing with the limiting current. The hypotheses `swap` and `stokes` are the two integrations by parts in §7. Neither hypothesis assumes the square of the limit vanishes. Establishing those identities for actual currents and connecting every chart to the geometric family remain outside this project.

## Remaining work for a full theorem

1. Realize the family and its smooth curve and divisor as algebraic varieties. Establish the required open conditions and connect the explicit rank certificates to their homogeneous ideals.
2. Construct the elliptic quotient and periodic correspondence, its torsion translate, its two projections and the Gauss branch and degree data. Instantiate the divisor calculation with those maps.
3. Formalize specialness over the geometric generic field, polarization, conjugacy invariants and the minimal relative dimension.
4. Construct the currents, the chart pairings and the global integration on the family, including the first-power test. Combine these with the algebraic results in the two theorem statements.

Section 8 is an independent written observation.
