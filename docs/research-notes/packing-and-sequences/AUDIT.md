# Proof and scope audit

These checks distinguish mathematical implications, finite calculations, and priority. The literature check used the ranked question texts, the primary papers and targeted searches of the OpenAlex and DataCite indexes and public GitHub materials. It was not exhaustive. A proof that an expression equals a constant does not by itself establish that the underlying community will regard the constant as evaluated.

## 485 · Identification of specified interventions

**Claim.** If the requested procedure has to decide every specified policy described by a finite arithmetic formula on the unrestricted domains of the model, the negative argument applies. Its output would decide a co-r.e.-complete set. A single fixed graph suffices. A separate construction holds the conditional policy fixed and varies a pair of probabilities in a distribution for another subunit.

**Source and exact target.** [Weinstein and Blei, JMLR 2026](https://www.jmlr.org/papers/volume27/25-0899/25-0899.pdf#page=36) ask about completeness on page 36. See Definitions 1–3 for the graph and allowed interventions, Section 5 and equation (18) for the observation and effect, and Section 6.1 for the collapse and positivity assumptions. A conditional soft intervention on a subunit together with a hard intervention on a unit is within Definition 2. The question does not fix an effective language of queries. The proof spells out one such language. Its answer is sensitive to that choice.

**Most important distinction.** On the graph in the paper the effect is determined whenever the difference of the two rows of the policy is constant. The test is finite on a finite table. The obstruction is deciding the identity for all arguments of a countably supported variable. It does not rule out a complete symbolic criterion that leaves a functional identity unevaluated, or an algorithm for finite tables on arbitrary graphs. A question about one formula valid simultaneously for every conditional policy also has different quantifiers.

**Witness audit.** The observed distribution is the law of A together with the entire random joint subunit law Q. Conditional on A=1, the bias of U disappears. Conditional on A=0, the Z law is fixed and the independent fair V obscures the bias. After intervention the two models still agree on the X and Z marginals separately. The interaction detects their different coupling. Every parent tuple has positive probability. There is a positive atom at each intervention kernel. Unit mechanisms have no dependence on the number of subunits. The unbounded search is in the decision problem, never in evaluating the policy at a specified tuple.

**Checks.** [check_identification.py](check_identification.py) compares the mixtures of the entire finite subunit laws for all 625 two-by-two tables with entries 2/8 through 6/8. Of these, 85 satisfy the additive test and 540 give unequal effects. Another 128 finite comparisons check the factors 1/384 and 1/768. These tests verify arithmetic identities in finite models. The infinite conclusion uses the classical Diophantine representation theorem. [Log](identification-check.txt)

**Prior work.** [Blaschke, version 1.0.1](https://doi.org/10.5281/zenodo.25581234) reports undecidability for data fusion across finite category counts. That abstract concerns different input tables and quantifiers. [Aiad et al.](https://arxiv.org/abs/2608.24500) describe a graphical identification and estimation pipeline. Neither comparison establishes priority here.

## 473 · The Tammes problem

**Claim.** For every N at least two, the output is an isolating interval and polynomial for the optimal cosine, and compatible algebraic coordinates for a realizing code. One common field has degree at most 3^(3N−4). The stated bit bound is 2^O(N). General decidability already follows from real quantifier elimination. The proposed advance to assess is the explicit complexity and common-field argument. This does not classify the geometry of all optimizers.

**Source.** [Musin, Section 1.1](https://arxiv.org/pdf/1604.02776#page=1) asks for point placements maximizing minimum separation. The [Kuznetsov–Sahinidis abstract](https://doi.org/10.1016/j.dam.2026.05.015) discusses numerical global optimization. [Nie and Ranestad](https://arxiv.org/abs/0802.1233) analyze algebraic degrees under regularity conditions. Standard real algebraic geometry supplies the trace and univariate operations.

**Failure modes examined.** Cube faces can be shared. Repeated assignments cause no loss. One closest pair is chosen before the rotation. The grid is used to avoid a quadratic number of branch tests. Both square-hinge derivatives agree at zero. Large-parameter specialization proves rational identities, and those identities persist away from finitely many parameters. Filtering signs at small positive parameter precedes extraction of limiting roots. The sequential prefix test prevents combining coordinates from incompatible optima.

**Checks.** The [geometry checker](check_geometry.py) exercises the coefficient signs at an infinitesimal, two separated wells, an infeasible system, a multiple root, a two-coordinate sphere quotient at fixed perturbation, simplices and grid inequalities. In the sphere test there are two negative critical values before the lower distance filter and one afterward. This is a diagnostic, not a complete implementation of the exponential algorithm. [Log](geometry.txt)

## 446 · Packing regular tetrahedra

**Claim.** The matrix coefficients and tail determine the supremum as a computable real, with an independent construction attaining it to surface-order discrepancy in balls centered at the origin. This is a representation with a convergence bound. It neither singles out a familiar finite crystal as best nor proves a new record enclosure.

**Source.** [Bezdek and Kuperberg, Section 8.4](https://arxiv.org/pdf/1008.2398) discuss arbitrary congruent copies. Existence of a density maximizer is classical. Compare [de Oliveira Filho and Vallentin](https://arxiv.org/abs/1308.4893) for motion-group bounds and [this public report](https://github.com/michaellady/tetrahedron-packing-lean/blob/667addb89810cf063986e5654c75f8f49e52a65e/REPORT.md) for related periodic approximation arguments. The claims to inspect are the effective surface-width transfer bound and the local discrepancy construction.

**Failure modes examined.** Rounding needs a margin both for rotations and center displacements. Containment in the fully dilated original copy supplies that margin. The upper bound starts with an unrestricted packing. The matrix trace enforces the last seam, and the dyadic alphabets nest. For the local replacement inequality, use a common period of the background and a fixed patch lattice. The replacement is made at every patch site. Changing just one patch in an ever larger background would give no useful uniform bound. Complements of partial shells give the lower discrepancy estimate.

**Checks.** The [geometry checker](check_geometry.py) verifies rational rotations, displacement bounds, nesting and the tetrahedron volume, and compares all coefficients of a one-dimensional memory transfer trace with exhaustive periodic enumeration. No full three-dimensional matrix was constructed. [Log](geometry.txt)

## 467 · Common subsequences

**Claim.** The correction integral is absolutely convergent after grouping by vertex count, with a finite error estimate. It is an analytic representation of the constant. The graph sums grow rapidly and cancel. The proof gives no practical record or elementary evaluation. The cut-norm continuity estimate is a separate consequence.

**Sources.** [Bundschuh](https://arxiv.org/abs/cond-mat/0106326) discusses the true sequence problem. [Boutet de Monvel](https://arxiv.org/abs/cond-mat/9810119) already identifies rectangle and loop correlations. [Majumdar and Nechaev](https://arxiv.org/abs/q-bio/0410012) analyze independent Bernoulli matches. The proof includes the independent computation to avoid transferring its answer to the word model. [Frazier](https://hexagonmath.org/pdf/2612.00653v1) gives certified bounds with a different automaton. Alexander’s finite-length argument and correction are cited in the paper.

**Failure modes examined.** One comparison is made per connected component of the edge graph, so the probability is p raised to vertices minus components. Isolated rows and columns have to be removed before counting placements. The absolute integrability proof compares two nonnegative differences of Poissonized means. It does not integrate individual monomials to infinity. Splitting a matched diagonal at a block cut can lose one match. This loss is included in the finite-size bound.

**Checks.** [check_subsequences.py](check_subsequences.py) derives the graph coefficients with union polynomials, then independently compares finite word and independent-cell means on 112 rectangle and alphabet combinations with total length at most eight. The short-interval quantity in the log is not a numerical estimate of the limiting constant. [Log](subsequences-check.txt)
