module

public import SolvedProblems.KazhdanLusztigBases
public import SolvedProblems.KazhdanLusztigCriterion
public import SolvedProblems.KazhdanLusztigCyclic
public import SolvedProblems.KazhdanLusztigPolynomial
public import SolvedProblems.KazhdanLusztigProjection
public import SolvedProblems.KazhdanLusztigSpecialization
public import SolvedProblems.KazhdanLusztigObstruction

/-! # ProofAtlas 421 — the matching rule and the remaining character problem

The two graphs are defined in KLMasks.Moves and KLMasks.Rule. The theorem
KLMasks.Rule.mask_coefficient computes their polynomial coefficients as
dimensions over a rational function field. Rule.chosen_independent proves
independence of the first order and minor. Rule.common_bases gives a
common specialization in the first kernel for all endpoints and grades.
Moves.colored_range identifies the first kernel with the homogeneous
commuting operators on decorated monomials over the complex numbers.
Moves.graph_map and Moves.realize identify the second graph with their
evaluated columns in every degree simultaneously. Moves.splitting proves
the generic complement and the bases for one rational choice given a
projection killing the unit and scalar endomorphisms of its kernel.
Moves.exists_bottom constructs a projection onto the complement of an
indecomposable containing the bottom line in this model. Moves.scalar_iff
characterizes the remaining scalar condition by a square-zero test.
Stalk.basis gives the homogeneous down-step basis of the polynomial
restriction image. Stalk.reduction_iff and Stalk.lift_filtered compare
reduction at the origin with evaluation modulo lower columns.
Moves.endpoint_expansion proves support preservation at the graph
specialization and Moves.induced_filtered gives the filtered action.
Moves.minimum_residue computes each matching count as the minimum
quotient dimension over all eligible operators. Moves.bottom_bound
bounds every coefficient by the specialized rank of one indecomposable.
Moves.projected_count gives equality under the scalar condition.
Moves.simultaneous_projected_bases proves independence and spanning of
the projected monomials in the specialized quotients under this condition.
Moves.determined and Moves.scalar_columns restrict the endomorphism test
to masks omitting one occurrence of every generator. Moves.distinct_bases
discharges it for words with pairwise distinct generators.
Character.constant_identity compares degree zero for all reduced words.
Character.short_interval_identity proves every coefficient for length
difference at most one. Character.distinct_identity proves all degrees
for words with distinct generators, with no bound on length.
Character.of_bottom_character and Character.mask_iff_minimum isolate
the outstanding general comparison. The general identification with
Kazhdan–Lusztig coefficients for arbitrary Coxeter systems remains open
in this development. See the research note for the proposed argument. -/
