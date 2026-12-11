module

public import SolvedProblems.KazhdanLusztigBases
public import SolvedProblems.KazhdanLusztigComparison
public import SolvedProblems.KazhdanLusztigPolynomial
public import SolvedProblems.KazhdanLusztigProjection
public import SolvedProblems.KazhdanLusztigSpecialization
public import SolvedProblems.KazhdanLusztigReduction

/-! # ProofAtlas 421 — the matching rule and the remaining character problem

The two graphs are defined in KLMasks.Moves and KLMasks.Rule. The theorem
KLMasks.Rule.mask_coefficient computes their polynomial coefficients as
dimensions over a rational function field. Rule.chosen_independent proves
independence of the first order and minor. Rule.common_bases gives a
common specialization in the first kernel for all endpoints and grades.
Stalk.basis gives the homogeneous down-step basis of the polynomial
restriction image. Stalk.reduction_iff and Stalk.lift_filtered compare
reduction at the origin with evaluation modulo lower columns.
Character.constant_identity compares degree zero for all reduced words.
Character.short_interval_identity proves every coefficient for length
difference at most one. The general identification with
Kazhdan–Lusztig coefficients for arbitrary Coxeter systems remains open
in this development. See the research note for the proposed argument. -/
