module

public import SolvedProblems.KazhdanLusztigBases
public import SolvedProblems.KazhdanLusztigCharacter
public import SolvedProblems.KazhdanLusztigProjection
public import SolvedProblems.KazhdanLusztigSpecialization

/-! # ProofAtlas 421 — the matching rule and the remaining character problem

The two graphs are defined in KLMasks.Moves and KLMasks.Rule. The theorem
KLMasks.Rule.mask_coefficient computes their polynomial coefficients as
dimensions over a rational function field. Rule.chosen_independent proves
independence of the first order and minor. Rule.common_bases gives a
common specialization in the first kernel for all endpoints and grades.
The identification with
Kazhdan–Lusztig coefficients for arbitrary Coxeter systems remains open
in this development. See the research note for the proposed argument. -/
