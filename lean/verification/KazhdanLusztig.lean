import SolvedProblems.KazhdanLusztig
import Lean.Util.CollectAxioms

#print axioms KLMasks.Character.hecke
#print axioms KLMasks.Character.mem_iff_bruhat
#print axioms KLMasks.Character.support
#print axioms KLMasks.Character.leading
#print axioms KLMasks.Character.triangular
#print axioms KLMasks.Character.degree_bound
#print axioms KLMasks.Character.constant_identity
#print axioms KLMasks.Character.short_interval_identity
#print axioms KLMasks.Character.outside_support
#print axioms KLMasks.Character.high_vanish
#print axioms KLMasks.phase_filter
#print axioms KLMasks.Square.unbalanced_iff_det_ne_zero
#print axioms KLMasks.Graph.selected_iff
#print axioms KLMasks.Rule.slot_range
#print axioms KLMasks.Moves.matrix_action
#print axioms KLMasks.Moves.operator_injective
#print axioms KLMasks.Moves.kernel_iff
#print axioms KLMasks.Moves.operator_iff
#print axioms KLMasks.Moves.colored_range
#print axioms KLMasks.Moves.multiply
#print axioms KLMasks.Moves.sample_relations
#print axioms KLMasks.Moves.read_letter
#print axioms KLMasks.Moves.down_specialization
#print axioms KLMasks.Moves.graph_map
#print axioms KLMasks.Moves.realize
#print axioms KLMasks.Rule.chosen_independent
#print axioms KLMasks.Rule.polynomial_independent
#print axioms KLMasks.Rule.common_bases
#print axioms KLMasks.Rule.mask_coefficient
#print axioms CoxeterSystem.geometricRepresentation_injective
#print axioms KLMasks.Rule.lower_descents
#print axioms KLMasks.rootValue_ne
#print axioms KLMasks.Rule.family_root
#print axioms KLMasks.adjusted_le_monomial
#print axioms KLMasks.monomial_independent
#print axioms KLMasks.family_independent
#print axioms KLMasks.column_homogeneous
#print axioms KLMasks.column_independent
#print axioms KLMasks.eval_column
#print axioms KLMasks.specialized_independent
#print axioms KLMasks.specialized_span
#print axioms KLMasks.Stalk.pivot_extra
#print axioms KLMasks.Stalk.span_eq_stalk
#print axioms KLMasks.Stalk.basis
#print axioms KLMasks.Stalk.basis_homogeneous
#print axioms KLMasks.Stalk.basis_specialization
#print axioms KLMasks.Stalk.coord_part
#print axioms KLMasks.Stalk.filtered
#print axioms KLMasks.Stalk.reduction_iff
#print axioms KLMasks.Stalk.lift_filtered
#print axioms KLMasks.adjusted_independent
#print axioms KLMasks.relation_span
#print axioms KLMasks.Projection.complement
#print axioms KLMasks.Projection.det_polynomial
#print axioms KLMasks.Projection.Summand.generic_inverse
#print axioms KLMasks.Projection.Summand.generic
#print axioms KLMasks.Moves.top_vanishes
#print axioms KLMasks.Moves.generic_complement
#print axioms KLMasks.Moves.splitting
#print axioms KLMasks.Projection.maximal
#print axioms KLMasks.Moves.idempotent_bottom
#print axioms KLMasks.Moves.exists_bottom
#print axioms KLMasks.Projection.reduced_zero
#print axioms KLMasks.Moves.scalar_iff
#print axioms KLMasks.simultaneous_minors
#print axioms KLMasks.Moves.endpoint_separation
#print axioms KLMasks.Moves.readRow_independent
#print axioms KLMasks.Moves.endpoint_expansion
#print axioms KLMasks.Moves.restrict_surjective
#print axioms KLMasks.Moves.grade_filtered
#print axioms KLMasks.Moves.induced_apply
#print axioms KLMasks.Moves.induced_filtered
#print axioms KLMasks.Moves.grade_preimage
#print axioms KLMasks.Moves.project_stalk_rank
#print axioms KLMasks.Moves.before_eq
#print axioms KLMasks.Moves.projected_count
#print axioms KLMasks.Moves.projected_span
#print axioms KLMasks.Moves.projected_basis
#print axioms KLMasks.Moves.simultaneous_projected_bases
#print axioms KLMasks.Moves.pivot_step
#print axioms KLMasks.Moves.determined
#print axioms KLMasks.Moves.scalar_columns
#print axioms KLMasks.Moves.scalar_distinct
#print axioms KLMasks.Moves.bottom_distinct
#print axioms KLMasks.Moves.distinct_bases
#print axioms KLMasks.Moves.bottom_comparison
#print axioms KLMasks.Moves.minimum_residue
#print axioms KLMasks.Moves.count_le_stalk
#print axioms KLMasks.Moves.bottom_bound
#print axioms KLMasks.Character.distinct_identity
#print axioms KLMasks.Character.of_bottom_character
#print axioms KLMasks.Character.mask_iff_minimum

-- Include generated declarations and private proofs in all the proof modules.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.toString.startsWith "SolvedProblems.KazhdanLusztig" then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses unexpected axiom {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No proof declarations found"
  logInfo m!"Checked axiom dependencies of {checked} declarations"
