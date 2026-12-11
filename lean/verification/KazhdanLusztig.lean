import SolvedProblems.KazhdanLusztig
import Lean.Util.CollectAxioms

#print axioms KLMasks.Character.hecke
#print axioms KLMasks.phase_filter
#print axioms KLMasks.Square.unbalanced_iff_det_ne_zero
#print axioms KLMasks.Graph.selected_iff
#print axioms KLMasks.Rule.slot_range
#print axioms KLMasks.Rule.chosen_independent
#print axioms KLMasks.Rule.polynomial_independent
#print axioms KLMasks.Rule.common_bases
#print axioms KLMasks.Rule.mask_coefficient
#print axioms KLMasks.adjusted_independent
#print axioms KLMasks.relation_span
#print axioms KLMasks.Projection.complement
#print axioms KLMasks.simultaneous_minors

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
