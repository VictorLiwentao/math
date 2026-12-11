import SolvedProblems.Witsenhausen
import Lean.Util.CollectAxioms

#print axioms Witsenhausen.estimation_split
#print axioms Witsenhausen.value_eq_reduced
#print axioms Witsenhausen.decoder_unique
#print axioms Witsenhausen.posterior_moment
#print axioms Witsenhausen.reduced_lsc
#print axioms Witsenhausen.exists_optimal
#print axioms Witsenhausen.optimal_representation
#print axioms Witsenhausen.encode_ae
#print axioms Witsenhausen.encode_l2
#print axioms Witsenhausen.Tree.stabilizes
#print axioms Witsenhausen.Accurate.value_error
#print axioms Witsenhausen.Accurate.infinite
#print axioms Witsenhausen.search
#print axioms Witsenhausen.all_optima

-- Include generated declarations and private proofs in all the proof modules.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.toString.startsWith "SolvedProblems.Witsenhausen" then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} uses unexpected axiom {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No proof declarations found"
  logInfo m!"Checked axiom dependencies of {checked} declarations"
