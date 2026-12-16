import Lean.Util.CollectAxioms
import Lean.Elab.Command
import BregmanResidual

/-!
Checks that the headline theorems of `BregmanResidual/Results.lean` and the internal theorems in the
namespace `FullRelative` exist and use no axioms beyond the three standard ones. Run with

    lake env lean scripts/CheckTheorems.lean

Any error makes the command fail.
-/

open Lean Elab Command

def headlineTheorems : List Name :=
  [``BregmanResidual.main_algorithm1_convergence_and_nonzero_steps, ``BregmanResidual.main_algorithm2_convergence_and_nonzero_steps, ``BregmanResidual.main_algorithm1_two_sequences_converge, ``BregmanResidual.main_algorithm2_zero_relative_convergence, ``BregmanResidual.main_algorithm1_zero_residual_retained, ``BregmanResidual.main_algorithm2_zero_residual_retained, ``BregmanResidual.main_algorithm1_averaged_attained_rate, ``BregmanResidual.main_algorithm2_attained_rate]

def internalTheorems : List Name :=
  [``FullRelative.sourceA1A5_algorithm1_convergence_and_nonzero_steps, ``FullRelative.algorithm1_eReal_last_objective_by_cases, ``FullRelative.algorithm1_eReal_averaged_attained_rate, ``FullRelative.algorithm1_eReal_attained_weighted_rate, ``FullRelative.algorithm1_eReal_small_sigma_little_o, ``FullRelative.algorithm1_eReal_small_sigma_objective_tendsto, ``FullRelative.algorithm1_eReal_two_sequences_converge_of_B, ``FullRelative.sourceA1A5B_algorithm1_two_sequences_converge, ``FullRelative.sourceA1A5B_algorithm1_two_sequences_converge_of_Q_optimum, ``FullRelative.sourceA1A5C_algorithm2_convergence_and_nonzero_steps, ``FullRelative.sourceA1A5C_algorithm2_zero_relative_convergence, ``FullRelative.algorithm2_eReal_objective_tendsto, ``FullRelative.algorithm2_eReal_attained_rate, ``FullRelative.algorithm2_eReal_optimal_cluster, ``FullRelative.eReal_a5_global_minimizer_unique, ``FullRelative.eReal_a5_algorithm1_global_unique, ``FullRelative.eReal_a5_algorithm2_global_unique, ``FullRelative.eReal_algorithm1_step_of_A5, ``FullRelative.eReal_source_nonzero_candidate_algorithm1, ``FullRelative.eReal_source_nonzero_candidate_algorithm2, ``FullRelative.algorithm1_old_relative_accepted, ``FullRelative.algorithm2_old_relative_accepted]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in headlineTheorems ++ internalTheorems do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
    IO.println s!"OK  {n}  axioms: {axs.toList}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"
