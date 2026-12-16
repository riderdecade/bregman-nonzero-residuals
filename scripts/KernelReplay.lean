import Lean.Replay
import Lean.Elab.Command
import BregmanResidual

/-!
Replays the main theorems, and everything they depend on, through the Lean
kernel starting from an empty environment. Run with

    lake env lean scripts/KernelReplay.lean
-/

open Lean Elab Command

/-- All constants reachable from `roots`. Fails on unsafe or partial
declarations and on any non-standard axiom. -/
partial def proofClosure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if selected.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"MISSING {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"UNSAFE_OR_PARTIAL {n}"
    if ci matches .axiomInfo _ then
      unless n == `propext || n == `Classical.choice || n == `Quot.sound do
        throw <| IO.userError s!"NONSTANDARD_AXIOM {n}"
    selected := selected.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    if let .inductInfo v := ci then
      todo := v.all ++ v.ctors ++ todo
  return selected

def replayRoots (env : Environment) (roots : List Name) : IO Unit := do
  let closure ← proofClosure env roots
  IO.println s!"CLOSURE_CONSTANTS {closure.size}"
  let empty ← mkEmptyEnvironment 0
  unless empty.header.trustLevel == 0 do
    throw <| IO.userError "NONZERO_EMPTY_TRUST"
  unless empty.constants.toList.isEmpty do
    throw <| IO.userError "NONEMPTY_STARTING_ENVIRONMENT"
  let checked ← Lean.Environment.replay closure empty
  for n in roots do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"ROOT_MISSING_AFTER_REPLAY {n}"
  IO.println "KERNEL_REPLAY_SUCCESS"

run_cmd do
  let env ← getEnv
  replayRoots env
    [``BregmanResidual.main_algorithm1_convergence_and_nonzero_steps,
     ``BregmanResidual.main_algorithm2_convergence_and_nonzero_steps,
     ``BregmanResidual.main_algorithm1_two_sequences_converge,
     ``BregmanResidual.main_algorithm2_zero_relative_convergence,
     ``BregmanResidual.main_algorithm1_zero_residual_retained,
     ``BregmanResidual.main_algorithm2_zero_residual_retained,
     ``BregmanResidual.main_algorithm1_averaged_attained_rate,
     ``BregmanResidual.main_algorithm2_attained_rate,
     ``FullRelative.sourceA1A5_algorithm1_convergence_and_nonzero_steps,
     ``FullRelative.algorithm1_eReal_last_objective_by_cases,
     ``FullRelative.algorithm1_eReal_averaged_attained_rate,
     ``FullRelative.algorithm1_eReal_attained_weighted_rate,
     ``FullRelative.algorithm1_eReal_small_sigma_little_o,
     ``FullRelative.algorithm1_eReal_small_sigma_objective_tendsto,
     ``FullRelative.algorithm1_eReal_two_sequences_converge_of_B,
     ``FullRelative.sourceA1A5B_algorithm1_two_sequences_converge,
     ``FullRelative.sourceA1A5B_algorithm1_two_sequences_converge_of_Q_optimum,
     ``FullRelative.sourceA1A5C_algorithm2_convergence_and_nonzero_steps,
     ``FullRelative.sourceA1A5C_algorithm2_zero_relative_convergence,
     ``FullRelative.algorithm2_eReal_objective_tendsto,
     ``FullRelative.algorithm2_eReal_attained_rate,
     ``FullRelative.algorithm2_eReal_optimal_cluster,
     ``FullRelative.eReal_a5_global_minimizer_unique,
     ``FullRelative.eReal_a5_algorithm1_global_unique,
     ``FullRelative.eReal_a5_algorithm2_global_unique,
     ``FullRelative.eReal_algorithm1_step_of_A5,
     ``FullRelative.eReal_source_nonzero_candidate_algorithm1,
     ``FullRelative.eReal_source_nonzero_candidate_algorithm2,
     ``FullRelative.algorithm1_old_relative_accepted,
     ``FullRelative.algorithm2_old_relative_accepted]
