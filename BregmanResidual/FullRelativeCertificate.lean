import Mathlib

/-!
An exact, nonzero two-point residual certificate for the relative stopping rule.
This is an arithmetic certificate, not the general convergence theorem.
-/

namespace FullRelative

theorem witness_residual :
    (1 : ℚ) / 2 + 51 / 100 - 1 = 1 / 100 := by
  norm_num

theorem witness_two_points :
    (1 : ℚ) / 2 ≠ 51 / 100 := by
  norm_num

theorem witness_residual_nonzero :
    (1 : ℚ) / 100 ≠ 0 := by
  norm_num

theorem witness_acceptance :
    (1 : ℚ) / 20000 + 3 / 200 < 1 / 32 := by
  norm_num

theorem witness_acceptance_with_nonzero_residual :
    (1 : ℚ) / 2 ≠ 51 / 100 ∧
    (1 : ℚ) / 100 ≠ 0 ∧
    (1 : ℚ) / 2 + 51 / 100 - 1 = 1 / 100 ∧
    (1 : ℚ) / 20000 + 3 / 200 < 1 / 32 := by
  exact ⟨witness_two_points, witness_residual_nonzero,
    witness_residual, witness_acceptance⟩

end FullRelative
