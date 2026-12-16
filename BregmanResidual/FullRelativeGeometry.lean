import Mathlib

/-! Elementary Bregman identities used by both original two-point algorithms. -/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def bregman (φ : E → ℝ) (grad : E → E)
    (x y : E) : ℝ :=
  φ x - φ y - inner ℝ (grad y) (x - y)

theorem bregman_nonneg_of_support
    (φ : E → ℝ) (grad : E → E)
    (hsupport : ∀ x y : E,
      φ y + inner ℝ (grad y) (x - y) ≤ φ x)
    (x y : E) : 0 ≤ bregman φ grad x y := by
  unfold bregman
  linarith [hsupport x y]

theorem bregman_four_point (φ : E → ℝ) (grad : E → E)
    (a b t w : E) :
    inner ℝ (grad b - grad a) (t - w) =
      bregman φ grad t a + bregman φ grad w b -
        bregman φ grad t b - bregman φ grad w a := by
  simp [bregman, inner_sub_left, inner_sub_right]
  ring

theorem residual_inner_le (Δ t w : E) (R : ℝ) (hw : ‖w‖ ≤ R) :
    inner ℝ Δ (t - w) ≤ (‖t‖ + R) * ‖Δ‖ := by
  have htw : ‖t - w‖ ≤ ‖t‖ + R :=
    (norm_sub_le t w).trans (by
      simpa [add_comm] using (add_le_add_left hw ‖t‖))
  calc
    inner ℝ Δ (t - w) ≤ ‖Δ‖ * ‖t - w‖ :=
      real_inner_le_norm Δ (t - w)
    _ ≤ ‖Δ‖ * (‖t‖ + R) :=
      mul_le_mul_of_nonneg_left htw (norm_nonneg Δ)
    _ = (‖t‖ + R) * ‖Δ‖ := mul_comm _ _

end FullRelative
