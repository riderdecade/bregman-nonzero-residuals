import BregmanResidual.FullRelativeGeometry
/-!
The two-point residual descent step for Algorithm 1. The subgradient,
convexity, and relative-smoothness hypotheses are stated at their original
evaluation points. The stopping rule uses the nonzero inclusion residual.
-/

namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem twoPoint_base_comparator
    (P f : E → ℝ) (gradf : E → E)
    (φ : E → ℝ) (gradφ : E → E)
    (a t w g : E) (δ L : ℝ)
    (hsubgrad : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hconvex : f a + inner ℝ (gradf a) (w - a) ≤ f w)
    (hsmooth : f t ≤ f a + inner ℝ (gradf a) (t - a) +
      L * bregman φ gradφ t a) :
    (P t + f t) - (P w + f w) ≤
      inner ℝ (g + gradf a) (t - w) + δ +
        L * bregman φ gradφ t a := by
  simp only [inner_add_left, inner_sub_right] at *
  linarith

theorem twoPoint_descent_scaled
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (a b t w g Δ : E) (δ L lam σ R : ℝ)
    (hw : ‖w‖ ≤ R)
    (hsubgrad : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hconvex : f a + inner ℝ (gradf a) (w - a) ≤ f w)
    (hsmooth : f t ≤ f a + inner ℝ (gradf a) (t - a) +
      L * bregman φ gradφ t a)
    (hinclude : Δ = g + gradf a + lam • (gradφ b - gradφ a))
    (hstop : δ + lam * bregman φ gradφ t b +
      (‖t‖ + R) * ‖Δ‖ ≤ lam * σ * bregman φ gradφ t a) :
    (P t + f t) - (P w + f w) +
      (lam - L - lam * σ) * bregman φ gradφ t a ≤
        lam * (bregman φ gradφ w a - bregman φ gradφ w b) := by
  have hbase := twoPoint_base_comparator P f gradf φ gradφ
    a t w g δ L hsubgrad hconvex hsmooth
  have hfour := bregman_four_point φ gradφ a b t w
  have hres := residual_inner_le Δ t w R hw
  have hinner : inner ℝ Δ (t - w) =
      inner ℝ (g + gradf a) (t - w) +
        lam * inner ℝ (gradφ b - gradφ a) (t - w) := by
    rw [hinclude]
    simp [inner_add_left, inner_smul_left]
  rw [hfour] at hinner
  linarith

theorem twoPoint_descent
    (P f φ : E → ℝ) (gradf gradφ : E → E)
    (a b t w g Δ : E) (δ L lam σ R : ℝ)
    (hlam : 0 < lam) (hw : ‖w‖ ≤ R)
    (hsubgrad : P t - P w ≤ inner ℝ g (t - w) + δ)
    (hconvex : f a + inner ℝ (gradf a) (w - a) ≤ f w)
    (hsmooth : f t ≤ f a + inner ℝ (gradf a) (t - a) +
      L * bregman φ gradφ t a)
    (hinclude : Δ = g + gradf a + lam • (gradφ b - gradφ a))
    (hstop : δ / lam + bregman φ gradφ t b +
      (‖t‖ + R) * ‖Δ‖ / lam ≤
        σ * bregman φ gradφ t a) :
    (P t + f t) - (P w + f w) +
      (lam - L - lam * σ) * bregman φ gradφ t a ≤
        lam * (bregman φ gradφ w a - bregman φ gradφ w b) := by
  have hscaled : δ + lam * bregman φ gradφ t b +
      (‖t‖ + R) * ‖Δ‖ ≤
        lam * σ * bregman φ gradφ t a := by
    have hmul := mul_le_mul_of_nonneg_left hstop hlam.le
    calc
      _ = lam * (δ / lam + bregman φ gradφ t b +
          (‖t‖ + R) * ‖Δ‖ / lam) := by
            field_simp [ne_of_gt hlam]
      _ ≤ lam * (σ * bregman φ gradφ t a) := hmul
      _ = _ := by ring
  exact twoPoint_descent_scaled P f φ gradf gradφ
    a b t w g Δ δ L lam σ R hw hsubgrad hconvex hsmooth hinclude hscaled

end FullRelative
