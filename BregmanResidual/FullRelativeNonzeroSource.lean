import BregmanResidual.FullRelativeGradientContinuity
namespace FullRelative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Source A1 differentiability and convexity suffice for a genuinely
nonzero accepted two-point Algorithm 1 certificate. -/
theorem source_nonzero_candidate_algorithm1_of_A1
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a p gradf : E} {lam R σ : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - a) + lam * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - a) + lam * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf + lam • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b + (‖p‖ + R) * ‖Δ‖ / lam ≤
        σ * bregman φ gradφ p a := by
  exact source_nonzero_candidate_algorithm1 hP hφ hstrict
    hpP hpI haI hap hmin hφgrad
    (convex_gradient_continuousAt hφ hφgrad hpI) hlam hσ

/-- The same A1 conclusion applies to the exact source inertial
subproblem and original momentum exponent. -/
theorem source_nonzero_candidate_algorithm2_of_A1
    {domP domφ : Set E} {P φ : E → ℝ} {gradφ : E → E}
    {a y p gradf : E} {lam θ γ R σ : ℝ}
    (hP : ConvexOn ℝ domP P) (hφ : ConvexOn ℝ domφ φ)
    (hstrict : StrictConvexOn ℝ (interior domφ) φ)
    (hpP : p ∈ domP) (hpI : p ∈ interior domφ)
    (haI : a ∈ interior domφ) (hap : p ≠ a)
    (hmin : ∀ z ∈ domP ∩ domφ,
      P p + inner ℝ gradf (p - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ p a ≤
      P z + inner ℝ gradf (z - y) +
        (lam * θ ^ (γ - 1)) * bregman φ gradφ z a)
    (hφgrad : ∀ z ∈ interior domφ,
      HasFDerivAt φ (innerSL ℝ (gradφ z)) z)
    (hlam : 0 < lam) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (b g Δ : E),
      0 < ε ∧ ε < 1 ∧ b = interpolatedPoint p a ε ∧
      b ∈ interior domφ ∧ b ≠ p ∧ Δ ≠ 0 ∧
      IsDeltaSubgradientOn domP P g 0 p ∧
      Δ = g + gradf +
        (lam * θ ^ (γ - 1)) • (gradφ b - gradφ a) ∧
      bregman φ gradφ p b +
        θ ^ (1 - γ) * ((0 : ℝ) + (‖p‖ + R) * ‖Δ‖) / lam ≤
        σ * bregman φ gradφ p a := by
  exact source_nonzero_candidate_algorithm2 hP hφ hstrict
    hpP hpI haI hap hmin hφgrad
    (convex_gradient_continuousAt hφ hφgrad hpI) hlam hθ hσ

end FullRelative
